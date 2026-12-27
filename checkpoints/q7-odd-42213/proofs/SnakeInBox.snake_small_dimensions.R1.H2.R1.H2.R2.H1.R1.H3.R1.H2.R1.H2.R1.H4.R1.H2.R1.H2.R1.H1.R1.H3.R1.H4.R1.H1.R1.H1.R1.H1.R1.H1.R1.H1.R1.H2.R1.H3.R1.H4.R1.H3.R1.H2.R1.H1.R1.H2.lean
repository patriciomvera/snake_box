import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2753631 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885426211) (lf 155653) (lf 155653)) (lf 468400752277372936) (lf 630851) (lf 1621353597059760168)) (node (node (lf 1207006484530044932) (lf 15302418532) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 35737416622121) (lf 14027432081) (lf 2056371)) (node (lf 5838659603) (lf 136351858458792) (lf 1117015867454570708) (lf 3252619)) (node (lf 12953329809) (lf 35738154827808) (lf 14967038159) (lf 3227975))) (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 876589) (lf 1925339) (lf 15906676941)) (node (node (lf 1771031555610981269512) (lf 15772319828) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751766697) (lf 14698586323) (lf 16712130791)) (node (lf 1269907) (lf 1548349) (lf 14698569883) (lf 3227925)) (node (lf 29139809902597) (lf 1614019) (lf 1013431976714698912) (lf 3162451))) (node (node (node (lf 7231862348606289805445) (lf 136350717116456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 14832738445) (lf 1958063)) (node (node (lf 3422740499) (lf 126459138850916) (lf 3422740499) (lf 3422740499)) (lf 417811) (lf 121510330671253) (lf 16980599003)) (node (lf 846764701211852940) (lf 139100906021045) (lf 14832853205) (lf 3195179)) (node (lf 125905692565637) (lf 125908377182341) (lf 486445941139456068) (lf 3244397))) (node (node (node (lf 13356032135) (lf 116561118134336) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 16040714439) (lf 1007667)) (node (lf 46732801122309) (lf 9002857884217955877012) (lf 9076798002144061571270) (lf 1139548161054703836)) (node (lf 999903581619568790) (lf 12953575611) (lf 1576312652513886286) (lf 3326269)) (node (lf 127004935774343) (lf 8486466157489704943750) (lf 495453140528414758) (lf 92368640737296)))) (node (node (node (node (lf 548883) (lf 1597603) (lf 548883) (lf 548883)) (lf 92919941079177) (lf 876623) (lf 876643)) (node (node (lf 13758472325) (lf 1925187) (lf 13758472325) (lf 13758472325)) (lf 26941055115281) (lf 1843409) (lf 9224480056518695862450)) (node (lf 117657878806662) (lf 4094124083) (lf 8255152219) (lf 3350935)) (node (lf 1335331) (lf 106115557171361) (lf 53332690051153) (lf 3162443))) (node (node (node (lf 4630618117) (lf 16912769148) (lf 4630618117) (lf 4630618117)) (lf 876603) (lf 6241787981) (lf 15906480301)) (node (node (lf 114910844559501) (lf 125358687682646) (lf 114910844559501) (lf 114910844559501)) (lf 12953460909) (lf 14698569875) (lf 16577781975)) (node (lf 14698373275) (lf 35738221977645) (lf 68725987057755) (lf 3326235)) (node (lf 55528894275589) (lf 1613893) (lf 6913040483) (lf 3293533))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 5436465223) (lf 16040714415)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 837768498751226002) (lf 9002984002601856041108) (lf 16846119099)) (node (lf 990895282450497676) (lf 139101174472885) (lf 15101305045) (lf 3326251)) (node (lf 8412526040113556504708) (lf 56630687883271) (lf 486445941139210276) (lf 3162479))) (node (node (node (lf 2751537159) (lf 126456722931776) (lf 2751537159) (lf 2751537159)) (lf 4228243495) (lf 1712209) (lf 67076786634802)) (node (lf 117110136283283) (lf 3422871575) (lf 9076798002144061472918) (lf 9335178535360133824700)) (node (lf 1318945) (lf 1581247) (lf 15101321435) (lf 3277119)) (node (lf 1384489) (lf 14564253833) (lf 495452590436827174) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 101716705222793) (lf 1695949) (lf 1925347)) (node (node (lf 9731956871) (lf 16644595832) (lf 9731956871) (lf 9731956871)) (lf 11215841098488869093392) (lf 1728595) (lf 16712114357)) (node (lf 2214764553) (lf 8254906427) (lf 6376087579) (lf 3326217)) (node (lf 811043) (lf 869299194305052832) (lf 53332622934096) (lf 3293515))) (node (node (node (lf 2508919334607006007301) (lf 13087604776) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1532077) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850316) (lf 136353804124246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879653521) (lf 51132995510293) (lf 1121531563521802424)) (node (lf 10403094669) (lf 11658630518499585720364) (lf 68725987057741) (lf 3260709)) (node (lf 99517413531813) (lf 11953940561512599404548) (lf 1876069) (lf 3244383))) (node (node (node (lf 4765048839) (lf 125356405981236) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 7449731143) (lf 15973843152)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012692) (lf 52232641470535) (lf 68727731888189)) (node (lf 12819062935) (lf 12685058221) (lf 139103053717709) (lf 3260721)) (node (lf 2751782919) (lf 14430101703) (lf 1099004218327990436) (lf 3342703))) (node (node (node (lf 9740061023700435124228) (lf 138551351017536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 15101206735) (lf 2007251)) (node (lf 117110136283269) (lf 3355754518) (lf 136903762043093) (lf 137455464071358)) (node (lf 53330676293649) (lf 35738356260913) (lf 15101321431) (lf 3178821)) (node (lf 26940786663433) (lf 14564335753) (lf 1108016365720846502) (lf 125353990062096)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 828759099802173576) (lf 1695939) (lf 68726792429613)) (node (node (lf 11745222791) (lf 123159530176596) (lf 11745222791) (lf 11745222791)) (lf 11879702697) (lf 6107619411) (lf 16443547861)) (node (lf 2147647496) (lf 16845873339) (lf 16846135515) (lf 3326221)) (node (lf 1859747) (lf 565315) (lf 123710025212121) (lf 3244369))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 14832738501) (lf 1958119)) (node (node (lf 1543675923) (lf 15033262176) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 50583239688212) (lf 8389615707)) (node (lf 14832328845) (lf 106115557187765) (lf 123709890978005) (lf 3227943)) (node (lf 125906229469349) (lf 15369674949) (lf 59930430971973) (lf 3342691))) (node (node (node (lf 10134610055) (lf 136351522422836) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 14027448519) (lf 15973613744)) (node (node (lf 46732801122323) (lf 16913358972) (lf 46732801122323) (lf 46732801122323)) (lf 6936804533563976614036) (lf 47834259308566) (lf 68727664771132)) (node (lf 14966841495) (lf 1564735) (lf 9298167940976811344076) (lf 3195197)) (node (lf 6912532487) (lf 14430036103) (lf 57731273252903) (lf 3277179))) (node (node (node (lf 11342520453) (lf 14362894422) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 123709085573265) (lf 2023635)) (node (lf 5838659603) (lf 136901614280873) (lf 15101272277) (lf 3162371)) (node (lf 1843361) (lf 35738289143856) (lf 14967070935) (lf 3293509)) (node (lf 57727649128485) (lf 118760544960648) (lf 66527500755045) (lf 136349106503696))))) (node (node (node (node (node (lf 286725) (lf 12886237248) (lf 286725) (lf 286725)) (lf 468400752277356552) (lf 745549) (lf 1925227)) (node (node (lf 9731940485) (lf 15435874371) (lf 9731940485) (lf 9731940485)) (lf 26941189333009) (lf 15101206733) (lf 1859795)) (node (lf 5838659591) (lf 136352328261800) (lf 1794139) (lf 3260675)) (node (lf 15100813457) (lf 106115691389105) (lf 1827031) (lf 3260743))) (node (node (node (lf 2483101701) (lf 16643981347) (lf 2483101701) (lf 2483101701)) (lf 385059) (lf 1053962173398220994) (lf 15906676909)) (node (node (lf 2951623176328392572936) (lf 136353669906516) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 97318390276241) (lf 14295916691) (lf 16712130775)) (node (lf 1532059) (lf 35738222026805) (lf 9224371956933029675162) (lf 3277077)) (node (lf 55528894308389) (lf 1630403) (lf 1013431976446263456) (lf 3277139))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 15906480269) (lf 16040714415)) (node (node (lf 5570224147) (lf 15301697636) (lf 5570224147) (lf 5570224147)) (lf 12550840499) (lf 9003002018649834406084) (lf 16980598971)) (node (lf 990879889287708812) (lf 16980091067) (lf 16980353243) (lf 3244331)) (node (lf 125906229436549) (lf 8412670172895966150788) (lf 486445941139456036) (lf 3260781))) (node (node (node (lf 7305658333200028598407) (lf 117660629778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 13893165199) (lf 811091)) (node (lf 10182981059645083369476) (lf 9002857885867424645268) (lf 8191327264458147414166) (lf 1139548161054703804)) (node (lf 999903581619568782) (lf 12953575611) (lf 1576312652513853518) (lf 3162431)) (node (lf 783718705347707014) (lf 14027382981) (lf 4058752127208773959718) (lf 98965710602256)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222823) (lf 745539) (lf 1007723)) (node (node (lf 918828891648401540) (lf 1597547) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605713) (lf 15101206673) (lf 16980582645)) (node (lf 2214780949) (lf 8254890043) (lf 6241869851) (lf 3178761)) (node (lf 303139) (lf 7121298999747529801888) (lf 53332690051105) (lf 3195211))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 7315529805) (lf 139104127590605)) (node (node (lf 97317584773257) (lf 126458199326806) (lf 97317584773257) (lf 97317584773257)) (lf 11879686289) (lf 1744981) (lf 2039929)) (node (lf 14698373275) (lf 68723839311925) (lf 68725718605909) (lf 3326241)) (node (lf 88253503491431971867082756) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3342685))) (node (node (node (lf 2617368583) (lf 116560312827956) (lf 2617368583) (lf 2617368583)) (lf 7315365933) (lf 6376005711) (lf 16040960209)) (node (node (lf 12013707411) (lf 15435915366) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 9003002017000365523092) (lf 2072701)) (node (lf 990895282853150860) (lf 12953559213) (lf 139103322218701) (lf 3178801)) (node (lf 1368103) (lf 12027664488512300269574) (lf 1099008066820260036) (lf 3211631))) (node (node (node (lf 1140924421) (lf 12885778496) (lf 1140924421) (lf 1140924421)) (lf 7449468967) (lf 53331750412305) (lf 2023669)) (node (lf 12147925125) (lf 4228177943) (lf 9076798001593970114710) (lf 1139544861982818492)) (node (lf 4362346513) (lf 1564859) (lf 15101321435) (lf 3309887)) (node (lf 26940786663461) (lf 14564335813) (lf 131407143297191) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 828759099802173604) (lf 1679555) (lf 2056427)) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (lf 11215908654132681342992) (lf 5839167571) (lf 16980549861)) (node (lf 2147663892) (lf 4501284810151336230938) (lf 4501428942933745877018) (lf 3195149)) (node (lf 1351843) (lf 869299194036617376) (lf 53332622934048) (lf 3342667))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 14027432133) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 138552827412566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460881) (lf 50583239802948) (lf 136905708208312)) (node (lf 12684845205) (lf 11658900736126696767532) (lf 68725718556749) (lf 3309861)) (node (lf 95119098552453) (lf 14295867589) (lf 59930162520133) (lf 3293535))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 7449862223) (lf 15973843120)) (node (node (lf 1220629) (lf 16643981419) (lf 1220629) (lf 1220629)) (lf 29140413874196) (lf 52232641372183) (lf 68726792364093)) (node (lf 14966546575) (lf 139100905971885) (lf 14832804045) (lf 3309873)) (node (lf 6912548903) (lf 15503843527) (lf 9003074083391570215076) (lf 3252619))) (node (node (node (lf 9731907719) (lf 14227767363) (lf 9731907719) (lf 9731907719)) (lf 16040468655) (lf 1712335) (lf 2007219)) (node (lf 954862087049461892) (lf 4161060886) (lf 15101272279) (lf 137454927200446)) (node (lf 1297089473536073744) (lf 35738356260897) (lf 15101321423) (lf 3195205)) (node (lf 57727649128487) (lf 118761216065732) (lf 1108012517094375590) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 828759099802157192) (lf 1794255) (lf 13429720636300764741676)) (node (node (lf 13892706439) (lf 125358553464916) (lf 13892706439) (lf 13892706439)) (lf 106114751783057) (lf 5839151123) (lf 16443547829)) (node (lf 155035032051730) (lf 12819325083) (lf 14832853147) (lf 3244303)) (node (lf 1351717) (lf 581699) (lf 1013431976714764496) (lf 3260753))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 15906480325) (lf 16040911055)) (node (node (lf 1812111379) (lf 15772418144) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 121510599237829) (lf 8389615675)) (node (lf 12684796045) (lf 12953559227) (lf 139103322218715) (lf 3260711)) (node (lf 125905424130181) (lf 14295801989) (lf 59930430971941) (lf 3228009))) (node (node (node (lf 11208351879) (lf 138550545711156) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 14966989007) (lf 15839396016)) (node (node (lf 3556941829) (lf 138555109113976) (lf 3556941829) (lf 3556941829)) (lf 9002857885867424759972) (lf 51682885550102) (lf 563017030879117372)) (node (lf 14966841487) (lf 4362592315) (lf 1826911) (lf 3244349)) (node (lf 88859811084653856798556166) (lf 15503777927) (lf 61029808365639) (lf 3309947))) (node (node (node (lf 11342585993) (lf 15033172035) (lf 11342585993) (lf 11342585993)) (lf 16040583343) (lf 14027448465) (lf 2023603)) (node (lf 188423) (lf 136902151184553) (lf 136904298930389) (lf 3187075)) (node (lf 12953329809) (lf 35738289143840) (lf 14967070935) (lf 3342661)) (node (lf 216195324652584968) (lf 118761216065672) (lf 57731273498665) (lf 138548129792016))))) (node (node (node (node (node (lf 155655) (lf 548899) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 647235) (lf 893035)) (node (node (lf 11611021453) (lf 15436636262) (lf 11611021453) (lf 11611021453)) (lf 35737416622097) (lf 123709085556881) (lf 1859763)) (node (lf 14429642899) (lf 1531963) (lf 6376104027) (lf 3293443)) (node (lf 15101075617) (lf 106115691389089) (lf 1827023) (lf 3293511))) (node (node (node (lf 4630585349) (lf 16644333688) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 1679437) (lf 16980484301)) (node (node (lf 2951695233922430500872) (lf 138552693194836) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879686313) (lf 14698602707) (lf 2023655)) (node (lf 1794203) (lf 68723839311931) (lf 1810525) (lf 3277083)) (node (lf 55528088969221) (lf 1728707) (lf 1013430876934635680) (lf 3178845))) (node (node (node (lf 1543577607) (lf 105565196386356) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 8707854109071898083468) (lf 16040911055)) (node (node (lf 3025491222364862709779) (lf 15772450916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148170899) (lf 8117540287063797563540) (lf 2056411)) (node (lf 990895282853200020) (lf 106115557138605) (lf 123709890928845) (lf 3260715)) (node (lf 6641602578041397330052) (lf 1630279) (lf 468429893160960036) (lf 3309933))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 3288719375) (lf 16040845519) (lf 811059)) (node (lf 12147925139) (lf 4228276263) (lf 9076798002144061571222) (lf 1139548161054572732)) (node (lf 999903581619536014) (lf 12953575599) (lf 1576312102422495310) (lf 3211583)) (node (lf 1035920284480454790) (lf 14564253893) (lf 468430992672604198) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 14228414548) (lf 1106053) (lf 1106053)) (lf 101716705222821) (lf 876635) (lf 1941739)) (node (node (lf 1215997189231337478) (lf 1925315) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 35737416572945) (lf 1712273) (lf 16712114405)) (node (lf 1543675913) (lf 4228341811) (lf 6376087635) (lf 3227913)) (node (lf 319523) (lf 869299194305118384) (lf 53332689952801) (lf 3244363))) (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 6241755205) (lf 139104127590573)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 51132995625029) (lf 136905708437720)) (node (lf 10805797013) (lf 68723839311917) (lf 53332555767885) (lf 3178789)) (node (lf 88255274378863047984037892) (lf 55531042021381) (lf 15504023779) (lf 3162463))) (node (node (node (lf 2617434119) (lf 117659824472116) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 7449747535) (lf 16040960177)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 33538661720085) (lf 9003002018649834291348) (lf 68727732019293)) (node (lf 14966595739) (lf 139101174472877) (lf 15101305037) (lf 3211569)) (node (lf 3154452519) (lf 12027736546106338197510) (lf 1099008066820260004) (lf 3244399))) (node (node (node (lf 2751537157) (lf 15772155968) (lf 2751537157) (lf 2751537157)) (lf 7449600047) (lf 53331750395921) (lf 2056437)) (node (lf 14295408773) (lf 4161159206) (lf 123709622509781) (lf 137455464202462)) (node (lf 6509830161) (lf 1564847) (lf 123710025162959) (lf 3326271)) (node (lf 22542605918217) (lf 14027366537) (lf 135805189808295) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 15301640227) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 1794253) (lf 1941613)) (node (node (lf 11745239183) (lf 16913031292) (lf 11745239183) (lf 11745239183)) (lf 106114751783081) (lf 6107603027) (lf 16980549845)) (node (lf 1476558856) (lf 12819341499) (lf 14967087323) (lf 3244301)) (node (lf 1368227) (lf 869298094524989600) (lf 53332622835744) (lf 3178833))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 14832771277) (lf 1648378493627318318)) (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 50583239802900) (lf 136905573990584)) (node (lf 14832328853) (lf 11658900734477227950124) (lf 12839366271999406669900) (lf 3326245)) (node (lf 125905692598437) (lf 15369609413) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 11208302727) (lf 12080472116) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 6375989263) (lf 130857723101360)) (node (node (lf 3556941843) (lf 16644923512) (lf 3556941843) (lf 3556941843)) (lf 32988905898004) (lf 51682885648454) (lf 68727664902236)) (node (lf 12819030159) (lf 16980091061) (lf 16980353237) (lf 3326257)) (node (lf 56627600613383) (lf 13893165191) (lf 1099008066820014244) (lf 3187075))) (node (node (node (lf 11342520455) (lf 14228676692) (lf 11342520455) (lf 11342520455)) (lf 12819226791) (lf 14027448465) (lf 2056439)) (node (lf 1237015) (lf 106115288703145) (lf 136904298930391) (lf 135255903944894)) (node (lf 1319057) (lf 35738356162593) (lf 15101321423) (lf 3227973)) (node (lf 57727112241161) (lf 972891882010476680) (lf 1108016365720617126) (lf 9664552976)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 1925327) (lf 13429788191944845393964)) (node (node (lf 13892968591) (lf 126458065109076) (lf 13892968591) (lf 13892968591)) (lf 12953460911) (lf 102157552558725185994768402) (lf 16443416757)) (node (lf 155037179535378) (lf 12550824091) (lf 16846151899) (lf 3178773)) (node (lf 29140078370853) (lf 680003) (lf 8302034753247350751392) (lf 3293521))) (node (node (node (lf 13221666949) (lf 11275165736) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 13758931085) (lf 16040911023)) (node (node (lf 3422724115) (lf 136354475212896) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 119311307415701) (lf 13946297033705294348346)) (node (lf 14832607381) (lf 139101174472891) (lf 15101305051) (lf 3309863)) (node (lf 99517413499013) (lf 15369543813) (lf 57731139018789) (lf 3178861))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 16040730831) (lf 1007715)) (node (lf 5704425477) (lf 9002857885867424759956) (lf 423386199232135190) (lf 68726725247036)) (node (lf 855771900466610318) (lf 4362592303) (lf 53332690034775) (lf 3277117)) (node (lf 96218610196615) (lf 127008023109831) (lf 56631493189671) (lf 3342715))) (node (node (node (lf 756683911430455428) (lf 15033983072) (lf 756683911430455428) (lf 756683911430455428)) (lf 8781505959783715618958) (lf 15101206733) (lf 2056419)) (node (lf 5838659591) (lf 105565532881064) (lf 16711885013) (lf 3195139)) (node (lf 15100813457) (lf 292768064666468384) (lf 1827035) (lf 3162439)) (node (lf 468400752277372964) (lf 118761216049288) (lf 66527500754985) (lf 11275624488))))) (node (node (node (node (node (lf 286727) (lf 1335363) (lf 286727) (lf 286727)) (lf 101716168335525) (lf 745551) (lf 909419)) (node (node (lf 13758505101) (lf 876611) (lf 13758505101) (lf 13758505101)) (lf 35737416605737) (lf 14027432081) (lf 1728691)) (node (lf 14429642887) (lf 4228358203) (lf 6241869907) (lf 3326211)) (node (lf 123708011454609) (lf 106115557171377) (lf 1843297) (lf 3342663))) (node (node (node (lf 1409392645) (lf 16912449571) (lf 1409392645) (lf 1409392645)) (lf 876591) (lf 5436448837) (lf 16980484269)) (node (node (lf 114908697043081) (lf 123159664394326) (lf 114908697043081) (lf 114908697043081)) (lf 106114751766673) (lf 14430134419) (lf 2023639)) (node (lf 14698111123) (lf 68723570860085) (lf 53332555817045) (lf 3293467)) (node (lf 55528894341157) (lf 1859779) (lf 1859683) (lf 3277149))) (node (node (node (lf 2617319431) (lf 12080144436) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 1695823) (lf 16040911023)) (node (node (lf 10134659219) (lf 136354743648356) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 9003002018649834406036) (lf 2056379)) (node (lf 990895282853200012) (lf 12953559221) (lf 139103322218709) (lf 3309867)) (node (lf 8412490009117514285188) (lf 56630687948871) (lf 486444291670442020) (lf 3342701))) (node (node (node (lf 1140924423) (lf 125357211287616) (lf 1140924423) (lf 1140924423)) (lf 7449485359) (lf 8781650092566125265038) (lf 679987)) (node (lf 14295408787) (lf 4228276247) (lf 9076770979996205891734) (lf 1139548160517701820)) (node (lf 999903581216882830) (lf 12953575599) (lf 123710025195735) (lf 3244351)) (node (lf 1035923583015338118) (lf 14564335815) (lf 495453140528185382) (lf 9664225296)))) (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 101716168319113) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 1216014783430647814) (lf 16643981379) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11215908654132681343016) (lf 15101206673) (lf 16712114389)) (node (lf 2214780937) (lf 4228341787) (lf 8255168603) (lf 3293449)) (node (lf 417827) (lf 869299194305118368) (lf 53332555735073) (lf 3260747))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 7315497029) (lf 139104127393965)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460905) (lf 46734814781461) (lf 136905708437688)) (node (lf 14832378011) (lf 68723570810925) (lf 68725987057749) (lf 3227941)) (node (lf 88255274414894044026257412) (lf 11953868503918561476612) (lf 8634112179769926238370) (lf 3211615))) (node (node (node (lf 4764917767) (lf 123157382692916) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 6375989319) (lf 15906513073)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 32988906012708) (lf 1761367) (lf 68727732019261)) (node (lf 10805764239) (lf 16980123837) (lf 16980386013) (lf 3244337)) (node (lf 56628003282983) (lf 12027736550504384708614) (lf 1062975421309026468) (lf 3285391))) (node (node (node (lf 2751602697) (lf 136352327729216) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 1513254010252525584) (lf 2007267)) (node (lf 14295670933) (lf 4161159190) (lf 14564384981) (lf 137455464202430)) (node (lf 6510092321) (lf 1581121) (lf 15101321431) (lf 3350935)) (node (lf 57727112241189) (lf 14564237449) (lf 1108016365720846534) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 15302156388) (lf 1597575) (lf 1597575)) (lf 828755251310133384) (lf 1925325) (lf 68726792429645)) (node (node (lf 13892722831) (lf 117661971955796) (lf 13892722831) (lf 13892722831)) (lf 97318524493969) (lf 5704933395) (lf 16980549813)) (node (lf 2147663880) (lf 12685107379) (lf 14832853203) (lf 3260685)) (node (lf 1466531) (lf 1597507) (lf 53332488618016) (lf 3211601))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 15906513101) (lf 1648378493627121710)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 46734747664404) (lf 2056315)) (node (lf 12684845197) (lf 11658900736126696718380) (lf 12839492372788973043788) (lf 3211559)) (node (lf 99517145063557) (lf 13758931077) (lf 55531981545509) (lf 3342687))) (node (node (node (lf 13355786375) (lf 15772057652) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 4058707078566841466894) (lf 130857723101360)) (node (node (lf 5704425491) (lf 16912449643) (lf 5704425491) (lf 5704425491)) (lf 103916265447589) (lf 51682885648406) (lf 68727664902204)) (node (lf 14966513807) (lf 16980091053) (lf 16980353229) (lf 3178813)) (node (lf 6912598055) (lf 15503909063) (lf 1892455) (lf 3219847))) (node (node (node (lf 9731907717) (lf 14362001475) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 15101206735) (lf 2023651)) (node (lf 188435) (lf 136902151184565) (lf 16711885015) (lf 1126035162746568894)) (node (lf 1581217) (lf 35738221944865) (lf 1843423) (lf 3260741)) (node (lf 26940786647049) (lf 114362498449544) (lf 9076870067985174806694) (lf 15771762704)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 483373) (lf 1794243) (lf 16980484325)) (node (node (lf 44533509398537) (lf 14227955796) (lf 44533509398537) (lf 44533509398537)) (lf 11879702673) (lf 14430150867) (lf 2040055)) (node (lf 155037179789339) (lf 9224227824150620029082) (lf 14967070875) (lf 3195157)) (node (lf 55528357437477) (lf 811075) (lf 1013431976714764448) (lf 3342673))) (node (node (node (lf 13221798021) (lf 15771959336) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 15906611405) (lf 1958095)) (node (node (lf 5570207763) (lf 138553498501216) (lf 5570207763) (lf 5570207763)) (lf 483379) (lf 134705007206597) (lf 2072827)) (node (lf 14832607373) (lf 12685107381) (lf 139103053766869) (lf 3162411)) (node (lf 125906229502117) (lf 125908377247941) (lf 59930162274341) (lf 3195245))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 14966972615) (lf 1007699)) (node (lf 5704687637) (lf 9002839869819446395028) (lf 122610110881991) (lf 139104127525053)) (node (lf 999887088542466190) (lf 1432179870104240174) (lf 53332690001999) (lf 3309885)) (node (lf 127005338443943) (lf 118211393151111) (lf 495453140528414790) (lf 10939924496))) (node (node (node (lf 1207006484530069517) (lf 15301640259) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1450033) (lf 1712333) (lf 2056403)) (node (lf 712727) (lf 136352328261812) (lf 16711950553) (lf 3227907)) (node (lf 15101075617) (lf 35738289045536) (lf 14967038159) (lf 3211591)) (node (lf 468396903785332744) (lf 647245) (lf 66527500738601) (lf 12080930868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba235ec60b0d79 0x37c08948dd8aaa 0xb6433982e291bf 0x238607581b705b3) (w 0x12ca471c49309ad 0x8f2472c6d50cbe 0xf0a1b1c36306ce 0x1b9a473c69b0d3a)) (q (w 0xb42373c6eb0cda 0x23a615c86eb81be 0x23ae353857f09c1 0x23b62f2866505e1) (w 0x2a477c5310b25 0x1752478c06900da 0x44a2e7c5cf0cde 0x19fc37645d581fe))) (q (q (w 0x198417748f38cf2 0x23de33384d691eb 0x131626686710989 0xbba266c67f098d) (w 0x1afc37048f98572 0x12d247ec69511f7 0x1a9c27248ff8926 0xb8410782dc9203)) (q (w 0x4840728140841f 0x138c33c84e89207 0x24162b683d109c7 0x3c4483c3bb0991) (w 0x242e13a81e69213 0x23ea39dc7cf0e75 0x187c42848fb8d16 0x1a5c46d490d90b6)))) (q (q (q (w 0x19d4370490f8d22 0x22fc0bf88709223 0x24562d485de9227 0x245e42c84fd1095) (w 0x246643784fd10c1 0x21ba48dc6bf0dc9 0x135248ec8bd02fe 0x190413e491f8926)) (q (w 0x1ad433586b29243 0x248e3eb878a8d6b 0x1f0e3d387cf0f85 0x246a492c4890b35) (w 0x24a61a489278d2e 0x1ab2495c36d0479 0x22dc45e892d8d42 0x24c61ec8062925f))) (q (q (w 0x172a499c3690de1 0xf5c2f949358c3e 0x24e61eb84e6926f 0x1b8a49dc3b30985) (w 0xf64274493d8d7e 0x8f2274c6a70b06 0x64c0d881b9118a 0x25061ec84e2927f)) (q (w 0xb724a1c5f91169 0xa8411e49458cf6 0x25261d984c4928f 0x216a4a5c2b905a5) (w 0x1b9a4a6c6910d16 0x1a54451494f8c3e 0x1ed43c849518d16 0x254e115840f0e8e))))) (q (q (q (q (w 0x183c4aac6410479 0x256616282dc92af 0x724adc2af0719 0x1904329495d87b2) (w 0x8ac384874892bf 0x258624f84c68e93 0x1b924b1c6650b89 0xdfa4b2c3550d2e)) (q (w 0x10cc1fd496786b2 0x93411e496987f2 0x2094448801c92d7 0x155c31286e69123) (w 0x25be1ec84e692db 0xecc2a980e70989 0x25ce35f896492e3 0x1a7c35749758aaa))) (q (q (w 0x25e617c86ae92ef 0x86a4aec3a312b9 0x1854373497b855e 0x25fe24984b692fb) (w 0x166a4c0c61f0ca1 0x199c25b49838a96 0x1d1e3a3822a930b 0x8624c3c5770b45)) (q (w 0x153c4b2498983c2 0x145421c84229317 0x26362d185a508be 0x49e25481270a45) (w 0x263e15081b10435 0x8624c8c2af0725 0x68c16a4993855e 0x265e15c82d0932b)))) (q (q (q (w 0xff24ccc5531291 0x17424cdc46900ca 0x1b24344499d8772 0x268606982d4933f) (w 0xb424d1c6610db1 0xd6417649a58cce 0x103c49187ca934f 0x26ae0cd81fc9353)) (q (w 0x19624d6c6bf0dd9 0x1bfa4d7c1e304de 0x2c3a189b18fa6 0xd041a9823c9367) (w 0x2c4d8878c936b 0x185436b49b1881e 0x26e615c82ce936f 0x170a4ddc7d30f19))) (q (q (w 0x5c42cb49bd8cba 0x4942a18522937f 0x270e15c82ec9383 0x27161a183570479) (w 0x1c1a4e3c1a30b89 0x34c25c47078e12 0x272630a86d48e13 0x272e25986630b81)) (q (w 0x273625983a90b95 0x7f24acc0e512b1 0x2ec08d49cf8346 0x1b0434440bb896a) (w 0x27460cd82d28237 0x1b624e9c27f0701 0x160c37649d58656 0x27661f3865893af)))))) (q (q (q (q (q (w 0x21144edc16f0b25 0x1abc17c82fb13bb 0x21324efc55b0a5e 0x160c2ad83c5123e) (w 0x78c35089df0d22 0x247e030819504ea 0x14bc25a866705d9 0x72c48f80df06b2)) (q (w 0x278631085ca923f 0x276a4f1c0df0969 0xbec4d749e58a5e 0x278c24989e510c6) (w 0x26ba4f3c52f032a 0x137c1f389e713be 0x1bbc33686ad0d5e 0x654350855b123e))) (q (q (w 0x108a48fc5eb00c2 0x196432984590c52 0x277e10589af8746 0x9d435781e3047a) (w 0x184c33686c50d8e 0x1a8448f86ed0dea 0x247e2f58061032a 0x19424f3c6290ca1)) (q (w 0x1bb24f4c65904a2 0x1abc35a866d09be 0x1a3c27886ac89bf 0x19444f4863093d7) (w 0x8f44ef86ae93db 0x78c309866d0d8a 0x8f24efc061032a 0x1ab434788a1135e)))) (q (q (q (w 0x279c21149ef93b2 0x1a3c1f388a1047a 0x27bc10586af0d6a 0x277c376845f0afa) (w 0xe8c13a81e306d6 0x78a4efc061032a 0x27644f3c26f0416 0x1bbc33686ad0d5e)) (q (w 0x1a84030819513be 0x8f248fc91f0bd6 0xcac1c049df8d8e 0x27c607f84da93df) (w 0x6540f1826f13b1 0x15ec27249f380c2 0xe4c1a5836293eb 0x45a4fbc177072a))) (q (q (w 0x11a42cb49f981ea 0x27f64e485cc93f7 0x23a24bcc69112f1 0x5dc1c749ff8656) (w 0x1c0437f800a9403 0x281633384b49407 0xb4a503c68d0b95 0x5bc08c4a05940a)) (q (w 0x196421b86309413 0x48c0b04a0b8ca6 0x283e33082f0941b 0x44a508c06f022d) (w 0x10bc36a4a1381ea 0x285e0ef823c942b 0x252a50cc0df0971 0x26cc1154a1b81be))))) (q (q (q (q (w 0x37c33082d09367 0x20ac4eac9d50656 0x1d0c1154a1d905a 0x287e33282ec8e87) (w 0x1b52510c3590ded 0x1b52511c4b50cbe 0x19742e04a258cc2 0x28a60b48118944f)) (q (w 0x8f23c6c78d081d 0xcfc11e4a2b8672 0x28be4368a2d86a2 0x12cc518c65f0db1) (w 0x28d609285229467 0x173251bc6c50afa 0x94c16e4a398c3e 0x28f606f82d29477))) (q (q (w 0xb8251fc16f0b29 0x18b42e64a41856e 0x290e29389b08c5b 0x2a522c52d0965) (w 0x136237cc6fb0df2 0x28b416e46fb81fe 0x29261e286fa948f 0xf5c4598a4b8926)) (q (w 0x14bc06f88fe949b 0x294624986fa949f 0x1bda4efc61313bd 0x164a529c6c50afa) (w 0x1bc3f64a558ab6 0x283e50786d494af 0x2c52cc0fb022d 0x1bfe38086ff11e2)))) (q (q (q (w 0x44a380c91f1499 0x1afc37748f181a6 0x279e0ca89e6949b 0x1abc2f580610cb2) (w 0x1c0434586ad07ce 0xd6417947018d42 0x297624984d894b7 0x1ab42f581df13e5)) (q (w 0x1ab24f9c68b0d42 0x27cc0f149d993b2 0x27624f9c061032a 0x17ac4f9820b0d16) (w 0x27ce34586a10d5e 0x45a52fc2b905e1 0x199c1784a6180ca 0xf042e84a6389b2))) (q (q (w 0x299e06d811894cb 0x27cc380891f1149 0x247e19589b68e03 0x5121c5c1770715) (w 0x268c16849b78242 0x29a607f8a6293e7 0x1bda535c3c10989 0x13f43564a6d86d6)) (q (w 0x1c043508a6f8d1e 0x29c609281448e03 0x12d2539c0c902bd 0x14bc36c4a7581a6) (w 0x29e6146838094ef 0x159420789230f5d 0x29b63638a6c9247 0x2762515c3451455))))))) (q (q (q (q (q (q (w 0x78c13a86ef0cda 0x276603089e7032a 0x184c36289af13bd 0x1bb253ec19514f7) (w 0x27640ef8a7d0aee 0x1842f586a113ce 0x2a064f888a694ff 0x29f4376855b14fe)) (q (w 0x77c03089e7078a 0x1a842f5870113b2 0x160c53d86ec94fb 0x27640ef8a7d032a) (w 0x17ac03086a113ce 0x156c27f8a8093b3 0x1acc26f866d0dda 0xf1435089d90d5e))) (q (q (w 0x1ab226fc7010bd6 0x15c42ce45eb89fe 0x27661d484c48d67 0x170a4f3c49f0991) (w 0x29f61698a7b8cca 0x29fe32c84370ca5 0x2a0626c86630bbd 0x58a541c29d0725)) (q (w 0x2540594a85813a 0x13cc24483f4950f 0x1a842d685f29513 0x2a36323823c9517) (w 0x1382547c56d09c1 0x8f2548c4a50ace 0x1bc2549c33b0696 0xaa41ca4a958aee)))) (q (q (q (w 0x1dce3eb8772952f 0x71c16d4a998f2e 0xb62118c2310586 0x198c2f24a9b8336) (w 0x2a7e24483fc953b 0x2a5a550c4ff0d69 0x11f42d24a97868a 0xd8a552c54b1547)) (q (w 0x2a9e1c783950552 0x2aa623b856d0b45 0x17da555c54d0b49 0x2a7426c4aad878a) (w 0x2abe091831e953b 0x2ac6019803505b1 0x51254dc0d31535 0x1740f14ab38246))) (q (q (w 0x187c3714ab584ea 0xb0c138896a956f 0xb8e1ca82dd05c6 0x2a0a4b5c67d0ddd) (w 0x1a1416d4a8386c6 0x18e43764ab98cde 0x19bc34282de9577 0x2afe2448658957b)) (q (w 0x17c2383c7070015 0x1aa42f94ac18d4a 0x2440594ac38b5a 0x1a6c0e182de958b) (w 0x2b262d485e0958f 0x174a51dca3b05bd 0x16a42f24acb8c3e 0x2b3e04b8466959b))))) (q (q (q (q (w 0xfea568c9df0ddd 0x151c2634ad38912 0xd3419e823c95ab 0x2b662d685ee95af) (w 0x277a56dc3db15a5 0x2b7637a86f10c82 0x1adc17783590de1 0x26ec3ba4adf8cc2)) (q (w 0x2b861d889bb881e 0x18e4536892b15b9 0xdac378492b8d4a 0x1b8a571c9df047a) (w 0xb7417186810c1a 0x1bd2171c349071e 0x71a379c6f30cea 0x2ad237ac03904aa))) (q (q (w 0x64c37a4ab5832a 0x7960ca81e48deb 0xf82164c1970591 0xe9c2d743e18746) (w 0xf0e1d083c28b5f 0x2412473c3a111cd 0x6540f1490589e6 0x79e0ca81e683c7)) (q (w 0x71a318c60d0c61 0x64c0e241c78326 0x7260c981c8838b 0x27aa485c1951215) (w 0x181430e49eb8d46 0x186e302861a8c3b 0x12720edc18d03b5 0xe641d8449d873a)))) (q (q (q (w 0xf2e1cd83ca8763 0xf321e7c39b079d 0x62c0d543cd8736 0x18de30386368357) (w 0x18d21d7c399075d 0x18242d546358c0e 0x6b60c581ac8b57 0x13a20d7c18b035d)) (q (w 0x1d44c444e9820e 0x263e17a898e9313 0x2672517c803145d 0x1a4c316499d8d32) (w 0x299634c8a648c5b 0x26ba4c6c3a11319 0x8e411849af8466 0x8e6382800a8463))) (q (q (w 0x2a37ec6fd0015 0x1cfc115400b8e06 0x1c163a0822a8e07 0x103a115c7450455) (w 0x1e2c207473f8f12 0x1d163c7840e8e83 0x103a3c4c791081d 0x1e8c24e440f8f26)) (q (w 0x12763d0849c8f17 0x1af22d5c7b90b55 0x1f7435e478f8fb2 0x1af63ed86bc8f23) (w 0x1df23b1c7d50ec5 0x1f543d6477d8faa 0x1e863ea87c88f27 0x1cfa381c7d50e05)))))) (q (q (q (q (q (w 0x1f5424e473f8faa 0x1c4e3eb8712893b 0x1d6238fc7d70e3d 0x1f5c3df47598fae) (w 0x1bf63eb86fc8f47 0x1d02382c7d70e09 0x1f4c38647418fae 0x1c863e987208e1b)) (q (w 0x1ce2397c7d30e5d 0x1f4c3ba47398fa6 0x1e063e987808eeb 0x1cc23d6c7d30f75) (w 0x1f3c3bb47318f9e 0x1c5e3e787168eef 0x1e0a3a8c7cf0ea1 0x1f3c3cd47838f9e))) (q (q (w 0x2e3e7800a8f37 0x1d12115c7cf0455 0x1ed438747458f9e 0x1c9e3da87268e1f) (w 0x1e123bcc7b50ef1 0x1ed43ce47858f6a 0x1ea63da87a88f3b 0x8e23d9c7b50f65)) (q (w 0x1ed43c442398f6a 0x1db63b7876c8f13 0x1ca239ac76f0e69 0x1dbc38847298ede) (w 0x1d863b787608e23 0x1caa38cc76f0e31 0x1dbc3aa472b8ede 0x1dbe446801c8eab)))) (q (q (q (w 0x7220cc4190039 0xe8400e43a5874a 0x1ed6445801c8743 0x721cbc3970039) (w 0xe9c00e43a38746 0x104e209801c874f 0x7220fc41f0039 0x220400e47b99062)) (q (w 0x1efe43a801c8f77 0x723e4c85f0039 0x21e400e47cf912a 0x1f56442801c8fa7) (w 0x723ebc87d0039 0x1fa400e47d99092 0x6e00d8422803b 0x108a3edc8090845))) (q (q (w 0x5c21140118022 0x108e41087da802f 0x16ba3b7c8210edd 0x207c3da45af8332) (w 0xe5e40383968f6b 0x16aa1d3c199074d 0x1ff43dc45ab8322 0x1eee40b87ba8f73)) (q (w 0x1f223dfc80d0f7d 0x20a43e747c99006 0x1f4e40887d28f9f 0x1f5a3eac81b0fa9) (w 0x1ffc3ec47d79026 0x763ef801c8fb3 0x17223edc1a314f9 0x258c16747dd8346))))) (q (q (q (q (w 0xaec4d947e98346 0xb440d08809857a 0x6c448482185aa 0x20c646a8011002e) (w 0x212631084830ca1 0x217e2b48573002d 0x1814122842f12a5 0x194a43ac5c30b8a)) (q (w 0x11dc2cd48798c72 0x1702440c57310fb 0xea426548858752 0x223627784c89117) (w 0xb0c44ac03b05b5 0x1dc41d742318462 0x29f637a814a92c7 0x2b962e1865d0da9))) (q (q (w 0x2b9e24b84951361 0xb42574ca7b05dd 0x7544d94985930a 0x1afc37841cf839e) (w 0xb0c11882dc95d7 0xa9c14d823c8463 0x80c03280b495db 0x1bd60f4819b0dea)) (q (w 0x51a577c0f71405 0x74c2f04af18aae 0x804175811495e7 0x2bde07287be95eb) (w 0x2be608a81f105e5 0x2aba57dc1d31591 0x2bfe3618afd8586 0x2c0608b82eb0401)))) (q (q (q (w 0x26ca4d8c0f71361 0x62c0fe4b03857e 0x35c4d94b05831a 0x2bd40cf81a503a2) (w 0x270257ac2030402 0x2706360857b094a 0x129c583c10501a1 0x2c260728121058a)) (q (w 0x1fc2585c0830f76 0x42c1774b0d82f6 0x10bc25c4b0f896a 0x35c07d87069623) (w 0x2c4e08c811701ba 0x2c5607b80d70225 0x2c4c03680690e0d 0xb041774b13962a))) (q (q (w 0x12da58cc0f7162f 0x5a45094b1b81a6 0x2c7629384b29427 0x2c7e353858315d5) (w 0x25f2590c6a715d5 0x185449e4b238a4a 0xe7c43f85c1164b 0x14942c94b278732)) (q (w 0x2cae33382ee9653 0x21fc25b8a9b0b89 0x2a6e1ce8399073e 0x1d72596c0e51121) (w 0x2c82597c3350456 0x2cce2c18b3186d2 0xb1427281070741 0x9340e34b358cf6)))))))) (q (q (q (q (q (q (q (w 0x156c59a82e10dea 0x132429283bb0b26 0x13bc24f81e9098e 0x170c0d283ae966b) (w 0x5d43f24b378b82 0x2cee27784c69673 0x1a5c2aa8b3d81de 0x92c5974b3f893e)) (q (w 0x2d0e0e985e49683 0x2d1607480f1072d 0x1b925a3c0ef098d 0xf444754b49887e) (w 0x2d362a8893a9697 0x2d3e2c0857b1061 0x4400b801b0f91 0x2d4e08781fe96a3))) (q (q (w 0x6340c7818b05e2 0x2d5e0e882f096ab 0xbbc06e81d11605 0x2be658c8af905e6) (w 0x2d6604180770169 0x12d25adc0731589 0x2444984b5d8a4a 0xda41c8493180e6)) (q (w 0xc25b0c86b16bf 0x69403680dd075a 0x6442e1881496c7 0x3ec5774b658316) (w 0x4525b3c2f115df 0x2d9c17382c101c6 0xb9e39081ff034a 0x165a390c1071281)))) (q (q (q (w 0x1b5c46b49418a5e 0xcc25b3c6050c16 0x2dae3818b698eae 0x35c5014b6d8616) (w 0x12d43a181d101ba 0x198432f86bb05e2 0x1b641838b6a96df 0x97257ccaf916de)) (q (w 0x3ac0a581bd087e 0x1eec585823d0022 0x25c04a81250246 0x205c0b281610122) (w 0x1f3a0decb09118a 0xb9c1764b0b8122 0x170c0fb81eb0e86 0x2dae330865d0d76))) (q (q (w 0xc1c1af822b0ed1 0x1b543058b6c96df 0x182c36a4b6d8dba 0x127c34e8b3c96e3) (w 0x1b6435c892296e7 0x25be083896e96eb 0x80c2e4806d075d 0x2de615f866896ef)) (q (w 0xf6400b858109c5 0xeec3dd8b7b820e 0x131c26485410aa6 0x2df6462849f09de) (w 0x1bda5bfc6bb0db1 0x2d6c4484b818d4e 0x1a744844b8396b2 0x15042a988309213))))) (q (q (q (q (w 0x127c27784c71696 0x22425c2c69d01de 0x12ca5c3c105020e 0x2c925c4c39d0732) (w 0x1f22592c3550d2e 0x12345ac8b0916b6 0x13437c4b8b8fca 0x16fc08b81ff031a)) (q (w 0x12cc03780dd01ae 0x1e7424a846f096a 0x18743de87c50e7e 0x165c2c9842b0896) (w 0x1f3a5c6c6051712 0x2c242468b5916b6 0x5b45928b8f8ff6 0x9fc1228b8d02d2))) (q (q (w 0x2e360428362964b 0x2c3e330865f161d 0x2e460b4835516bd 0x5b40b781691716) (w 0x2e4e31986569717 0x11bc5cacb130f3d 0x2e66589840e972f 0x19a417585b703fd)) (q (w 0x1d1c19b82bf0626 0x8e4288850f0eba 0x2d8407d89230016 0xdbc1aa82cb02ee) (w 0x189c1b18b2096c3 0x12bc5b04b9b927a 0xa0c08c811701ae 0x9fc5cb806f0512)))) (q (q (q (w 0x2d8622583ad0756 0x2e625cec0d30231 0x2e54237828d10d6 0x2e6618182d8972b) (w 0x1a408b804d03fd 0x1d1c1758312973f 0xa0c08b81ff066e 0x11bc037828d0512)) (q (w 0x1c1c11c875d0f3e 0x170c3328b9f0016 0x34c06b8b990336 0x1254288850f096a) (w 0xd545b08b95081a 0x2d945c481e90596 0x2c944e583ad0756 0x2e2c2cb85930896))) (q (q (w 0x5b45c7428984fe 0x5dc5af451182d2 0x2e5a5c7c34716c3 0x112c5c78871051a) (w 0xa2428885970b26 0x2c945b289cb0756 0x1d32144cb8904fe 0x2c96149861d0f46)) (q (w 0x2e5639f87bd0c39 0x9845d0c06d03fd 0x1d543bc8293075e 0x10bc30e87c70f8a) (w 0x2e523aac2450b7e 0x20341b14b958c0a 0xd243138b3f0722 0x2cfc4304ba38c1a)))))) (q (q (q (q (q (w 0x2e462888b9102de 0x1d2a5d2c2451729 0x2ea61498ba78e06 0x2e425d5c02d0b91) (w 0x1e525c8c28904fe 0x2cda5d6c46f0e7e 0x1e5c3b98741073e 0x7ac1764baf88de)) (q (w 0x2ec62e085c90cca 0x2ece35483d709c1 0x2cc25dac2450c39 0x1c1c3bd4bb78ab6) (w 0xe640168bb9875e 0x1be438e80e29777 0x2ede5db8592977b 0x2ed45d78609166d))) (q (q (w 0x11bc3cb87730f46 0x127c27784e4975f 0x45c0f882f0977f 0x2f0e01681189783) (w 0x1bf40d2806d0b92 0x19945e080f701f6 0x1e8c5da8b65166e 0x2ebc3cb840b0ee6)) (q (w 0x1ebc2b24baf88de 0x3dc07d8bc58dfa 0x2d9433281a51782 0x109c21585c10b92) (w 0x112c5d784010806 0x2f263538bbe978f 0xa3408b886101ea 0xa245db8bc700de)))) (q (q (q (w 0x2e442c9855b0b2e 0x29060cd8a40976f 0x26d25e3c6090b85 0x2f2e0ca860f04f2) (w 0x18cc31c8afb10d1 0x17925e6c6a7135a 0x23440f88bcf8cca 0xf141eb81171782)) (q (w 0x13bc5df84e101ea 0x2edc45286a7093e 0xa245c885930ab6 0x98c13082f28513) (w 0xa4a57ccaf91723 0x1bf40ff874d04c2 0x3ec25c83ad0b7e 0x2be4087810b01ee))) (q (q (w 0x2db257ccb89048a 0x1b541218b0f04c6 0x181457c4b0f8dba 0x5bc1658b55161e) (w 0xc45014af982da 0x16d4087810b01f6 0x19a4177807f0b66 0x1d343a783090e26)) (q (w 0x2dbc1498ba91632 0x6940ff4031848a 0x1d7408780fb0016 0x9841988b1905e6) (w 0x1434018822504c6 0x185c4918b750d72 0xbb203fcb55048a 0x2dac0f5871384c6))))) (q (q (q (q (w 0x1b5457282430cc2 0x2c6424e4b0f8dba 0x1aec36c803116de 0x9141498ba90e96) (w 0x280c3ad40318c2e 0x7fc36c81a50662 0xbb408780fb0cc2 0x98458c8b6b85e6)) (q (w 0x101c018822504c6 0x2d54587824500fe 0x2c3e3028b7080ff 0x21745b8c34716bd) (w 0x5bc0b68af900fe 0x2c3c13f82cb02d2 0x6340c581fe80ff 0x1b5430b846e976f))) (q (q (w 0x2ea43a986bb0f3a 0x112c5e8cb0f0526 0x2f5612186dc97a7 0x1e6c2374bd78c32) (w 0x2f665ba83310eba 0x2e242cb844b161e 0x185c1d589ca97b7 0x2f4c1128bda97bb)) (q (w 0x2f4e5ee859717ae 0x1d4c5edc79d08dd 0x2f5c5e982230526 0x2f4e5ee85970896) (w 0xc945edcbdb0e8d 0x2e242258b0f16ea 0x2f861928b7e97bf 0x19525efcbdf0b2d)))) (q (q (q (w 0x178c40c8be38c72 0x1df43d083cb0c6e 0x2d9430a846f0f2a 0x2f7c0c680070322) (w 0x2f5c13f8bd30502 0x2f742cb844b08d2 0x7fc1748668800f 0x125425985bf0b66)) (q (w 0x2edc4918b6d0d72 0x1bc1468283022e 0x2c3c5c48bdd000e 0x1e2cb844b17ae) (w 0x165c2258bd717a1 0x1e863ac83308efb 0x112c58782cb17b1 0x28ac0bd8b5e97a3))) (q (q (w 0x201c444885d0fce 0x18545f14bd197a2 0xe7c2f185c11106 0x165a2f1c39b0732) (w 0x289c36a4bd197a2 0x2f425e9c617084e 0x9fc3be825f044a 0x1fc2cb8bd317ae)) (q (w 0xebc3bc87528efb 0x64411185c50526 0x2f5c3be80030316 0x88e03f859717a6) (w 0x2f4c2258b0f17b5 0x11ba3becbe10b2e 0x17141d78a999532 0x1df4001818b0322))))))) (q (q (q (q (q (q (w 0x112c5eb82230502 0xe03f859717a6 0x2182111c5b50cd1 0x2d825e4c28d1792) (w 0x1aec36c8bd18642 0x102c1988b7497b3 0x1c0c3d987570aca 0x2c3c1658bd90e8e)) (q (w 0x45c5db80f51792 0xc037828d0506 0x165c225800717a6 0x9fc165855b00fe) (w 0x2e62001c28917ae 0x101c018407f8336 0x1d4c3ce846f080a 0x2f5c587829316da))) (q (q (w 0x2c642f18b6a8063 0x894131826704c2 0x5bc0188bd704fe 0x2d545e9846902da) (w 0xc2c9859115f2 0x1792001c2cb0512 0x9845644031809e 0x3ec5e0428984ce)) (q (w 0x2ea43a682bf0dfa 0x18e4468440b8526 0x2f3443845e38de6 0x1b406e81188ea7) (w 0x2dae2d485c295f3 0x12d425c83ab15cd 0xd245cd4bb79712 0x209c4008b9b8d2e)))) (q (q (q (w 0x177a0c4c189103a 0x2ec240ec44f08a6 0x2ed459b4bc9976a 0x694383877b0f8e) (w 0x170c3aa85c4979b 0xbb407d8665179a 0x98c1308b1905e6 0x2eec3e38bc88eab)) (q (w 0x7dc0d281190e0e 0x1b45e14bc99632 0x45c05c87069787 0x2f360fb81a50232) (w 0x1bc2018c04d0061 0xd7c5744bd78b06 0xa4c10f82450482 0x2ba65c887670e9e))) (q (q (w 0x2e3c438897510c1 0x2f6e5da85c297b3 0x19625efc427075d 0x16a42e04be58c72) (w 0x2eae0d28baa97cf 0x1f1c37c8bcd1741 0xd245934ba18f7a 0x2c9e449885d0d2e)) (q (w 0x2f36203840308dd 0x170c10f84311729 0x10c42e44be990ea 0x35c29b4beb885a) (w 0x1d1450187a717db 0x91459247458f1a 0x2fbe24f8b3a964b 0x3ec5f8c0f70df9))))) (q (q (q (q (w 0x2f0c4d88bc097e7 0x170c2e486650c12 0x2e7c5f58ba516ca 0x1e9c3bb83ae9363) (w 0x12c42e04bf58a6e 0x189c1b14b37966e 0xb8434086e497ef 0x2fee34b834917f3)) (q (w 0x2ff62e0834912f9 0x1f1a5ffc4311749 0x30063028bb50e92 0x28a601c52701c5) (w 0x1f1c22a87190102 0x10c45da8ba5164a 0x24a443547198a0a 0x1c540404ba591ae))) (q (q (w 0x3ec2058a030146 0x2e9408b81190172 0x7dc0d282410a4a 0x14945d2892308aa) (w 0x30162c585050b12 0x38c38e87930ac9 0x2e428283ff0a5a 0x45c08c8c05180f)) (q (w 0xb2c0d2858b03ee 0x12c433285c0980b 0x2e845da8bc905da 0x46405c81eb01f6) (w 0x301413181f7022e 0x69408b8119180e 0x2f262c582cb03ee 0x28a602c5051245)))) (q (q (q (w 0x9e38c8b25004e 0x9a051c4b11775 0x115405185c9048a 0x45c08c80b9180a) (w 0x2fc43a6402797d6 0xd7c17644558526 0x87c07b8a030ece 0x170c3328bc108aa)) (q (w 0x1b403781f1164a 0x16242928ba5004e 0x2f245f5858b173e 0x19945d08bda804f) (w 0x98c13082ed1632 0x2f245cf8beb004e 0x156c0c48b270b16 0xafc1738312804f))) (q (q (w 0xcdc293850b0a12 0x1d343a787590e82 0x2e941658ba90526 0x7dc120816d0a4a) (w 0x290c3aa418983d6 0x98c5c88b1901f6 0x5b42928ba50312 0x2fcc1784189834a)) (q (w 0x2ea414982bf0e9a 0xf3e1e7845685cf 0xa2413282670312 0x98c58c87070f0e) (w 0x7ac1738b9101f6 0x14945d2816d0482 0x2ec20c4c1a50b1e 0x98c0c4842d0862)))))) (q (q (q (q (q (w 0x9040f581a505ce 0x6260b68525174a 0x4545d584b1075d 0xbc457481f10eea) (w 0x1dec29383ae88ab 0x115e50187070f1a 0x115c0148b6317b1 0x9fc22a80f701f6)) (q (w 0x2fac0b68525174a 0x2ffc2e186650b92 0xa613f8bd90a4e 0x115617881f10229) (w 0x1e1c0468635079d 0x280c383871b0f9a 0x199422a80f701f6 0x170c5b583ad0962))) (q (q (w 0x2365f58b250b92 0x2341308b531721 0x163c0c48bd90052 0xc013827f02da) (w 0xa65b98860804f 0x2ef2046c4310b81 0x1c8c601840f0a5a 0x3dc07d87070016)) (q (w 0x2fe20c4c1170232 0x18e437944558d2e 0x18d6468858308af 0x2bea38cc5830ea5) (w 0x1d4e379874f8c66 0x2fec2c183690c6a 0x7dc08c80d30e32 0x22923aac5250336)))) (q (q (q (w 0x12c45fa4a438d3a 0xb0405185c495d3 0x2e7c5e081130cca 0x1d8419b40a397d6) (w 0x2ed460087c70626 0x2eac2858509048a 0x4645f581891362 0x7fc17482eb04c2)) (q (w 0x12c45dc41898146 0x280c3e08bb50b92 0x28c07b8beb173e 0x1f0c29b450b8232) (w 0x142c57c8bab176a 0xb2c08c8189080e 0x6265f58525174a 0x98c1af821f0815))) (q (q (w 0x2ed42e1866505da 0x7c40058ba10ed2 0x3dc0c4806d00de 0x1d545cf8beb0146) (w 0xc2928ba5004e 0x209c4948800804f 0x224c494885c8313 0xc2928189004e)) (q (w 0x6261aa82e0804f 0x18e4205c3d70bdd 0x1d562d480308a17 0x2ed43a08609166d) (w 0x1c7c3b987a31806 0x132a38fc46f0f2e 0x18245f447c3893e 0x26c65f58505180a))))) (q (q (q (q (w 0x1e8c1d78bb50b91 0x11bc06b87970ee6 0x2fac4d885950e3e 0x1c7e08b806d0226) (w 0x1f145d087a917d9 0x101c57485c9176a 0x44c03681f10e3e 0x1c7e5f58b9f022e)) (q (w 0xdea4d8c48d07ed 0x2c7c46b4b258642 0xd641ad8743164f 0x280c16c832106f6) (w 0x46407b80fb01a6 0x66c0fb81a5022e 0x46259bc2870502 0xbb40f88bb90962))) (q (q (w 0x1994304874706b6 0x1f1c5da85c90b86 0xa1c14087070472 0x2ebc2ca4b5397d6) (w 0x1ea429b84070a0a 0x2f0c2e48bb50f8a 0x1c7c07b8b5315f2 0xc0c59b8b9f17d6)) (q (w 0xdbc00181e90596 0x9c140828d02de 0x1afc30a86e0804f 0x209c5b284078d2e) (w 0x224c20385c08e3f 0x1c7c0138399073e 0x2f1a013c0030a4a 0x3ec5de44078c0a)))) (q (q (q (w 0x45c08c871f8172 0x2cde24f8b3c904f 0x222a59ecb7310e5 0x171434e849f01de) (w 0x62e0c581911016 0x1d3411487a116cd 0x103a173c29305ce 0x3ec3838787079e)) (q (w 0x9945c882891632 0xb9c113826304ce 0xb2c0b6858f0b16 0x62c29485310d96) (w 0x904292852f167a 0x88a132c1a503d6 0x289c36b42238d9a 0xb2c132882685cf))) (q (q (w 0x14942978b3d0316 0x1652132c1a503ee 0x88a1e7c56508de 0xc941bd82e7061a) (w 0xebc1e784090e06 0x14bc0c585290a62 0x1ddc3cd87930a4a 0x38c38e8723093a)) (q (w 0xa0408b81190172 0x694132816f051a 0x14a4165824103ee 0x2e45de40e38a5e) (w 0x99601f83a08447 0x7c4332835b05d9 0x8e408c85c50e8e 0xa0420382231772))))))))) (q (q (q (q (q (q (q (q (w 0xdea173c0f7050e 0x7fc2e482eb0da6 0x28c173806d1786 0x14c4165816f173e) (w 0x14942978b3d0316 0x28e001802701c6 0x14bc13f8b8f0051 0xc01380a30a4a)) (q (w 0x14bc5b9889a8007 0x1eea013c5250006 0x242426383d901d2 0x28e24f84ef09ce) (w 0x127c08980d31675 0x62e0348a5881c7 0x1a5c29283551235 0xc01388c905cf))) (q (q (w 0xc365df889a804f 0x74c1e7c02b03fd 0x1aa403688c10232 0x3d407b830d0472) (w 0x12760c5887f102a 0x45c160806d0471 0x230c3a3849d1782 0x12760c5887f102a)) (q (w 0xdec1928b3f1191 0x5bc44d849d06b6 0x12d224ec2870502 0x2e7a061c0d70186) (w 0x1d0c11c872f035e 0x12542b2458f8e8e 0xc2c0e985ab0cd2 0xd6c15f837b05da)))) (q (q (q (w 0x2c54589858f0f6e 0x156c225849d15f2 0xa0414385930b2e 0x205446182cb02de) (w 0x1a9c186449d90fe 0x1eea186c55b01ea 0x1b36008801b002e 0x1a740778b0916f9)) (q (w 0x1b5238ec0031136 0x163c23686bb0c36 0x9145ea42938526 0x28ac5868b5e8b1f) (w 0x205c13f825f0506 0x163c149425f918a 0xa0c59888c88507 0x219c46182cb04be))) (q (q (w 0x2c4c3e385970ab6 0x21fc58a86fd0e9a 0x2be42c9818b102a 0x97c0b48b7084bf) (w 0x9c24e88670e3a 0x1bda001c27f0006 0x3bc5cc40278c72 0x694036820284bf)) (q (w 0xa4e27784c28507 0x12762828bcd0b29 0xffc21485650b29 0x1e6c3d4849d0a6e) (w 0x1d5c3ae875f0f26 0x7b4178471d866a 0x8e45bb82c101ee 0x2c1438187470ee2))))) (q (q (q (q (w 0x66c12f47238506 0x2cf4391889f080e 0x7a429886d3065a 0x97e190836f0a4a) (w 0x44c3cb849d15d1 0x2fac5bb82eb0ee6 0x67c12581fd0b92 0x1bc12f871d0506)) (q (w 0xb2c0c58b0106ba 0x97e1c0837f060e 0x172417584b10225 0xcd40cf824b03fa) (w 0xc0c54d800b0eba 0x97c2978b150316 0x2c1419083070506 0xb2c1b7838106fe))) (q (q (w 0x88a12fc00303d2 0x80408b8119009a 0x1a5c521449d960a 0x1a9c31c85f48e3b) (w 0xfdc21e83c28e47 0xacc1eb814b16b2 0x1fac44e8181091a 0xb0417881d317de)) (q (w 0xb2c08980d3177a 0x5a3bbc3470316 0x21c3c687bf088e 0x227c3f581250106) (w 0x2fbc0a2814b1142 0x1e865848177068e 0x1efc24682b31589 0x1e8407780eb0fd6)))) (q (q (q (w 0x3dc50181771612 0x194582818b0eee 0x2cf424e802900de 0x1dde29282cb0506) (w 0x1e8658480910f7d 0x123415980b316b2 0x1a743f581810f53 0x19403780290eee)) (q (w 0x14c42948b3d093a 0x1dde14185250596 0x22941598ba30dcd 0x1c740bb8b370fd6) (w 0x12740378029068e 0x205614182cb167a 0xe641cf8bfd1125 0xc3bb8814904f))) (q (q (w 0x21c23bbc25f0a4a 0x34c03f481592e6 0x205203fc1190406 0x24c3e748158a4a) (w 0x20a416182c5047a 0x394585409391b2 0x2d4042809305c2 0xacc5ac86f50166)) (q (w 0xd1c3fd8181091a 0xd1c48d806f00ca 0x2cc5848b0a8127 0x60424682b316b2) (w 0x1bc04986970ff6 0xc4c3a1409380ca 0x18742e0865d0c12 0x734174811d066e)))))) (q (q (q (q (q (w 0x80c10084b1033e 0x24c58081170232 0x280c392875d0f82 0x2c1440a88270016) (w 0x149c0c58af9162a 0x97c3bb852f0a5a 0x24e29280030596 0x1faa08ec16f0051)) (q (w 0xc4e59b825f8f52 0x97e189869d04bd 0x1dc3df431380ca 0x2cdc58487eb00e6) (w 0x1a7449b889c866f 0x74c19b866b0cde 0x132a12fc1cb04be 0x1c9624f833781de))) (q (q (w 0x97e189825f0401 0x5b40b48525023a 0x2e6208ec0030126 0xf0c1fb477794fa) (w 0x123405780870f53 0x1f24048807307b2 0x2c241aa877701d6 0x5bc0b487e510e2)) (q (w 0xacc28847c182da 0x246c288c16d0ff6 0x20562888697068e 0x474255852f0f82) (w 0x24e0f485250126 0x99208ecb370fd5 0x5d408e42658326 0xa0c59e849d00de)))) (q (q (q (w 0x1e840b248278596 0x3bc075811301ea 0xd643bb811d01a6 0x127403788270ab6) (w 0xa0c59e85930642 0xb2c014838106fe 0x476049800303d2 0x209e43982830939)) (q (w 0x2d4203fc1e900fd 0x9c44e493790da 0x1c1413682691592 0x156c225846f0f2e) (w 0x165c2c9835917a6 0xc94413806f06fe 0x227c4308381065a 0x19b434e871d1016))) (q (q (w 0xc165811d0cd6 0x604189411d8126 0xa0c24e806f0fd6 0x2cdc189c8730596) (w 0xc4a38ec11d0006 0xc08e871d0d3a 0x35c5018798823b 0x1a40378bb708de)) (q (w 0xc845ba43139712 0x2c3c189871d80fe 0x112c5c48af917ba 0x109c21589ca9017) (w 0xe043ac8334904f 0x8a4110886b0f2e 0x886037831308de 0xc841c0835510e1))))) (q (q (q (q (w 0x2be4165822100fe 0x164c225880b104e 0x1b52110cb050b2e 0x1e34259850f0b7e) (w 0x30c0268a0315ce 0xc4c08b82030402 0x112c5c48af9161e 0x2e240378b969017)) (q (w 0x165c2c988270896 0x11bc04780a0944f 0x1c6c3cc81cd0102 0x67c0268a030e2a) (w 0x45c10182010186 0x112c5138b8915f2 0x2c142cb8593104e 0x2865c68390811f))) (q (q (w 0x23e0498003011d 0x97c01440c3823a 0x30c0b4816f02da 0x3d449840298006) (w 0x34c07581150f92 0xc1c177411d9612 0x92c3ad833104bf 0x125c36a86d91406)) (q (w 0x43c25a86670cbe 0x1c5616580690222 0x1c6e141880110ba 0xc8451985bf0db9) (w 0x66c0e5811d1732 0x1f0438d82030402 0x5bc3f284ab03d2 0x5bc38a411d82da)))) (q (q (q (w 0x2bd238acb890506 0x199c08582ef060e 0x16fc25984b91466 0x2c3c5c481cd16da) (w 0x1f06101819f0402 0x5bc16587158e2a 0xa408e8b05102a 0xa604980030186)) (q (w 0x2f84196835d0e09 0x2c3c582838106fe 0x3bc1908b348187 0x1f9434e8b7502ea) (w 0x30c430885d1006 0x1e5c58784690006 0x164c2258bd308de 0x30e03780930b2e))) (q (q (w 0x1c7208ecb0106fd 0x112c587811d10ba 0x1c762cb8bd30b26 0x30e04980030186) (w 0x20565ef84271531 0x101c2e482691681 0x24c61838b0503fa 0x1e4c3cd8bcd0ac9)) (q (w 0x67c19a87570eba 0x2054183844b1262 0xdfc190807f00de 0x112c14182cb0702) (w 0x106203fc5970b26 0xf442718105020e 0x14fc27789371212 0x200c438849f0aa2))))))) (q (q (q (q (q (q (w 0x164c2ad807f10c2 0x30c04980290006 0x1b6435c856480ff 0x1bf41838b188187) (w 0x171430c839f0662 0x1d641418b0515ca 0x1e6e5f882f2866b 0x16d43cd839d0cd1)) (q (w 0xc2435d830716da 0x67c0f68331044a 0xa0c58282cb066a 0x30c3ac806906de) (w 0x11bc3cb87950f26 0x112c141806f102a 0x30e2cb8bd30b26 0x2efc1a3867b05c1))) (q (q (w 0xb2c24e88730d3a 0x464069811701ea 0x30c112c2030336 0x30e2c9855b0506) (w 0xd642d48b210c69 0x44c05e82ef0cd2 0x1d045f8850d0a1e 0x11bc3cb855b0dfa)) (q (w 0x3dc5e243358896 0x172433281ed05e2 0xcd4201842b0b82 0x1bc40a8069160a) (w 0x170219ac2830896 0xcd42dac6050c12 0xa0c225806f102a 0x1e5c3d1861c866b)))) (q (q (q (w 0x17042e2846f033e 0x205419a839f0802 0xcd6225828300de 0x156c19a82830449) (w 0x1fc2cb85930186 0x24da03fc0930006 0x18fc4d640c39696 0xcd6313893c844b)) (q (w 0xb721a9c69706a6 0x23c03f4401856e 0x15042a980c280ff 0x1f02047c49f09de) (w 0x1c6404788610e36 0x23e0b788010596 0x23a061c2310479 0x1fc01480930006))) (q (q (w 0x65c4b783a0811f 0x132437a82e10cf6 0xacc277848d1212 0x2c24077849f0d3a) (w 0x24245bd801c8c3b 0x2c2430e87f709de 0x5a424f85410aa6 0x1cc059461d82da)) (q (w 0x2d6458487a10f7e 0xb2c159848d0e2a 0x1faa31ac16f02d2 0x5b40b782cb0e2a) (w 0x2bfa31acb550c6a 0x1fdc3ef823d06c6 0x2e2c15482b3053a 0x5b430e86350a22))))) (q (q (q (q (w 0xa403f808f068e 0x28a014c0030126 0x1fe34e80e301ea 0x6f45ac81070f75) (w 0x2b72047c1751612 0x1bc3f8808f0556 0x164c234855b023a 0xc8440b852f0b2e)) (q (w 0x5bc1c0837f06b2 0x1fc44d808f8d4e 0xc8449388c90d4e 0xe8a049c16f0702) (w 0x138400b80a38036 0x15042a989091696 0x23c44d849f09de 0x156c35388c5102e))) (q (q (w 0x5bc04985250b26 0x23c59088c8811f 0x24c29285930ab6 0xc0b7837f06b2) (w 0x2392001c02910ce 0xe42047c4270856 0xda40bb8add0552 0x164c2ad83470127)) (q (w 0x226a071c8170a5e 0x24a446480e300fe 0xacc32d407f8d4e 0x1bc36a87f10c2a) (w 0x11a4186811715be 0x38c2c9855b0b2e 0x2e6c46440e38d4e 0x14942c9855b01c6)))) (q (q (q (w 0x1fe462881700fe 0x12345ac8b5b0f75 0x5b43f88b090566 0xa4001807f02d2) (w 0x1bdc55a84ea8007 0x17bc33e86830b06 0x1aa40f487230c72 0x1fe19689b28053)) (q (w 0x17f446083d70051 0x196a001c0030bfe 0x1b62014c39117ee 0x221426540e38d72) (w 0x1c0a0dec6830b4e 0x19743b886d7064a 0x7dc2e485c3075e 0xc36143828100da))) (q (q (w 0x45c08c8bab0e3d 0x18e432a8615061a 0x22b443b880f0596 0x1fb4246827f0956) (w 0x1712186c863051a 0x2e41118bbb034a 0x16a408b81190062 0xebc22889ba8447)) (q (w 0x7c42e28acd1592 0x16a4111806d03ee 0x203c165830d1156 0x12ac2ff88ad10ee) (w 0xc3631c85f08447 0x2dac0fe88ab0396 0x1b4c5cc81bd0336 0x3bc11183810642)))))) (q (q (q (q (q (w 0x218c0f485310a52 0x29320dec69d0bfe 0xc84320837b06b2 0x6f44598927136a) (w 0x6f64318811115e 0x18dc140826d06fd 0x11441e587810f9a 0x62c0e98afb159a)) (q (w 0x88e2ff86a51156 0x249c4d686411369 0xa04143877c8a23 0x18762ff8593051a) (w 0x3bc13489ab1731 0xc84196806f0efa 0x18741c0837f0e3a 0x156c28888b30c3b))) (q (q (w 0x7a411181bd0b26 0x218c4078811115e 0xa1c3a341bd8bfe 0x6f445446358502) (w 0x25cc45941bd8006 0x144445946f58a5e 0x8842c9855b000e 0x22bc16582230dea)) (q (w 0x22a42ff88631022 0x6f600181bd112e 0x164c40781e90c39 0x22aa288c5ff10c6) (w 0x18cc31c861d95f6 0x88c38ac5ff135a 0x156c28882239166 0x218c0de85250b26)))) (q (q (q (w 0x88a288c0031152 0x144444b8221000e 0x14942c9855b0596 0x22a42ff8863037a) (w 0x155445940078006 0x88613f8b60837b 0xacc0c080a10295 0xa0c24e806f0fda)) (q (w 0x225c1a380ef0442 0x22bc16585250dea 0x8862ff88771022 0x1fb2111c27f171d) (w 0x12745c7806f0566 0x17fc25582830596 0x202c44b449d90ee 0x165c5e98223093a))) (q (q (w 0x8842ff880f0b26 0x18cc30e42219152 0x17fc38a86f30d4a 0x4400b87d28447) (w 0x161424ec8af0036 0xd8c11145118a2a 0x1444457881106a6 0xd24494893d087e)) (q (w 0x22a411088b30d2e 0x2d82003c003000e 0x1fb41a382218566 0x1c0b7816d10c6) (w 0x2dcc45140038006 0x2e0a003c5250a5e 0x1234584822382ea 0x22c414687f904fe))))) (q (q (q (q (w 0x187630b86dc8a23 0x17ba189c06d0625 0xf5c31c84eb0d06 0x1c5603782008deb) (w 0x1446001851110dd 0x248a38cc7b70ac9 0x1c6e2cb844b17ba 0x46406b80dd0dfd)) (q (w 0xdfa189c7430626 0x1c6c201831306ba 0xc941968b851146 0x208c2cb844b0702) (w 0x22c4003888f11a6 0xc43788c70a22 0xc941ad837a8627 0x1bfe00385928a23))) (q (q (w 0xc4e00188b10626 0x2ad438dc67d0ded 0x18e439186f50bde 0x160c38ec3d70d52) (w 0x7a418985fb119e 0xc4e00188c71162 0x20c423f83b307e9 0x1384273857900a6)) (q (w 0xf6424f86a71696 0x1cfc3d285368e3f 0x1d6624a84b28e47 0x1b82061c9b50185) (w 0x20c43128657086a 0x1bbc2bc857f04e2 0xd4c0618641135a 0x235441286a70d7e)))) (q (q (q (w 0x30e181890f11b6 0x1df62ab85431061 0x7a445883130185 0xd8c56e40c38006) (w 0xa741b18ad08627 0x16a42e247938552 0x233c1b487528f2b 0x22c40f4855b0e3a)) (q (w 0x7a438e88cf0bf6 0x1b523a9c55b1162 0x11cc23347978856 0x20c4321809d07a2) (w 0x189c36186c1047a 0x209437386e50c4a 0x27e4275479b91aa 0xacc0bd83908f43))) (q (q (w 0x243c1a4879a8f47 0x1e292800711b6 0xacc246817b0051 0xc3a988c68053) (w 0x11442f247538186 0x74c2d485fb15f6 0x1e4c31c8a7e8f37 0x127c5d947c18c72)) (q (w 0x1e1c1e547df89de 0x2f344138bac9003 0x164a3cfcb130f3e 0x30c00188b1000e) (w 0xf5c1fd40078ea6 0x11cc23f88309017 0x189459486e6902b 0x2d3c37f88db0692)))))))) (q (q (q (q (q (q (q (w 0x22c40618753000e 0x25b441840078006 0xacc2468b828187 0x5b443787f91612) (w 0x22c4003816902de 0x1b0c37140038006 0x1bfe2fd879e800f 0x1bfc3a9c44b0b25)) (q (w 0x9ec57146ff8b2e 0x1e7e1a98b21135a 0x1b8a411c63d0be9 0x209e11e89b50c4e) (w 0x17c2442c01704c9 0x18e437689318cfa 0x26ee33e85ee9357 0x18e43808a278dda))) (q (q (w 0xdb456e49ab9356 0x29661a88a2d1487 0x29f631d83d30be9 0xbb254cc4951639) (w 0x13c42634a9b857e 0x27e42734ab5893e 0x2b16297859293f3 0x165a568c35512d9)) (q (w 0xa7411e4ae988da 0x64c16d4af58552 0xd4c1b14aff832e 0x2c163e886369603) (w 0x3d4585c3c509d5 0x2c4e15987f6961b 0x28a58ac34715fd 0xe8a051c3d107b2)))) (q (q (q (w 0x127c4844b1d81d2 0xede1db83fc9213 0xfe2598c6b90da9 0x78a59ac9690786) (w 0x2cde2f985ef04f2 0xfea59dc55b0b29 0x16ba59ec073091a 0xdc1f945af8c22)) (q (w 0xf0c1f9403787f6 0x2d0607484c8967f 0xb725a8c3210db9 0x74c0fe4895912a) (w 0x2d265a4893c96a7 0x1ab25aac52512c9 0x2d8e27b86a30d22 0xdac3774b658006))) (q (q (w 0xaac14f89df047a 0x27b631f89ec96cf 0x1bba5b6c0870295 0x154447e4b718c82) (w 0x2540584b758c4a 0xdb43774b77853e 0x3bc5234b7d8c82 0x2d9e5b38658948f)) (q (w 0x2d9c31c86ff1155 0x22bc03787ed091a 0x22b443b880f1022 0x2e0e52a89aa8dff) (w 0x19625c2c69f02de 0x165c234827f0e9e 0x22ac08e852f02de 0x225c29786ff170a))))) (q (q (q (q (w 0x1a7c34886ad09fa 0x22a4431816f0006 0x2e0c455411d96ca 0x225c297811d0bf6) (w 0x5bc34886ad09fa 0x1a7c5b288a910c6 0x4765b288b30006 0x1a2237fc69f0d59)) (q (w 0x16bc16189270a2e 0x18e441389b5093a 0x196431286410c7e 0xa343f6848d0cb6) (w 0x2044457869104fe 0x29323a7c6bf0d3e 0x145c24e4b8392ce 0xb0c4938b490d12))) (q (q (w 0x18e441389b50b5e 0x1d3c5c186410c7e 0x22bc348869f0d7e 0x218c0b780031022) (w 0x25da08ec11d16ca 0x47417b85178d22 0x19e426340038006 0x16be1968380823b)) (q (w 0xdfa3a7c0ef05c1 0x21ca5a4c35d0512 0x1cbc0d54b659712 0xa6411e4b838056) (w 0x2e2e32a8a6d054a 0x16525c6c5830ded 0x18e45c5481d903a 0xec43bc87c4971f)))) (q (q (q (w 0x92c0168b978c36 0x16e43ac4b9b896a 0x185c1d588e4973f 0x1d4e3a985969743) (w 0xbb25d1cba70521 0xbc25d3c35d03ae 0x1d0c11c8aef03b2 0x7641e54ba98e8e)) (q (w 0x11242ef4bab8bbe 0x207640e844d889a 0xb7a5d7c6371591 0xa2c1c04bb18336) (w 0x2ed62bc84e09767 0x17ba5dcc2490355 0x1a9c2854bc18c72 0xeb406e84b88a17))) (q (q (w 0x1bdc31985e09787 0x2f1636c86b70cba 0x1a7c2f784df0be1 0x2f1e19586d689bf) (w 0x168a5e4c3b9038d 0xf825e6c57508e2 0x1a5c171445f88be 0x2f4e30f86e085c7)) (q (w 0x18e43c94bd58d26 0x188432d4bd98d4a 0x2f7e00887b897b7 0x2fa62d486150b81) (w 0x2b5c1c6864d1279 0x1c825f6ca4d0c82 0x5c5ef4bf18ab6 0xd8c1c74bdf8036)))))) (q (q (q (q (q (w 0xeec5e44bf3952e 0x2fd655e85d09793 0x2fde37c87710761 0x2fe616f8a3b038d) (w 0x132a5fdc0850169 0x6fc2e64bfd8942 0x1a843574c038c46 0x17bc38085f0980b)) (q (w 0x301e2d685cc8e03 0x1ee2604c0e50f71 0x2fb2605c0f101d2 0x1a343574bed9602) (w 0x246a607c69f181b 0x304e1a78c118aaa 0x305635085ad0e01 0x1a3430f89110d5d))) (q (q (w 0x305e24f84c29223 0x2a4a60cc4f70d61 0xda41c786f304e6 0x2baa60dc9f702ee) (w 0xee42614c1d8d3e 0x13b44b04c1f89f2 0x3086244865a92c3 0x3022563c0eb158d)) (q (w 0x15742c94c0981d6 0x163c1c04c238a52 0x75c5814c25865a 0x2c0e17982ef1632) (w 0x13cc613c4890b45 0x141428684b49853 0x6340c782ec8a1b 0xe741cd86fa9857)))) (q (q (q (w 0xe7406f84b6985b 0x171c43f4c2f8732 0x1b9c0cd86150c3e 0x11561cf839908aa) (w 0x6142e3c5711851 0x224c297887b1853 0x1494069834708aa 0x30b443b8b65096e)) (q (w 0x211c1cc839d0956 0x16b43444455985e 0x130c01e84c69863 0xbc261ac68f1867) (w 0x14bc5c44c3783a6 0x30ee0b781129873 0x21ca61ecc2d10ed 0x19043794c3f9872))) (q (q (w 0x220c2fc85de9883 0xe6c37686330c72 0x166a2efc87f073e 0x21da621c48909e6) (w 0xeec2624c458df6 0xd3c3724c4781da 0x24ce35389329893 0xe5a622c4ef1889)) (q (w 0x3112064c0c901da 0x131c622c39d0736 0x24ac44140c98192 0x222440385c10bf2) (w 0x187c43f839f0732 0x1b9437082590c2a 0x31360dc82e09897 0x9a627c48f0b41))))) (q (q (q (q (w 0x17a444180278d4a 0xe7c202839b0c6e 0x201414587490fa2 0x1a540644405910e) (w 0x19141e985ee8193 0x1712629c6a518a3 0x1a9455d4c558bfe 0x315e1858b789577)) (q (w 0xe7462cc2b90cd1 0x1aa42054c5b873e 0xe741cd84d88817 0x2e3e3528b8e98bb) (w 0x317e31f85730de5 0x318600d8011072d 0x318e43985251711 0x315255bc693156d))) (q (q (w 0x31561cf83990346 0x1b9a632c2570389 0x1aa449c4c67869e 0x6e417a82d89273) (w 0x31ae1de85d098d3 0x2cda636c3b90991 0x84a637c6a907ae 0x21ea638c2af05ea)) (q (w 0x30fe27984ef187e 0x1bca639c5770de5 0x237263ac63f0b0a 0xdc59f48dd8d2a) (w 0x31de2778876967f 0x31dc48080f515bd 0x127c33485830d4e 0x211c15c8c2f10e6)))) (q (q (q (w 0x30b443b839f073a 0x30b4484887698ef 0x15c44924c7798ee 0x2d9461c852510f6) (w 0x30b443b8c7710e6 0x13cc43b4c779126 0x30fc63b4c79985a 0x30fe4498c2d10ee)) (q (w 0x30fe61f8121072d 0x267263bc6bf1315 0x1a5456a4c7b8b5a 0x31f624f8c3c95ab) (w 0x12ac5b28525124d 0x30bc4238c7f86aa 0x155463e80c89903 0x32661f8c8110e6))) (q (q (w 0x271a61fc0d31875 0x2df263ec39f0732 0x30bc4394c818d7e 0x13c42724c83908e) (w 0x37c2ea4c858d46 0x137607f84dc990f 0x322626384390991 0xdfa645cc3910f5)) (q (w 0x4bc2cd4c8d851a 0xe6c26e412f8b46 0x6142d044dd873a 0x138402f84e4991f) (w 0x120c23b80169923 0x4be444812f1927 0x325608383df09c5 0x1a8c24f84f11921))))))) (q (q (q (q (q (q (w 0x326627b86ac992f 0x322a64dc6a30d16 0x14bc5b24c8b89ea 0x325c439812f10f6) (w 0x322c3518c91094a 0x325c4398c9b1126 0x17ec63e412f8b06 0x32263ec68d10fe)) (q (w 0x1a8c64c412f825e 0x116c25280169917 0xfec4b484e709c6 0x15402e86a309ee) (w 0x1a8c27a86ac9933 0x326664c85f2993b 0x26aa64fc05d09cd 0x18e426f49ab8d42))) (q (q (w 0x30f2650c66f09bf 0xb5c2e6412f825e 0xbba651c6e305af 0xac432c4ca581fe) (w 0x32a607f8116994f 0x31b2655c49f1119 0x2fc42c94c6d8d32 0x13bc24f84c70a4a)) (q (w 0x2fc4335896e97e3 0x32b60b7849f09de 0x13bc5a6c6951699 0x11544394caf893e) (w 0x32c623983fc88ab 0x1bcc49e864d0721 0x148428d84c68c9b 0x12f418e82dc8a37)))) (q (q (q (w 0x2cf418eca2b047a 0x263c03081dd07ee 0x22244038993091a 0xfda25ec07505ea) (w 0x1840ee83fb063a 0x16542348993131e 0x1d425e87e702da 0xc76444880705ea)) (q (w 0xa4a25ecc2d0005 0x14946168877093e 0x28405642938b26 0x2440918aed00e6) (w 0x5a40b683470fce 0xa4c050c889100e 0xc7441784bd0772 0x130c09a8c6c863b))) (q (q (w 0x315443f84ef0772 0x1322290c49f108e 0x164209ac4c3026a 0x224c1fd86d108d2) (w 0x130416881330dca 0x316c35b82b901a6 0x21dc24f84ef026a 0x2dea3f3c847185a)) (q (w 0x4d41d987e70a36 0x22241ec84ef00ea 0x21dc290882f093e 0x21da09ac31d185a) (w 0x1a642ef8c2d0b06 0x24ca18ec66b0cda 0x146e2ad8c5b0d6e 0x211c07780a117e1))))) (q (q (q (q (w 0x4d461e831d0a36 0x320a050c455063a 0x177a09ac6950d2e 0x30e443986990b06) (w 0x30b443b81351126 0x1bc209ac66b0cda 0x1adc1bd83590d4e 0x21dc2c18c5b0656)) (q (w 0x3bc656431d985a 0x30b443b8c3910e6 0x21740b7831d108e 0x4bc44780c90142) (w 0x10ec00b431d9126 0x30bc43985810f86 0x1b9437088470266 0x156c4448b2912ca))) (q (q (w 0x2592099c16f0a3e 0x21cc617884718c6 0x11542aa8c4a88ab 0x217409a86bf0266) (w 0x4bc44780c90142 0x3242050cc3d063a 0x1c82097c6750cfe 0x21dc099c57109e6)) (q (w 0x28443d80c9185a 0x14942a48b648143 0x4d61a38c688193 0x196a18ec4890b41) (w 0x1bc08c4455855e 0x5e424485a48a37 0x15bc2cd451f98f2 0x177e25184c68a43)))) (q (q (q (w 0x147a3e1c7df1105 0x5c63040c98192 0x1e30f80068a3f 0x195a28fc8890a3d) (w 0x128c63647e784e2 0x263e2d685d09267 0x1bca594c6951825 0xfca59ec45b08ba)) (q (w 0xf5c2fa4b6587a6 0x5e42ce4b7b8d52 0x5e42d14bf18a9a 0x312e29e85229827) (w 0x2cda630c16f190d 0x318e1eb86a31932 0x21ec634c52f13a9 0x1ab434588930192))) (q (q (w 0x13dc5b188470d46 0x318c63e888298f3 0x31e442e82fb105e 0x2224356866f0d6a) (w 0x2d8c42384f70d46 0x2d8c4f5887296c7 0x21c05a4b63987a 0xbdc3574c63890e)) (q (w 0xd5455b4c798d22 0x31fc4494c7d8d7e 0x211c064887b1872 0x11cc32c4c7f985e) (w 0x194a64cc6431907 0xc4a22ec65b08ba 0x2224403822d0b06 0x22244038a930d4e)))))) (q (q (q (q (w 0x32b6616887710ba 0x217440385830125 0x32b461688770d4e 0x32b6622890890bb) (w 0x2e8a659c6a71901 0x21ca402c887100a 0x2c1a5d1cc7f195a 0x2d145d18397058a)) (q (w 0x31fc439849f0142 0x29f428a8016960f 0x1f7c0f084c71912 0x17e44418c450d52) (w 0x22240dc887f0b8a 0x2d8c447839f0732 0x29f60cd849f0d3a 0x20bc25e8c4518d9))) (q (q (w 0x127c064887b14fa 0x29f65838c7f10e6 0x2f2462283d907f1 0x21cc41784bd037e) (w 0x2c1c064887b18fe 0x220c6228938968b 0x6e443f85c50bf2 0x46407a8065168a)) (q (w 0x66c53e80d31876 0x2d8c447839f0732 0x32443d885d02de 0x220e63f8873093e) (w 0x14942ad812f0a45 0x11cc2cb85950a3e 0x1d44b483fb08d2 0x21ec0508c4507b2)))) (q (q (q (w 0x31fc439849f0192 0x32443d885d02de 0x156c64840a1960e 0xee44ce82930cee) (w 0x28441784bd188a 0x21ec42e816f1106 0x21cc24f869d0192 0x28661e8b0718fe)) (q (w 0x1adc30f85550dc1 0x72c202412f8d32 0x904149c213100a 0xd641ae827f0336) (w 0x160c1bd8381059e 0x4bc449832b0d76 0xbfc0b78c7f10e6 0x21dc62d86b706de))) (w 0x2174064887b185a 0x2d8c05088470572 0x3fb83d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,1139544861512794299),(5,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(19,137454457438398),(20,9335106449725327687825),(24,468430992672219143),(27,118761216065669),(63,170158797070213366351379405195609278300164),(70,3837377684776262672452),(71,563000536661106765),(73,1108007567077376162),(80,1482819),(81,70730204196258027511496836),(93,10404378035472652779547),(97,9335169513865214394488),(100,1843267),(113,68725651497020),(141,76473634987712128990462130),(142,9113790571682373214356),(147,1126021967399051411),(151,139103590588539),(153,15101255815),(154,1031430429688012948),(196,9335151479123860553876),(197,2751725575),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(222,995413179688255574),(226,810742502202318980),(227,1026915284316102788),(228,1026919682631049348),(231,17614360195764927671581866039235985412),(237,10847144907794660253702),(241,95668787273862),(242,126455112851590),(243,126455515504774),(263,73751411787513494880026761),(272,12953550993),(273,9150521906049252991096),(274,139104731513039),(277,14794766160564486242338),(280,73752887558569537844977832),(284,14942159955973048942596),(303,33539064479766),(306,108312969494662),(321,468429889805295621),(324,468430992873758767),(329,187092490032394810736968784425491572162164135012171816),(356,102266662445202),(363,73753182891143742732312757),(364,846777897163456660),(369,76471679362599595298521236),(371,16980025437),(390,135255434215590),(393,9076852048636648194210),(398,123709958095008),(410,139104597016749),(411,9003002017000365523125),(425,16980025517),(433,1053948428495978658),(453,869299194305118384),(459,80273342496835),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(471,1459212463857246212),(472,1459221259950268420),(475,972891882479747205),(481,1026937276964839556),(485,1468220762757849094),(486,1468229558850871302),(487,3837107435808439205893),(496,1035945575865442438),(509,15369314371),(512,9002857885867424514099),(515,58830852235300),(517,130857387704535),(519,15053020595190753755202),(521,923326993851793540),(524,932334193106534532),(527,986377388634980484),(529,119860593524899),(550,468430992672694351),(554,129756332302505),(555,15503966398),(558,15839387824),(559,1035950524204638342),(590,981902380337037398),(610,990910679573102740),(614,9261364524272049627284),(622,6308945987),(623,16711999714),(625,999917878962077846),(628,14497276039),(645,15503999191),(646,52232909922324),(648,68723839295520),(651,16711614645),(653,22542136016913),(655,119860593524803),(656,1013430876934693072),(711,68725651152941),(725,1837524729771876418),(727,562985690770808864),(730,58830852235332),(739,15101255840),(743,129757741613220),(746,5838733332),(751,9003002018649833898131),(753,1135029164639748198),(757,136905708437729),(781,1639370194458083372),(782,563005484933161020),(790,1139536614974136484),(792,1135037413527748780),(794,122105418783587037975224354),(795,201218077605934),(806,76473561101638498461909152),(857,8302025743849005645984),(858,16711876792),(862,1819522427433730106),(870,8634103167071704154212),(883,139104060407996),(885,46733271146546),(889,15973728446),(890,1108012516826079382),(892,14351864145614343290884),(893,5839142982),(894,14499438098204019703812),(895,16712106200),(896,9187586565073077551201),(897,14352044302795457003554),(898,14499618255385133416482),(899,15089733908562725355524),(900,81919790981188),(902,3252489),(903,3318025),(904,3350793),(905,27491079413798),(906,468400752277372945),(907,3285261),(908,1837520880809984078),(909,1108016365452378302),(910,127008492937384),(911,9150557956291244908664),(912,122060287959175),(913,307041169708493863709275947074),(914,9003002018100078477493),(915,3318043),(916,3350811),(917,3350817),(919,3252517),(920,3285285),(922,3350821),(924,3252519),(925,3285287),(927,14352044320389790793794),(928,14499618272979467206722),(929,14610298719827390726178),(930,168797668150216573936684183447023231483908),(931,14905446625006743552034),(932,15089914065743839068194),(935,9002970478057132277924),(936,3285297),(937,53332488609824),(938,468430992873545735),(940,50583642480708),(944,3350845),(945,3187007),(950,3350847),(951,129202415255684),(953,3219781),(954,3252549),(955,5030602148861532873849428419805332),(956,3318085),(958,1139547059999326328),(960,3252551),(961,3285319),(962,3318087),(964,14942340130748496445506),(965,14757800630218742456338),(966,14610298737421724516418),(967,1801508028924248122),(968,1837536825943212090),(969,9076870069632227483810),(970,468430992873914404),(971,563017029805285453),(973,56631627472937),(974,3318097),(975,76473634942673933424828578),(976,74357129229057803178737672),(977,106115624304785),(980,68916594074382001775902852),(982,3252585),(985,3318111),(986,80273342496875),(988,756685010740740136),(989,1026900988382969956),(991,954843394345042004),(992,9076852053585255997602),(993,999917329071259715),(996,864771401797632064),(999,1134987379439861884),(1001,963850593599782998),(1002,1035908187637710950),(1003,1008886589873487968),(1004,810728206269186100),(1005,3984965149811403989012),(1006,3984965149812410720297),(1007,127008492937429),(1011,1071986467646464175),(1012,3837377668281373466665),(1024,1837515932202229766),(1028,2150098842092411620113824656441348),(1029,1040450275608494216),(1034,136354073288824),(1038,3837386691975785865248),(1040,17613609731752801004877586598912491526),(1041,1108012515215138982),(1043,626473226745193385972171391138),(1048,1117012568181407864),(1060,130857253478605),(1070,548928),(1071,1053966022829768839),(1082,141574248130456179305083031190782160961570),(1084,15839584432),(1086,1013431976714764495),(1088,123709823844559),(1090,70730204155725630730969234),(1093,9003002017000365129797),(1094,9002979499002228670612),(1096,1116972980930379896),(1098,9002857885867424759941),(1134,1139548160517644476),(1135,46732801212438),(1136,846777897163497605),(1137,51682885672982),(1138,563009333223923780),(1139,1103494072113733764),(1140,5704745013),(1141,972895731106570438),(1142,468430990793293846),(1143,563003286044123168),(1144,9999482902),(1145,15973728467),(1146,8254898198),(1147,51682885394454),(1148,4161183766),(1149,139104932954332),(1150,139104060408021),(1151,50583374045204),(1152,999917878962176150),(1153,846776246486589580),(1154,123709488226454),(1155,9002984002601855647877),(1156,972895731307683973),(1157,126456656355462),(1158,1067452076055625780),(1159,134702322122872),(1160,1139547610292125880),(1161,1134995625105686592),(1162,495453140528439366),(1163,977380083239649332),(1164,977386680309416000),(1165,139104597278908),(1166,1116981226327769152),(1167,1067421839351357493),(1168,855780697969049742),(1169,32040039506532928642973762),(1170,123709958095064),(1171,139102986404021),(1172,139102986444981),(1173,1053969321297281186),(1174,136905574113496),(1175,9003020033042101878880),(1176,1130538762374013094),(1177,1031443076219043987),(1178,1139544861513105604),(1179,981897982156210240),(1180,1040450275608510614),(1181,9003002018649834406093),(1182,139104597409980),(1183,6863004042621361627236),(1184,563003285440167968),(1185,8412724170455587283040),(1186,9113790554088039424148),(1187,70729281728435107755532450),(1188,990910679573176468),(1189,3557064724),(1190,136905640345652),(1191,139103590645948),(1192,139104663568468),(1193,2150158270771006118241827568320546),(1194,1076488966285656226),(1195,131404123177122),(1196,1098981675520925843),(1197,869299194305118377),(1198,968383332164452484),(1199,15839133871),(1200,9003024538847128756372),(1201,1747442840008957956),(1202,139104999932085),(1203,105007722922016),(1205,135255903985854),(1206,16980222140),(1207,1108004270019068039),(1208,118761551667347),(1209,16980345013),(1210,16980287669),(1211,16712106168),(1212,136905707921577),(1213,869295894495002760),(1214,139102986403949),(1215,47834460618772),(1216,139104194699472),(1217,9335065933273479381197),(1218,382843355748802580),(1219,123709555343520),(1220,1040432680804884615),(1221,139104999973045),(1222,70730462455180858096132256),(1223,1099005318040944804),(1224,869299194036560032),(1225,869295894495019144),(1226,454896551270359060),(1227,4026966036),(1228,118761551667348),(1229,118760409800713),(1230,125909249728676),(1231,74357940935341590908985522),(1232,81917643235364),(1233,68725651243059),(1234,45633759518740),(1235,12818202662),(1236,13540387581146570522690),(1237,136904701624417),(1238,139104731644126),(1239,1071976571437711533),(1240,108864805675144),(1241,2150098843603384418178676142686212),(1242,9335106447525834768546),(1243,990895282853150867),(1244,4026966052),(1245,1130538762374013126),(1246,554002134774620196),(1247,436899746759057425),(1248,16980336855),(1249,4161183782),(1250,1139539361270186146),(1251,3837377684774584754217),(1252,130300517498972),(1253,3984965149814021595204),(1254,73753182891143736221933650),(1255,3837377660034230853670),(1256,90713266470932),(1257,97311141625888),(1258,563000536660975669),(1259,137455464202455),(1260,990910679572709445),(1261,53332622934081),(1262,7084360425570017443892),(1263,138000387637410),(1264,1099004218328064196),(1265,50583239802933),(1266,563003286044188737),(1267,9002984003701568995476),(1268,15973613741),(1269,16711868629),(1270,9298212980820704616652),(1271,562985691106377760),(1272,6308945990),(1273,563000534983155732),(1274,9076784491345179459734),(1275,1053948428026249378),(1276,74356907868128918664118280),(1277,114905475416096),(1278,73752924623181822760534108),(1279,68725181521973),(1280,106115624304824),(1281,14647012050793696116740),(1282,414377898519330836),(1283,1121526064957112516),(1284,53330676187144),(1285,9298230998519090905260),(1286,999903583431557270),(1287,563009333223538710),(1288,22542136033297),(1289,10805764116),(1290,563017029805252677),(1291,70730683680981960566825122),(1292,50583239688245),(1293,5704687652),(1294,58035080926042198874169384),(1295,6644285478),(1296,1126035162746568767),(1297,563009333223923732),(1298,68726725247027),(1299,1108016365720813766),(1300,10804690952),(1301,8633945525140149616802),(1302,1053946228801650850),(1303,864795044452089920),(1304,68725651431484),(1305,563000536661000252),(1306,1126021967399051474),(1307,14765744338),(1308,1139544861513105572),(1309,9002839869819446468756),(1310,46732801359908),(1311,53332622835777),(1312,9002857884215941685285),(1313,1108007565869285538),(1314,436895898602676292),(1315,604185469190854767206947209378),(1316,13355376722),(1317,13355376725),(1318,139104731644094),(1319,563003285574426677),(1320,5839167558),(1321,135255903920318),(1322,122602056810528),(1323,963849490866184201),(1324,9076852048636379832482),(1325,12818104342),(1326,47834460635158),(1327,3557081110),(1328,9194176534),(1329,47833453740054),(1330,1031448573777313925),(1331,29139205685253),(1332,5839044646),(1333,8449599696438547349637),(1334,135255903944891),(1335,16712122581),(1336,990912327162527892),(1337,8191075027140792705166),(1338,81919790981202),(1339,563017030140862524),(1340,292766963879641105),(1341,486445941139071012),(1343,15973589168),(1344,4058752127208035762198),(1345,70729281719426808854888608),(1346,8191286718315256610970),(1347,7674638264415596716168),(1348,1013428126947508360),(1349,1121523316177813670),(1350,8818597636552047034530),(1351,74357239914028594649227462),(1352,9076811514592278274246),(1353,1053948428361777314),(1354,137455464095934),(1355,869295895300382880),(1356,53332421550148),(1357,4161232934),(1358,3837386685926659637270),(1359,123709555245192),(1360,16711950520),(1361,1013430876934611104),(1362,1139534415280054432),(1363,8633945524590595031200),(1364,1013428677844263072),(1365,1013428677374484640),(1366,9076870067985174544455),(1367,1126004373065261234),(1368,846777897163235461),(1369,990895284665188500),(1370,9187577547977144311956),(1371,139105000005820),(1372,1022420481855627428),(1373,16779108574),(1374,1022418282630906004),(1375,15973753008),(1376,130857387704486),(1377,1040457422433992870),(1378,563003286044188704),(1379,1031425481885761669),(1380,495453140528439334),(1381,9335151505515361108132),(1382,468430992873930790),(1383,8781650092566125265041),(1384,16980222133),(1385,123709555261576),(1386,9335065929974743187604),(1387,9335106449725394895010),(1388,1108016365720871110),(1389,1040455223477338247),(1390,1108007566875918498),(1391,135254829391894),(1392,262473514794756239832709087236),(1393,9076852048635373125794),(1394,4612172464368527310884),(1395,2150145892881844370974053398265860),(1396,436899746557460497),(1397,139104731513022),(1398,8633945523490613641361),(1399,1787965338231693316),(1400,9334975842585475760268),(1401,495453140528414761),(1402,1053948428160475298),(1403,7822234720708013883476),(1404,46731995906053),(1405,495453140528439337),(1406,1126004373065261237),(1407,1098981675520925859),(1408,9335106449725529170082),(1409,2150190453584733471358636001378308),(1410,224307821789230),(1412,14429888659),(1413,9076798001593969721415),(1414,9076798001593969074199),(1415,8389484636),(1416,490942942623146004),(1417,129205569724432),(1418,1098984424299995299),(1419,4160929811),(1420,507923),(1421,81919321194564),(1422,64382642513860942950875268),(1423,16980304062),(1424,139103120842942),(1425,139100838273117),(1426,103908211408928),(1427,118210251685995),(1428,16980287681),(1429,5570543638),(1430,9150400294015101599864),(1431,307041168527758110209454997538),(1432,68726725247067),(1433,16980304065),(1434,8412688191692588777604),(1435,9076838540037124849798),(1436,105563921317904),(1437,122602056712224),(1438,14027448510),(1439,8412688191693260423366),(1440,73752444949314404689027219),(1441,468430992672604201),(1443,9003002018649834406069),(1444,3837386693622905561120),(1445,118761685926095),(1446,1139529467276443853),(1447,1117015317564457080),(1448,103912238317660),(1449,468430989316923428),(1450,139104999612509),(1451,27490542338055),(1452,936845490254913669),(1453,936845490254913671),(1454,121501739794452),(1455,106115489988768),(1456,12953551024),(1457,2039875),(1458,1040450275138724036),(1459,9076870069633233993873),(1460,14314961665113761153068),(1461,486445941273698340),(1462,8117490733720645304465),(1463,32038895686789422668677154),(1464,137455463809199),(1465,120960709206197),(1466,16980287693),(1467,936844940499099788),(1468,67076786634811),(1469,130857387614374),(1470,16779231407),(1471,68725651243067),(1472,1126030763626258622),(1473,14646949005897947717653),(1474,1121523307318575169),(1475,1117010915222388856),(1476,6174711875),(1477,609138439122591332849727905954),(1478,1126035162746511550),(1479,71335257473943191051116706),(1480,3288719382),(1481,129756332163183),(1482,37480722203628425615786028),(1483,4021840609817492029444),(1484,74960485212607560323203220),(1485,269901155104287026273338302525),(1486,9999482888),(1487,4021863141561068118101),(1488,563005484933226573),(1490,990891432146198592),(1491,56629211316271),(1492,17614360195764927892965315670666526724),(1493,807170154911494033511581073447),(1494,32039854998555396720312336),(1495,110620549881432193263583270),(1496,9002839869819446263845),(1497,292766964148076561),(1498,9076784491345179459782),(1499,2150185509683442860682403876225028),(1500,10773389459995748507652),(1501,25390246427773483916345350),(1502,207993875794582045163639586820),(1503,1108007568553975958),(1504,135255434215622),(1505,55531511914501),(1506,4990022465304342219277384483831846),(1507,563017030878896181),(1509,1139542110049312935),(1510,123709555335328),(1511,468430990793400358),(1512,12953452605),(1513,1139548161054646492),(1514,139105000005852),(1515,137455464014014),(1516,1053969319351165090),(1517,125908041703600),(1518,4612154448320146350157),(1519,8634058124478226169896),(1520,68725651284027),(1521,129757875929264),(1522,15503851696),(1523,486445941273698372),(1524,1067410293204492356),(1525,468429892825489444),(1526,626472017819373775191488766114),(1527,1098999269787607188),(1528,1013431976446263501),(1529,70729281737446155770675360),(1530,73752924488084832814137492),(1531,247610979993596671374374518788),(1532,604183654732200676539210301572),(1533,7674638263316085088392),(1534,9003002020299101733012),(1535,37480722217145821701881905),(1536,307042075775525141743355133986),(1537,1099004218327867565),(1538,136905574113464),(1539,1099008066954502308),(1540,815243901531111464),(1541,7859128219301800099880),(1542,136905708314808),(1543,16711983288),(1544,139104597221564),(1545,123709958062288),(1546,1121527164602982497),(1547,9003002018649968648388),(1548,1121531563521794232),(1549,1053964371548897442),(1550,139104932839614),(1551,9003042555994752852178),(1552,15839535280),(1553,563003285842878496),(1554,563000535318634528),(1555,123709958062240),(1556,15101255873),(1557,507939),(1558,712771),(1559,5704802357),(1560,75566940623003906559590578),(1561,9003002018649834406021),(1562,9187469459386929922181),(1563,56628204609558),(1564,68725986992195),(1565,53330676203540),(1567,81920126361622),(1568,14899724463),(1569,123709958095063),(1571,120960776315013),(1572,1139548161054572737),(1573,9224385468831423414426),(1574,73752924452054386326446228),(1575,1013431976714305681),(1576,135255434215631),(1577,15503999183),(1578,544991084745760809),(1579,53881573187643),(1580,67076786634805),(1581,8187830325),(1582,5839020054),(1583,15101190334),(1584,436896998315532341),(1585,923334691372802184),(1586,1067452079008948356),(1587,139104060408001),(1588,563003285440045109),(1589,1099004218327728261),(1590,1031443076219551892),(1591,1040455773166305414),(1592,869294245227577508),(1593,15973753022),(1594,1695934),(1595,16980385973),(1596,136905708019893),(1597,127008962683044),(1598,16980418741),(1599,696387),(1600,16980557999),(1601,15973605552),(1602,9187478466036428849302),(1603,47834460495904),(1605,16712106199),(1606,292768063391268881),(1607,1013431976714698945),(1608,9076798002144061571207),(1609,1053966022494265479),(1610,999917878962151559),(1611,1121518367436087431),(1612,13892976815),(1613,16980582615),(1614,136905574064343),(1615,74356907868128918665224327),(1616,16712114407),(1617,626473226745202416813946118325),(1618,5838979122),(1619,130855843733649),(1620,5838733320),(1621,1098996520874180756),(1623,139102651064525),(1624,118761148940424),(1625,16980304047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753631,get4 s2753631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fc0cd81a70525 0xe04167835906ba 0xcac35d858306f6 0xa4e0f486b70572) (w 0x147c2fc85810f85 0x1b8430a86250b82 0x224c34a85551382 0xe641fd887f0526)) (q (w 0x5bc63f8873073e 0x316c35b836f05fe 0x32443d8c2d10ee 0x223c050884710ba) (w 0x34c4cb40c996c6 0x13bc4498c6d0656 0x20bc62a887f025e 0x30b443b849f0192))) (q (q (w 0x2174050884718b6 0x2d8c4478c7f10e6 0x4644cd85968143 0x11cc1dc83f28193) (w 0x66c2e7412f87a2 0xfee32186528527 0x305a202c52f0965 0x12944fa44bd8772)) (q (w 0x174463285ca8a3f 0x173a3e1c6710d06 0x1afc5e948058c46 0x9ac31b485d8d26) (w 0x25a634586ae9107 0x1ba2357cca10d5d 0x1a6c16f499b8a4a 0x8962b9822493eb)))) (q (q (q (w 0xdea53ec2550389 0x10ec1e14b078656 0x27b201bc3f3006e 0xbc2208c41108ee) (w 0x6c3df49ed91ee 0x2d1645080170022 0x28b457ec36b15f9 0xaac14f823d13be)) (q (w 0xd6c05c89b296c7 0x2e8e1768ba705e2 0x2f260dc82c305b5 0xf824a3c295128d) (w 0xfcc1fe846100ae 0xf426083c288c3 0x130635285ee807b 0x18e42fac6a50be9))) (q (q (w 0x305e01f81c497a7 0x19f42e68a0704a6 0x30f630f894f0dc2 0x311610d826f042d) (w 0xb7a567c475159d 0x5fc5af4c5581de 0x28ce2978a3298b7 0xbba539c0c714e5)) (q (w 0x8f2632c0ff11ee 0x1b943708259062a 0x202640482d098ff 0x2ed225ec6990979) (w 0x24ea5dac6a7094a 0x143c3c8493b8a8a 0xb3c12486dc9913 0x14426c4cad865e))))) (q (q (q (q (w 0xbc265ac10305e2 0x13bc4844cb781fe 0x32e633880d09213 0x135a65dc16d0b29) (w 0xf5c5614cbd8ab6 0x266e4cd84b29587 0x16b42854cbf8926 0x330e312893c9983)) (q (w 0x3316353856f15d5 0x32da663c0ff11c5 0x18b265bc18f031a 0x13bc6364cc9837e) (w 0x1a945264ccb893e 0x1bca667c639199b 0x13aa668c6330ab6 0x335637b8cd38cfe))) (q (q (w 0x17a266bc52f11fd 0x17a6319867f1616 0x160c37ac6a70de9 0xbc407a8cb7101e) (w 0x1bc2585c18f031a 0x6440c686f30bd2 0x32dc40785830d4e 0xbc407a8c2b06b2)) (q (w 0x20620c6c18f031a 0x208a0c6c18d1616 0xce45e4418f83be 0x28aa0c8c2f50d36) (w 0xce65f98a971506 0x17a634c83b90995 0x320a407c1850b49 0x13f437f48198c7e)))) (q (q (q (w 0x12d2541c68f1047 0xc844be4a978a5e 0x2c2e2a786e492fb 0x1b924d0c3211341) (w 0x132a5f9c3210aaa 0x34c4ec4c2b8cfe 0x320e3208ad693b3 0x169265bc297150d)) (q (w 0x10a429b4cd988b6 0x122427c85a48a6f 0x3376234859499b7 0x196a66fc16f0701) (w 0x2ada670c6250906 0x123c2d14ce3869e 0x339e1a7896c99cb 0x33a60c1848b16b1))) (q (q (w 0xf21cfc39f0b55 0x1a2c49e403d8872 0x2ad63478ab48b57 0x12f2642c49f1909) (w 0x1a9435744bd89de 0x1c9634e87248d5f 0x2b22675c5f91599 0x17e43aa4ced8bf2)) (q (w 0x1c0635087008eab 0x1bc260fc699183d 0x1a4c0034cef8d3e 0x4be277812e800f) (w 0x2daa5e4c69b1791 0x14cc5d04cf18bf2 0x104620e84109743 0x1c7a3e0c6a50f81)))))) (q (q (q (q (q (w 0x1a74523471f89de 0x30f63468c3c948f 0x209a679c16b1919 0x17ec57d48278d2e) (w 0x1f0620b87c095f7 0x23a5eec53317b9 0x1a9c3cf408f8a66 0x2fb634b8bec8f3f)) (q (w 0x33d62fe85ff1181 0x33de420807b0ff1 0x33e63f885f90fe5 0x33ee42080751121) (w 0x103a67ec1a31295 0x271a67fc5270a5a 0x6c44249c78b52 0x34062fc89c6910b))) (q (q (w 0xc1c05c80311365 0x7f416982cf04c6 0x74c15c89c305e2 0x90c16749b3831a) (w 0x74c15c89b303fa 0x26cc01082d29367 0x26ce0ff80a10572 0x68c2d481d30bf6)) (q (w 0x1f363e686369a07 0x34160ea806903fd 0x196a5fbc18d17ed 0x2d7437042ab8556) (w 0xd4c6408ae29a0f 0x21b4401855b0d3e 0x218c684c0ff11c6 0x342e355891909ee)))) (q (q (q (w 0x3436360854312c9 0x19d43458d0b0d59 0x322c431496592ca 0x21846848d0b8d16) (w 0x1f124b2c9650aaa 0x3e426c47c58f3a 0x287c2f04d098936 0x343e1338263143f)) (q (w 0x9a688c0ff0229 0x23143664d138d7e 0x122427c859a8d9b 0x45c05c8bba9a2b) (w 0x135a68bc18d0232 0x1ebc2b04d1981f2 0x2c7268ec7411a37 0xf9426340f181e2))) (q (q (w 0x13aa58ec0f10996 0x12ca68fc6a7094a 0x1c1c5fb840f0a56 0xb041784d21831a) (w 0x28542594d238202 0xb403f4d258a66 0x63425a84b30db2 0x349e12081ae80ff)) (q (w 0x27b2694c72d035d 0x191c37b4d2b81fe 0x17dc3078a8c9a5b 0x6c00e45f78d4a) (w 0x2a363fb80170022 0x13aa66cccd90b3d 0x1682697c6a70ade 0x1682698c4830a9a))))) (q (q (q (q (w 0x2a52699c4710ae6 0xcb436c4d3586d2 0x34e60b58bb29a6f 0x2a42542c36d1509) (w 0xf32548c6a907ae 0xaec3754d3b8f0e 0x19bc34184ca8dd7 0x165421485929a7b)) (q (w 0x272e2fc89ca8853 0x73a410c18d1041 0x63443a41cf831a 0x1be60c686f890eb) (w 0x1bf2005c18d0015 0x63457346fd831a 0x1c1e0c6870695cf 0x8e2501c18d1405))) (q (q (w 0x6343a34239831a 0x1d260c687488e8f 0x1c0a3a1c18d0e85 0x6343824703831a) (w 0x8ae0c6822a8e0b 0x254a5dbc18d176d 0x63431a4953831a 0x2cbe0c68b2e8c6b)) (q (w 0x2ef23a2c18d0e89 0x6345dd4bbd831a 0x30060c68c009777 0x2bba5b7c18d16dd) (w 0x6345d44aef831a 0x2c0e0c68b029753 0x20225d1c18d1745 0x39c3dc418d831a)))) (q (q (q (w 0x8e439e81da9013 0x22a463d88aa9a7f 0x350e11c87469a83 0x35165d6828b12a5) (w 0x351e45481a31069 0x1c2e03886f90e15 0x35260d682390e65 0x1f5a6a5c69f1359)) (q (w 0x22ec00d8011002e 0x189423f86509a9b 0x3546383840e9a9f 0xdec1c0835b0c69) (w 0xbc433285e09aa7 0x5240a6814a9aab 0x5366418a4c8293 0x1aec35c861712a5))) (q (q (w 0x285a641c6d90dba 0x1e9429a4a17832a 0xac6a44d578e7e 0xe426a4c2cf05a2) (w 0xb3a128c25904a2 0x15743c64d59834e 0x72c5564d5b8abe 0x357615c8ca4955b)) (q (w 0x19426afc2af107d 0x3586306860f0912 0x183c2f880610bdd 0xabc0f14d638c22) (w 0x184411b860f0be2 0x1e041e64d639ac6 0x1a946b14d658f1a 0x19ac33d88949ac7))))))) (q (q (q (q (q (q (w 0x359e0e982ec912b 0x359a6b4c1d30401 0x17f46af4d678572 0x2c4e0378b129ad7) (w 0x233413f81d30402 0x35b6157883f1ac6 0x35be6b188cd1ad6 0x23346b685fb1abd)) (q (w 0xfac5034d5f9ac6 0x357c46286510d6a 0x183c1c18d6f11aa 0x1ad26afc6110c1a) (w 0x194460b82f707d6 0x8cc3468a070b9a 0x358e308860d0c1e 0x2d4a6b6c16d0b2d))) (q (q (w 0x183413f85cd0336 0x23546b5883f0c22 0x14bc6b64b539ac6 0x19446b084691a9a) (w 0x108420e84170c1e 0x1a4c45088d90c1a 0xacc5468b530d32 0x105e210841d082e)) (q (w 0x1076351868d1831 0x34aa20bc4171189 0x17ec6b4442183a6 0x2d4c589883e96a7) (w 0x105e20b883f04fe 0x105a589c327132d 0x61c2d24417855e 0x2d4e35286ee830f)))) (q (q (q (w 0x183c6af8417119a 0x1c1c69d44178c26 0x357e24d8bbc9a77 0x29a246ec8dd11b1) (w 0x17c42f781cb078a 0x184420588af1ac3 0x305c2e5440b8c1e 0x126c3344c178b9a)) (q (w 0x35ae19082e09ac7 0x22826b6c48f0ca1 0x124424986890d3a 0x35b26b7c6110c26) (w 0x16826b6c60d0c1e 0x24fc2e64d718a92 0x183411d8237118a 0x5bc1bf423b8c22))) (q (q (w 0x3fc59586fa927f 0x184430784c09657 0x35cc2f6840a9ae7 0x102e308860f1582) (w 0x17b6158816b0fed 0x5ac1bf4d7386fe 0x105c2f6886c9aeb 0x83417045ed8702)) (q (w 0x3fc08980d305ba 0x105c436832106e6 0x19ec13f85ed1aef 0x105c43686a7115e) (w 0x21b413f8d730cd6 0xcac46e4d79882e 0x237630686130642 0x1e3c2b0858b1905))))) (q (q (q (q (w 0x135c33483c70a1e 0x764501849b09b2 0x1d0c2d4888905e2 0x180c38287af0456) (w 0x40c1758ba28f1f 0xd6c0d381a90f1e 0xde41c082cf05a2 0x2e9c13f88890c06)) (q (w 0x21b420588cd0572 0x364501478f882e 0x32d447f84b3005a 0x228437484930a4a) (w 0xc8c46e874311b2 0x1e3c19083290656 0x222430686030c26 0x102c46682b9174e))) (q (q (w 0x22823c7c41710da 0xcac46e88d9197e 0x66c1d482cf0642 0x1e3c46285cd0b96) (w 0x22bc6bc88570572 0x1834309866b0d4e 0x184620b886d0c22 0x18343c7c54f0dcd)) (q (w 0x320e30686e691bb 0x19443fb8469137d 0x21b4306860f0562 0x22ec6418525082e) (w 0xc8419588d911ba 0x1bba3fbc41710da 0x2376307861306b2 0xc84195878f11b1)))) (q (q (q (w 0x9fc30688dd06f2 0x337a46ec41710da 0x9fc46e88bb0fee 0x1fde308841710da) (w 0x105c436827f0bd9 0x231434d823a8bdb 0x33ac26982f28477 0x14bc2958560918b)) (q (w 0xba426c807f078e 0x222430186690582 0x7640eb841710da 0x6aa174c40b119a) (w 0x1b444e585c3075a 0x1cbc3d782e90d9e 0x23140eb87430e0a 0x23342fc85a90c06))) (q (q (w 0x21b4192832d0816 0xba60f48c65082e 0x156c2bb8ac51175 0xba41ac83730dee) (w 0x105c436860f0c26 0x1a746b788d91142 0xba642b86730d2e 0x21b413f8d771ae5)) (q (w 0x2e0c08946d1882e 0xbbc1ad83730e86 0x7a4301824701fe 0x15dc2ca88ba91bb) (w 0xd641b986f70ab6 0x32924dfc60f0c26 0x17b417486d1056e 0x1fdc42b88af0476)))))) (q (q (q (q (q (w 0x126426a49cb8c22 0xfdc3c4855b078a 0x1d1c234844d0dee 0x272c1ac835b137e) (w 0x170c1d4842f0496 0x183c30988dd0b8a 0x2e9c2d488890c06 0x17b417486d1056e)) (q (w 0x102c466823b0bf2 0x21b430887f710ae 0x1dba226c8af082e 0x11341088ab100ea) (w 0xba419086d1058a 0x1844457823b0bda 0x2e3211dc7f710ae 0xba6307861306b2))) (q (q (w 0x1136123824b0b85 0x21b413f82e91ae5 0x8ee11d8611082e 0x2282174c6a705d1) (w 0x155445d88af18c2 0x1ab442b85990b06 0x1a2c4d686e112f2 0x21b4306860f0c26)) (q (w 0xde22ccc69f082e 0x1bbc42b83590656 0x9fc307861312f2 0x236420b886d0d3e) (w 0x8ee11d88d50b32 0x1d222ccc27f127d 0x73a2f6c3230652 0x1e1a0e7c2bb057a)))) (q (q (q (w 0x24fa308c3cb0e0e 0x105c436827f05d2 0xf240818a9c85d3 0x5bc12383808da3) (w 0xd743688a030e86 0x22bc691893f06b6 0x9fc444860305d2 0x105c436840b119a)) (q (w 0x9fc0fe82010046 0x102c466883f0bfa 0x8ec15a8d6d1176 0x74c20b82370466) (w 0x8ec41f840b119a 0x156c2348a3e85d3 0x235434f86ed0ca2 0xad46b688bb05d2))) (q (q (w 0x183c30982330476 0x105c436860d046e 0x8de39787428467 0x14ac36a423b8356) (w 0xd6463942b58d72 0x74c5e782ec85d3 0x74c46284208817 0x180e0308c9e882f)) (q (w 0xb3a309c7490fa1 0x183c329476f8336 0xb3a119c2330c1a 0xcac4dc460d8346) (w 0x1fde24984b28c1f 0x357241fc0df1309 0x3545d4485786b2 0x2bbc3a1486d81b6))))) (q (q (q (q (w 0x228619082d09113 0x22be2e28bb90b81 0xb3a45dc0d51aa1 0x13b42ce48c58576) (w 0x1d5411c48cd8ae2 0x23362a488cc91ab 0x1d6246cc7330355 0x1c0c3de48dd8a56)) (q (w 0x272e1ac8b06937f 0x6960d283ad0b89 0x7560ea83c919d5 0x1d2251fc69517dd) (w 0x13cc359426b84d6 0x2a76245859c8d67 0x2e0e3a181d11405 0x2e3635c85050da9))) (q (q (w 0x2ee607c80fd0e0d 0x2f3e35d83270dad 0x2c1a5f7c3a912fd 0x11c5314c8382de) (w 0x47a531c0ff0092 0x1c1439b411f861e 0x8c501430f83b6 0x348c0fe82010206)) (q (w 0x32962498d24993f 0x195a535c0ed14d5 0x9041674cbf891e 0x15744a94d6d9a92) (w 0x2ba62988ae89adf 0x280a6b9c55d081d 0x7ac4e14d778206 0x7643684d7986f2)))) (q (q (q (w 0x9a413685e08da3 0x270c0f582ce9af7 0xfd20f5c2b906f2 0x16a44d943f588d2) (w 0x5c464649b38346 0xd640e589c2991b 0x7260e482149afb 0x35fe03480fd0229)) (q (w 0x360602480510401 0xbc1014d83879a 0x361e1e484d89b0b 0x1d626c4cbb90e0e) (w 0x1dec20783b10a0a 0x2c2e1aa8b0a9b17 0x2361d5808d0965 0xbc433286370bc1))) (q (q (w 0x3fc6c481d30fa2 0x142628486689b1b 0xc744b6857517bd 0x8cc0bc83551a1a) (w 0x118c04883e097bf 0x14021f0c3f70166 0x118e1fc83f70912 0x1c26c7c17d0b49)) (q (w 0x364e2078d918e22 0x13626cac577189d 0x36065dc87071b02 0x1dda071c52b01c5) (w 0x2d9a3bbc3550a9e 0x365e11984890c72 0xdbc35581790eed 0x366630c86d68eef)))))))) (q (q (q (q (q (q (q (w 0x35426cdc3ab0965 0x74c57d8d230c0e 0x7b420387409b3b 0x34ec1e68d230efe) (w 0x10b41d68a631b3a 0x12d425b8d110a1a 0x124c37d844f185a 0x1f326cec0ff11c6)) (q (w 0x105c57d8a0306ba 0x113c69d47cd83aa 0x8026cfc0d701ba 0x74403482f306ea) (w 0x35c3e68d9f0316 0x113c6168d9d01ba 0x3fc47184930df6 0x5ac5318d928f9b))) (q (q (w 0x3444286842d075a 0x30b425a84b70baa 0x238c24986fb089e 0xd745814d9381fe) (w 0x210c03f8d371b43 0x20dc3348777057e 0x103c6ad85050a1e 0xf246c4808d1406)) (q (w 0x113c61685b10b52 0x3fc47184930df6 0x364c06b80dd01a6 0x34ea3bbc7cd107a) (w 0x124c37d844f185a 0x35c06e80ff11c6 0x1ddc3e6883d1b26 0x1f843528d969b27)))) (q (q (q (w 0x45c0b7816b106e 0x1ddc41d8d9314c6 0x1dde07f87cd0ffa 0x364e29e854d126d) (w 0x33fa6cbc06f0405 0x162c2af81131772 0x7fa6d1c493096a 0x3f403484d900a2)) (q (w 0x369e3b2835e9b4b 0xbc437e826d057e 0x74c0ea841715f6 0x367406b80dd01fe) (w 0x105e3828da683ab 0xafc100819f04c6 0x32d40348da505e6 0x36740ea8d9f03a2))) (q (q (w 0x3fc47184930df6 0x1a5c36a88d683ab 0x12c41a382b705c2 0x16d443586690336) (w 0x18143058609080e 0x2846ce80d303aa 0x3126cfc7770926 0x1c1c58c82c1023e)) (q (w 0xeb4531840f0e52 0x12dc688850d085a 0x124c37d844f096a 0x8f2062c0ff11c6) (w 0x1d1c11f89df155e 0x9cc3198ac903ae 0xafc1b483910de6 0x20dc3348185056e))))) (q (q (q (q (w 0x103c11c855d0a1e 0x16a46c483c9011a 0x113c3fe883d105e 0x238c2ad84930df6) (w 0xc72046c23301fe 0x344a08fc1850a9e 0x1a9404943ad86d2 0x23441d855b0ffa)) (q (w 0x20f406280dd01ae 0xd1c07f88e3105e 0x2363bb8d9f105a 0x1b5a394c0f917ed) (w 0xe645fb47778d76 0xfda6cfc0f91a27 0x2b8445c87f50916 0x194036806f0b16))) (q (q (w 0x45408983c5089e 0xe6421680ff09b2 0x12d425b850d0752 0x36a6663808d0926) (w 0x33fc25984270b2d 0x1c1c6938da49b57 0x19a239ac7351b02 0x113c2b04d818bba)) (q (w 0x1edc6d7c4d91b5b 0x35c07f8c5d0e6a 0xb2c0468da901ba 0x36c666385050926) (w 0x62c1138d8d1a75 0x1cd46d8858b19fe 0x2346d480dd01ae 0x13642278c5d0596)))) (q (q (q (w 0x3636663849301fe 0x15846c5c4031b15 0x15842068d8a9b63 0x1edc66384d9089e) (w 0x35c07f8c5d0e6a 0xb2c0468da901ba 0x90c1014d8b8926 0x36ce35d8331048e)) (q (w 0x360a6dac06507f1 0x1cc41e48da51a4e 0x1e1c3ab875d0df2 0x349c0ff47318e6a) (w 0x34ec39981d31ad2 0xadc5d84d838472 0xc0c6c18cb51b4a 0x34c433869b1b6a))) (q (q (w 0x317426c844f078a 0x36a406e80d701fe 0x12cc1d482cb011a 0x140466384931b1a) (w 0x1aac2678d8b0b0e 0x109c1d84bb18956 0x362c5d8816f0b2e 0x3fc62e87350ef6)) (q (w 0x2346d480dd01ae 0x124c6c684b30596 0x32d45208da49763 0x113c28285609483) (w 0x317439a87b709b2 0x37406b84930596 0xec420185609b07 0x1edc3bd84d9089e)))))) (q (q (q (q (q (w 0x12cc1658c5d0e6a 0x37406b8d830926 0x7fc69382009b07 0x33fc2978ba49a4f) (w 0x1a5c3264ba58a4a 0xd1c464817706d2 0x1784136835e8c9b 0xbcc1788665057e)) (q (w 0x1bf469d876503a6 0xd1c326869b1482 0x36ca326c36f09b2 0x165c36a86dd0222) (w 0x1cc4213842f0c9a 0x1dec26c80d30762 0xdbc1658c5d0e6a 0xdbc6c18ba50966))) (q (q (w 0x136422787351762 0x37406b80ff18ba 0x124c663855b1b52 0x2fda088c08d0596) (w 0x94570464d804a 0x1cc626c8115089e 0x368c2c580250231 0x1dee24984b7096a)) (q (w 0x331c28680ff0e61 0x10b441e882f011a 0x44424984b5096e 0x238c28687309483) (w 0x124c25a84b7085a 0x210a5d8c0ff174b 0x2cda5efc53317be 0xf2441d85ad0d4a)))) (q (q (q (w 0x20bc5fb8c5d8086 0x346a5fbc3c51072 0x317468dc44f0dfa 0x20e44178bf70806) (w 0x124c26c83c511c6 0x290406b80dd011a 0x34725fbc11101fe 0x1364227883d105e)) (q (w 0x12cc2928bdf0a0a 0x3fc471883717ee 0x103a5efc1110926 0x1243838bf79b56) (w 0x2f7c0b7855d022e 0x37441e882f105a 0x13642278a4101ae 0x44407f88e30926))) (q (q (w 0xec42c584b298bb 0x1dd45018049022e 0xd7a6c1c4931ab6 0x1d943af8331043a) (w 0x32d46c5c6fd0472 0x1b7433086bb11ea 0x10bc63e8843194a 0x2f7c6c1852d0966)) (q (w 0x238c26c8c5d06de 0x290406e80d701fe 0x444417883d1072 0x23624982cb011a) (w 0x21aa088c6d305a9 0x2906302860b178e 0x8ae199822b0eb9 0x35fc42a8d9f0e61))))) (q (q (q (q (w 0xaf433443338732 0x2e94326860b0c12 0x35fc3944731822a 0x35fc19987310732) (w 0x12dc21683990a1a 0x2346ce8493096a 0xd2c56e4333998e 0x1f340ea40938126)) (q (w 0x143606f8855108e 0x215437d844f1b61 0x331c28687350f6e 0x35c04680df108e) (w 0x3442199c4930666 0xcce19980dd00da 0x752286c3ab1489 0x2ee4034811702de))) (q (q (w 0x157c6ad840f1406 0x1dec06b80dd0aba 0x14344238cc710aa 0x5bc2cb41d58926) (w 0xd3c180838e8a1b 0x1f8a394c36902ee 0x165c190816d0442 0x2114394885b0dba)) (q (w 0x12cc213842f0a1a 0x75439a840f19fe 0x21543bd80dd01ae 0x15742af8493108e) (w 0xccc04686ab198e 0x12d42c58c8683ab 0xccc66381d501be 0x69c16a41d58926)))) (q (q (q (w 0x20bc06243338652 0x23441580df107a 0x20f44178bb103aa 0x2340ea882b01be) (w 0x1ca61968d98811b 0x1a94323836d1499 0x1cd624483f28e63 0x1dda3aec26d1591)) (q (w 0x946c24777864a 0xf3e01083ce8f9b 0x2916010802b0405 0x293630586090cd1) (w 0x2b260ce832905a9 0x2e9631c85ad0981 0x1e32565c6931595 0x22d25efc5330a56))) (q (q (w 0x187c2e74c5d8a9e 0x231619388c4990f 0x33fe34986df0ba5 0x35fe07081a11295) (w 0xbb46c1c3110cd1 0x363651282ec9b0b 0x3666428885d10b5 0x2342671cce310a1)) (q (w 0xc544aa4d9d97a6 0x94c33b8add135a 0x1a4c64385cb0326 0x8cc35f8ab70c3e) (w 0x367e0bc831c92ab 0x2d4a53ec03914f9 0x10bc30d4da38c72 0x16b41864da98dba))))))) (q (q (q (q (q (q (w 0x74c2f3430d8d4a 0x1cce3bc87329b57 0x172a6d8c67d0b95 0xc344614db38cee) (w 0x40458b4db79196 0x21441868852962f 0x36ee0168d3a9b73 0x72c0e9830d11a1)) (q (w 0x36fe0e983cc9b7b 0x18cc33289a70de5 0x37060e98dab0bca 0x370e69181cb0619) (w 0xd8a6e2c5ad0b95 0x8cc11e43638466 0x2636119898c847b 0x282a4fbc23313ed))) (q (q (w 0x8cc4e24a0b8466 0x28b61198a2c938b 0x2a4a515c2331455 0x8cc5534a938466) (w 0x24ae119892a954f 0x26d256bc23315ad 0x8cc57149b58466 0x46119801095c7)) (q (w 0x5a576c23315d9 0x8cc00d40178466 0x217e119885e8037 0x1e7a014c2330051) (w 0x8cc3c9479f8466 0x209e11988268f27 0x2962189c2330625 0x8cc5234a598466)))) (q (q (q (w 0x2fb61198bec948f 0x2bd25c7c233171d 0x8cc5b34af58466 0xce6119833896cf) (w 0x2c025c5c2331715 0x8cc5ec4b018466 0x28e11980a297b3 0x31fa60dc2331835)) (q (w 0x8cc4a34c7f8466 0x2d8e1198b62928f 0x2212649c2331925 0x8cc50b48858466) (w 0x536119814c942f 0x214a119c2bf1b09 0x235a1d6c845075a 0x5fc6724d85961e))) (q (q (w 0x371e18688b699cb 0x1f625bcc6bb16f1 0xd743a34dc98022 0x354c1bf832d1b97) (w 0x11341984d538c6a 0x2da63818b689b9b 0x1b5a6e7c347071d 0x18e44294dd18cc2)) (q (w 0x313e0be8c4e9ba7 0x446eac01b0f9d 0x11c623e84711926 0x4400d80170fa9) (w 0x7560f481d488fb 0x35c1d58d89081d 0x2f0c25a84b31712 0x5dc59c4c938926))))) (q (q (q (q (w 0x375e3208a2a9673 0x1b640d58b950b85 0xafc1af8dcd043a 0x1db43b086610cca) (w 0x103c65a82f30e5e 0xeac6b280510f1a 0x3742598c930df6 0x157405080ff0ef6)) (q (w 0xb2c0ea84930abe 0xbd41b48dce8edb 0x376645f8dcf82f2 0x2c0c3a382e50eb9) (w 0x1d5c6e686db0c32 0x19a437c8239057e 0x3fc05085a90792 0x5a41ac899085cb))) (q (q (w 0x298c028811705e6 0xbd46ec82e51a76 0x2f0c07f80a10596 0x124c25a80d70df6) (w 0x104469889368eaf 0x16c43ab886502f2 0x113c68e85030a1e 0x28425986fb0756)) (q (w 0x2342ad84930eda 0xf240ec85e68eaf 0x34c51782d88ebb 0x335c449877a8edb) (w 0xafc6e686d89323 0x1d8465a86610cca 0x29742078c931aca 0x3fc06f885b17ba)))) (q (q (q (w 0x157c24980a11322 0x374a3b0c7570aba 0xda428786f305ca 0xeac227885b1a3a) (w 0x12cc37d80df01ae 0x124c0508bc3096a 0xb963b087570ab6 0xb943b0c9e31089)) (q (w 0x32d2172c4930eae 0x375c1c647578572 0xe541a2836293c7 0xd8c1c74a2f8726) (w 0x28bc14a82a11456 0x6e434d8bf4945f 0x28be0bb8a2e97eb 0x10141d48bf5102e))) (q (q (w 0x34c04682f50926 0x2fd409a88c897eb 0xb944c8808d01a6 0x34c09a88b49323) (w 0x2644172808d1b9e 0x2a4a09ac493096a 0xabc3798b610c82 0x37c3ff899186d2)) (q (w 0xd8a5fac08d0ab6 0x4d45fa4cd78c46 0x2fd600b8dc8826b 0x4d425a4dcd8036) (w 0x27d440b41358926 0x20124fac1970326 0xc8436d4805836a 0x1a1430a8adf05c2)))))) (q (q (q (q (q (w 0x6e42e885cf0cee 0x2d4417046db8d36 0x12cc1d486da95bf 0x21c42ad80d301fe) (w 0x124c3b081d5105a 0x12d4172813510ce 0xd2420041358926 0x36ec1d68cb50d2e)) (q (w 0x3fc25984d91926 0x35c06980a10926 0xbd464983ac85cb 0x12d406f808d05ca) (w 0x4d4249855f0aba 0x2c5417142e58ab6 0x1ffc60d42e38d2e 0xb8e069817705c6))) (q (q (w 0xb8a08fc11f109d 0x2342ad811f05ea 0x4d417288ff01be 0xbd44fa8c1a823f) (w 0x156c06980df19c6 0x124c25a86bf011a 0x256a08fc135023e 0x1a5c1a48aff1602)) (q (w 0x4400d87b885c7 0xf141d48db485cb 0xeb624984b30df6 0x5b43f2807b07f1) (w 0xea41e283ad022e 0x140407f84b30df6 0x1aac26784ab0b0e 0xeb624981d5105a)))) (q (q (q (w 0x1d841d6898b10c9 0x4d408f86bf0926 0x4d65be8ae2823f 0x26d41d6c36d1881) (w 0x1b6e1b6823c8803 0x1bda3b0c66b1289 0x251634082c312ae 0xdfc50181031721)) (q (w 0x1d1a4abc35d162e 0x173a4adcbe1184a 0x1b6430a86610ede 0x255e4ab895a93eb) (w 0x23d24adc32b0db9 0x2c0665286dd06e6 0x45c383804909b1 0x124c0b780d71772))) (q (q (w 0x2e242ae855f081e 0x2d4624984b3005a 0x124c259842f1601 0x2e2633082ce9603) (w 0x12cc5a884270a19 0x47c5a8c8ff0926 0x324e0508d1c9837 0x298c03f8da11a75)) (q (w 0x124c26c8d3717c2 0x19423883f680ff 0xf1407f83a9022e 0x1ec1fb4ce38df6) (w 0x1bec1e283a908e2 0x22fc671816b0ff6 0xe7a238c4930966 0xd742d985dd0e92))))) (q (q (q (q (w 0x2f458b8d230cd2 0x1ec43d98956873f 0xb407f85611602 0x124c259840307fe) (w 0x1ec622786fa8b67 0x2c0c69d49578926 0x45c1b982f300a2 0x3fc26c839f00fe)) (q (w 0x143c5c680e31a6e 0x28460d89571a3a 0x23fc24984b3005a 0x47c2d9811f17c2) (w 0x1fe47f80a11836 0x47c649850308e1 0x210c37d844f1836 0xe7e249807f03aa))) (q (q (w 0x16b446883c91a35 0x23240dc869b0ba2 0x1bec1cf84030756 0xb403f884301ae) (w 0x124c47f84b30752 0xe7e0508c1b03aa 0x11c600880171ba9 0x16ce19183290e8d)) (q (w 0x1fc4abc0df10b5 0x1fe249839f096a 0x1b621cfc0df109d 0x2c0e2df8b019712) (w 0x220e48a888319d5 0x32d41fc82b7041d 0x118a5c6c3c51a76 0x16a433482b7041e)))) (q (q (q (w 0x12ac2808355171a 0x1a5c3558493099e 0x143c4c583c5011a 0x1afc37d844f1a3a) (w 0x34c5e180a100fe 0xeac1d484b501ae 0x47c5a884930966 0x83e0bc85a0811b)) (q (w 0x156c4b9895518b9 0x12cc1d48b5100fe 0x2360468493023e 0x25ce0cb819305bd) (w 0x367a5c6c36d0de5 0xe7c2a78c1b8ab6 0x47c04684b516a2 0x34b203fc07f0926))) (q (q (w 0x1bca046c6a506da 0x298c3a2411f8c66 0x3fc5a8c0dd022e 0x162c29785050142) (w 0x324e03f855f0a5a 0x249a671c0a10ef5 0x324c67144018802 0x124c3d88d1c9927)) (q (w 0x1fc29980a10a0a 0x306e2928c1a8f63 0x1ec603f87b1117e 0x1ec435f8b5500fd) (w 0xac410c47b19926 0x14bc2998d1c99c7 0x2944227807f0a0a 0x14b45a8877a9a3b))))))))) (q (q (q (q (q (q (q (q (w 0x113c07f85050b16 0x5e4427477b94a2 0x1fc4238d1d0ef6 0x34743bd884f063a) (w 0x211c03f85250ab6 0x19c08b477b8f62 0xa64152823c8f63 0x2ec268ec21516a3)) (q (w 0x21ec1cf80c5818a 0x306c3bd82cb1926 0x1cb40d6407f80fe 0xfd603283f4873f) (w 0x331a3bdc16d0fc9 0x150c49b407f80fe 0x15f42c289369763 0x2d4432086569837))) (q (q (w 0x1b8c21a8341136a 0x1a5c35f86250dc2 0x52c14b89c49927 0x34b62408087016a) (w 0x35f65e98d7d199d 0x36865ac83c307c1 0x367a1bec28906f9 0x1d41fb4d9f8aee)) (q (w 0x259e13f89669b6b 0x36ee2be85851a99 0x35626e7c5770801 0x15dc55d4d598652) (w 0xb9600b82e49ba7 0x2c5c6eac26903b5 0x2840624dd79a46 0x6444a3821a9bb3)))) (q (q (q (w 0x1b0c11e41918372 0x24364868652928f 0x376e06b80dd0e0d 0xb3a6eec2410701) (w 0x1a4c6d84ddf8492 0x353a6d8cbd50c3e 0x9ce4e28ce104e6 0x1002670caf50721)) (q (w 0x23fc292855b103e 0x230c34d8c4c9bc3 0x16d606984b10b6a 0x45453180251a35) (w 0xc8429785b5096e 0x103430286d70daa 0x215452880ff110e 0xb0415b81d5107a))) (q (q (w 0x1824249860b0cd2 0x101c461440d80fe 0x622203c19b0372 0x235c6f0869701a6) (w 0x182c33482b7081a 0x215420386090926 0x331c03f81d5107a 0x182c2498c5883ab)) (q (w 0x1fe0ea807f0c12 0x29320eac2951525 0x2a8442c42958572 0x1abc429440780fe) (w 0x16d61258b68881b 0x254a443cb151005 0x6d43164c4d847e 0x42602981088c5b))))) (q (q (q (q (w 0x33c5a88cfb0431 0x316641281e90246 0x1104045807b19c5 0x22e62c8141028a) (w 0x17c262cc16b022d 0x14f44184ce38c7a 0x85c0728cfa9bc3 0x378e47081e905b2)) (q (w 0xc7469884111bc1 0x8f44ef8afc9bcb 0x234323893095fb 0x3792498c1df0d4a) (w 0x16c46f3c1790aee 0x118a6f4c07f0d96 0x25fc67d80610752 0x378c06980e503ce))) (q (q (w 0x7a426784ab05b2 0x2984622446391c2 0x29265248b34988b 0x12ac62281b714c2) (w 0x209451685b10926 0x33ea6f1c16f00fe 0xa9416c821b018e 0x22a6f5c1e90362)) (q (w 0x824063827d029e 0xa646228a4919f6 0x37ac57e836d0c82 0x20940f484930956) (w 0x238407a85b100fe 0x12ac280816f1bc6 0x3d403f88bd099e 0x53e517886e8117)))) (q (q (q (w 0x22e03f88250116 0xb6423189891659 0x209457e81b1054a 0x32e416e446391c2) (w 0x262616280e50242 0x118c14c81dd0431 0x23844c4889119f6 0x12ac28080ff1bc6)) (q (w 0x1fc45e84cf03d2 0x20946f4814f0116 0x278c379408b80fe 0x15d4061414f855e) (w 0x243c585831d0d82 0x30e0bc88db06aa 0x1b7c14c86430cad 0x153c06141dd936a))) (q (q (w 0x30e03f88db117a 0x1bca231c57d1061 0x156c1d649898afa 0x2d542c9835515fa) (w 0x1afc0b7882506a6 0x1fc46d80c313c7 0x236c171886e8187 0x22e03f808b0186)) (q (w 0x84c13c827518e5 0x30e4128a2d0532 0x86c10980551121 0xb644708b5101ca) (w 0x6e441280c31792 0x30e03f88bd118e 0xd4433d836d1289 0x156c16c82df145a)))))) (q (q (q (q (q (w 0x5bc25a859301a6 0x6e434d88250926 0x22c46380c30a5e 0xda40a740c380fe) (w 0x21bc41288e30ab6 0x30e07f807f0186 0x1fc46d8c7d118d 0x34ea045c08b0186)) (q (w 0x1d844b440c380a2 0x11cc6da414f86aa 0x145c0454a2f87aa 0x145e1e384da8117) (w 0x17520a7c0d3029d 0x153400d4a4982de 0x22c2034b2d8a7a 0x213c202885a880f))) (q (q (w 0x10160458493080e 0xeac2078d890819 0x157c06b80dd080a 0x5bc6118593152e) (w 0x1fc42c80a10926 0x216c203884f0a5e 0xda467744058116 0x7541c744078ab6)) (q (w 0x1ffc1b489f702ee 0x1014607885083ab 0x1fc42c81d5108a 0x1a2c4bb41d58116) (w 0x1fc42c81d5080b 0x1b2c6f3408b8116 0x75603f82f9117a 0x243c46d86bf1615)))) (q (q (q (w 0x1fc17c88bd03aa 0x27ec5c741d58116 0x6ac57288250c2a 0x24c45168afd047e) (w 0x103c3978d89119e 0x231c41280a11ab6 0x2a5c06e80d71846 0x14bc2c9855f0ab6)) (q (w 0xbd4437816f0926 0x22c17c81e900fe 0x1fc4638bdd03aa 0x236a206c08b05f2) (w 0x21bc0ea840d13c6 0x1fc04582f905ea 0x9fc67b821483ab 0x7a41bd837902d6))) (q (q (w 0x22f42928d9e881b 0x1032487c07f05f2 0xbbc0e582b71ad6 0x29d40dc869b05e6) (w 0xbd443780ff0926 0x18fc418440d85f2 0x34c4379853d1263 0x5e41ac855b063a)) (q (w 0x1034471807f117a 0x1fc17c80ff121e 0x10bc3428ade881b 0x12cc1d48ae10ba2) (w 0x164c06980dd0abe 0x5bc2978c23152e 0x21bc0508493081a 0x16c403f82f905ea))))) (q (q (q (q (w 0x236a206c1b90d36 0x1bda487c07f18fa 0x103448749e38c92 0x75604582f903aa) (w 0x213c27f84891825 0x7542ad807f10b2 0x19b42f5440d98ca 0x10341ac869f152a)) (q (w 0x754427807f10b2 0x243e27f86fe881b 0x216c35f8b250dc9 0x5bc292852f129a) (w 0x216417d8845081a 0x29d60ea807f0116 0x103c6c489ab10a5 0x156c03f88591b36))) (q (q (w 0x35c2c9855d0abe 0x124c0b78a9701ba 0x290e5218ae295bf 0x214425983a9100a) (w 0x1a7c3ff80a115be 0x124c53a85930ab6 0x216417d884502de 0x10340ea807f0116)) (q (w 0x271431385aa95bf 0xdb4571836d0ffe 0x156c56f885b183a 0x5bc3ff8a750b26) (w 0xbec422840d0d3e 0x75403f88590116 0x2b7e64089c494eb 0x253442d86bf0dca)))) (q (q (q (w 0x1a7c3ff85250a5e 0x1d1c3ae82389617 0x1bcc429823f0c66 0x35c06e89ab15ba) (w 0x156c60e885b152e 0xd6c1ae8b0b0b26 0x5bc34f8a7506b2 0x1ffc17d8845081a)) (q (w 0x28404581d510b2 0x3782045c07f0926 0xa6455f41d58a9a 0xed42e7440d8c82) (w 0x15cc418475d8c42 0x16142314a758ad2 0x2c2e313836288c7 0x2a4c1a586411415))) (q (q (w 0x14f45968bf4964b 0x2b7e34f8ade9793 0x27145a886411219 0x243636587ff0686) (w 0x135258dc3a91635 0x26125fac3f9078a 0x19dc2e84c0f805e 0x113c0614c138cd6)) (q (w 0x124c26c88e305e2 0x30760e582f08187 0x3116299852b12a5 0x2dba25bc5b7096d) (w 0x357417885b784d2 0x26fe4df861a9973 0x23a2677c36b1419 0x156c4714cfb8642))))))) (q (q (q (q (q (q (w 0x11fc32d4d6b81fe 0x309e27f8c269b37 0xf141fb4db58aee 0xdcc6ae4de180ca) (w 0x378e07f88e911be 0x379e0c981950425 0xc846f4c3591401 0xae407f88e905de)) (q (w 0xae40cd8a3c9bd7 0x9a41238b6e9bdb 0xf1c6a84def85e2 0x5e46da4df18792) (w 0x37ce0ec8d429b6b 0x6b26fac0970165 0x37de16882d30652 0x350a11bc2370359))) (q (q (w 0x8f26fcc35b06ba 0x155c6964dfb8c4e 0x18e46a784629a5b 0x372a6fec6bf1576) (w 0x2d441fd4dcb86b6 0x11726ffc343138a 0x187c6ff800716a2 0x20c4139896c9c03)) (q (w 0x2094699831d0ad6 0x8aa139c1790a9e 0x156c4c8422b848e 0xf82701c825063b) (w 0x27143724e0580f6 0x2ec62ab8bb09c0f 0x1752704c1931471 0x382e66388ff0b16)))) (q (q (q (w 0x215c3784e0d81be 0x1afc34f88e30ab6 0x361e0818d869c1f 0x170a01cc0390281) (w 0x246a708c5a90346 0x11945754e13869e 0x1b9270ac6bf0dde 0x211270bc49316ba)) (q (w 0x5b428d496592ca 0x28460b68a108a37 0x383a70cc1a31435 0x101c4714e0f81fe) (w 0x297a70dc0ff0d7e 0x25f43ed4e1d81fe 0x383c4b2497d85aa 0x18ec2fa49659c36))) (q (q (w 0x387e16582fc9c37 0x27da65bc07b196d 0x2a844274e218ffe 0x389612981c49c47) (w 0x389e6678b0b1279 0x2bd2714c63b0cb1 0x17d2715c391155e 0x2c2c3294e2d84de)) (q (w 0x2c2e5ec8639199e 0x38be1de81c30ba1 0x2212718c05d0be5 0x1b0457a83b508ba) (w 0x22d222ec5cd0b96 0x28e2719c8370bfe 0x17fc40b8a398d26 0x38d60c981990ffa))))) (q (q (q (q (w 0x2adc003867d08b9 0x333222ec61f0d26 0x2bd44af4ccd8c8e 0x187c55b833d15ae) (w 0xcf635f881b19ea 0x257e42885ff1055 0x20e219ec33d1075 0x273271bc7fd08ba)) (q (w 0x253c55b85250cfa 0x1f6a4e6c6930c3e 0xc02591c4b51646 0x38ee0f48e398596) (w 0x38f60bb8857071d 0x3332701ce03198d 0x2b5e56b834d06c6 0x7a442c83011c79))) (q (q (w 0x8843fc4ccd92ca 0x38760e98e1c9c7b 0xe44128829d15f9 0x24f4412836902ee) (w 0x9464b28ccd0d2e 0x25941288e031081 0x7a471a4251869e 0x7a4585833c999b)) (q (w 0x333603f8ccd0bfa 0xcf2701c36319c1 0x1ff471b8b0b0bf2 0x252c2de897e867b) (w 0xc046f545bd80fe 0x25941288ccd1056 0x37ac18e8cc69bd7 0x286c6f78d5c863b)))) (q (q (q (w 0x1ffc15c80ff11d2 0xb8a18ec31d103e 0xc7403f833d05ea 0x36c2128c251199a) (w 0x124c4bf83a916ba 0x9461a7825085c7 0x386a18ec0df0b79 0xc74422433d87a6)) (q (w 0x3336128896510de 0x37c66682e310cd 0x338a171c251108a 0x285e352823d142e) (w 0x82c0ef82050ed9 0x11cc31d833d0cb2 0x816686896d126e 0x196a105c4731c51))) (q (q (w 0x82c49b847f0c4a 0x200c36086c316a2 0x1a5c1028e168edb 0x20b42fc88690eda) (w 0x21bc03f82e30bfe 0xb8c1aa825112ca 0x18f42398650840b 0x1c360823d126e)) (q (w 0x1e30f8803156e 0x194432983e31c59 0xed400389b50c7a 0x21a42d68cc90b96) (w 0x187c34b88030bfa 0x2f2c1f68d1c800f 0xd0414c86530cb6 0x173433e8ab7136a)))))) (q (q (q (q (q (w 0x1c41681b9190e 0x200c10288670c3e 0x2594128886f00fe 0x3012003c2e30d2e) (w 0xdc32d420585fa 0x1c1b7820484a3 0xdac11e42059bfa 0x1db614f8a8685c7)) (q (w 0x19c433681290a45 0x259613786528253 0x816102868b1bf9 0x1012543c5fb1c21) (w 0x14944ed4bcb85fa 0x2dae2fd8b6a980b 0x1942591c0df1645 0x9e44b246438c86))) (q (q (w 0x2656190899492cb 0x2f2e003836f1795 0x2c8e2fd84931645 0x2c8a664c5271729) (w 0x231c10288cf132a 0x216406f8bcb10b2 0x93432d42059796 0x305c12985cc932b)) (q (w 0x1a4c33a8677156e 0x2df44e24b238c3e 0x187c34986bf127a 0x2c8c17e8c0c9797) (w 0x2c8e102800706de 0x205460b89950b99 0x1b9c37185430cfa 0x17324cac61f0d26)))) (q (q (q (w 0x20c2666cc17049a 0x155c2a188150c86 0x271460b867d17aa 0x187c349899506ae) (w 0x8165918205104a 0x1a321c6251a0d 0x2c8e415899598c2 0x1c1b782fd1541)) (q (w 0x305c5918836982f 0x1b6a102c2051082 0x11ac2ca46db86d6 0x1bc0b581189647) (w 0x18ac2ab86e0982f 0x341e2be82e48c57 0x45a54ac3591529 0x15f423e4deb80d2))) (q (q (w 0x8f431786e69bdf 0x674167462f938a 0x38463458cc29bfb 0x347a548c4f31521) (w 0x17ec4e34d1f8af2 0x2a162c28a84938f 0x23326cac17d1b29 0x1a342f548cd82f2)) (q (w 0x38260cc8e088bd7 0x18aa70bc69b1c5d 0xe74573462b8d26 0x1e7e2c1879e95cf) (w 0x35a2600c2451801 0xe6c69d4d698bfa 0x19361cd864c9a77 0x2bf20c8c2f50321))))) (q (q (q (q (w 0x1a7458e4afd945a 0x2b861cc8ae0963b 0x25126b2c39b1ac9 0xe6c6f849458cf6) (w 0x343e0eb8d0e9be3 0x24a4e7c5fb139d 0x146eb409386d2 0x34b603d8d2c800b)) (q (w 0x34826c5c3071b15 0x30b40614d2195ce 0x346e1cd8d1a8187 0x375e34b835512b1) (w 0x1932704c6931c11 0x65c4a2464d8092 0x24361aa890c928b 0x25a2592c34f1649))) (q (q (w 0x156c6324e1b8d42 0x1afc6678abb06b2 0x38b652480069c53 0x81435f8b5511fd) (w 0x38de1b588269c5f 0x38fe35f881706da 0x2212651c61f1945 0x383c4274885876a)) (q (w 0x1a2c4874e0f9c5a 0x1b0c6fd4e0f9c1e 0x38b64e286e50dce 0x25e433a8b550969) (w 0x2d567178e0f0926 0x28e2707c3d507ed 0x265445e4e2f8372 0x2d54139499596aa)))) (q (q (q (w 0x9ce5aa8859132a 0x1ba24cac3ad1c59 0x2540b14e418cfa 0x20945ae84009c87) (w 0x9cc2498cc70ab6 0x38dc667427396aa 0xb4a5aac6bf0e62 0x29841fb4b5d8342)) (q (w 0x31660378c5894c3 0x2b8a722c06507ed 0x26b431f86410846 0x16142114e478d3e) (w 0x1a7c6408e4715fa 0x8145688d0d06a6 0x1a5c1a0823095a3 0x24f412b82d88463))) (q (q (w 0x1a5c4b989b5047a 0x22541188e1506da 0x34340e383031062 0xd545cc835312da) (w 0x34c102800706de 0x81463e8ad104e6 0x2bf42318b8c840b 0x1df431f8231904a)) (q (w 0x16141b689e285b3 0x4d42c28dcc8683 0x16ac70885430c4e 0x37c3ff8adf1c5a) (w 0x1afc139868b16fa 0x123465b45ab8d3e 0x1ec6968da08efb 0x1bfa44ac48d02ea)))))))) (q (q (q (q (q (q (q (w 0x6c6e449738d16 0x53a42fc56910be 0x8142d5827305f2 0x216406f8272829f) (w 0x324c16c4273829e 0x20941aa892706a6 0x53e139814f040a 0x33d441c85f91075)) (q (w 0x20dc2fe88b6840b 0x187c349899a84e7 0x12d4085859285b3 0x9d43378c7f0a4a) (w 0x13541e28bd30982 0x333c71a849309ae 0x1afc55d855b0c72 0x16ae0a7807f040a))) (q (q (w 0x15a436685ff05c9 0x353c2d58e33044a 0x1afc31c8abb0d4a 0x16ae0a7807f040a) (w 0x187c3498ccd10f1 0x338a493c5ab0b5a 0x14944b28bd50cea 0xea44e684b3136a)) (q (w 0x187c34985ad0b96 0x1fc71a8493124e 0x25962d58927829e 0x2e402784271a25) (w 0x156c26b84d50b22 0x12cc01683a912aa 0x9cc42e8525096a 0x53c03f849312ca)))) (q (q (q (w 0xb624b2c5ab0b62 0xb9216cc3a906aa 0x152c31f847d0bfa 0x122442e86510a76) (w 0x53c03f89270c3e 0x285a2d5c9650b56 0x15f4493cb51135e 0x18e455d836b0982)) (q (w 0x17c24b2c6bf199e 0x18e43528965032a 0x189c43c49658b56 0x32041b58b51047a) (w 0x66433b85ab199e 0x17e4429487992ca 0xac444a496590a2 0x9841bf817119f2))) (q (q (w 0x8e46e589c31a7e 0x34c06c80e11ab2 0x22dc2de87570572 0x133c2fc881b1196) (w 0x16ac0f484930956 0x1c03f8965185e 0x318445a45bd829e 0x1fc43c89650b7a)) (q (w 0x22da2dec14f000e 0xc740a748959286 0x122462e820e863b 0x16f42c38577063a) (w 0x53c03f887912ca 0x12cc292885c863b 0x26e22dec31d0926 0x66c49e89438642))))) (q (q (q (q (w 0x1a4c2de83a9190e 0x28e22dec31d0c3e 0x19dc5e5476f8ede 0x24f415c83210ede) (w 0x1dbe704861f0d26 0xe0413f89fb0cb5 0x16f4486893c9337 0xc7430f86930b62)) (q (w 0x298c69d431d8b56 0x1bec08b85bd8abe 0x3740b78cc701fe 0x344a486c49301ae) (w 0x12448684270bf2 0x3fc37d81170b2e 0xb403f80d702de 0x243624984b50966))) (q (q (w 0x1fc43c889505ce 0x1e18e814f000e 0x28e4643867d05b1 0x16ac24980070372) (w 0x17e440d4007863a 0x18e456042d9902e 0xc72173c1950332 0xe9a003c00718ee)) (q (w 0xc7600b801b0022 0x6322d5c1a312f9 0x63619982d50352 0xcce29f855105c9) (w 0x131243cc55518cd 0x15543df493d8076 0x25f600c800f002a 0x5924e6c5ff0fb5)))) (q (q (q (w 0x152c5a249e3812e 0x9c411e4a178a76 0x29960dd8a649583 0x1712129c2530479) (w 0xa1449f4ad1804a 0x126c526870495bf 0xc1c0ed8d3f0e6e 0x9a40118a63048e)) (q (w 0x35741788d11132e 0x3fc05082b91296 0x2e6607387d8971b 0x22424dbc0e7136d) (w 0x377416a4bcb81ce 0x2b5c7134c5d8652 0x319e03d8df495af 0x40c178805109b5))) (q (q (w 0x1a542aa8e0698ef 0x32de0bc8cda9927 0x108c00b801b0741 0xdea1dfc3c1077e) (w 0x124426b43c182de 0x343607e8dea999b 0x324a696c4230745 0x34fa6d0c6bf0e62)) (q (w 0x16f426c4dc994c6 0x9a469f45bd89ae 0x352a3abc7571bbb 0x15446e64deb8b0a) (w 0x31fc2be85851beb 0x1ffc6678abb16fa 0x37d2703c6a50d7e 0x126426b4df58a7e)))))) (q (q (q (q (q (w 0x346624d8d189c23 0x2d5a057c091015d 0x29ec30641038206 0x1b8445a86150346) (w 0x34c4454a7b97aa 0x222e34a85ab0fd2 0x68c3f489d905a9 0x1b0c3138e0293b3)) (q (w 0x301a5abc6e50dce 0xae43064e038d26 0xb5415e8bba9c2b 0x38d62fc88c29c4f) (w 0x30da490c0951241 0xeb46494e478572 0x1afc5ba8c1b1c93 0x2d5a725cb291006))) (q (q (w 0xd3c34a855502ee 0x39361f5865896af 0x31d2727c0ff1421 0x3946413893706d6) (w 0x39362658e4d098d 0x5361a683630299 0x66421184a10d11 0xbec606434d832e)) (q (w 0x352e31f8d4a981b 0xb226f5c63f1bd5 0x32e34484cb0196 0xb2635f836d18fd) (w 0x312634a85551891 0x2f546d886c1077d 0x66426f881a9b63 0x222c33f8a7a9ca7)))) (q (q (q (w 0xea43ee488b8d2a 0x19fc30a84cb0fbb 0x222c19086e50dce 0x222e34a85ab01a6) (w 0x2aea53dc67f0985 0x156c2104e558ad2 0x16141d64e578de6 0x2b540b488f09cb3)) (q (w 0x23c62a384f919b6 0xfbc13c83bb0391 0x8b426384cb1c9a 0x2b561b48c748393) (w 0xa6464086790391 0x204c16880d31c5a 0x1a5435f86e50642 0x7264ba884f0572))) (q (q (w 0x18b45a883fb0479 0xfee30f867d0d86 0x18b67048bd51b62 0x19e42488cbd15d5) (w 0x265c1ac80d30996 0x2bae07f86951aba 0x2cac5408359023d 0x13e443e411f81fe)) (q (w 0x30f433e82d6997b 0x187c5ea8911129e 0x244621183a485af 0x3fc08f855b09b5) (w 0x26ce0e989b2823f 0x213a61ec09b08cd 0x39641714db192ea 0xd6466842e398ea))))) (q (q (q (q (w 0x16142be86cc9c9b 0x20ec5f9860c9cb7 0xb9c6d04bf38d2a 0x2fce35f8bf31b43) (w 0x2fcc4608e5b1575 0x2fce5ba86bf0572 0x10026f7c5851bdd 0x1b3429f8e5b8afa)) (q (w 0x214471fce3f18ea 0x20b43fe8b569cbb 0xc8434a8c109cbf 0x2112608c2b90c1a) (w 0x304672f8c111652 0x24a44018c1b0801 0xeb4728492996ea 0x1afc494853f1836))) (q (q (w 0x3044594880316ea 0x219c40b8b569253 0xea457549299252 0x1b9430a83210b82) (w 0x17e42d4855511fa 0x23f634a86bf17e6 0x1afc63a8e591c6d 0xb941998e5a95d7)) (q (w 0x1ff44158b7515d6 0x2bec3cd86368667 0x18cc4c44aeb8f96 0x214c63a8afb1b9a) (w 0x1ffc5ba8e070592 0x155419989750d2a 0xf3c5d142c991fa 0x265c0e981030bfa)))) (q (q (q (w 0xe0414382b917e6 0x1a542aa86e50642 0xb2441c887f1186 0x2dd472e89290d7e) (w 0x24a4164816f102e 0x20dc4458db08593 0x155416488b51c66 0xcce66e86568593)) (q (w 0xb24445c55510b9 0x6c1d38cfe8593 0x14fc00b8011077e 0x18542e548fd8aa2) (w 0x1a5453d86e49253 0x29ee57f87fe9313 0xb2257fc1d31aa9 0x2d6c3dc4b578b0e))) (q (q (w 0x1fa25f9c17516b2 0x1fa60d1860d1c4e 0x299a608c06d1771 0x11d41724cdd80da) (w 0x134c53044758902 0x11244f844d3878a 0x33fe0808d7694c3 0x2adc29283211335)) (q (w 0x266e30f86bf10ba 0x35de06d80d50e0d 0x164c26b84990a6d 0x13446c045378b2a) (w 0x157435e86371502 0x1f2c3d285370abe 0x34fc37e86f90472 0x3541ae835b14c6))))))) (q (q (q (q (q (q (w 0x357408b82f101b6 0x1c36580ff1876 0xae40508b5703d2 0x1346725816f1c96) (w 0x28429bcd191779 0x1ffc64946bd8042 0x156c35f83ad12ea 0x30ec08b8a630d7a)) (q (w 0x1c72584d101fe 0x1cf2268ce4b02de 0x1cf61e686bd8f0a 0xfda3d2c44d1a71) (w 0x1246af4c938772 0x44c26b84db0042 0x2b4226ec4dd022e 0xe02568ca670352))) (q (q (w 0xae468c8c771ada 0x164c292891b0642 0x172a6afc5f90142 0x3922219c4370866) (w 0x357c4cd855b102e 0x392c5ab81e90d2a 0x10de35f84d10bf2 0x1b2c21b85551b31)) (q (w 0x45a21bc4d10bf2 0x3541ae82f11b92 0xae45c688f901b6 0x10dc050885301fe) (w 0x2d5c0f48e4b1c52 0x2dd440b8e3e886f 0x18fc22d89ac9abf 0x2adc47e867703ba)))) (q (q (q (w 0x6e47178e0910ba 0x17e45ab8d5f0d7e 0x1bea0eec43709a2 0x2ef424d80050e7a) (w 0x13740108a630abe 0x1c07f8113022e 0x7741658b5703d2 0x136a0eec4370142)) (q (w 0x219a21bc9ed0bb2 0x2ca426ec8690bf2 0x123470244d189a2 0xee443c87e50562) (w 0x133c268861f02da 0x38a40ee816916ae 0x1cf62468b6689a3 0x7760ee816f09a1))) (q (q (w 0x13462c984290e45 0x1a5469e89a10dd1 0x26cc42746e98cfa 0x22e445b8837116a) (w 0x156c66688f08e47 0x23c607f85471a2a 0x25d410281dd0e46 0x1b8433f8c1e8e47)) (q (w 0x151c39186950c3e 0x5fc41642c98592 0x23f62508a368e47 0x7260ee85550391) (w 0x776239847f0021 0x72616488f10391 0x722164c1831539 0x113459741c99116))))) (q (q (q (q (w 0x72671481c891e3 0x45a4d0c7030e95 0x13cc27049b382de 0x19f42854a9d8ade) (w 0x328437f4b579576 0x127c27684e09943 0x29e60b88a78999b 0x17f42f04d5f8642)) (q (w 0x2b626b6c6090c0e 0x19c42704ad98c76 0x26964d284b49b33 0xbc25c1c1cd1705) (w 0x36c5c18db195de 0x78a6e4c2b901aa 0x38162f885ef00c2 0x381e33a867b155d))) (q (q (w 0x34d2492c53b1249 0x6643444e278d4e 0x1c4264e2f832e 0x53c4a84e339096) (w 0x1c3df414f9162 0x544088e378392 0x138271fc019001e 0x15b443e4e4987a2)) (q (w 0x15b42798e4890fb 0x392e2798aa89c93 0x441d080a30e69 0x394627980170036) (w 0x20d445885ff1151 0x12740038b449cb3 0x39762418dcc9cb7 0x3662492c5671249)))) (q (q (q (w 0x1a9c54e4d998cd6 0x392c5098904953b 0x23f62a088fc9427 0x191632283dd0981) (w 0x392e08b80210225 0x29a60ec83c914d1 0x103a2d7c2870b5d 0x1d24632855f15d2)) (q (w 0xdfc1968325050a 0x1d0a72fcc2306f6 0x2eda730cc2517c2 0x2f0c0898119008a) (w 0x2e94030830c9cc7 0x1aa41e98ad89ccb 0x37f61978dfc95b3 0x103a733c24703f9))) (q (q (w 0x945734e698a52 0x46425c84b5008a 0x1242f24e6b8226 0x1d563aa8117008e) (w 0x25825d6c2851759 0xdfa4b0c69d01de 0x11c6a14b919722 0xbcc7258117057e)) (q (w 0x39b658c8b9105de 0x19ee33d868709c1 0x1efa737c3591989 0x1c96292852f0e4a) (w 0x173a738c07f10c5 0xb440cd8661123e 0x226248fc32b05aa 0x20d2739c0070392)))))) (q (q (q (q (w 0x6642f94e758006 0x204435483d7032a 0x39e62bc8dcc9cef 0x7247194e7b8afe) (w 0x14f42114e7d909a 0x379e1578de69cff 0x2b9c3bf82330e09 0x9140fe42338796)) (q (w 0x1c120cfc19f16d6 0xc43e582f1057e 0xc603f82330c6e 0xbb402480c10c21) (w 0x343c6bd8d6905e6 0x2a72060c03103a6 0x380a119c56f11e6 0x1a5471746118c3e))) (q (q (w 0x153473f4b6b893e 0x355e2188d569c07 0xd325b5c6bf16d5 0x1a9c5b5434d8d8a) (w 0x15e42bf842296d7 0x3a0635f8ab69cff 0x2b2e0cc81931595 0x12d2741c9c10845)) (q (w 0x3a1e06c8e85892e 0x3a260cc81931339 0x12d2551c5451545 0x1a5c53d4e8b9462) (w 0x31521a4c7ff0692 0x1ffa62ac193032e 0x10541a6474f8e9e 0x6243ff434d8836)))) (q (q (w 0x64c0cb80d301be 0x106e5d585e08313 0x37c0c486970ffd 0x2cc62948b308313) (w 0x1d3a5d5cc550ffd 0x64c0cb83210656 0x25862a489608e9f 0x31562a285390845)) (q (w 0x8e2245c48b0d65 0x1322746c0d701ba 0x502264c4ed0d32 0x149419b4e8f810a) (w 0x249c26043378d3a 0x18e433e86c50d8e 0x4c19576 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051177),(2,1324114371378741267),(3,16979255381),(5,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,137454457438398),(20,1139516821214609553),(24,90553089785614150830110190067493230694302773936439300),(27,8744783630414852522182),(28,6936718953624573739141),(30,125359158239381),(63,66527433515093),(69,6235476935654773530676),(70,137454457438383),(71,68725181653069),(73,135254829965474),(80,67),(81,8043748802220791185540),(87,7674566190327542120583),(93,10404378035472652779547),(96,6076914987202569204533352016549035333196873089192327284834308),(97,30830818516475327010717700),(98,477429394961874964),(100,7969876198701979140116),(101,41543364945224170936768836971429052596),(113,68725584339004),(120,7859209291242790887558),(129,47832111587335),(132,117657878806665),(136,4612176961917619044372),(141,76473634987712128990462130),(142,9113790571682373214356),(143,57181517570118),(147,1126021967399051411),(148,1103503969262198971),(151,125908511531215),(153,15101255815),(154,1126035161672417442),(164,1004423675800354956),(166,1139545958608511138),(167,1139547061610004600),(195,8302025743848535761041),(196,139099160354837),(197,2751725575),(198,2150185501824687082370019671310342),(199,1108012515215138985),(200,8449478080004202184840),(207,3837386693621563334694),(210,3837377684775725506565),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(222,995413179688255574),(226,810742502202318980),(227,1026915284316102788),(228,139102516093015),(231,2150190453584401461496005454520324),(234,1117016417478754424),(237,10847144907794660253702),(238,14631444613),(241,95668787273862),(242,126455112851590),(243,126455515504774),(245,292768064666509353),(258,1035953269896061033),(261,15503843504),(263,123709958095056),(272,12953550993),(273,9150521906049252991096),(274,139104731537615),(277,37480611406061045989883941),(280,9150657029433585926264),(281,130856984961222),(283,262473513614020486333089488900),(284,1823994134176776196),(285,262460819671553603842240454660),(286,102266259734690),(296,8412688191693260374192),(297,851282595832701090),(303,33539064479766),(306,108312969494662),(309,15089936610131060293671),(313,8486511172590022500448),(321,468429889805295621),(324,468430992873758767),(329,129757741613093),(330,7181320245),(341,129756332138641),(346,68726725238869),(356,1013431976714764433),(363,9335174031760036692136),(364,1035953269560516713),(369,13892944034),(370,981897982156013608),(371,1892515),(372,15973752895),(390,15504023718),(391,262474118076930293647676858374),(393,1108007567077245090),(398,124809201172684),(409,8781713125361339580448),(410,139104597016749),(411,959382182505652317),(412,869295895300292768),(414,15503843494),(416,137455463948463),(420,1139516820946182196),(422,1108019663450316963),(425,16980025517),(433,106115691282594),(446,257522661737749244834262409248),(453,869299194305118384),(459,80273342496835),(463,14315123785353289572356),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(470,1818799),(471,1459212463857246212),(472,1459221259950268420),(475,972891882479747205),(479,1031444175731146949),(480,53330676531260),(481,1026937276964839556),(485,1468220762757849094),(486,1468229558850871302),(487,468396903785209861),(496,569517103277352646072343863432),(506,972886384317177865),(509,9335183030711477412002),(512,1139532766280851618),(514,16980582584),(515,137455665160287),(517,468430990793490473),(518,15100928169),(519,15053020595190753755202),(520,138553767764175),(521,923326993851793540),(523,3910998008641085620268),(524,932334193106534532),(525,98531513050719486512644174),(526,136904567349432),(527,986377388634980484),(528,56631157776425),(529,119860593524899),(532,53332622811168),(537,1099004218328096973),(539,472934592031678486),(550,468429893160902701),(554,129756332302505),(555,15503966398),(558,1139536612759666850),(559,1035950524204638342),(560,8818579613909079687364),(561,136354408792184),(568,1135026966690889852),(570,981899629007347752),(574,1035947774888738918),(581,1013430876867133585),(590,981902380337037398),(603,3726688205987186515988),(606,125908847091925),(608,127008492560546),(610,990910679573102740),(612,69219305176161721517637780),(614,9261364524272049627284),(616,2515281263461055152098503842873376),(617,7674728292422779461664),(622,8486529200182671515712),(623,16711999714),(625,999917878962077846),(628,14497276039),(644,441403896880578610),(645,15503999191),(646,53332488618049),(648,68723839295520),(651,463922444504784918),(653,53329065574417),(655,1108005919353659542),(656,1013430876934693072),(667,232759024621578380412907995140),(711,68725651152941),(716,97313289150526),(725,76472675126447617643716628),(727,562985690569449504),(729,14905446628856040955950),(730,32947139582506186584784942),(731,3910998008641286930471),(734,252569087675446006927650267140),(739,15101255840),(743,129757741613220),(746,5838733332),(751,9003002018649833898131),(753,1135029164639748198),(756,1031445275242807444),(757,136905708314849),(758,15089914069593136472110),(762,130857387475110),(763,69823804902881143901438114),(769,9076770979996205637767),(774,454896551270432809),(775,68723839246372),(776,139103724937380),(777,1652879341253935148),(781,1639370194458083372),(782,563005484933161020),(789,139105000005837),(790,1139536614571810985),(791,9335043405927480148130),(792,1135037413527748780),(794,14905446628855839596585),(795,201218077605934),(801,76473782561653164801146900),(802,127008761372879),(806,3689691127350883926025),(829,999917878962077875),(855,16711999672),(857,1013430876867526816),(858,16711876792),(862,2679079),(870,1026940575633997924),(872,57181517570055),(877,12819202210),(883,139104060407996),(884,626468994877572400713564594212),(885,46733271195701),(889,15973728446),(890,127008492937366),(892,1751936540138848260),(893,5839142982),(894,1769950938648330244),(895,16712106200),(896,1121527164602957921),(897,1751958533056086060),(898,1769972931565568044),(899,1842008532686258180),(900,81919790981188),(901,19948751844240868136501252),(902,3252489),(903,3318025),(904,3350793),(905,27491079413798),(906,468400752277372945),(907,3285261),(908,1837520880809984078),(909,1108016365452378302),(910,127008492937384),(911,1117010919383163000),(912,122060287959175),(913,1013402285940146216),(914,4361203391989789400602839052197981),(915,3318043),(916,563017030409134125),(917,3350817),(919,3252517),(920,16980435119),(921,2662693),(922,123709555261636),(924,3252519),(925,3285287),(926,135255903453329),(927,14352044320389790793794),(928,14499618272979467206722),(929,1783483730447679532),(930,20605184100368234123130393486312914948),(931,1819512527466643500),(932,1842030525603495980),(935,9002970464309477908541),(936,3285297),(937,53332488609824),(938,36573843430036157654892551),(939,16949421718935311118204895954779389956),(940,50583642480708),(942,15369609380),(944,1112492474403037332),(945,3187007),(950,936844940499099784),(951,16980418613),(953,3219781),(954,3252549),(955,68726725025851),(956,3318085),(957,864770299802419233),(958,96218610139281),(960,3252551),(961,3285319),(962,3318087),(964,14942340130748496445506),(965,14757800630218742456338),(966,14610298737421724516418),(967,139104060448956),(968,1837536825943212090),(969,1108016363170308258),(970,468430992873914404),(971,563017029805285453),(973,56631627472937),(974,3318097),(975,139102650802338),(976,74357129229057803178737672),(977,106115624304785),(978,3837377684774383362065),(980,68916594074382001775902852),(982,3252585),(984,17593662578695),(985,3318111),(986,80273342496875),(988,756685010740740136),(989,1026900988382969956),(991,954843394345042004),(992,127007351906466),(993,8449559153044570308740),(994,2990417),(996,864771401797632064),(998,468412297619251205),(999,1134987379439861884),(1001,963850593599782998),(1002,1035908187637710950),(1003,1008886589873487968),(1004,810728206269186100),(1005,3984965149811403989012),(1006,7268503610982702424105),(1007,127008492937429),(1011,1071986467646464175),(1012,257522056647699677509469937670),(1019,50583374045252),(1024,1837515932202229766),(1026,125907236135081),(1028,7859069662060277170216),(1029,1040450275608494216),(1031,1013430876934635713),(1034,136354073288824),(1036,1695920),(1038,3837386691975785865248),(1040,2150098844208105591415721020260358),(1041,16712106197),(1043,9335178503470605254818),(1048,1117012568181407864),(1055,46733808074805),(1060,130857253478605),(1067,12818505781),(1070,16980418780),(1071,8302039249149591191604),(1078,2150190453584585937947240675246101),(1082,17282012711237326575327518455906025508),(1084,139104060350657),(1086,1013430876934693071),(1088,123709823844559),(1089,110621177075235400071102534),(1090,1031444175261311141),(1091,1098979476296196160),(1092,32038969451239472898433028),(1093,16980418773),(1094,9002979499002228670612),(1096,1116972980930379896),(1098,8486529217774857560160),(1104,103907406004244),(1111,722988418740655753939327975428),(1117,2150158270771006118239077111218180),(1122,68723436593188),(1126,123709488275664),(1130,1002768005627685544232784904196),(1132,14905203422929881440260),(1134,68725584339012),(1135,46732801212438),(1136,846777897163497605),(1137,51682885672982),(1138,563009333223923780),(1139,1103494072113733764),(1140,5704745013),(1141,972895731106570438),(1142,468430990793293846),(1143,563003286044123168),(1144,2515281265576933626857288125284398),(1145,15973728467),(1146,8254898198),(1147,51682885394454),(1148,4161183766),(1149,139104932954332),(1150,1794261),(1151,50583374045204),(1152,999917878962176150),(1153,846776246486589580),(1154,123709488226454),(1155,9002984002601855647877),(1156,118211795656837),(1157,126456656355462),(1158,4464548965584940474433),(1159,16712106209),(1160,65894242622850078675615876),(1161,1134995625105686592),(1162,495453140528439366),(1163,977380083239649332),(1164,977386680309416000),(1165,139104597278908),(1166,1116981226327769152),(1167,8449491560009778503700),(1168,855780697969049745),(1169,32040039506532928642973762),(1170,1139534415481471191),(1172,1099004218327990381),(1173,127008492585122),(1174,136905574113496),(1175,9003020033042101878880),(1176,1117024113858805880),(1177,1031443076219043987),(1178,1139544861513105604),(1179,981897982156210240),(1180,1040450275608510614),(1181,9003024536647971258573),(1182,8117540287062857785477),(1183,53330676531248),(1184,563003285440167968),(1185,12684009508),(1186,999903583029059756),(1187,1139548706112372898),(1188,990910679573176468),(1189,3557064724),(1190,136905640345652),(1191,139103590645948),(1192,139104663568468),(1193,262470492037476332793191841836),(1194,139103590662340),(1195,1135006070466060309),(1196,1098981675520925843),(1197,563009333223759925),(1198,968383332164452484),(1199,8412526037911579992116),(1200,123709488275637),(1201,1747442840008957956),(1202,8486529193585601749044),(1203,105015239254048),(1204,139104933036216),(1205,135255903985854),(1206,16980222140),(1207,1108004270019068039),(1208,118761551667347),(1209,16980582616),(1210,16980287669),(1211,16712106168),(1212,136905707921577),(1213,869295894495002760),(1214,139103053307988),(1215,47834460618772),(1216,139104194699472),(1217,9335065933273479381197),(1218,382843355748802580),(1219,123709555343520),(1220,9335043411976606220476),(1221,139104999973045),(1222,8302007725051375820960),(1223,1099005318040944804),(1224,122058744078498),(1225,869295894495019144),(1226,1139544861043294370),(1227,4026966036),(1228,118761551667348),(1229,1139536606316208160),(1230,125909249728676),(1231,74357940935341590908985522),(1232,1373656164356964396),(1233,68725651243059),(1234,414377898989232148),(1235,12818202662),(1236,13540387581146570522690),(1237,136904701624417),(1238,139104731644126),(1239,1071976571437711533),(1240,108864805675144),(1241,53330676203528),(1242,1139514621721690274),(1243,990909028627644563),(1244,4026966052),(1245,1130538762374013126),(1246,554002134774620196),(1247,32947139744644019507281964),(1248,16980336855),(1249,4161183782),(1250,139100905914530),(1251,463926291520200745),(1252,130300517498972),(1253,860256252667011104),(1254,4464598510126361813012),(1255,3800484171886811750438),(1256,90713266470932),(1257,97311141625888),(1258,563000536660975669),(1259,137455464202455),(1260,544758907138607916221928480809),(1261,53332622934081),(1262,7084360425570017443892),(1263,138000387637410),(1264,1099004218328064196),(1265,8191286718314249896081),(1266,563003286044188737),(1267,9002984003701568995476),(1268,15973613741),(1269,16711868629),(1270,51682885287958),(1271,562985691106377760),(1272,6308945990),(1273,563000534983155732),(1274,69218234859624297375694901),(1275,106115221553314),(1276,74356907868128918664118280),(1277,114905475416096),(1278,73752924623181822760534108),(1279,68725181521973),(1280,106115624304824),(1281,1787965337157812228),(1282,414377898519330836),(1283,1121526064957112516),(1284,53330676187144),(1285,1135037963283333292),(1286,999903583431557270),(1287,563009333223538710),(1288,53329065590801),(1289,123709488226324),(1290,563017029805252677),(1291,9335065932723455115348),(1292,50583239688245),(1293,5704687652),(1294,58035080926042198874169384),(1295,495453140528119846),(1296,1126035162746568767),(1297,563009333223923732),(1298,68726725247027),(1299,1108016365720813766),(1300,10804690952),(1301,869298644079460514),(1302,103915996954786),(1303,113812608196743),(1304,68725651431484),(1305,563003285440069692),(1306,1126021967399051474),(1307,14765744338),(1308,139103590695076),(1309,9002839869819446468756),(1310,46732801359908),(1311,1139531666433941652),(1312,105561505751093),(1313,135254829793442),(1314,468400752277233669),(1315,7859141737249454276770),(1316,53332152950804),(1317,13355376725),(1318,7181320242),(1319,563003285574426677),(1320,5839167558),(1321,135255903920318),(1322,122602056810528),(1323,963849490866184201),(1324,1108007566808883362),(1325,12818104342),(1326,47834460635158),(1327,3557081110),(1328,51682885640271),(1329,5838544903),(1330,1031448573777354885),(1331,29139205685253),(1332,6912925703),(1333,1031445275444158597),(1334,135255903944891),(1335,16712122581),(1336,990912327162527892),(1337,999887088206897294),(1338,1117016417612955768),(1339,563017030140862524),(1340,436884902009708561),(1341,1098981675520778292),(1342,98967322140813),(1343,15973589168),(1344,4058752127208035762198),(1345,2040021),(1346,113811198836890),(1347,486445391383273513),(1348,1013428126947508360),(1349,1121523316177813670),(1350,981897982155816976),(1351,74357239914028594649227462),(1352,127008694296791),(1353,106115557081250),(1354,137455464095807),(1355,563003285440184340),(1356,53332421550148),(1357,4161232934),(1358,123709488251078),(1359,123709555245192),(1360,16711950520),(1361,1013428677710028960),(1362,1139534415280054432),(1363,869298094524874912),(1364,1013428677844263072),(1365,1013428677374484640),(1366,9076870067985173766183),(1367,1126004373065261234),(1368,846777897163235461),(1369,990895284665188500),(1370,1121517267924459668),(1371,139105000005820),(1372,1022420481855627428),(1373,16779108574),(1374,1022418282630906004),(1375,15973753008),(1376,860289795288826018),(1377,127008962699430),(1378,563003286044188704),(1379,1031425481885761669),(1380,292763115857453076),(1381,139103590449315),(1382,468430992873930790),(1383,1071978770998018193),(1384,3837377684773577949189),(1385,123709555261576),(1386,1695937),(1387,1139544861647052962),(1388,127008962699471),(1389,1040455223477338247),(1390,1108007566875918498),(1391,436884902143975441),(1392,32040223973969267557703684),(1393,1108007565802176674),(1394,4612172464368527310884),(1395,32039670540121858879045636),(1396,563003284902903825),(1397,1765467685556437033),(1398,869296994543485073),(1399,218257487486980),(1400,9334975842585475760268),(1401,495453140528414761),(1402,106115355779234),(1403,7822234720708013883476),(1404,46731995906053),(1405,60480052568105),(1406,99517480665250),(1407,495453140527947798),(1408,563000534983155748),(1409,37782953708079374922121269),(1410,224307821789230),(1411,562985691710398496),(1412,14429888659),(1413,139103724642466),(1414,9076798001593969074199),(1415,8389484636),(1416,490942942623146004),(1417,68723436593172),(1418,1098984424299995299),(1419,5838979091),(1420,507923),(1421,108311895253074),(1422,66498779337645340180627590),(1423,16980304062),(1424,139103120842942),(1425,436900846203306001),(1426,1026926830597570722),(1427,118210251685995),(1428,16980287681),(1429,5839044670),(1430,123709890871443),(1431,37480611392548597437677612),(1432,68726725288027),(1433,16980304065),(1434,8412688191692588777604),(1435,9076838540037124849798),(1436,10805051408),(1437,122602056712224),(1438,14027448510),(1439,8412688191693260423366),(1440,73752444949314404689027219),(1441,468430992672604201),(1442,981901280825409620),(1443,9003002018649834406069),(1444,3837386693622905561120),(1445,118761685926095),(1446,1139529467276443853),(1447,1117015317564457080),(1448,102266461036706),(1449,137454927274174),(1450,139103724544162),(1451,15503966423),(1452,936845490254913669),(1453,936845490254913671),(1454,238718270792957957),(1455,106115489988768),(1456,12953551024),(1457,99517681909905),(1458,1040450275138724036),(1459,1108016364176818321),(1460,32038895677780574549164076),(1461,139102651064483),(1462,8117490733720645304465),(1463,3910998008641286946860),(1464,137455463809199),(1465,120960709206197),(1466,16980287693),(1467,936844940499099788),(1468,68726054076475),(1469,130857387614374),(1470,16779231407),(1471,68725651243067),(1472,1126030763626258622),(1473,262463237744544753136515039236),(1474,1121523307318575169),(1475,1117010915222388856),(1476,67623992074276),(1477,74357719619450351801147554),(1478,459414994304696340),(1479,8707903656364581658786),(1480,292768063793922070),(1481,129756332163183),(1482,37480722203628425615786028),(1483,4021840609817492029444),(1484,7859123705255805616180),(1485,269901155104287026273338302525),(1486,9999482888),(1487,4021863141561068118101),(1488,68726255427661),(1489,17614360195767043513140630773060124676),(1490,15504023750),(1491,56629211316271),(1492,2150190453584585924434242635448324),(1493,1098995419416125492),(1494,2150158271677774314969489882882095),(1495,110620549881432193263583270),(1496,1139532215585603648),(1497,292766964148076561),(1498,120411020517574),(1499,262473817100029646078455365636),(1500,1842020080779714564),(1501,3099395315889445421062),(1502,25389877416323669033009156),(1503,1108007568553975958),(1504,135255434215622),(1505,55531511914501),(1506,4990022465304342219277384483831846),(1507,563017030878896181),(1508,8302030241950336450612),(1509,9150544409203177455736),(1510,123709555335328),(1511,68726724976693),(1512,12953452605),(1513,15503769766),(1514,139105000005852),(1515,137455464014014),(1516,127006546469026),(1517,125908041703600),(1518,563007134804648013),(1519,119688268305299409180672066),(1520,68725651284027),(1521,129757875929264),(1522,15503851696),(1523,486445941273698372),(1524,1067410293204492356),(1525,468429892825489444),(1526,9335160492920587853986),(1527,108307734503444),(1528,1013431976446263501),(1529,7674638260566366494760),(1530,7969876220142590550098),(1531,8275485590897981956027835883208736),(1532,604183654732200676539210301572),(1533,7674638263316085088392),(1534,9003002020299101733012),(1535,37480722217145821701881905),(1536,4575283464424686755886),(1537,1099004218327867565),(1538,121502545199169),(1539,1099008066954502308),(1540,815243901531111464),(1541,7859128219301800099880),(1542,1121531562514981033),(1543,3136216737647807332357),(1544,15089828501748629823497),(1545,135805055565988),(1546,1121527164602982497),(1547,35736879530001),(1548,1121531563521794232),(1549,122609238278208),(1550,11207589910),(1551,1031448024491663570),(1552,15839535280),(1553,563003285842878496),(1554,563000535318634528),(1555,136904298971296),(1556,15101255873),(1557,9261364524271848161428),(1558,712771),(1559,5704802357),(1560,75566940623003906559590578),(1561,9003002018649834406021),(1562,9187469459386929922181),(1563,56628204609558),(1564,68725986992195),(1565,53330676203540),(1566,8781650092566125265031),(1567,81920126361622),(1568,14899724463),(1569,123709958095063),(1570,2535563671855448907461402672087084),(1571,120960776315013),(1572,139104999874753),(1573,9224385468831423414426),(1574,428359293447726618612752400430),(1575,123709958094993),(1576,135255434215631),(1577,15503999183),(1578,1013431426489106595),(1579,53881573187643),(1580,35736879546385),(1581,123708011675824),(1582,292763115857379348),(1583,15101190334),(1584,436896998315532341),(1585,923334691372802184),(1586,6308945982),(1587,7674777876554405118097),(1588,563003285440045109),(1589,1099004218327728261),(1590,1031443076219551892),(1591,1040455773166305414),(1592,869294245227577508),(1593,15973753022),(1594,1695934),(1595,51682885386247),(1596,136905708019893),(1597,127008962683044),(1598,16980418741),(1599,76473782561661418252648610),(1600,16980557999),(1601,563003284097843253),(1602,1121518367436087446),(1603,139103590449316),(1604,1837536825943253050),(1605,16712106199),(1606,436884902143926289),(1607,1013431976714698945),(1608,9076798002144061571207),(1609,1031441426616467592),(1610,999917878962151559),(1611,1121518367436087431),(1612,13892976815),(1613,16980582615),(1614,136905574064343),(1615,982955826473932651420346269719),(1616,16711999704),(1617,76473782561666368403873973),(1618,563017029469773901),(1619,130855843733649),(1620,5838733320),(1621,1098996520874180756),(1622,563000534513369133),(1623,139102651064525),(1624,118761148940424),(1625,16980304047),(1626,47834259144711),(1627,15101296853),(1628,262469584826535226615670341654),(1629,53332622835729),(1630,1013431976714739919),(1631,1071986468787191953),(1632,15504023767),(1633,139104597156028),(1634,139103322169534),(1635,6308946005),(1636,2515288691101253948370709012561964),(1637,125908511531156),(1638,9076811516241478590662),(1639,16980435134),(1640,12751593567),(1641,9261373532570748764310),(1642,74357719556396108056346774),(1643,1067479018721763490),(1644,1013430876934627488),(1645,123709823819936),(1646,29139809861637),(1647,53330676514864),(1648,7121298999747663904928),(1649,1108012517094187174),(1650,1013431976446140561),(1651,16980222145),(1652,123706870472837),(1653,544992186539229222),(1654,544996034964398118),(1655,122058341351574),(1656,544994935452770340),(1657,35738288988177),(1658,1035953266741813289),(1659,1116968032187777040),(1660,8486529173794392449040),(1661,12684271669),(1662,55528894308372),(1663,1787976885251268612),(1664,4464575992129231691817),(1665,477438192128532521),(1666,468430988847120391),(1667,1004415980292866088),(1668,5839044627),(1669,1139547607808000064),(1670,47831507533831),(1671,57181517258799),(1672,5838635016),(1673,3689691126247949647876),(1674,123709958095061),(1675,3099395315890183536646),(1676,6308945939),(1677,29017724957488105341894660),(1678,6862949995027451101320),(1679,120410953269398),(1680,20771337617170997999964174930765987844),(1681,5838782483),(1682,563017029335531597),(1683,722988418703555085364703068164),(1684,14315123789751604518916),(1685,6308945958),(1686,65894058146399393546289284),(1687,1013428127752831126),(1688,123709957972128),(1689,123709823770784),(1690,137455464095937),(1691,563017029805154349),(1692,35738154803217),(1693,3763487110841554223108),(1694,1022438075987951764),(1695,252559716987521837668862312452),(1696,7896165820435117408342),(1697,262463237744553761983627837444),(1698,17614096561584327188230061121174118446),(1699,8412679160296561352741),(1700,2028404386586195586886435954900998),(1701,139104932839631),(1702,1008926177124515936),(1703,16980492493),(1704,262470492037476332790507159556),(1705,122106119944513272555053088),(1706,495453140527923222),(1707,269902968640626434002379194434),(1708,454899300049502253),(1709,119687567288493311217205314),(1710,5838979125),(1711,851233660249382929),(1712,1108016365720846423),(1713,549493036447842323),(1714,32040297760945562395926534),(1715,56629010014249),(1716,544992182982221832),(1717,14965989461),(1718,544994385696464934),(1719,17614238573116594006839822205619388460),(1720,1013431976244936864),(1721,1010191112170186332089059213378),(1722,35738289045521),(1723,1842008535035191302),(1724,2398355985748044619813),(1725,468430992672546863),(1726,139103724683317),(1727,46732801286149),(1728,4501469469831491633191),(1729,441397847687389234),(1730,16912310364),(1731,56630687973383),(1732,123616465476733269268643844),(1733,163427430323348531806663131140),(1734,563009333223735334),(1735,1013430876934635665),(1736,15089616805076205092868),(1737,1013431426019229760),(1738,15101296785),(1739,468400752277356561),(1740,1103503968993730758),(1741,15839371440),(1742,1135015968889602150),(1743,1843420),(1744,16980435157),(1745,16779108542),(1746,3837314625581896466439),(1747,1765446242529656878),(1748,110016861721360227189096492),(1749,495453140528185385),(1750,1576312652513886279),(1751,105784551419033653483290646),(1752,1787965339305558020),(1753,1112523264218669252),(1754,2040033),(1755,91266646589540),(1756,810739199237718068),(1757,123160269258848),(1758,1135033008500580391),(1759,12027628455864977121286),(1760,999856298793680937),(1761,127008961650707),(1762,1099008066954502340),(1763,1031447471111061600),(1764,982956430162043181591093911573),(1765,1819512527936544812),(1766,981897982156111924),(1767,1139534415548293282),(1768,68726724984883),(1769,16779108577),(1770,10847144917140509089798),(1771,139100570427539),(1772,58279955439636),(1773,1842018981268070406),(1774,252559717614711136174987067396),(1775,490925348289396781),(1776,114362363207689),(1777,47834460594229),(1778,76171477247726622942167160),(1779,106115221495971),(1780,106115490054207),(1781,16980582607),(1782,11073658933),(1783,126458804142182),(1784,262474421489161483201370275844),(1785,2150190453584585906418744278794244),(1786,9335047913926496256052),(1787,722987208486467894123423760388),(1788,262463238002884740209226858500),(1789,1139541010336301218),(1790,562979093835259945),(1791,9335115464621230989474),(1792,1139536613699035298),(1793,123709890871459),(1794,9076870067985174610088),(1795,135802438254779),(1796,16980418723),(1797,53332153114644),(1798,53332153114677),(1799,936862535100989575),(1800,51683154124822),(1801,139104597278913),(1802,55529364168745),(1803,125909249466501),(1804,55531041890345),(1805,139104932913336),(1806,56630687735849),(1807,105565532782645),(1808,869295895233298484),(1809,1121497474365390900),(1810,851279296895164548),(1811,137454054727873),(1812,16980435031),(1813,75564985024914070546170016),(1814,1139544860908699810),(1815,1126035163149123747),(1816,9076838540037124710535),(1817,1139528367697461300),(1818,1026887242675462247),(1819,9334710100518767632471),(1820,136351858360373),(1821,136351857418281),(1822,1116998823077412880),(1823,139102583545977),(1824,9335151509363719110844),(1825,8191210148874247422097),(1826,114362498449417),(1827,56628405936150),(1828,1108009217821393103),(1829,2147663877),(1830,7449862207),(1831,53332152754193),(1832,8302016736099391078562),(1833,16711442534),(1834,137454457463003),(1835,1071961171831742505),(1836,9150611998933997396054),(1837,9335034403677772824780),(1838,8302016732800855998516),(1839,2535563673064448460008581669060625),(1840,119688268305298858082418720),(1841,32040260876468462656159764),(1842,15504023687),(1843,3837197513300155637798),(1844,1010196854899879905402200621122),(1845,32039928803546090067722260),(1846,32038969482773466383122454),(1847,139103322169407),(1848,7896071221203576725568),(1849,1139533859148005463),(1850,8412679167448890220630),(1851,15503482966),(1852,8228216244057734021172),(1853,1004420928095289396),(1854,1139528365549494324),(1855,122609976574115),(1856,16980418748),(1857,1139528917050818723),(1858,50583239294995),(1859,50583239565331),(1860,15369674915),(1861,563000536660934676),(1862,1824004582758588422),(1863,6936754982421592703121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ff2493c65f09b1 0x12041fb4bfd8d3a 0x61e24781869d23 0x1bf2749cdcb06fd) (w 0x35ec1be4e9581aa 0x35745de437d8b52 0x8ea74bc0a1162e 0xc4443a81f70482)) (q (w 0x241be838106f6 0x2eba004c5a90002 0x1f4439681ab03da 0xc2c00087490e06) (w 0x436785c28003 0xc2c2268b49165e 0x19a4526850f0012 0x45c08980d5017a))) (q (q (w 0x268c30640018b52 0x16a42fd881c8013 0x8ee6ad8592817b 0x2c02185cca90005) (w 0xfc49e437d8656 0x18360ee83fc807f 0x1642367c0d31295 0xae460e45658aca)) (q (w 0x24f67188b3690eb 0x268e2a985410021 0x2a3e35483dd151d 0x130a5a0c69d1681) (w 0x9141c04baf8aaa 0x33c0a04ca98496 0x35cc2c94e31818e 0x2d062518b409ae7)))) (q (q (q (w 0x36c74cc3271705 0x252c4dc8dfd01aa 0xfda74dc2b905e2 0x3a7624683db00e6) (w 0x359274fc4f90e69 0x359626b84d9089e 0x2686148835b1341 0x1d3407e87b10521)) (q (w 0x98c3a387050472 0x11ba750c38106f6 0x3a8e2cb85930896 0xefa4c7c68d131d) (w 0xf5c39a4ea58af6 0x3aa62a084c69d4f 0x3aae297808f0b2d 0x426cdc6291b35))) (q (q (w 0x3732051c0a307a2 0x3ab628a845b086a 0x216a757c5391b99 0x8f24b9c4fd12e6) (w 0x32cc7194eb184f6 0x3732759c85b12e6 0x155c2a18e7b1a96 0x25343ff8eb318fe)) (q (w 0x216c4b98e330d7e 0x216c4b98e33163e 0x352e23b8e5c92e7 0x167a72ec54d1b99) (w 0x5e45548d311792 0xf1448a459f8ae2 0x167e27a859e9553 0x27825e4ca511095))))) (q (q (q (q (w 0x9647584eb3876a 0x3ac618a865b0cb2 0x2dc2500c3691401 0xd9e336869f06ce) (w 0x1ffc1b38a931401 0x25dc42c436790b2 0x25ac380436786ce 0x2a4c1c847018d3e)) (q (w 0x280615f8b8292d7 0x15cc2b48e5d0b49 0x61427f8c270912 0x2c945b04b7190b2) (w 0x1ffc26f8bd90b5a 0x123450887e29cbb 0x101c4f64a1181fe 0x397442981d301fe))) (q (q (w 0xd9c17d882b109a 0x366c4ef4e5d90b2 0x206432c8dcd0c82 0x1ffc36386c515ea) (w 0x2dc44278a111cba 0x21341b382fb1056 0x160c049436790b2 0xd9c3ff869f1423)) (q (w 0x1a34356436790b2 0x17160f685c496e3 0x21441e285fb1599 0x2b360e9868d1b32) (w 0x2a4c1a5863d1415 0x282e2438dcc8697 0x2a9e553829d1525 0x388272ec9f702ee)))) (q (q (q (w 0xc0442987ff17b2 0x17f40f483670d56 0x2842710c36700fe 0x213475ac6a70ffe) (w 0x2f6a710ce211d6f 0xecc6e64eb988fe 0x127c5478ea71522 0x4bc49d8eae951f)) (q (w 0x2a3c4b28699097a 0x371249dc4ed093e 0x3ab41f94a8f8c42 0x3732548c7df07ae) (w 0x12f4097847f0a82 0x3a9e0b68118825f 0xff4032807b0fc6 0xee466580d3025e))) (q (q (w 0x2a4442985fd1056 0x45a097c3b9097a 0x1ec3f184bd82da 0x24e407a880b00ca) (w 0x116c73c480b893e 0x257c3ef880b08fe 0x4be277812f12ca 0x4be097893b109d)) (q (w 0x27ea405c1050fb1 0x1f8a49cc84f0a4a 0x213c49c816d091a 0x24e429e8d4a9273) (w 0x125c5c182f09273 0x143442244978cce 0x23ae47988ea9277 0x25024fdc16f1cbd)))))) (q (q (q (q (q (w 0x127c2704a9182de 0x371272fc6a309e2 0xb45704e798c46 0x29562928a5495c3) (w 0x329a756c6a71359 0x4a46fd4ca7891a 0x37342a18e2d0dce 0x9ec3ff89c512da)) (q (w 0x216473e8b211d5a 0x39f42c186cb12e6 0x4a6365897310b2 0x39f4094863f1d59) (w 0x1604365897310b2 0x1b2c4b988591cfa 0x15fc75641298252 0x1a9c1894dfb8c7e))) (q (q (w 0x1d41ea8c929d5f 0x32fe1598cbe9927 0x39ec1d985530985 0xf6427384e30cd6) (w 0x139e083849f09de 0xe8a5ccc0ed1731 0x397c64b8c85018e 0x1aac1b389dc990b)) (q (w 0x397e2a28dcc93bb 0x107a405c1071015 0x28c1dd8523019e 0x4a442d40cf893e) (w 0x28d62a08a348a47 0x21c0a48b771525 0x5260bd87ff1732 0x52475dc0910161)))) (q (q (q (w 0x1494159817b010e 0x3af63538a108293 0x131433683b3019d 0x139c2708b99098e) (w 0x127c3ff84ef177e 0x90c73640cf8d4e 0x139e1e0893f0487 0x1bc463f827b1359)) (q (w 0x321455a4b998d7e 0x321624f84f1186a 0x33a75fc6951731 0x397a067c5250b06) (w 0x1d546a14e5f8a72 0x3a52144c5a90512 0x93c5604d4381b6 0x8c4a54ac1862a))) (q (q (w 0xeba74aca6701b6 0x7244394ec1804a 0x16b46014ec39126 0x12a44cf4ec58d36) (w 0x20a40c986108953 0x267e34d8c028c23 0x10208dc4a50235 0x1b1c2fb404181d6)) (q (w 0x20cc00388348bef 0xefe1df85ca9807 0x212c42c807f1099 0xefe34c83be9d8f) (w 0x3b2645180071161 0xb9253eca7d0889 0x39e2765c5390a8a 0x254a73cc6990772))))) (q (q (q (q (w 0xdec36e82630856 0x3b366128be10702 0x1b5436c83070b69 0x34ac26b82690cbe) (w 0x37522dac0ff18ca 0x315235ec3cd0d7a 0x122424f859b1696 0x1ffa767c4ef0ade)) (q (w 0x320c3a78ed18d3a 0x3b3c4098ed38782 0x261a767cb6b1052 0x200c1ac837b02d2) (w 0x1d3c1958ed0930f 0x122427c89870e9f 0x38dc4148ed31026 0x641ac8ecf1022))) (q (q (w 0x261e4018015001e 0x380c31f83d111d5 0x12242b784f30b36 0xb8458d85d09c6f) (w 0x1fc24982d90d36 0x2c6e0cc8193032e 0x1a6c40b82d90511 0x34c06b80dd05c2)) (q (w 0x2504755844b1cd6 0x24fc0b7852f158a 0x2c6c3e98e371026 0xc94195832d0ffe) (w 0x3c0cb80190642 0x207c4038193002a 0x380a403c2e71036 0x204c00e8d951032)))) (q (q (q (w 0xdec13f816f02d6 0x641ac880706f2 0x20344018015001e 0x190c2114807930e) (w 0x65c717811b0922 0x5400387d30332 0x3a0a08dc019001e 0x1ffc4cb832112da)) (q (w 0x1a9c6fd811b0d2e 0x1c35f81890fa6 0x261c40688071052 0x46e00a800f0032) (w 0xbcc72580511d2d 0x66607f8b2b0baa 0x2f9455d827113bd 0x201e34c8c308c87))) (q (q (w 0x207e1778dd505e1 0x1b5a4c3c0ff05e5 0x2c6e1968379048a 0x119c02d827703c5) (w 0x48c0b142778bea 0x53e345814e9863 0x285a6cac68b1259 0x15dc6dd4a178a8e)) (q (w 0x25ee17d897a9b77 0x2782245c17d0915 0x127c26449e18d1a 0x28d62508a348993) (w 0x18ba700ce091c01 0x38241fd462f8aae 0xb5e34682d687f7 0x23aa717cac11d61))))))) (q (q (q (q (q (q (w 0x19f42fb48eb8afe 0x1af602886bc8bef 0x67a728c4231ca1 0x1a4c651419f8bf6) (w 0x2e461ae8b909947 0x89e6a282271759 0x1d525d6cb0f1cc1 0xe7424b47558bf2)) (q (w 0x125e5878ecc873b 0x2322144c5f90511 0x2f926a2c8d10bf2 0x193452e4e618912) (w 0x124c25a842d022a 0x7bc5c6464d92fe 0x37c15c82f11296 0x256a741c0ff00fe))) (q (q (w 0xcac1d484b113ea 0x3a5e2068a2c93eb 0x13041e2855b13e1 0x1d72758c2e7174a) (w 0x2b8253ec62114fa 0x2b8625984b5161e 0x18ec2ba83d304ed 0xed454742778912)) (q (w 0x14f42b5820e951f 0x1d62766c489041f 0x14ac07182b51736 0x2e925cdc4930806) (w 0x5c0088ecf8746 0xb9c75882770036 0x17c41378e0484ef 0x153453e4e058caa)))) (q (q (q (w 0x9dc1da8a8f0d36 0x395213bceb10912 0x9de13b8e558d8a 0x103c06283c91bb5) (w 0x3492758c86b10d2 0x3ac41788ed18cc2 0x124c03f88690bb2 0x331c07f8a5d089e)) (q (w 0x346c06e864c9d63 0x1fc2ec83c91a46 0x193607f8a5d198e 0x1a14161899f0479) (w 0x3a5c34d81b905c2 0x255e41480d312ae 0x3a5e43485fd1059 0x210c20689571bb1))) (q (q (w 0x1c46b88d10bfa 0x11f2206c27700fe 0x9dc2c388190c9a 0x10345cd8eb91d9a) (w 0x28475849578b62 0x2e445ef8bac9bb3 0x1fcc300816b0f5a 0x1bec326844f1196)) (q (w 0x124c03f80ff198e 0x9dc2c38dd91736 0x16c42068b9b0142 0x18064ab82af0562) (w 0x35c1788ed11be1 0x297406285d901ba 0x3fc249807f1736 0x18fc1c186f28c9b))))) (q (q (q (q (w 0x20f432647ad9032 0x9dc2d886011076 0x319a300c0a1081a 0xcb469c464d8562) (w 0x34c43d6847c92af 0x1eb640d81850672 0xc1436a81cd1889 0x8f447a8b1b05e6)) (q (w 0x27a41ac82710c2a 0x134a47ac6f30ca2 0x12241da8d3102d2 0x18fc47a4b1b8ab6) (w 0x3a5c58d847d1032 0x29742ad844f0f5a 0x7a47668489198e 0x28474188531036))) (q (q (w 0x17f407f88cb081a 0x9de13b807f0c02 0x103631182a51841 0x10fc2448d6b191d) (w 0x9dc10282af0cb6 0x316a23ec48900fe 0x1c23e863104b2 0x81415784890cb6)) (q (w 0x391223ec27700fe 0xf144bf81150752 0x1ec67c460194ba 0x81426983f702d6) (w 0x5a42d047ad878a 0x38d420748f58912 0x45c0248ddb1a76 0x1494295853311ea)))) (q (q (q (w 0x35c3d683a90966 0x113c2ad860101ba 0x124c52e88e30736 0x351423e84dd0912) (w 0x9de03f800704ee 0x14ac15a8b9f1735 0x3fc13b439b80fe 0x11f62bb84c084ef)) (q (w 0x14ae46485ff1085 0x17c2300cbd917c9 0x1a9433e89df04de 0x18e45f28dd30f5b) (w 0x23d613b82e70912 0x9dc47a863913d1 0x141436c42778912 0x1c44d45058d72))) (q (q (w 0x170a58dc8a911eb 0x9dc4314b9b8482 0x7f25cfc86f10c2 0xc2412f47138e26) (w 0x2a4c042814684bf 0x177a184c36506c6 0xf8c70245df81ce 0x16b435485ef0372)) (q (w 0x2f7e34d8dc5180e 0x30a603c0ff1ac9 0x3a346a940c38bb2 0x452633cd0d0baa) (w 0x227267cc06d01ba 0x171269dc0070392 0x198c05f82f11776 0x1a407f8c070cce)))))) (q (q (q (q (q (w 0x50456081628b8b 0x20ca539ca730242 0x179a6a9c8430392 0x2cfa6b2c26904da) (w 0x261a6b5c3f30872 0xbdc19c4dd983a6 0x17f40e988ec9c0b 0x2fc6c18b1891db)) (q (w 0x1cb438186f9057e 0x2f9c0158249115e 0x312a05fc5a90f2a 0x14e460f4c4b824a) (w 0x152468a4c1f8942 0x38d60b687fa9b07 0x3472273c16f09cd 0x74c46488430372))) (q (q (w 0x348c0e5882919e2 0x23442fb80269c8b 0x72c2ad83c51c8a 0x348c68c823509b2) (w 0x216c5de8afd0936 0x8fc19482470496 0x3fc03f88291126 0x354597423590e2)) (q (w 0x235c11a87470472 0xd6c1ae83591126 0x1e446c0423590e2 0x13640f8855d03b6) (w 0x126c6918d190582 0x1d0c3a482390e72 0xe041ad835d0e8e 0x45c0328a63046a)))) (q (q (q (w 0x3fc27381131c96 0x21c40b788d71126 0x2bf40ba877c83b7 0x7c641480d510b6) (w 0x1fec0f889b91779 0xa1c1208d391086 0x8d41c081db047e 0x45c725806514c6)) (q (w 0x21c40b784e70226 0x3fc03f889311ae 0x7c61888c8883b7 0x8a410f835b1cd9) (w 0x57c28a8558846b 0x9dc46d44e7828e 0x356c5fa45599b6a 0x194012852d1406))) (q (q (w 0x46425a80f901fa 0x235c4bf83a90226 0x12ac28084931126 0x3f62ac88bf099e) (w 0x13c22485270e89 0x10a42ca88e30b26 0x124c44988d709aa 0x112606e8559117e)) (q (w 0x2ee46c485bd022d 0x157c2ae8bf70926 0x3f406e80d70892 0x22fc249889311ae) (w 0xaa457e40fd8ab2 0x20a42ad83ad16c2 0x29fc2be84708893 0x2b545498641075a))))) (q (q (q (q (w 0xda441487a30566 0x5bc438816d0ff6 0x3f62ac88bf01fa 0x2c5c52e85d90d79) (w 0x40603f81011a46 0x156c380835918c9 0x22fc26ac9ab0c72 0x27822acc0fd0ab2)) (q (w 0x147463a8471076a 0xd6437986ef0cfa 0x147607e869f1bb2 0x1d7475c824d15f9) (w 0x17de414857d08e2 0x2b8c378867d133d 0x3f434f88290bee 0x147431f864114b6))) (q (q (w 0x216a28ec0ff03a6 0x17ec464851d1c3a 0x17de421855911a2 0x1d1642d8e1d1085) (w 0x1d142acc55911a1 0x1df61da8e908e8b 0x1564421851d0e89 0x1c1c6bd8b048a3b)) (q (w 0x74c69182f30bc2 0x29a407f8cf90b52 0x232424986fb078e 0x15642fb88930a3a) (w 0x18e4380451d9086 0x1b142be86f08ab3 0x19b420380fc8bef 0x378c43882fb12ee)))) (q (q (q (w 0x3fc26b80fd0a3a 0xbe44bb44078926 0x14742038973129a 0xfa45d2440781fa) (w 0x1f3c0e280e91266 0x3a7473c8c7b00ee 0x17f4468852b0772 0x1a9440343e99086)) (q (w 0x2ff43e78519058a 0x16b44148e1701e2 0x17a2078c4a10772 0x71401d85198a82) (w 0x3c623884a101e2 0x3a741f483f707a6 0x31ec1dc8e79151e 0x17f4468852b0d32))) (q (q (w 0x13aa1f4c843091a 0x1294354857b127a 0xf5c3be84710a3b 0x2cda380c5ad15b2) (w 0xf5c354870100e6 0xfa445280fd1166 0x17f446885ad0d56 0x22fa07ec52b1086)) (q (w 0x3f43fd84891c9e 0x393c3fd43e99086 0x11c207ec84301fa 0x22fc60f84f916ca) (w 0xee454783e901fa 0x14ac20388a50d32 0x3f642185fd11a2 0x11c41da847f07ed)))))))) (q (q (q (q (q (q (q (w 0xf5c59b80550a3a 0x16b43548ad91586 0x234429580fd1166 0x3c207ec8430bfa) (w 0x1a6463d8e79151e 0xf6c4598407114a 0x3c65d283d707a6 0x1b521f4c1bf05c1)) (q (w 0x17e45f3451d8a62 0x12cc21389408a57 0x38cc203849302de 0x8ea380c84b109a) (w 0x211c42a8d0d1406 0x37406b870102de 0x21344258493096a 0x44c60881188477))) (q (q (w 0x1d1634786fe8e03 0x1df64258859122e 0x21444418b490c25 0xf1408980d31996) (w 0x2404270885301ea 0x164c2ad844b0fbe 0x4bc49d8c2517c2 0x127c277877d0d4e)) (q (w 0x5bc1b78855019e 0x5d4326412f9096 0x10945748dcd0fc6 0x1e246e5893e8c27) (w 0x11a447e8613044e 0x164c2cb844b0aba 0x211c42a8c2517c2 0x2134415884b02de)))) (q (q (q (w 0x21c6e64613825e 0x12340ba80b50c9a 0x9fc14587e300f6 0x6646e5832d0702) (w 0x2114094885b10aa 0x157c3c488fd1322 0x21543ff855b0b16 0x14c4294882b108e)) (q (w 0x33c426812910b6 0x110c31841299096 0xda422b425b84b6 0x9ae13587d08517) (w 0x1bcc6a589e90c85 0x110e3ff86391caa 0x8ea321c73f12c5 0x213c11dc4ab0a5e))) (q (q (w 0x211427b84ff122e 0x212a326c6ab06ce 0x1df239fc52f019e 0x7a417e8e230476) (w 0xd9c4228973099e 0x366c6e6477d8d56 0x31d456e85f7054a 0xd643c8c69f0ffe)) (q (w 0x2b142ad877d1056 0xd9c422897302de 0x13ec37f477d8d56 0x201e5e484fb8d1e) (w 0x2b4c01b82111841 0x388c27f85eb0912 0x1a7c1e284fb0b0e 0x5e455544fb900e))))) (q (q (q (q (w 0x201c5e68dcc900f 0x19342448179041e 0x13ee4b984fb1056 0x2132326c66d0dd9) (w 0x1d1a27dc4fb0b3e 0x1e41db459f9d1a 0x160c40584e4876f 0x1a8c1ec87d9094e)) (q (w 0x84423f825087b3 0x1a346cc8b351cf6 0x1a8c37f86b514de 0x7741db421187b2) (w 0x6cc68e42518022 0x1bc41b5890b0db6 0x19c45a582510af2 0x1e465086ff0cda))) (q (q (w 0x1a8c3ff8211001a 0x9460b788448423 0x13ec427873f12e5 0x156c27d884f13ba) (w 0xbf456686b0876f 0xd9c1db882b0d46 0xf5c42982110d56 0x366417e86b087b3)) (q (w 0x1a8c355836707b2 0x2672108c3b70422 0xede34187c3006a 0x25cc11d87451095) (w 0x213c3558367108a 0xf821ecc21109f6 0x1ec158848d02ea 0x1df44fd87e31942)))) (q (q (q (w 0x211c42a87451096 0x1aac1b3884512e6 0x84442684fb109e 0xf661ec882b0752) (w 0x212c1f0c52f0fed 0x13ec42786ff0d1e 0x25cc1ec8211109a 0xf6634686fe8423)) (q (w 0xaaa358cd091779 0x186c15a42ab8c46 0x211239fc7c7081e 0x213c4b9836713ca) (w 0x844355891709f6 0x1e441ac89868e8b 0x22c2ec87450ab6 0x213442a823b1056))) (q (q (w 0x213c108891709ee 0x1aac1b3884509f6 0x213424986fb12e6 0x844355891709ee) (w 0xd9c5c288448117 0x13ec42789730a5e 0x214c10886ab122e 0x5e46b8408b8116)) (q (w 0x8ee24b85968423 0xd9e75f8dfb1be9 0xdfc13082670bcd 0x392c6f842679aca) (w 0x14c43cb8590892f 0xacc2468b5a89f7 0x20ac710884a8bb3 0x214c5258ba48e8b)))))) (q (q (q (q (q (w 0x213476385fd12be 0x22c41588591096 0x257c66088528efb 0x20ac04588590bfa) (w 0x1dc413387028f23 0x309468983b1009e 0x215405c82511d56 0x2114425852f17c2)) (q (w 0x349469b8030809f 0xd7422885db0cc2 0x355417988ed05e2 0x12d425983cf009e) (w 0x22c42c884510aa 0x13e0e9884b0a5e 0x198c1788b0d0bc9 0x302128c6670922))) (q (q (w 0x1e6c67585a9033e 0x13c1e783ab15f6 0x74c12884b50966 0x211c42a871d10a6) (w 0x160c353852f099e 0x22c42c884b1056 0x1c0a027c77d0f22 0x13c29140c186ba)) (q (w 0xfa027c84f0e8a 0x2f940e2893907ce 0x39e463d8ba517b2 0x33446aa403f8ffe) (w 0x74c07f8d2b06d2 0x2144415803f10a6 0x373201fceb5109a 0x1ffc35287c10bee)))) (q (q (q (w 0x395a133c36915aa 0x99c4298afb0c66 0xfc75a884d06d2 0x214a01fc82b009e) (w 0x74c1e2826797a6 0x2ef46918d090396 0x213407f81131c96 0x21140b7812f0316)) (q (w 0x13c2558847007e 0xd9a01fc82b109e 0x1ffc73e86a70b06 0x9a097c08b10b2) (w 0x373413a86c50afa 0x17fc6dc8c5303c6 0x3434c8a8f0b5a 0x214c73c8c7b038a))) (q (q (w 0xfc4af882b0bfa 0x22c42c812f10b6 0x188432a403f809e 0x4be23d8a0a809f) (w 0x72c1e283c704cd 0x157c07f8d2b09b6 0x392c6c84267909e 0x1d1607f811714c6)) (q (w 0x184c3bec9911089 0x1d14207808f0f23 0x7a442388550ffe 0x156c6118267007e) (w 0x39f442d884f0b26 0x1d160458859099e 0x11b42078ddb0f21 0x44c2ad8a630e8a))))) (q (q (q (q (w 0x1ffc2c98c23022e 0xfc0f4884710aa 0x216c42780ff04ce 0x22c42c84cf1cfa) (w 0x16340b785b484cf 0x216c427885504ce 0x22c42c84cf1cfa 0x156c0b7877c84cf)) (q (w 0x1ffc13385910b2e 0x3732133c84f007e 0x2b544c8812f0292 0x5bc0b688450fc6) (w 0x23f401f884f0ffe 0x2ef40948d18825f 0x45c0898e4b14c6 0x99c297884b025e))) (q (q (w 0xfc0f4884701fe 0x21642678e7d10b6 0x3adc094c84f0116 0x5bc5628522825f) (w 0x212c06785928293 0x4bc422816f0292 0x526094884d109e 0x156c35387ff06cd)) (q (w 0x99e094884d0292 0x33c133861310b5 0x213401f81e91096 0x33e42788450252) (w 0x280c39f86650ea9 0x2f845d687491752 0x39ac06b80dd184a 0x18cc6768d2084cf)))) (q (q (q (w 0x216442388551716 0x4a442686a70116 0xfc3ff8b8f10a6 0x2e4407d81490ab6) (w 0x2e3c429826703ae 0x37406b82b50c2a 0x11a42258e6b1246 0x1ffc2978eab1522)) (q (w 0x4a401f884710aa 0x33c0b781490ab6 0x22c42c884f108a 0x213201fc12f0a46) (w 0xfc2ad856f18ca 0x4a601f8443019f 0x4a4097c2e9007d 0xf1469741298c72))) (q (q (w 0x3d407f8b43109a 0x23cc17682f30cca 0x22c42c85fd025e 0x52601f81d30aee) (w 0x1a9c697867f1529 0xf14332884d05da 0x179c2f080f501fe 0xfc0a486331aaa)) (q (w 0x22c42c85fd03a6 0x4a6415812910a6 0xfc2b787ff15c5 0x1540f341498d4e) (w 0xa940da82130436 0x33346b5859a84cf 0x24541e2848909e6 0x524133885112ca))))))) (q (q (q (q (q (q (w 0x4a404582ff10b2 0xfc2b786410c66 0x217a0a4c8530d4e 0x13e42308d150766) (w 0x9dc4258e5f0912 0x216431f8149109a 0x1f8a0a4c03f0116 0x2afc653827f1aea)) (q (w 0x52401f812f0252 0x1ffc094847d108a 0x1b147134129807e 0x4be01f81291a96) (w 0xfc0948ad51cbd 0xfc2b98cbc8293 0xd9e68a803e84cf 0x37c46ea85c51b71))) (q (q (w 0x72c24c84250e6e 0x136c26b8dcd0dfa 0x15a40678d1913da 0x392c53183670ab6) (w 0x211c42a8113022e 0x52413384ab007e 0x4a475a884d01fe 0x33c0b48cda819f)) (q (w 0x2122067c149007e 0x1f041d9896508c2 0x13e468a85691b9a 0x52413380cf0912) (w 0x4a475a803f0ffe 0x35aa067c08b10b2 0x103431988511552 0x9dc42684f3157e)))) (q (q (q (w 0xfc04588591096 0x3abc49c8129055e 0x21342b784c110a6 0x1ffc045885904ee) (w 0x33c4258e211056 0x25920a4c03f0252 0x13040948eaf081a 0x212c13b884d0ade)) (q (w 0xfc3ff808b10b2 0x5240978c8e84cf 0x2134415856f04ce 0x33c42582771c42) (w 0x22c42c803f0252 0x22e2bb8210807f 0x35a2067c1cd0e25 0x4a613f82b314ae))) (q (q (w 0x3122097ca2b007d 0x22aa0a4c6951856 0x12243004211999e 0x14ec2a5849c84cf) (w 0x10362168a1486cf 0x1272216c8111525 0x2ea2221c5690ae6 0x332c459446d81ee)) (q (w 0x1bc08b80ef01fe 0xc2a23ec8bf02da 0x1fec23e816d00de 0x348c5de430b917e) (w 0x1306016864288fb 0xd1c18582b30721 0xd8a185c84302ee 0xbb400182b707d2))))) (q (q (q (q (w 0xd6441481d3130e 0x148e414836287d3 0x3b14001844918c9 0xd1c1f488d10a46) (w 0x1a7445f830b06b2 0xd8a185c0ef1086 0xbbc15b82e104aa 0xd6445980ff1052)) (q (w 0x3bc2a4814b0d3a 0x338212ac961030a 0x15240a288290246 0xc2c12a818501de) (w 0x1d240f84255868e 0x72447a41f18622 0x128418b80d08617 0x244366823d0f76))) (q (q (w 0x205c0ae8097012a 0x28d418c823c81a3 0x25c0ab80950d9a 0x55e0438085102e) (w 0x23f4188c5850d99 0x55c18cc163062f 0x214041813b01a2 0x346043813702ea)) (q (w 0x4de2b585750d99 0x4ee2c0857b0d99 0x21440b86db01a1 0x29e053846681a3) (w 0x150409c8a850d99 0x9f405484668273 0x17602f805d0c92 0x26dc3dd801702a2)))) (q (q (q (w 0x3440ba80950272 0x17e09280870106 0x2ca053c057014d 0x9c4053806308b2) (w 0x17c0b2827504f6 0x5143dd8125002e 0x21c0ba8139136e 0x17e04a80d10106)) (q (w 0xc5a053c54114e1 0x58a02fc05f010e 0x8f409186db0b0a 0x25c042881700be) (w 0x5d406880a70d9a 0x5d418c405f810e 0x1eec0488131010e 0x1b6c041805f01ce))) (q (q (w 0x22a202fc085102e 0x156c043813b198e 0x2aba02fc05f1136 0x1b2409382c7027e) (w 0x244366823d0f76 0x21440b8097012a 0x24602f8083010e 0x8f4366805d0f75)) (q (w 0x30c40b281250242 0x5d440b809102c6 0x17c0418087010a 0x17640b80850db6) (w 0x22d4634836910cd 0xfc2a18b2d1192 0x28dc073889b01ca 0x17e06680970d9a)))))) (q (q (q (q (q (w 0x8f412c83ef0889 0x16745608315016a 0x20e5968485028e 0x2bb421f8ded04b9) (w 0xd8c1b083091526 0x5d440b8c6910ce 0x2bc2048c03f00ba 0x22d404888c9138a)) (q (w 0x39444d805f0106 0x1740ba881701ce 0x56c04a80970242 0x20e634889a80bf) (w 0x2cb4054c8b50aa6 0x1b3447e8082819b 0x219c46488b5019a 0x2a4c4e28b2d007e))) (q (q (w 0x17c0a08143145a 0x5d440b8097012a 0x1b3202fc12100ba 0x1454058843508b6) (w 0x205c0a081431582 0x139c00388a88107 0x57c02e81370276 0x242066c89b02ea)) (q (w 0x22d405888c904e2 0x3342a684350aae 0x1740af8083027a 0x4da048c89b02ea) (w 0x19450488b5090a 0x2b0443380ad0162 0x39404881470612 0x57c04180d301ce)))) (q (q (q (w 0x1740ba881700be 0x11e4596405f8242 0x2461b28a928107 0x22d404889b310cd) (w 0x2b405880650106 0x31c7188a730286 0x17c07a815502b2 0x48402e8175102e)) (q (w 0x20e28a831080bf 0x23f401f8c611135 0x25c04a86cd145a 0x5d440b808302c6) (w 0x156c7218a2c8107 0x226c63089db007e 0x5d440b80830aa6 0x15d40b140838a4a))) (q (q (w 0x20c45a8b2d012e 0x31c08281431152 0x17c090805d02ea 0x2cb405486cc8107) (w 0xfc04b81610a2a 0x2544e288c9145a 0x205c0ba812102ba 0x31a42bb88b48123)) (q (w 0x2440a180e71136 0x28b44e2803f1192 0x20c0b0815d012a 0x48402e8175102e) (w 0x10d4366408380be 0x31c22d81430a2a 0xa6c0b1815d0162 0x20c4338a93012a))))) (q (q (q (q (w 0x48402e8175102e 0x23fc454408380be 0x34c073889b0b06 0x51c0a081610a4a) (w 0x48402f80831c62 0x30c202ec05d02ea 0x17e57682a706c6 0x27da041c2c11401)) (q (w 0x1e141e54091954e 0x22cc20388a48153 0xbdc58a8e04815b 0x2eda063c03f0d22) (w 0x34629780cd9786 0x271a098c0ed120d 0x9d412941378752 0x38bc1f8899312f6))) (q (q (w 0x1ad41c98395062a 0x4e617d82af1bce 0x12341c88cd70cb5 0x146c3f6413b8566) (w 0x4e441a88110276 0x4f66d887428277 0x286c190813b1a8d 0x293c09c80df132e)) (q (w 0x11746a38a1a8277 0xae445080071022 0x4e406f813b015a 0x156461b889c8277) (w 0x4e4419836901fe 0x4ee09d88970572 0x4ea09fce4f0fe5 0x38aa09dc0c71506)))) (q (q (q (w 0x2f5a0a1c6730cda 0x13dc35186ad0cda 0x3864460415186d2 0x4ee0a8813a82ab) (w 0x2a7a0a8c3870695 0x12244c6845f00ae 0xf646b58c271942 0x309c2b784890b4a)) (q (w 0x2dc467e88b480af 0x226441b869f01be 0x24a02bc13900ae 0x229c34f8cc70ab6) (w 0x13fc27b88131132 0x31c09d8a8300ae 0x15ac625405782ee 0x4e674a8aee818f))) (q (q (w 0x1b142bc812712b9 0x36c589835e824f 0x13ec3c48df10ed6 0x136c32f8499078e) (w 0x75c6ae84d71a32 0x4ee15c80ff05e2 0x3a6a0abc32716fd 0x9a411541598346)) (q (w 0x56e17882ef04be 0x13120aec42f172d 0x57e29286d30fba 0x2e5a0b0c0431a25) (w 0x288c25c802f0b7e 0x9a46f9422b9296 0x94e15c88f905e2 0xfca12cc5451291))))))))) (q (q (q (q (q (q (q (q (w 0xfd42cb425d87aa 0x1d4c73142718232 0x103c6ad8b2284f7 0xa6e15e8d6284fb) (w 0x366a153c43f0c61 0x37c50242bd8552 0x18541d4829285ef 0x203413b88108527)) (q (w 0x127413b8b448613 0xc5e2b38c428623 0x227212cc4f904b1 0xfa18cc8ab04ee) (w 0x92416a434b904e 0x2bd45498ab286c3 0x186a14ec177053a 0xd96215846f0f8a))) (q (q (w 0x22aa1cac5250bd1 0x39cc45343e99a76 0xfd618588a887df 0x33c43ca842f1d81) (w 0x10fe06d88ba8857 0x2b2222c3230dd5 0x12a400d444989ee 0xb4406a8d4888b3)) (q (w 0x11be3308bc688b7 0x57a23ccdb5117d 0x68c57287db01a6 0x1216196874882bf) (w 0x22237c46f05a1 0xfa254c9d90a4a 0x13dc49740038006 0x131645f868b0d56)))) (q (q (q (w 0x139e2a6853d0021 0x137c31c867d16a5 0x150c2ab8b4489bf 0x18ec1ee85f48a47) (w 0x163663480028ad7 0x24b22cec0eb15ed 0x1a8463c45b58d22 0x179e2a78d8e8b8b)) (q (w 0x3842300c32b132d 0x13c426146138aba 0x1aba278c68f093e 0x192601f864385f2) (w 0x19246ae83590ab1 0xbbc04182f28ce7 0xcac0f540838142 0x16d62da803e8d5f))) (q (q (w 0x1b26050832f1d31 0x38436446cd859e 0x128475440d981b2 0x1bae4f486da8d93) (w 0x2840f581031bf1 0x26f45e347138572 0x2541b681628e6f 0x2bf45168e8e812b)) (q (w 0x58e0728121012a 0x2540a0808515f9 0x139c59683a286db 0x1d4e00889108e8b) (w 0x1df6430800710c5 0x1fba3c8c4f70b69 0x1a8431c8c590e7a 0x20dc45380ff1026))))) (q (q (q (q (w 0x1e4401f88650c86 0x1cf60e58bd28c87 0x190e32184ff0b69 0xfa26fc35909bd) (w 0x17143214791945a 0x5c3a945c5807e 0x18e42cc86588c87 0x31643f5848d0b8a)) (q (w 0x13dc44b80ff09be 0x15c48c86491066 0x16d427e85b50d56 0xfc27b8e7489bf) (w 0x251a2ccc5c50b6a 0x18447628ca30c7a 0xbe42cc85ad182a 0xfc36580071c36))) (q (q (w 0x2e122ccc4df0b8a 0x12ac2cc84490a5e 0x137e2e285b509be 0x137c27b84d510c5) (w 0x13562e285b500ae 0x225a26fc4f71069 0x11222ccc4fd09ee 0xf9c0c7444989fa)) (q (w 0x1afc48d8c7f1c5e 0x14546f58e5a831f 0xbf427b8d4f031e 0x386c31c85591356) (w 0x13f434586a100ae 0x175c72984d50596 0x38a427f88a6831f 0xbf427a84c485fb)))) (q (q (q (w 0x63e36585d7031e 0x365217ec05710c5 0xb1c22c418f831e 0x116602b8860858f) (w 0x229c44b8c6905f9 0x156670c84d4898b 0xb3c19580571231 0x63c22482b90d56)) (q (w 0x32842ac84d50346 0x113c35e82ee8ab3 0xae42eb84d909ae 0x16d62ac80ff09aa) (w 0x13dc27e84ff0989 0x13540c78ca10892 0x3fc2da82f0898b 0x16d626a82b9098a))) (q (q (w 0x171644c86731065 0x15642da84c50926 0x156665084fd09fe 0x328427e84ff0b89) (w 0xcac60688648b6b 0x293c41b88b511d2 0x112427f86a10b6a 0x156426a818f1942)) (q (w 0x2fbc4c745b5898a 0x286c527819b116a 0x112427f84d501be 0x13142ac818f1942) (w 0xf9460e8a8a8b8b 0x3fc26a82b90c23 0x13f42e2889b098a 0x263a324c5591942)))))) (q (q (q (q (q (w 0x135415c864913a2 0x328427e85c51136 0x1b3417846498ab2 0x63c224819b0572) (w 0x227c26280ff0b6a 0x35465084fd0b8a 0x63e26a864901b6 0x226c0c78611131d)) (q (w 0xae426280ff0b8a 0x156465084fd09aa 0x112657788f8831f 0x13161978ddf0dad) (w 0x37f44cb8dc90e85 0xfa26ac2b90142 0x41427242f985f2 0xd6c0604559894e))) (q (q (w 0x16d63cf803e8183 0xb922e2c347007d 0x42405946118af2 0x150c6fd82e48213) (w 0x19265948c030aae 0x189c31286110625 0x1ff432486e71bf6 0x2ca460186a7069e)) (q (w 0x195c35b89c88c23 0x1ff404946498dda 0x16da339c5830d4e 0xcdc01f46a1995a) (w 0xc061a38300866f 0x1ff40488af516c2 0xc14048c17700ae 0x1cec1e3881e860b)))) (q (q (q (w 0xd7c3b287690e82 0x9a432f84fb060a 0x27b447b84d700a2 0x20f4417861309b6) (w 0x210c339883506de 0x3fc47b82ef0c22 0x2b82177c673106a 0x124c65286d50b72)) (q (w 0x198406182f0860b 0x40452e802d060a 0x14bc03f83e11c16 0x24c19d8e068187) (w 0x156c1b487fd0122 0x25b4172409185de 0xbbe2c28d068203 0x278a182caf516c1))) (q (q (w 0xc041c9433b8b0a 0x15cc76543018722 0x167a1a3c5a30b4a 0x20ca1c9c1d703b2) (w 0x13e41a344fb84ee 0x9dc2e38834868f 0xd1e24483471066 0xd1a2b9c6230cb5)) (q (w 0xdbc04888370e46 0x1ee2048c0571082 0x242439084e3020a 0x1c843dc434789de) (w 0x18460358aee8b3f 0x199433184b71479 0x37c73544b781be 0x1af607688088ce7))))) (q (q (q (q (w 0x1b361958b89178d 0x13fc27c84fb1081 0x1c8e0b7882c89f7 0x2e4c48a473b8122) (w 0xfa1f1c3c507c6 0x20b419580ef81de 0x19043f386ee8e83 0x322c3488a1c8ea7)) (q (w 0x290a3cbc52f00ae 0x1e5c419479f8b06 0x1e5e42186a314de 0x3bc3e2c4fd1331) (w 0x1f8423a8bf28fb3 0x11d64178a0300d6 0x1f840438175015d 0x356c2ca8469013e))) (q (q (w 0x20f4417827f08ea 0x3e40218415084a 0xcac0b7838100ca 0x44c08c8057105a) (w 0x34c07680e70f72 0x15c416816f0f8a 0x1e5c41a88430fb2 0x35c6f884d8813f)) (q (w 0x3fc25a8c2301ba 0x15c416883d02de 0x124c0c7883b084a 0x27c41988430a5e) (w 0x20d204fc797106a 0xcac4f940af9c16 0x10560838c0881f3 0x160427183df1811)))) (q (q (q (w 0xfc20a851f05ca 0x20b404f884318d2 0xfa1efc6a300ae 0x325c2928c0b13e6) (w 0x34c3fe8583190a 0xf7c41980570e82 0xd642fb43df9086 0x1d04416816f06f6)) (q (w 0x2bc419869f00ae 0x4b40b2441581a6 0x26c42b812d82ce 0x161407680e70f72) (w 0x20d420a82e501de 0x3d406980af1066 0x20b40b780d30226 0x133c26f416580ae))) (q (q (w 0x210c04f816507be 0x59e02b872282cb 0xfa1efc58105c9 0x301441642c5858a) (w 0xb9220ac55b00ae 0x1a3c26384a10b0a 0x14a42c9447589fa 0x27c20a8474898f)) (q (w 0x276c416416582ca 0x20cc297855b00ae 0x261a0b2c84302ca 0x4d41ac823f0726) (w 0x144434f86c50de2 0xb9447e8833015e 0x20b43fe883d105e 0x20d40c7883b00ae))))))) (q (q (q (q (q (q (w 0x11cc3758c74815f 0x59c05787fd0c7e 0x210c04f879702ca 0x139c59680f2813f) (w 0x72444f40af8a92 0x9045c4416591ae 0xca46548381178e 0xd461a8803e82cf)) (q (w 0xfa0d8c1b1007d 0xb7c01f42db85b6 0xb7616e803e85bf 0xfa1a2c345007d) (w 0x240c01f42e185c2 0x1056470803e8727 0xfa079c2cb01e5 0x3ac01f447591ce))) (q (q (w 0x396072803e81d7 0xfa074c0e9007d 0x1a5c01f451f8d22 0x1a5e34e803e8d23) (w 0xfa34dc69b007d 0x6dc01f42f585ea 0xb0e161803e836f 0xfa19fc33f007d)) (q (w 0x6fc01f41b98372 0x70e0e1803e837f 0x71217fc2cb05fd 0xd5401f41c58596) (w 0x1a764bc803e86ab 0xfa375c2cb1439 0x28ec01f47239562 0x1e5e4da803e8e83)))) (q (q (q (w 0xfa3e2cab9007d 0x2c2401f47d9957a 0xd4e1a9803e8fbb 0xfa3f0ca59007d) (w 0x262c01f47e3948e 0x1fde5f6803e8fcf 0xfa19cc339007d 0x302401f47ff96e6)) (q (w 0x205e563803e9017 0x1f0a40fcc7d007d 0x242401f47c38596 0x20ae5b1803e904f) (w 0xfa422cb1d007d 0x251401f484792ea 0x1006200803e9093 0xfa0c8c191007d))) (q (q (w 0x221c01f484b95fa 0x1d863b0803e909b 0xfa427c959007d 0x375c01f48519b9e) (w 0x8c6118803e90a7 0xfa42acb55007d 0xb2c06548599c2e 0x1c96392803e8197)) (q (w 0xfa42dc2cb1c49 0x31c401f485f97f2 0x22865a0803e910f 0x29f245dcbfd007d) (w 0x10401f48e18596 0x239e4cf803e8083 0xeda47acbdf007d 0x167401f43b78596))))) (q (q (q (q (w 0x95612a803e8b3b 0xfa47bcec5007d 0xdb401f416382c6 0x23fe5a3803e86db) (w 0x2ba01fc347007d 0x63c44e40af8596 0x4bc62d42cb9146 0xc4c154822d1c76)) (q (w 0x4be2b786a7101a 0xc0a116c36910c1 0x31aa097c1e9025e 0x2bbc08a43478b5a) (w 0x241e67783049207 0x4a65ec81291155 0x3860708c0f05a9 0x20d440885771321))) (q (q (w 0x242e06d8b5c9213 0x244616580071155 0xcfe161833f05c1 0x12123ecc7d90ba1) (w 0x2543c84485864a 0x8c11b409586da 0xae417882d303ae 0x268c1e88d98846f)) (q (w 0x127c2778c470262 0xdb66238bca8263 0x245e2b4853d189d 0x24b624f84ef1695) (w 0x3082466c4891199 0xe2442f892f855e 0x5e469843898b46 0x24e628f8c9c9267)))) (q (q (q (w 0x3aba122c2451735 0x1bb249dc80d0b06 0x24f635386c50af2 0x8aa203c007080d) (w 0x1bfa115ca231622 0x1a3e44b868f0b32 0x6f24a2c2570389 0x10c430d41bd8656)) (q (w 0xcac36c8bc70c37 0x1a60348202928f 0xad2101c1b90b9d 0x22ca4a4c403172e) (w 0x1e3e190832b0f1e 0x28ca1cfc0c1073d 0x14bc07c832b13ea 0x253674088a881f3))) (q (q (w 0x23145e781a30c35 0x10b41c8461b843e 0xabc216c36902ee 0x10b2462c64110c6) (w 0x11a465d442d8c82 0x256665386590fda 0x25624afc57d0939 0x229c1b486f30ab6)) (q (w 0x7a415788c51212 0x11fc4af48c590c6 0x25661b486f3167a 0x4a641a88110251) (w 0x10b409489590cb1 0x4a643188c50252 0x218c09480571161 0x10b62a383ee8253)))))) (q (q (q (q (q (w 0x2ae2d180ab0cb1 0x1e401983b718d9 0x32c400b40338772 0x1f0c1d28eb300ea) (w 0x29ac2ef86830942 0xee434c8e890986 0xe942398c92876f 0x3a2425186430f86)) (q (w 0x11cc12e45478772 0x5b4064425d802e 0x1f5c1f9848d003a 0x31b406980e70746) (w 0x15242928e890a8e 0xedc2a9854104ba 0xcc30640c98772 0xee41db85410192))) (q (q (w 0x97442c84188067 0x31b436486830c86 0x1a6474480ef1332 0xce1dc80331142) (w 0x3260b688fd1519 0x165a12ec0ef0a31 0x3bc45d40c98192 0xee40b68a8d076f)) (q (w 0x26744a285ca8bbf 0x1a6447e81dd063a 0x1836239847f0772 0x5c00d83a5066d) (w 0xedc239847f03ba 0x3a2406485250c1a 0x11fc24684690772 0x1b3c2f440c988e6)))) (q (q (q (w 0xcc1f38ba4866f 0xc4c3258db2876f 0x4ec3f943e78de6 0x156c2ca816d0fea) (w 0x2014234836907ce 0xf9c47e893687cf 0xe521f3c6990252 0x247c1cacb0101a6)) (q (w 0x3a241f3860d8656 0xee4239847f091a 0xcc05084ef076e 0xede06481b90336) (w 0xb521f3c3b90c19 0x177c2ca4395872a 0xda42ad851505fe 0x86c27e86ef0dda))) (q (q (w 0x19f418e864f0c96 0xedc609899d0b9e 0x11cc23f848d08d2 0xcc1dc80c907e2) (w 0x7240b687ec876f 0x23f423845df9c6a 0x11a42cb85250c5a 0x177c064847308fe)) (q (w 0xcc277848d076e 0x128c25086428193 0x177e0cd894a876f 0x8da28cc0d30a31) (w 0x252c6888247064e 0x146407f8b8d132e 0x7a46a688b90b62 0x32445383ef117e))))) (q (q (q (q (w 0x13bc23f8473076e 0x1ac211bc03309f2 0x45c7258a631a36 0x348c69580ff0baa) (w 0x193c0b582150396 0x6e40c8820310ca 0xee474484ab046e 0x12343f7887b07e2)) (q (w 0x13bc6a68503114e 0x11fc23983b70192 0x34420c8c03309f2 0x353441b806f0a32) (w 0x13bc453848d0fde 0x11fc23983b70192 0x17a2064c03309f2 0x322101c54101ce))) (q (q (w 0x177c10a40c98322 0x1f5c03a83f700c2 0x150410185e901da 0x247c43282af0192) (w 0x13bc1f788bf0a32 0x97401984f90772 0x64664c823c80c3 0x3a24077833f16a2)) (q (w 0x6e41dc88050d32 0x8de03a8e0e8407 0x6e43ae82031a99 0x80e030803309f2) (w 0x3a2407680e70831 0x8de1dc80c9046e 0x97643282af0cb1 0x17a4292863f12b6)))) (q (q (q (w 0x173c6a68615046e 0x22fc06483b90eba 0x80c03084ef07de 0x97211bc03309f2) (w 0x22fc064863f07ce 0x13e410184ef07de 0x97611b819b0066 0x18841f3845510c9)) (q (w 0x8dc0cd825d1a9a 0x22fc06480610406 0xcc27c84ef07de 0x29942a381b880c3) (w 0x1a0c250899d1d66 0x22da030c69900c2 0x190c62882039c3a 0x1a0c25184a11d66))) (q (q (w 0x13bc45386990cf2 0xcc27c8061106e 0xfdc1e98202846f 0xee431181c5006a) (w 0x229c03088370192 0x97601984f909de 0x1a6412e8dc50405 0x229c03088370772)) (q (w 0x97601984f909de 0x3241dc855311c1 0xaa42b943f180c2 0x15042f480ed038a) (w 0x1841f388650192 0x13bc1f788bf046e 0x13e40cd83f11a9a 0x80a11bc25d0066)))))))) (q (q (q (q (q (q (w 0x13bc453823718f6 0xcc27c8061106e 0x29b404e823c8407 0x27631f858508ce) (w 0x19f43628eb31a99 0xf4c47688b6846f 0x324744809d078a 0x229c07f8061106e)) (q (w 0x97601984f909de 0x18cc2ad8a2105e5 0x9cc0e98d551a56 0xf9e07f8837116e) (w 0xedc1d182c50d11 0x2a3c7328ba510b2 0x97411b83e70b5a 0x13bc45386991d12))) (q (q (w 0x80c030803309f2 0x188c0df85ce846f 0x23b46f081fe84bb 0x22dc13980ff03a6) (w 0x8dc60986a50336 0x20dc27788a70192 0x97401984f900c2 0x1792030c3b90406)) (q (w 0x80e0e981ff1bc2 0x8de41a88ab0bfa 0xbc403686670b79 0x9ce07f81ff1a46) (w 0x1b5412f824b1705 0x280c6ad85310db2 0xf1426d8d09124e 0x284032806d07ee)))) (q (q (q (w 0x1e8a12fc1d101fe 0x45c0b788690b8a 0x97436d827304be 0x232c46887f31d36) (w 0xee47448e4f0406 0x72405080610192 0x134c684420381fe 0x29a43078bbd1a32)) (q (w 0x210c41681131c96 0x80c048873b1076 0x72405080610956 0x80e1dc80c901fe) (w 0x183c53184d30d61 0x44c7258117086e 0x24439d883b105a 0x72407e80a10956))) (q (q (w 0x7d423e427381fe 0x30ec6868e4b022e 0x7d607f80a102de 0x21a4159817b0601) (w 0x3a6c12e86db03ea 0x393c2fe88cb0fe6 0x3fc10180fd04e6 0x13f41dc8e890956)) (q (w 0x28403080c90066 0x147446841f58392 0xbc430985dd180e 0x197433280ff0df6) (w 0x172c30a86090cc6 0x199433185a7196a 0x1841dc869903ea 0x162c26941f58392))))) (q (q (q (q (w 0xbc43338a250df6 0x4d2101c0ff1a56 0x24c434413585de 0x74c08b816f1bde) (w 0x80c07f813504be 0x74c41e41358c2a 0x185410181351196 0x23447238254826b)) (q (w 0x4d407e884303b6 0x173c33e862301fe 0x66c609875d133a 0x3241dc8e8903ea) (w 0x80a07ec1c900c2 0x3c430a830d0396 0xee434c80fd1b8a 0x1860e480610192))) (q (q (w 0x173c2d3819b046d 0xee434c85cb1b8a 0xcc27780610192 0x3f633b871a81e3) (w 0x343c143806d0279 0x8dc0fe81ff0cca 0x161407e899d0336 0x17f447e849d0c7e)) (q (w 0x20d41dc88ab03a6 0x1b6c30a87770c42 0x222c45980f10c46 0x28409488ad0192) (w 0x3a24030803309de 0x18e4529849c8193 0x3242d68c530d4a 0x3c431086230db6)))) (q (q (q (w 0xcc2778e8900c2 0x66c30781b880c3 0x18fc2c280fc8193 0x26742fb849d01e3) (w 0x1b6c0648c130eba 0x3a24094888b1166 0x184402803309de 0x3a2436d41358772)) (q (w 0x3c41dc8061100a 0x3c42fb831c81e3 0x201436d86770eba 0x3c674483b900c2) (w 0x66c16780c90d41 0x21c2064c1b90572 0x94c5578329060a 0xc8418380c911a2))) (q (q (w 0x297c47c82cf1b0a 0x2844a580d501b6 0x66c2d686850cfa 0x149407f81b90572) (w 0x6e44a580d31a7a 0x3a2436d80f10336 0x72403083b9100a 0x12842a340f1826a)) (q (w 0xca46a18da6827b 0x3244688ba903b2 0xc342f485251b0a 0xb3c13483070396) (w 0x35406d8d5d14be 0x724050894b01a6 0x6e409e82b90336 0x3acc0308a65133a)))))) (q (q (q (q (q (w 0x4d407f869901e2 0x15041a0831c80c3 0x32633e884b0aa6 0x72078c3ad1095) (w 0x3acc11841359d4e 0x3a2442586410d32 0xcc27e83b904ba 0x32469e41db80c2)) (q (w 0x3a2407781db0cee 0x233a064c3b904ba 0x76e0e581d3061a 0x24c20fac61512b5) (w 0xd8c18986ef0a2a 0x19f431181f510de 0x304c3ae899d0b9e 0x236c29283b91d12))) (q (q (w 0xcc27e80610aaa 0x2b5441841f58192 0x13f403085410aa6 0xdf448c41ff8066) (w 0x236c0fa819b03fe 0x18425585250aaa 0x7d6064803309fa 0x17a469e8eb3076d)) (q (w 0x7fe0fa83b90d32 0x88a101c0e70445 0x80e10185e90946 0x8c62ca8ae91ab5) (w 0x198434189290dad 0xee434c82cf072a 0x2464064832b0192 0x8de01980610956)))) (q (q (q (w 0x236c30f86e90b95 0x1841dc8699046e 0x7d4064803309fa 0x4f419b42378336) (w 0x3240fa819b1d72 0x4f611b82af0376 0xe2a0ddc3591acd 0x6ec126885b1c72)) (q (w 0x21040e28e79119e 0x1840648237027a 0xc4a064c03309fa 0x11cc62883f708be) (w 0x17a469e81ff0cf2 0x3401d81c1006a 0xee474482370192 0xee0fa803309de))) (q (q (w 0x1fe424682b30405 0x13f403088bd02da 0x3260fa803309f2 0x22c209ec32b08dd) (w 0x18427781bb8baa 0x34f4069803309fa 0x7d41dc803b133a 0x5bc064886e8077)) (q (w 0x13e403088bd0076 0x35da019c03309fa 0xb4a01dc7011a1a 0xb22030c1ed039e) (w 0x101c6a940c989f2 0x73e2a488808383 0x13e40e78ecb196d 0x157c5308594839f))))) (q (q (q (q (w 0x20dc048882d02de 0x12438341ed839e 0x3fc26d8e4b022e 0x164c2148529081e) (w 0x704417883d1a32 0x20dc048882d02de 0xb820fac1ed039e 0x2ea418741ff837e)) (q (w 0xae452f816701aa 0x1c2101cb91046a 0x372c4a9870f15d2 0x1c34038423782de) (w 0x255c61285311ab6 0x8d45c88199046e 0x20f4725811714c6 0x5bc0e084ab105e))) (q (q (w 0x15740f68091105a 0x3fc0e7883703ea 0x7b62428bb28383 0x20b20fac46b0521) (w 0xa2441c423586b6 0x1ee47258c6d016e 0x324441d80f50d7a 0x20f43ef8131177e)) (q (w 0x20d4277849f105e 0x7d411340b78382 0x156c26385950852 0x8d4381874b016e) (w 0x320c1c0826302ce 0x1a9c416832b02de 0x20dc417883d0122 0x2de0e08835039e)))) (q (q (w 0x2db2098c57b07bd 0x154c3ff41cf8aa6 0xfa0fac1c1106a 0x1ff40fa81310146) (w 0xfe05b81c1106a 0x20d401f85410ffd 0x210a01fc0b70382 0x202205bc03f0aaa)) (q (w 0x28fc61981310e42 0x1a542778b4d016e 0x20d424f803f1086 0x2a0c420403f8382) (w 0x15c4621403f807e 0x16f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17282053283485685419283165918626234387),(1,1026874047126208553),(2,1324114371378741267),(3,16979255381),(4,4612140932571314167849),(5,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,137454457438398),(20,1139516821214609553),(24,90553089785614150830110190067493230694302773936439300),(25,1876181),(27,8744783630414852522182),(28,6936718953624573739141),(29,15089828501749435277344),(30,125359158239381),(31,14295564328),(32,7231862344207974834228),(39,1071982619355881648),(43,2040001),(46,125354191757412),(47,67102504229050576308150414),(48,17614360195763416514307347751828004868),(52,468400752277356551),(63,66527433515093),(65,3910988990995329368068),(69,15101239504),(70,137454457438383),(71,68725181653069),(72,12953387048),(73,135254829965474),(74,67101360454352413798834228),(78,9076734946800334897314),(79,1135044006570106920),(80,67),(81,981902929958592674),(83,986405429000274068),(84,1824005133320118278),(85,71939388301821483685126281),(86,138552828133500),(87,1013431426018877493),(91,15101296855),(93,10404378035472652779547),(94,3800484196078147936288),(95,144297005627761386033050421403847577739270),(96,1751958533525987372),(97,2535600811265737796467859264962582),(98,477429394961874964),(99,137454054760658),(100,1013431976714739857),(101,41543364945224170936768836971429052469),(102,32040260876468462656061446),(103,468401852191678500),(104,309517050082244055185573969926),(108,309517049491786097645614063637),(112,46733271146501),(113,68725584339004),(114,10000425012),(116,117107988783156),(117,10000310324),(119,14295408692),(120,122057334734900),(121,954845044417790005),(124,8449171789044414685237),(126,130857119236286),(128,9335034399278115389480),(129,47832111587335),(132,529901207450737291282978316430),(136,4612176961917619044372),(141,105565935394937),(142,9113790571682373214356),(143,57181517570118),(147,8117553798961452826756),(148,14362001472),(150,999903580948439182),(151,74961702819330658663039017),(153,15101255815),(154,44131105681782117572444168),(155,887265758219247657),(156,1787965339506835479),(157,2535563674878206250424884085129269),(158,563009331411722260),(159,8486150848334338383913),(161,9039773895311985229984),(164,9335043410326197903508),(166,1139545958608511138),(167,139104664338552),(168,76170850058410522416980130),(170,8486529150702231920681),(171,68725651234869),(172,37782843027600637939752982),(173,37480611406061045452939286),(174,490947339595644932),(175,4381527874628413211676686955225129),(176,4981071301650388500484),(177,8191084039837471350836),(178,558512881428783188),(179,562985691106353184),(195,1013430876934512785),(196,139099160354837),(197,2751725575),(198,2150185501824687082370019671310342),(199,2040039),(200,932347389259645090),(204,47834393460768),(207,463926289976598566),(210,3837377684775725506565),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(216,95119098552372),(219,92919806599220),(220,125905424130100),(221,1117010363385380884),(222,66801047699485813583093813),(223,125905692565556),(225,125905155432500),(226,774711505958502453),(227,1026915284316102788),(228,139102516093015),(231,7859236316688711581841),(234,1117016417478754424),(237,1117018609722662951),(238,14631444613),(241,95668787273862),(242,126455112851590),(243,126455515504774),(245,292768064666509353),(246,1012672734978306524923184807953),(248,37481238784529428497416236),(255,73752924452052736723288116),(257,170158797070213363932863620122705733402628),(258,1035953269896061033),(261,15503843504),(263,15101288656),(264,1139528366220427350),(272,12953550993),(273,9150521906049252991096),(274,139104731537615),(277,4612100396325907300372),(278,116561051025472),(280,8032143720095996112946961548836881),(281,130856984961222),(284,1823994134176776196),(285,2535541388632694783153534759567392),(286,102266259734690),(289,262463238002880245957528911894),(290,468429893160804397),(296,74357129228999522687541286),(297,2150190453584585937943940529537028),(300,123709353992340),(301,138554371768461),(302,125907236134964),(306,108312969494662),(307,127008694083746),(309,13540410107939457957927),(312,65289300052602023869415444),(315,123703179010133),(317,32040260898990309553471508),(318,67798659881706363680014104443079622673),(321,468429889805295621),(325,15503966401),(329,125901396811813),(330,7181320245),(333,549493036447866899),(334,990898032773185684),(339,1135037413527888044),(341,125908041441425),(346,68726725238869),(350,13758898349),(353,12550823988),(354,12013690932),(355,74357940935334443680751763),(357,116556286443604),(363,1139547610292125864),(364,1035953269560516713),(365,9002857885867223318580),(366,9002857885867223187508),(367,9002839868169239298100),(368,9002857882567748780084),(369,13892944034),(370,981897982156013608),(371,1892515),(372,15973752895),(378,106115288604724),(379,50583239565348),(380,136901614182452),(382,136903559659584),(383,136352328261685),(386,106115490070690),(388,1013427578130948217),(389,1139536058171293783),(390,15504023718),(391,262474118076930293647676858374),(392,68010121097625910757654649),(395,123709823869143),(396,8486515701484524347494),(409,8781713125361339580448),(410,139104597016749),(412,869295894025207860),(413,932349587208978577),(414,15503843494),(415,1098981124422664244),(418,106115557072948),(419,1099005318040682629),(420,1139516820946182196),(421,9335178503470135394356),(422,1108019663450316963),(424,12684992564),(425,16979959860),(426,16980090932),(432,490925348289355796),(433,106115691282594),(434,4021840612566875078672),(435,9335065932723589333078),(438,74961518356394068535197816),(452,22290531767604603788644009330108582954164890402868),(457,846764700742025268),(459,80273342496835),(461,563016479982411861),(462,262468981064588178354757353476),(463,262473513872351464558688509956),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(470,1818799),(471,1459212463857246212),(472,1459221259950268420),(475,117112150016204),(479,8707894651365021622478),(480,53330676531260),(481,1026937276964839556),(485,1468220762757849094),(486,1468229558850871302),(487,468396903785209861),(492,16711983320),(496,563003285574426692),(497,71333966048710348304605285),(500,1139537163924217958),(503,1139533865389334624),(506,1139536064412590180),(509,1139548709803647145),(512,1139532766280695860),(514,16980582584),(515,8322211925),(517,468430990793490473),(518,68727664648261),(519,15053020595190753755202),(520,138553767764175),(521,923326993851793540),(522,846777896357896244),(523,3910998008641085620268),(524,932334193106534532),(525,98531513050719486512644174),(526,136904567349432),(527,986377388634980484),(528,56631157776425),(529,119860593524899),(533,802221719300356454291347898377),(534,9335047914476721348704),(537,1099004218328096973),(543,262470492037476332792856092678),(545,1013432526067826774),(546,46733606740021),(548,1787965340110987268),(550,468429893160902701),(555,15503966398),(556,136903425425472),(557,247607957346947703477348139014),(558,1139536612759666850),(559,1035950524204638342),(560,8818579613909079687364),(561,136354408792184),(566,2150190453584585924434242635489284),(568,1135026966690889852),(570,1103494072113332276),(572,138555176222816),(578,15089999660526313381934),(581,123709823836305),(587,2150190460839210870385626239385618),(590,981902380337037398),(596,534854476883333206077973372969),(603,55531981676597),(606,53327790481416),(608,262470492258846274375257702421),(610,563017027187785773),(611,563003286044237856),(612,8449622213886928781460),(614,9261364524272049627284),(616,2515281263461055152098503842873376),(618,37782842842948655171092521),(622,8486529200182671515712),(623,1121515615501860904),(625,999917878962077846),(627,123709890871429),(628,14497276039),(632,1121517267924459716),(637,1013429224444977192),(642,68725852823612),(644,441403896880578610),(645,15503999191),(646,53332488618049),(648,68723839295520),(651,463922444504784918),(653,53329065574417),(655,16712114228),(656,1013430876934693072),(657,1139532215988371540),(661,544994935452770372),(667,232759024621578380412907995140),(684,1108007568621101203),(690,105784588299011001953157198),(693,127008023109798),(710,68913383840948738905874473),(711,68725651152941),(716,136903760986196),(718,954845043612090420),(719,67103352950418050382856232),(725,76472675126447617643716628),(727,562985690569449504),(729,14905446628856040955950),(730,139102650646580),(731,3910998008641286930471),(738,12953559092),(739,15101255840),(743,129757741613220),(746,5838733332),(748,106113610686599),(753,1135029164639748198),(755,1139534415280078993),(757,136905708314849),(758,15089914069593136472110),(762,130857387475110),(763,16510574782),(768,68723839246356),(769,9076770979996205637767),(775,68723839246372),(776,1787965337493446665),(777,53332421566486),(781,13429792686745225437225),(782,563005484933161020),(789,139105000005837),(791,1139523418150256802),(792,1135037413527748780),(794,14905446628855839596585),(795,201218077605934),(802,127008761372879),(804,74357719556392258288722012),(806,135256373838046),(825,32039928803546090067894304),(829,999917878962077875),(839,136903559659604),(840,16980549684),(843,16443416628),(845,16443547700),(846,136905707823156),(855,562985691710398505),(857,1013430876867526816),(858,16711876792),(870,563009331411722276),(871,9999654948),(872,57181517570055),(877,12819202210),(883,139104060407996),(885,58034638010511503456116776),(889,15973728446),(890,127008492937366),(892,1751936540138848260),(893,5839142982),(894,1769950938648330244),(895,16712106200),(897,1751958533056086060),(898,1769972931565568044),(899,1842008532686258180),(900,81919790981188),(901,19948751844240868136501252),(902,3252489),(904,3350793),(905,2150150839201171137847782577160196),(906,468400752277372945),(907,3285261),(908,1837520880809984078),(910,127008492937384),(911,1117010919383163000),(912,122060287959175),(913,846777894210412596),(914,4361203381411245748106015319760948),(915,3318043),(916,563017030409134125),(917,3350817),(919,3252517),(920,16980435119),(921,2662693),(922,123709555261636),(923,37782916828106973918961700),(924,3252519),(926,15503769639),(927,8275532635339926829490472726577196),(928,9002839868169843277876),(929,1783483730447679532),(930,8302030241950000758918),(931,1819512527466643500),(932,1842030525603495980),(935,959356339216719933),(936,3285297),(937,1126035162612236463),(938,4464575992131244785671),(939,16949421718935311118204895954779389956),(940,50583642480708),(942,15369609380),(944,1112492474402766900),(945,3187007),(950,936844940499099784),(951,16980418613),(953,3219781),(954,3252549),(955,68726725025851),(956,3318085),(957,864770299802419233),(958,1139528367697559616),(960,3252551),(961,3285319),(962,3318087),(964,14942340130748496445506),(965,14757800630218742456338),(966,14610298737421724516418),(967,71334925355913894225748021),(968,103915527094324),(969,1108016363170308258),(970,468430992873914404),(971,1139514621251829812),(973,56631627472937),(974,3318097),(975,135254360031394),(976,74357129229057803178737672),(977,106115624304785),(978,3837377684774383362065),(980,68916594074382001775902852),(982,9261337508718981775522),(984,17593662578695),(985,3318111),(986,80273342496875),(988,756685010740740136),(989,1026900988382969956),(991,954843394345042004),(992,127007351906466),(994,1022420481855488052),(996,864771401797632064),(998,468412297619251205),(999,1134987379439861884),(1001,963850593599782998),(1002,1035908187637710950),(1003,1008886589873487968),(1004,73752924488084831673155636),(1005,3984965149811403989012),(1006,14429610036),(1007,127008492937429),(1008,1108007566808727604),(1009,7859141735599918301236),(1011,139104999972916),(1012,257522056647699677509469937670),(1019,9335160492920587698228),(1024,1837515932202229766),(1027,123709555343565),(1029,756686660007526440),(1031,1013430876934635713),(1034,136354073288824),(1035,1031425481684066356),(1036,1695920),(1038,3837386691975785865248),(1039,16980418612),(1040,2150098844208105591415721020260358),(1041,16712106197),(1043,118211795263540),(1045,97317651882036),(1048,1117012568181407864),(1055,46733808074805),(1058,66498779337645338905329716),(1059,16980287540),(1060,999903582894784564),(1061,95669055668276),(1062,1098979475087425588),(1063,1098981675520647220),(1064,1139534415548137524),(1065,139100570148916),(1066,139103724388404),(1067,12818505781),(1068,125909249073204),(1070,16980418780),(1071,604183654732187160241427742772),(1078,2150190453584585937947240675246101),(1082,11207614486),(1084,139104060350657),(1086,1013430876934693071),(1088,123709823844559),(1089,110621177075235400071102534),(1090,1031444175261311141),(1091,869287647956467764),(1092,32038969451239472898433028),(1094,9002979499002228670612),(1096,1116972980930379896),(1098,8486529217774857560160),(1111,722988418740655753939327975428),(1126,15101255893),(1130,1002768005627685544232784904196),(1132,14905203422929881440260),(1134,68725584339012),(1135,46732801212438),(1137,51682885672982),(1138,563009333223923780),(1139,125909249400884),(1140,5704745013),(1141,1071975473000079558),(1142,544992184458616854),(1143,563003286044123168),(1144,2515281265576933626857288125284398),(1145,15973728467),(1146,8781713155606768705588),(1147,127008962355252),(1148,4161183766),(1149,139104932954332),(1150,1794261),(1151,9003002018649834405940),(1152,999917878962176150),(1153,1787965337292046340),(1154,123709488226454),(1155,8191223666820089381014),(1156,1013427576855248936),(1157,29140413915141),(1158,4464548965584940474433),(1159,16712106209),(1160,9335088446873300566118),(1161,1134995625105686592),(1162,495453140528439366),(1163,15101288593),(1165,139104597278908),(1166,1116981226327769152),(1168,855780697969049745),(1169,32040039506532928642973762),(1170,1139534415481471191),(1171,67625804152854),(1173,127008492585122),(1174,14430150863),(1175,129757473153193),(1177,15101313229),(1178,1139544861513105604),(1180,136904298913844),(1181,968390481070620756),(1182,15973703895),(1183,53330676531248),(1184,563003285440167968),(1185,12684009508),(1187,110016861820443816769265708),(1188,37782621621646203585658884),(1189,3557064724),(1190,1139528366086193238),(1191,139103590645948),(1192,139104663568468),(1193,262470492037476332793191841836),(1194,139103590662340),(1195,68723839180817),(1197,563009333223759925),(1198,968383332164452484),(1199,1004420378473889878),(1203,105015239254048),(1204,139104933036216),(1205,7121298993149788831904),(1206,16980222140),(1207,1108004270019068039),(1208,118761551667347),(1211,16712106168),(1214,139103053307988),(1216,139104194699472),(1217,9335065933273479381197),(1218,382843355748802580),(1220,9335043411976606220476),(1226,1139544861043294370),(1227,4026966036),(1228,118761551667348),(1229,1139536606316208160),(1232,262462935697579810963568525328),(1233,121510330744965),(1234,414377898989232148),(1235,12818202662),(1236,13540387581146570522690),(1238,139104731644126),(1239,1071976571437711533),(1240,108864805675144),(1244,4026966052),(1245,1130538762374013126),(1247,32947139744644019507281964),(1248,16980336855),(1249,4161183782),(1250,139100905914530),(1251,463926291520200745),(1253,860256252667011104),(1254,4464598510126361813012),(1255,3800484171886811750438),(1257,97311141625888),(1258,563000536660975669),(1259,137455464202455),(1261,53332622934081),(1263,138000387637410),(1266,563003286044188737),(1267,9002984003701568995476),(1268,15973613741),(1269,16711868629),(1271,562985691106377760),(1272,6308945990),(1273,563000534983155732),(1276,74356907868128918664118280),(1277,309517049934625056153391317009),(1278,73752924623181822760534108),(1279,68725181521973),(1281,1787965337157812228),(1283,1121526064957112516),(1286,999903583431557270),(1287,563009333223538710),(1288,135254360203426),(1289,123709488226324),(1291,1139534415615606868),(1292,50583239688245),(1293,5704687652),(1295,495453140528119846),(1297,563009333223923732),(1298,68726725247027),(1299,1108016365720813766),(1300,10804690952),(1303,113812608196743),(1304,68725651431484),(1305,563003285440069692),(1307,14765744338),(1308,139103590695076),(1312,105561505751093),(1314,468400752277233669),(1316,53332152950804),(1318,7181320242),(1320,5839167558),(1321,135255903920318),(1322,122610378350624),(1325,12818104342),(1327,3557081110),(1329,5838544903),(1331,29139205685253),(1332,6912925703),(1334,135255903944891),(1335,16712122581),(1338,1117016417612955768),(1339,563017030140862524),(1340,436884902009708561),(1341,1098981675520778292),(1343,15973589168),(1344,4058752127208035762198),(1345,2040021),(1347,486445391383273513),(1348,1013428126947508360),(1351,134155922612429),(1352,563003285440168001),(1353,106115557081250),(1355,563003285440184340),(1356,53332421550148),(1357,4161232934),(1358,123709488251078),(1359,123709555245192),(1360,16711950520),(1361,1013428677710028960),(1362,1139534415280054432),(1366,9076870067985173766183),(1370,1121517267924459668),(1371,139105000005820),(1373,16779108574),(1378,563003286044188704),(1380,292763115857453076),(1381,139103590449315),(1383,1071978770998018193),(1384,3837377684773577949189),(1386,1695937),(1387,1139544861647052962),(1388,127008962699471),(1389,1040455223477338247),(1390,1108007566875918498),(1391,436884902143975441),(1392,309515236361441714717917298764),(1393,1108007565802176674),(1395,32039670540121858879045636),(1396,563003284902903825),(1397,1765467685556437033),(1399,218257487486980),(1401,495453140528414761),(1402,106115355779234),(1404,46731995906053),(1405,60480052568105),(1407,495453140527947798),(1408,563000534983155748),(1409,37782953708079374922121269),(1411,562985691710398496),(1413,139103724642466),(1415,8389484636),(1420,507923),(1421,1139536064413335652),(1423,16980304062),(1424,139103120842942),(1425,436900846203306001),(1426,1026926830597570722),(1427,118210251685995),(1428,16980287681),(1429,5839044670),(1431,37480611392548597437677612),(1432,68726725288027),(1433,16980304065),(1436,10805051408),(1437,122602056712224),(1438,14027448510),(1439,8412688191693260423366),(1441,468430992672604201),(1444,3837386693622905561120),(1445,118761685926095),(1447,1117015317564457080),(1448,102266461036706),(1449,137454927274174),(1451,15503966423),(1452,936845490254913669),(1455,106115489988768),(1456,12953551024),(1459,1108016364176818321),(1460,32038895677780574549164076),(1461,139102651064483),(1463,3910998008641286946860),(1464,136905708314840),(1466,16980287693),(1467,936844940499099788),(1468,68726054076475),(1469,130857387614374),(1470,16779231407),(1472,1126030763626258622),(1473,262463237744544753136515039236),(1475,1117010915222388856),(1478,459414994304696340),(1480,35737282281494),(1482,37480722203628425615786028),(1484,9335160520960684818594),(1486,9999482888),(1487,9150598488138068787264),(1488,68726255427661),(1489,17614360195767043513140630773060124676),(1490,15504023750),(1491,56629211316271),(1492,2150190453584585924434242635448324),(1493,1098995419416125492),(1494,14610384306913283522592),(1495,9335151498367663227076),(1496,1139532215585603648),(1498,120411020517574),(1500,1842020080779714564),(1501,3099395315889445421062),(1502,25389877416323669033009156),(1504,135255434215622),(1505,55531511914501),(1506,4990022465304342219277384483831846),(1510,123709555335328),(1511,68726724976693),(1512,12953452605),(1513,15503769766),(1514,139105000005852),(1516,127006546469026),(1517,125908041703600),(1518,563007134804648013),(1520,68725651284027),(1521,129757875929264),(1522,15503851696),(1523,486445941273698372),(1524,1067410293204492356),(1525,468429892825489444),(1528,1013431976446263501),(1533,7674638263316085088392),(1535,37480722217145821701881905),(1536,4575283464424686755886),(1537,1139528367697362984),(1547,35736879530001),(1548,1121531563521794232),(1549,122609238278208),(1552,15839535280),(1553,563003285842878496),(1554,563000535318634528),(1555,136904298971296),(1556,15101255873),(1558,712771),(1559,5704802357),(1560,999903583431557262),(1562,9187469459386929922181),(1564,68725986992195),(1565,53330676203540),(1566,8781650092566125265031),(1567,81920126361622),(1568,14899724463),(1569,123709958095063),(1570,2535563671855448907461402672087084),(1571,120960776315013),(1572,139104999874753),(1574,428359293447726618612752400430),(1576,135255434215631),(1577,15503999183),(1578,1013431426489106595),(1579,53881573187643),(1580,35736879546385),(1581,123708011675824),(1582,292763115857379348),(1583,15101190334),(1585,923334691372802184),(1587,2535563670042060123995713625727008),(1588,563003285440045109),(1591,1040455773166305414),(1593,15973753022),(1594,1695934),(1595,51682885386247),(1597,127008962683044),(1600,16980557999),(1601,563003284097843253),(1602,9187478468785342161058),(1603,139103590449316),(1605,16712106199),(1606,436884902143926289),(1608,9076798002144061571207),(1610,999917878962151559),(1612,13892976815),(1613,16980582615),(1614,136905574064343),(1615,982955826473932651420346269719),(1618,563017029469773901),(1621,1098996520874180756),(1622,563000534513369133),(1623,139102651064525),(1625,16980304047),(1626,47834259144711),(1627,15101296853),(1628,262469584826535226615670341654),(1631,1071986468787331217),(1632,15504023767),(1633,139104597156028),(1634,139103322169534),(1635,6308946005),(1636,2515288691101253948370709012561964),(1639,16980435134),(1640,12751593567),(1641,9261373532570748764310),(1642,74357719556396108056346774),(1644,1013430876934627488),(1645,123709823819936),(1646,29139809861637),(1647,53330676514864),(1649,1108012517094187174),(1650,1013431976446140561),(1651,16980222145),(1652,123706870472837),(1653,544992186539229222),(1656,544994935452770340),(1657,35738288988177),(1658,1035953266741813289),(1659,1116968032187777040),(1661,12684271669),(1662,55528894308372),(1663,1787976885251268612),(1664,4464575992129231691817),(1665,477438192128532521),(1666,468430988847120391),(1668,5839044627),(1669,1139547607808000064),(1670,47831507533831),(1671,57181517258799),(1672,5838635016),(1673,3689691126247949647876),(1674,123709958095061),(1675,3099395315890183536646),(1676,6308945939),(1679,120410953269398),(1681,5838782483),(1682,563017029335531597),(1683,722988418703555085364703068164),(1684,14315123789751604518916),(1685,6308945958),(1686,65894058146399393546289284),(1687,1013428127752831126),(1688,123709957972128),(1689,123709823770784),(1690,137455464095937),(1692,35738154803217),(1694,1022438075987951764),(1695,252559716987521837668862312452),(1696,7896165820435117408342),(1697,1769950940997263366),(1698,9298194966416557285481),(1699,8412679160296561352741),(1702,1008926177124515936),(1703,16980492493),(1704,262470492037476332790507159556),(1706,495453140527923222),(1707,269902968640626434002379194434),(1708,454899300049502253),(1710,5838979125),(1711,851233660249382929),(1712,1108016365720846423),(1715,56629010014249),(1716,544992182982221832),(1718,544994385696464934),(1719,17614238573116594006839822205619388460),(1721,8275485590898055752009130818682912),(1723,1842008535035191302),(1724,2398355985748044619813),(1725,468430992672546863),(1726,139103724683317),(1727,46732801286149),(1729,15101313237),(1730,16912310364),(1731,56630687973383),(1733,163427430323348531806663131140),(1734,563009333223735334),(1737,1013431426019229760),(1739,468400752277356561),(1741,13758759085),(1742,1135015968889602150),(1743,1843420),(1744,16980435157),(1745,16779108542),(1746,3837314625581896466439),(1748,110016861721360227189096492),(1749,495453140528185385),(1750,1576312652513886279),(1751,105784551419033653483290646),(1754,2040033),(1755,91266646589540),(1757,14966947936),(1758,1135033008500580391),(1759,12027628455864977121286),(1760,999856298793680937),(1761,127008961650707),(1762,1099008066954502340),(1763,1031447471111061600),(1765,1819512527936544812),(1768,68726724984883),(1769,16779108577),(1773,1842018981268070406),(1774,252559717614711136174987067396),(1777,47834460594229),(1778,76171477247726622942167160),(1779,106115221495971),(1780,106115490054207),(1781,16980582607),(1784,262474421489161483201370275844),(1787,722987208486467894123423760388),(1789,16980304079),(1790,562979093835259945),(1791,9335115464621230989474),(1792,139103590539433),(1793,123709890871459),(1795,135802438254779),(1796,16980418723),(1797,53332153114644),(1798,53332153114677),(1801,139104597278913),(1802,55529364168745),(1804,55531041890345),(1806,56630687735849),(1807,105565532782645),(1812,16980435031),(1814,1139544860908699810),(1815,114362028630178),(1818,1134986279256858657),(1819,15101255843),(1821,136351857418281),(1822,1116998823077412880),(1823,139102583545977),(1824,9335151509363719110844),(1827,56628405936150),(1828,1108009217821393103),(1829,2147663877),(1830,7449862207),(1831,53332152754193),(1832,1013429777355882700),(1834,15503991003),(1836,9150611998933997396054),(1837,9335034403677772824780),(1838,12953518242),(1840,15503990960),(1841,32040260876468462656159764),(1842,15504023687),(1843,3837197513300155637798),(1844,1010196854899879905402200621122),(1845,32039928803546090067722260),(1847,139103322169407),(1848,7896071221203576725568),(1849,1139533859148005463),(1851,15503482966),(1855,122609976574115),(1856,16980418748),(1858,50583239294995),(1859,50583239565331),(1860,15369674915),(1861,563000536660934676),(1862,1824004582758588422),(1865,14905446628855168466976),(1866,3557031941),(1871,123709353935044),(1872,144294180267732053650733324581469654499332),(1873,12396648917279309037584),(1874,8449613206687674122437),(1877,563003285440143392),(1878,139104194642135),(1879,999917327729655970),(1881,134155788370125),(1885,7674638256168252833927),(1886,14429986978),(1889,558512880086581315),(1892,1139547059529613432),(1895,8523427175438721532036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210a098c0911059 0x244416885d13ca 0x2e620e0c03f1066 0x300c34986a70ade) (w 0x20da0fac03f0ffa 0x17aa113c1c1016e 0x8d613b88410d3e 0x70441b8227106a)) (q (w 0x1cfa0e0c03f1066 0x44417b42278896 0x9942e6411181be 0xff421980a2846f) (w 0x19c42e8803507f2 0x1ff41de84a50d06 0xd439083a4806b 0x7042ad87fd094e))) (q (q (w 0x70c40587d8806b 0xd464883bd0d36 0x95635381c10ab6 0x20cc416884313fe) (w 0x4143dc8303007e 0xd448086a71922 0x1aac04881c10ab6 0x5bc46f825484bf)) (q (w 0xc0c12f81f5106e 0x20cc35580f5105a 0x240408287b9007e 0x156c01a8c910122) (w 0x210201ac6a70382 0x210a01ac03507b2 0x95654881f590ba 0x244416803f1066)))) (q (q (q (w 0x97e01a84f3106e 0x3094491894911b9 0x20f44aa88431d56 0x20b42ad85b1105e) (w 0x9ce01f88330122 0xef412f844b0b12 0x20b40b784cf003e 0xd427988370122)) (q (w 0x5843dc401f8382 0x1f743ac80d701ba 0x20f433989231cd6 0x133c01f8833105e) (w 0x58404781f482c3 0xfc41985b10b12 0x20dc048882d02de 0x7d60e0803509e6))) (q (q (w 0x165c293852d1245 0x704417883d03ea 0x13cc41b816f099e 0xfc4198091105a) (w 0x95200fc01f006a 0x20b401f88330896 0xd427988370122 0x2a4200fc01f0382)) (q (w 0x124c2d88ae1011e 0x101c13b88370a5e 0x20b441a803f1066 0x20dc2af855d0122) (w 0x7c41a81c104ee 0x309a01ac03f1066 0x27c41b81790ab6 0xfc60180351082))))) (q (q (q (q (w 0x23e200fc1c1003e 0x18a01ac9c3009a 0x109c735404d8136 0x326c04f40638972) (w 0x164c1de82728137 0x1c620e0c01f0a4a 0x58402184031bb6 0x20bc3ee81c10f72)) (q (w 0x7c29285930b62 0xfc41980dd106a 0x24342c9844b00c6 0x7c292883d02de) (w 0x1494286803f1066 0x37c0314043803e 0x20f40b785970896 0xfc419801f0a4a))) (q (q (w 0x7c29289db0086 0x58638482e08087 0x1a7c00384df16e1 0x20cc0218841013e) (w 0x20ca021c131007e 0x10c41b803f046a 0x327404883028263 0x4c441a8043106e)) (q (w 0x14f417241c18d36 0x10c41b801f0a9a 0x13cc082859e83eb 0x10c41b8131106a) (w 0x24142b6867b102e 0x153429e81f50146 0x13cc00f87fd0382 0x10c41b8131106a)))) (q (q (q (w 0x210c04886ea8263 0x149401f88330a9e 0x4c40218837003e 0x256c5818a32803f) (w 0x2712021c52f0656 0x11fc312896d0ea6 0x70631b841a8263 0x210a0fac77f0f96)) (q (w 0x35c50185b5175a 0x2f0c13d875501be 0x20ec10285a91692 0x1ff441e85830e3a) (w 0x5bc00f8839105e 0xfc4198091105a 0x402048c09b1082 0x27046598dfb138a))) (q (q (w 0x1ff4048852f1086 0x2da048c03f1066 0x18fc475409b8a9e 0x14f417281018146) (w 0x12242b7859b0a9a 0x1ff4048883709e6 0x1e7c4e283348123 0x2362102c6a71966)) (q (w 0x12e211ac0dd1d1a 0x104417242558da6 0x14f42b4859a84bf 0x7c12f42738912) (w 0x13ec2448273100e 0x24441a803f1806 0x238c2af80c2803f 0xe6c061c40701fe)))))) (q (q (q (q (q (w 0x7c41b809f1082 0x24441a8c03080e 0x260a00fc03f1066 0x19ac69a403f8ae2) (w 0x24635f854f1c26 0x27e0cb819305c1 0x8942bb83671731 0x94a12fc8110d3e)) (q (w 0x357406a83e906b6 0x5940508e2901fe 0x1e7a139c0070d96 0x1eac29a42898d4e) (w 0xb9629286488593 0x1be2177c52f1445 0x31a180c0f701f6 0x63c4884313894a))) (q (q (w 0x7a42fd85ff1cb2 0x1a2c12f431d9636 0x29bc0de811c84bf 0x34c06f88970b32) (w 0x6f670f86b4823b 0x1b0414f8c990939 0x25b440886e51c5a 0x12742238e62853f)) (q (w 0x1fb414f85250a86 0x4744b688ad182e 0xdbc0f481bd0b32 0x229c0b783210d16) (w 0xc8474088a904be 0x166214fc2d5023b 0xdbc0f481bd01be 0x225a14fc29f066b)))) (q (q (q (w 0x173c29284bb134a 0x66c6a3861f05ae 0x6f408e8335053e 0xa08ec1e906de) (w 0x47412f88a7103e 0x6f6255868e823b 0x189c5a881910939 0x1b9c36086c30c4a)) (q (w 0x7c34588110dca 0x3ec0664191823a 0x150c24e844711be 0x5bc45680df0aae) (w 0x97c45381bd112e 0x33619081910a4a 0x7c06682f90809 0x3acc24e40cd823a))) (q (q (w 0x19f436083fb04bf 0xc8406688a9156e 0x33608e801f0d16 0xfec51c8885140d) (w 0xa7e30f867d0d82 0x2f6c33b820d12d1 0x10e421a8c87140e 0x23a434e420d8c3e)) (q (w 0x38042a1849c85af 0x7c14f8bd5041a 0x19d416b420d823a 0x1a2c4088dff0dc6) (w 0x6f444b811d003e 0x28bc3e9429f819a 0x1d8420a8853007a 0x1b7c47482f90d3a))))) (q (q (q (q (w 0x155c2a1849d053e 0x6f444b811d003e 0xd5201ec20d019a 0x33401e819111d2) (w 0xf617e81bd112e 0x19f43608d3304bd 0x5e4349854f17aa 0x47610d801e819b)) (q (w 0x7a0c8c2af003d 0xac0fd41b98372 0x8361f08406837b 0x1db44158bfb1095) (w 0x97e70a88b48437 0x2aea10bc217003d 0xa7e2bf86450cfa 0x353216bc5830515))) (q (q (w 0x2f6453f8be5167a 0xda437786c51026 0x222219ac6390d4a 0x1cf219bc35d06b6) (w 0x2cac1798341878a 0x3fc6b080fd06b2 0x29fa1b3c6a50c72 0x1cda1bec6ef12ce)) (q (w 0x18f45bd438b8346 0x1afc35389d6872b 0xf7e1b183908773 0x1fb43fc82770fd5) (w 0xf9e0b787ee87c3 0xfc630b840d0a55 0x48609080e50289 0x24d20a2c5550a45)))) (q (q (q (w 0x340c00143fb8d26 0x1ed427987d70807 0x2eea202c7bb099e 0x3dc07d842f01be) (w 0x2a1c7238d011296 0x2a92206c0030346 0x104c3df81891452 0x179c03e4415995e)) (q (w 0x1f5c20284891512 0x133c64d8891081a 0x109e00f87bb0faa 0x39bc21383c50815) (w 0x133c3ea840d0fae 0x326c44887bb0bfe 0xfc1e14427803e 0x10343eb88cd0912))) (q (q (w 0x7c3dd8427080a 0xe9c63787d5099e 0xfea01fcc9b1122 0xfc349861f046e) (w 0x15b4211403f874e 0x149462142378ace 0x10364e38002880b 0x195c213c46518a9)) (q (w 0xc0c1c3838919b6 0x5a4069885f05c2 0x3fc0cb81171a22 0x13e474486ab0912) (w 0x33942138186870f 0xc0c5d54187997e 0xe1c037801d030e 0x1eec318815908ea))))))) (q (q (q (q (q (q (w 0xc2474483b309f2 0x7c1cb87b50d56 0x1b2c1d0822f04ca 0x1bfa0c3c7d301fe) (w 0x13fc5508e1f0a3e 0xe840c3882500ae 0xe1e71b83a0830f 0x61a1c4ce890741)) (q (w 0x1f3c1c48631125e 0xe1c1d0822f0122 0x46c44841878766 0x12fc62a86ff18be) (w 0x46e27c81870742 0x345444085690845 0x13e41d983a10236 0x9dc6da88248237))) (q (q (w 0xe1c3e9811b0f7e 0x2bec00f411b8742 0x23ec3e78c690d3a 0x1f5c32886330d3e) (w 0x200c0c787d50236 0x1efc3dd83a100ae 0xf0c21d843908fe 0x2e5411a80d0830f)) (q (w 0x200c0b7881d0eaa 0x9242d48195110e 0x20745ca40d1803e 0x12e40a5852f02d2) (w 0x20fc07980df0642 0x2f9c124840d01a2 0xb642d48a990f2a 0xe5c3da8e770faa)))) (q (q (q (w 0x1eec1d082650752 0xf0c21e8439084a 0x46c3eb81871122 0xea410640d18f7e) (w 0x3443df811b0fae 0x20a43e98b6b01a3 0x39dc16c40f38742 0x61e73b83a08297)) (q (w 0x196a11ac505098d 0x994157821507da 0x13821c3c3a1032a 0x9fc1f186a71cfe) (w 0x200c0b7874f0702 0x18541d984ef070e 0x1f542068be7003e 0xea4079814b030e))) (q (q (w 0x1eec08d87d70742 0x3ce06887d3093e 0x3cc41289eb01a1 0x206a079c3a10fa6) (w 0xb820c3cd0105ce 0x61c23a80ef0b8a 0x9941d480571122 0xecc3dd83a1032e)) (q (w 0x18fc567418781a2 0x1f5421183e30b0a 0x9fc00e82e711fa 0x18c43a78cdf14f2) (w 0x1eec11781c90f9e 0x1f5c06883b301e6 0xe840c388030236 0x8be5418824830f))))) (q (q (q (q (w 0x61e06883a1030e 0x1ec07f84bd0039 0x994157821500ca 0x61c00f83a1032a) (w 0xe1e08d87d701e6 0x3fc08b80650429 0x5bc3a78cdf04fe 0x7243e783871006)) (q (w 0x3441d0819504ca 0x7c079811b0fae 0x2a0c06840f3830e 0x3ce1d080f3104a) (w 0x3cc17382d9045d 0x379a068c3a101a2 0x37c34d40f385f6 0xc840b041878972))) (q (q (w 0x28640b0c52f1466 0x20a20cbc1970a5e 0x8be1d080d11c12 0x8bc2978187032d) (w 0x1f5c13283a90f7e 0x3a241d080d10236 0x2092068c0d10742 0xfc34a8e3f1046)) (q (w 0x108c2a5848a807f 0x742798a13124a 0x332208dc803182e 0x2f44e68c5d085e) (w 0x5bc001840d04f6 0x1f54448811b0fae 0x6243e98e771936 0x7c01f87bf080e)))) (q (q (q (w 0x2b2c3dd83970f6a 0xfe40187cf01a2 0x1134183806b1111 0xac41c0893f003a) (w 0x464032821504fe 0x5bc1cb87b50226 0x203434a8caa80d7 0x1aa05ec0d30312)) (q (w 0x1ae2d4816f1692 0x1941e884150845 0x122454f892507e6 0x2f403587d709e6) (w 0x326c3ea88910296 0x1eec0ca81931cee 0x1f3c26780d11596 0x108a01fc03f1006))) (q (q (w 0x1a7c5ba834d1bd6 0x1c412814f101a 0x1f3c01f87d31c7e 0x1ae03d8134807f) (w 0x34410a8065017a 0x38fc15781950326 0x2443eb80f31122 0x209205ec7cf007e)) (q (w 0x18ec3ea8cf109fa 0x1854211847b0cb2 0x21e44c486c10346 0xd3c6738c49108e) (w 0x2b2c3dd82b312fa 0x3ce00f880d01a2 0x1bc5ce85550291 0x2443eb80d102da)))))) (q (q (q (q (q (w 0x3cc00e801f101a 0x2f601f87cf017a 0x3ce0c48cfd0005 0xabc10a806500d5) (w 0x101c0c480f3003e 0x1eec0ca8193017a 0x2443eb80d11596 0x1f3a01fc7cf007e)) (q (w 0xd0c065406b908e 0x155435f869f1236 0xe9c0e4883100d6 0x107c20c83a501a2) (w 0x1f3c34a803f0826 0x1f4c2778bae80d7 0x1f3c068869500d6 0x9c2035c03f074a))) (q (q (w 0xa400e409182de 0x1eec3da827b02da 0x37c1d380d107f6 0x1f3c01f806b0f7e) (w 0x2443e4834f0053 0x1efc06f83a301a2 0x1f5c3e7803f00d6 0x2463e785250a9e)) (q (w 0x9ec014816f0f91 0x1eec3da89a50642 0x37c1d380d107f6 0x1f5c3e7806b0f7e) (w 0x396c04884f30053 0x1064209841f00d6 0x24629287cf007e 0xae416883211235)))) (q (q (q (w 0x1f3c03587bf01be 0x2a7401440918122 0x107c72d83a3074a 0x1f3c01f84190826) (w 0x189c3cf402980d6 0x19ac47483210dce 0x396c01485250122 0xfc20c8413083e)) (q (w 0xa603587bf0f9e 0x592048c4071d85 0x6401f40bd880e 0x32e077859c807f) (w 0x3252079c56f0885 0xfa4488411b8b02 0x53e0b583e68293 0x17620b2ce0908b9))) (q (q (w 0x182c0f8418782f6 0x65e27c8aa28313 0x1d120f8c69711fd 0x1524064422f9c06) (w 0x9961a487f68193 0x26fa138cca5080d 0x34439242af8c0a 0xbee1cd840685b3)) (q (w 0x17a1a1c3990981 0x640b1405f82ee 0xd262fc888282c7 0x2520a1c1770285) (w 0x123c055409582ea 0xd362d487548157 0x7a0afc15f0951 0xa8c00f42a18542))))) (q (q (q (q (w 0xa96152801e8547 0x7a0d9c1b3003d 0xab400f41b18362 0xbd617a801e855b) (w 0x7a158c2b1003d 0xa5c00f42998532 0x1ee03d801e852f 0x7a03ac075003d)) (q (w 0x77c00f41b7836e 0x7860f0801e83bf 0x7a0dac1b5003d 0x81c00f407980f2) (w 0x826104801e840f 0x7a17cc2f9003d 0x86400f42138426 0x7e10a801e8433))) (q (q (w 0x78a0f2c1e903c9 0x7a40e341e383d2 0x7160f481c4838f 0x1f210ac1e90605) (w 0x7a470f407d83d2 0x14ac5ff84b883d3 0x16d2181c5f9017e 0x106420f8e5b0052)) (q (w 0x1f3c01f841300d6 0xdfc121837a8053 0x13b405784c280d7 0x78a057c6990992) (w 0x1aa42f985ef04f2 0x1cd2121c3a3074e 0x1854512427989e6 0x1a6c17885cb070f)))) (q (q (q (w 0x13ac07a8e4703a6 0x353429786a70b06 0x1f5401987bf04f2 0xe8c06883a70486) (w 0x106420f8413074a 0x6e42e842438052 0xc841ef43898d36 0x66c0da8b010733)) (q (w 0x3441c480290ba2 0xbda0dac191074e 0xe6436e439b8336 0xe6c2e786150c46) (w 0x3e43e4819102ee 0xe9c06883890a5e 0x1b3c26543998052 0xe940bb81b50a4a))) (q (q (w 0xe2434c85d10336 0xe9c1cc87bf01a2 0x6d436687c8836b 0xefc2e886150336) (w 0x107c1cc87bf0d32 0x3441c480290832 0xd8c0a141b5874e 0x1f242e885cf0c46)) (q (w 0x252c190832b0336 0x1efc15c80df05a2 0xe240da87d7015e 0xa406883a70486) (w 0x1efa057c419074a 0x95c0e241b58066 0x7163468a070ba2 0x27e2121cb9d13cd)))))))) (q (q (q (q (q (q (q (w 0x25043df82430cd6 0xa41d283a301a2 0xe8c1d287a08487 0x1efc562855b0d4e) (w 0xfdc1f9806509de 0x3534014859708d2 0x104c20c841f04f2 0x26c21ccc0d10746)) (q (w 0x11a4121439b80f6 0x13bc1fc83f300ca 0x5b41cc852f0f7e 0x9e46a6839b003a) (w 0x104c1d1802901a2 0x1f52121c419083e 0x9e65f2865b17d2 0x2f021ccc6990ba1))) (q (q (w 0x66c30743a18d4a 0xcc3dd43a58052 0x78a1e1c5ff077f 0x444678427584ea) (w 0xcac3e480571122 0x37c01481a305aa 0x359c71d8de887bf 0xa419587c90642)) (q (w 0xf7c3dd81c5132e 0x71606f83a701a2 0x68c2ff81110fb5 0x63c44880df0052) (w 0x2ba1efc1c50faa 0x1f541ef87bb1cee 0x10120e2c4cf038a 0x288c29787d7046e)))) (q (q (q (w 0x188401480df0c2a 0x34405781930b9e 0x133c0a58242846f 0xb9c1d185ee87bf) (w 0x20fa173c3a70c72 0x37c08885bf04aa 0x1f5c71b82428223 0x37c014811105de)) (q (w 0x44611b87bb038a 0x71608889eb0f7d 0x1dd403787991d45 0x340468283af1a2e) (w 0x164c2ad87df0faa 0x57c0d186170da6 0xcc27787bb0952 0x4443df83c319ba))) (q (q (w 0x57e0e288910052 0x1dfc3e583cb0691 0x45c07d8d43103a 0x1f5403285a90232) (w 0x52c73b87bb003e 0x90c0198193032a 0x4443df84cf072e 0x57c0c881c51122)) (q (w 0x8de35482e68297 0xb5433286d30b85 0x64c1cc425585a6 0xe9c06887bb015e) (w 0x265a1d1c1110f7e 0x5b400e82b317a2 0x1e2a1d7c7c90296 0x2de400586d90a0e))))) (q (q (q (q (w 0x16a412981d90d76 0x26e40d382370faa 0x44426787b5072e 0x42c52f80d501b6) (w 0x1f241d1814b075e 0x34b42f9400b8052 0x94c3ea86a90ad6 0xcbc19380a7039e)) (q (w 0x297c0e5800b0642 0x34c06d80d50216 0x5a40b6801d075e 0x1ed41cb87c90296) (w 0xa408887bf074e 0x3542988d508017 0x2074568818d0476 0xb9c3ea85a9069a))) (q (q (w 0xe041e08263046a 0xe941cc87bb07be 0x5bc195815f0d4e 0x3443da83970016) (w 0x4443df8029074e 0x1f5a005c1c51122 0x4443df800b119a 0x42e2a48cb68017)) (q (w 0x44600588570fa5 0x64400e806f0269 0x27cc19083910f46 0x4d6014811102ee) (w 0x64400e83c31b2d 0xb341c887a304fe 0x4d408881770642 0x174a088c10b0fae)))) (q (q (q (w 0x1d5c52f414b8d32 0x57e07f8d5d04a6 0x9240a587bb0012 0x66c32f86bb0c2a) (w 0x44458086d90dba 0xe5c09a80db01aa 0xa41d380d10f6a 0x42c3eb800b0fa6)) (q (w 0x2d842118a928223 0x194c23f864111fa 0x16fc0c8881904f2 0x4d60d186150b76) (w 0x265c32f80d502bd 0x2f3c5b083210dae 0x68c0d48191026a 0xa41cb87b5034e))) (q (q (w 0x4d61df800b0fa6 0xc842ff819116c1 0x52e014899704aa 0x57e0c8894316c1) (w 0xb3c3f486671b49 0x9fc0348bba8353 0xc843698b610b92 0x3540af83c30352)) (q (w 0x4d401987bb0296 0xa425581110a62 0x42c3eb800b0fa6 0x15c44840698f92) (w 0x2eb2034c7c900d2 0x8e450186350c36 0x33743e3882101aa 0xee195803b1a1a)))))) (q (q (q (q (q (w 0x2eb4148853104f9 0x350c50187070e9a 0x8d40c680db01aa 0x320c131816f0656) (w 0x4d635282e68223 0x4441a6814b8faa 0x98c01d83990f76 0x27bc1d28c8302ce)) (q (w 0x1a40b78a831122 0x34401487b5072e 0x1f4c08587d7074e 0x27fc3df40698016) (w 0x15c3e4802900d2 0x9dc70687d68223 0x1a43df800b0fa6 0x1a622f80aa8017))) (q (q (w 0x2e00581111121 0x11841f9806900f9 0x122427f82f907fa 0x63c00580d11542) (w 0x14446334069899e 0x25dc17c807d82de 0x1a43eb80570f92 0x147c01487b5072e)) (q (w 0x2a0c3df40698016 0x3062034c89100d2 0x1a8c005851f05f2 0x2ae44880690fa6) (w 0x34405781930ba1 0x2c448851f074e 0x1f5a088c0690fa6 0x2ac08880031272)))) (q (q (q (w 0x2c44880690fa6 0x8bc0bc86b280d3 0x122427983f307a2 0x32c44640ab81a2) (w 0x1efc24f869701a2 0x141411d41118016 0xbba0afc5970896 0x27c2e980d30c2a)) (q (w 0x1a6c05785c50326 0xe9c0688003042a 0x1f5c26786ab0016 0x44403480290156) (w 0x8be5988922813f 0x2d2411dca031759 0x8dc3ea4255869a 0x5bc13d80d704aa))) (q (q (w 0x1eec1ef87c91786 0xe5c04f838905ea 0xb641d380d10f6a 0x2ac3eb81110016) (w 0x95204fc02900d2 0x1f240b6827b01ae 0x1f5403d8191003a 0x64c0ca82170426)) (q (w 0xf7c5e182431cee 0x1ed41cb87bb0006 0x44400582d9099e 0xa403480ab0fae) (w 0x57c2c94111813e 0x2134190816f02bf 0x44434d80af14f6 0x2ac3eb82d9013e))))) (q (q (q (q (w 0x27e014800b072e 0x17f40c98ecf0fa9 0x34434d83890ba2 0x1a403f800b074e) (w 0x52a055c09f0fa6 0x2ac3dd80af8bf2 0x27c3e9806900fe 0x2be05780688157)) (q (w 0x184c1e28e9f0fad 0x34424c80ff0df6 0x2ac3df809f0fa6 0x5b41f884968223) (w 0xe6c00e8e9f0fae 0x199c16086fb078a 0x1efc06887b50cc2 0x4d43ea81110156))) (q (q (w 0x1f4c07f80690052 0xd0c05f414b813e 0x1f5c0b685d515d2 0xf1c1cd8e9f003a) (w 0x3443da8397078a 0x44405587bf0016 0x52c17881d70da2 0x2bc09a87d501fe)) (q (w 0x7604f87d30052 0x114c1f889a90691 0x74540892709b6 0x4443da839701fe) (w 0xa405781350faa 0x76034809f0fa6 0x1084014ce4d05e5 0x1a607f81d315f6)))) (q (q (q (w 0x1f5431c86a51ac1 0x1f4c00e83a700d2 0x6d200ec7bb013e 0x1fc200ec01d0156) (w 0x8c169405d80ba 0xb82034c0db022a 0x18e44dd409f8d2e 0x3a1411c40af9576)) (q (w 0xf9427240bf9d1a 0x19dc5a7811189d6 0x4562e785cd076a 0x4545a7866b0221) (w 0x173c1da83bd170e 0x15c6858870822b 0x64e17a838c8297 0x8f20cac2a50239))) (q (q (w 0x256a0dac2a50532 0x13d443e42178a5e 0x1bec2ee8a5e846f 0x52213cc66301fe) (w 0x9f62678e290392 0x49a166c9a3188d 0x24b41668bb50a82 0xb3e1ac8026824f)) (q (w 0x22f42ff8ba51169 0x269c5c042d3831e 0x36ac5a186330cca 0x7842fa42d983a6) (w 0x180c0f341e187b6 0x138c08287d685cf 0x294c6a641058e42 0x16b431c875d18a6))))))) (q (q (q (q (q (q (w 0x17f40cd88b5116e 0xe5e10081fb0bfe 0xe6626c844f09ad 0xa1c31a8dcb1535) (w 0x72c0e98dc68737 0xe9632e86d68747 0x69e30c81a70b85 0xe9e43282d7116d)) (q (w 0x5321d7c0331129 0x204c508414d8d4e 0xda40c943b58d4e 0x1bf21dfc1910327) (w 0x1f2c0b48e4b0316 0xd643c986370722 0x18cc228826d0582 0x23b457f82f105e6))) (q (q (w 0x204c2da426d83a6 0x1d4a1e1c8bf07de 0x330c3708797086a 0xf2e34886bf0c4a) (w 0x2aec1ac8d67116d 0x1afc1f785791642 0x18ac190825e87b7 0xf0c1ed8d4d12da)) (q (w 0x22fc1f78dfb0d7e 0x27040988d4c84bf 0x1a9c6fd86bf1026 0x21721e1c8bf07de) (w 0x3a040a68dfb1762 0x3c00a803e829b 0xf6e57f889c807f 0xee20d9c1b3003d)))) (q (q (q (w 0x188c3d443df8c72 0x15e468f8eaf00a6 0x4c006895d002e 0x18e40f0400d8c96) (w 0x29fc40c84708027 0x2b40c88639127a 0x7860198d4480a7 0x287a1f1c1df19c5)) (q (w 0x14ec72843e583a6 0xa9432d43e78a96 0x18fc11943ed8c46 0x153429e84710146) (w 0x8ce01f856f1886 0xd221f8c66b0c99 0x9ae675891504d6 0xd265f289e90f59))) (q (q (w 0xa8411e43f38c72 0x1bcc1c886c70c8e 0x5c00542a18de2 0x1bc436280110036) (w 0xfe6353856f18be 0x18cc07a88f31a5d 0x37041f282f3078a 0x25aa1fdc56f03a6)) (q (w 0x15a42d043fd830a 0x4400e440d8a72 0x11dc008c01b002e 0x39540c88be514fe) (w 0x1a9405740178c72 0x18a432b401b8ade 0x6c1ee80110906 0x3c00a800a8037))))) (q (q (q (q (w 0x15d4008400b8032 0x65c244840d0b46 0xe1410940af89f2 0x95c00683f903ce) (w 0x99c2b78eaf057a 0x190440c8c210016 0x3624481910cb2 0x57a0cbce7110c1)) (q (w 0xa220afc32b0a5e 0x420f3c96d06ae 0x317423642578796 0x237c74a8ba704cf) (w 0x57c46880df088a 0x5720afc2b9185e 0xad406b80dd04aa 0x974144435791ba))) (q (q (w 0xbb41b28a24870b 0xd741bf828504c2 0x165c225873f0e92 0x30e42c98eab184a) (w 0x5bc2978b0f17c2 0xa16283850884c3 0xbdc17782930971 0x94a149c52f01be)) (q (w 0xd6c6e5839f11aa 0x183c195816706f6 0xbde2fb801084a7 0xc4a1b2c0970021) (w 0xb9469943138d8a 0xc4c00884770c7e 0x1a9c2b781791266 0xc4e1908c5a85cb)))) (q (q (q (w 0x421cfc6331701 0x1afc6fd89c10262 0x32b411541318d4e 0x106c465422b8572) (w 0xdfc6e584090c0e 0x37dc13f8787096e 0x1cb408e87070472 0x66c032804501ee)) (q (w 0x4640898c5d0602 0x5bc06f8e951436 0xbfc05082b9099e 0x232c6e543dd8d56) (w 0x37dc13f85f906fe 0x1943968239023a 0xc040cd80fb01ee 0x286c46f8c5d0232))) (q (q (w 0xf740b780df1d2a 0x1aac17f80a10572 0x21c4297822a81f7 0x3ec06f800b0262) (w 0x28409c811281f7 0x27fc09888be8273 0x3ee00580fb10ca 0x16fc1d887330359)) (q (w 0xb544c285330492 0xcac4ea813d01c2 0x122435940e181be 0x6b66fd83e6827b) (w 0x310c0d680e10465 0x6b411943dd8ade 0x3ea119c56f1886 0x124472443dd87ba)))))) (q (q (q (q (q (w 0x310c2928d93096a 0x15bc35383dd01be 0x4c445240fb81f6 0xf76430800b0656) (w 0x2294129c0d504a5 0x3a541ee813105a2 0x227c005816f0572 0x227444c886110e6)) (q (w 0x15341fc43dd81f6 0x2294195837b06b2 0x14842e38169035a 0x21841ee84f30912) (w 0x1f440e040fb81f6 0x20742d985ed0f0a 0x6320d6c5a91692 0x266c45481ad1692))) (q (q (w 0x237c08c80ad008a 0x22b40b780df18d2 0x30bc03f88a71156 0x101c4a680ac808b) (w 0x63647483210656 0x6b61f780e1117d 0x23020c6c5f90319 0x524468804301f2)) (q (w 0x3ec02281ad031a 0x83c1718310808b 0xc843c7896d0c4e 0x122407080ad11d2) (w 0x3ec02282770016 0x137414980ac808b 0x2e7c0cb877d10ca 0x11607d86ab008a)))) (q (q (q (w 0x3541948d390e15 0x175474a811704e6 0x227443980ff0da2 0x80a070c16f112e) (w 0x3fc30086d11d2a 0x22640b780e1114a 0x225c44e8873113e 0x38607d804510c2)) (q (w 0xc4207cc54f1b3d 0x2d40598087012e 0x36bc26b414982fa 0x1ebc262865f0d72) (w 0xd6c06a8d431752 0x18045d386d100d2 0x229407f82b91aba 0x2274439889f01f2))) (q (q (w 0x3ec0228861112e 0x94a070c0e10b0e 0x183c300802b02de 0x227c44c876f114a) (w 0x3e644d886110e6 0x21744c0863f142d 0xb8c107801081f7 0x2c307819b0eba)) (q (w 0xfb407d88a50912 0x17e444d80f90912 0x114430889d01c2 0x2ffc256852a808b) (w 0x18c1ab892281c3 0x2b14225808f184a 0x2f0c06b823a81f3 0x65207dcb49069a))))) (q (q (q (q (w 0x41c088417d8362 0xb141c488590156 0x272088c6850d0e 0x1a0c008809d91ce) (w 0x13a42758d1f07d6 0x2574121818d820e 0x160c1c287dd077a 0x16d446481b90eba)) (q (w 0x9aa0cac03f0d4e 0x34e41ad8dcb0152 0x12bc13d40a98782 0x24fc24a80e10606) (w 0x386478835b18ae 0x38201fc03f0b69 0x20741a68b490142 0x2682070c5a902de))) (q (q (w 0xe041e080a9048a 0xd3440e80e10153 0x235c2d4816f1692 0x1fc0ca803f11a2) (w 0x123403d821a807f 0x6c60b4814f032b 0x18c46e802d1291 0x3aac612844b1246)) (q (w 0x5bc031ca91158a 0x14bc6c280a100fe 0x22402041c18d96 0xfdc4ae80a3036e) (w 0x1d403c80aa8113 0xea440d87dd0112 0x35c28188dd04aa 0x9ec234844b1246)))) (q (q (q (w 0x5bc5488ac51786 0x14bc6c281c11742 0x28403f803f0d96 0x1a0c04e8d4c807f) (w 0x41c1f584eb1a3e 0x1f744ae8243020a 0x1d742c18385077a 0x22640986a70372)) (q (w 0x46408986110521 0x1d0c3818e8d0e96 0xe041ad82450e8e 0x1e5204ec0a106f6) (w 0x44c57780250046 0x1d1c3a18e8d0232 0xd3404e832d064a 0x6c42d480a11692))) (q (q (w 0x16d445f8089116a 0xfc45c8813116e 0xea40b0403f808a 0x6e434d83850222) (w 0x2de419841058d4e 0x2b9c07186190ebe 0x2074491822f017e 0x28403f8ac5069a)) (q (w 0x14bc5e185a91742 0x5b40ca87e481c7 0x41443380e302d2 0x21942da88710b06) (w 0xfc435880310d2 0x2d2404e403f808a 0x22a407085a9069a 0x1fc45680ad1336))))))))) (q (q (q (q (q (q (q (q (w 0x3e4548409d82de 0x229c0b7809d0a5e 0x65c45588ad10ee 0xfe03f8045007e) (w 0x153429e81010021 0x15bc62184f31c6e 0x1f9a070c03f013b 0x18fc4f440e38d7e)) (q (w 0x24cc107884b0022 0x12241848577075a 0xfe022803f01c2 0xef4055895d0319) (w 0x1d742c187dd070a 0x3863538d450372 0x2262c181050111 0x230c0b7852f00c5))) (q (q (w 0x18e2678089112a 0x248c11785b911b9 0x14bc2c98a910896 0x2e8444a88cb02de) (w 0x38403185b10bf2 0xfc2da84cf0142 0x540554063808a 0x18c044c019001e)) (q (w 0x2242c1810480c7 0x14bc5188a9681c3 0x21c407084dc81f3 0x1142da806310ca) (w 0x18e04e8089007e 0x22dc455852f1219 0x4062fc88a881c3 0x41600383e9103e)))) (q (q (q (w 0x22aa061c2fb0185 0x40644a80c30202 0xf1c6ed87b70ac1 0x294406282fb0792) (w 0x98445c88a7198e 0x28408085b101c2 0xfc0228105015a 0x30c43240e180c6)) (q (w 0x38603180e110c6 0xfb43ae80f301e1 0x17e445484890372 0x18c07082770632) (w 0xfe022803f0112 0xfac008863f1879 0x257427481071a3e 0xe143ae83bd01a2))) (q (q (w 0x2d2405440638372 0x5bc2d4881d069a 0x1214400826a8153 0x2074054832d064a) (w 0x226c2d48b49069a 0x20342c187dd00c6 0x21840b784cf113e 0x20342da88a5113a)) (q (w 0x18a054c03f008a 0x11440685830fba 0x227405485f91136 0x27401f8899007e) (w 0x126c0008d1880c7 0x3fc2ea8e4b177a 0x72c00f4001869a 0xcfc5de81b51a46))))) (q (q (q (q (w 0x34c0328a630042 0x6e434d8113022e 0x5bc07f8873101a 0x207400040a990c2) (w 0x2a444d85f90b52 0x6439886102de 0x20341f6857701e1 0xc42054c8990912)) (q (w 0x83c07189330822 0x226424480a90aee 0x227403188970002 0x42000c045007e) (w 0x366c008403f8af2 0xda414485f7008b 0x40c886a71032 0xa5406240638016))) (q (q (w 0x37c03181290926 0x2a6000836f0142 0x4ea006c00d0b8d 0x2a4c4528c410ab6) (w 0x2c1b78b61069e 0x35741ac8873113e 0x64444c8063112e 0x18e054889d0002)) (q (w 0x19046ae835907f9 0x12240068659112e 0x2c000819100c6 0x224406400b8152) (w 0x2c2e283be801b 0x4e43a140018002 0x18e1ef88708017 0x297c2c180f50de9)))) (q (q (q (w 0x431c8b7b0396 0x35f41e9895e8113 0x101c05689ad1a9e 0x2a600086390d4a) (w 0x2240548c690359 0x219470688628153 0x42044c0890152 0x19f41f986450906)) (q (w 0x2a672a856f1576 0xfcc4f486db0ddd 0x22431c86a50912 0x42044c00d0002) (w 0x31631c893d053e 0x164435b855b1575 0x314056852f0daa 0x29fc58584690c2a))) (q (q (w 0x18e419a8be50ca6 0x224000800d0322 0x2260008089002e 0x37ec1e5893d0021) (w 0x1d403c813481a3 0x21415180b481c3 0x1a9451340b582ea 0xf8c33e808c81c7)) (q (w 0x277c167408d8d4a 0x9fc1528299127e 0x248c15a86150caa 0x3aac234855b0896) (w 0x2840b78a910b26 0x3c62978d850c72 0x1bd407e80f514b5 0x2dec28581cb0b06)))))) (q (q (q (q (q (w 0xa640ef82188203 0x431c8100820b 0x3442a80ac8203 0x41e00081010112) (w 0x314c11e82c70269 0x1a6c547834707c6 0x1a942d688f70372 0x30c07841118026)) (q (w 0x41c000800d0d96 0x3c4061886281e3 0x156c1b340c38202 0x40406188a7198e) (w 0x29fc06240c38002 0x64a062c1910c72 0x185429786dd0642 0xcd4132865300a6))) (q (q (w 0x30c17a81910c72 0x14e04480010d4a 0x442061c22504ad 0x5a40a340f1801a) (w 0xc543558b9f06fa 0xa9c6d1825b0636 0x27a41f98651036a 0x1044008848314fe)) (q (w 0x395405480c301e2 0x4352800d0c72 0x14c00b80530112 0x1450140538002) (w 0x2bbc43a40058e72 0xd6c13f87430426 0x320c66f816706ba 0x66c01582ff02de)))) (q (q (q (w 0x2294195860f0c02 0x1aac06288610772 0x14c44c8873113e 0x3772015c0010c72) (w 0x36c06a8a5f18ee 0x2e3407f8d5d0ab6 0xac44b82b906ce 0x402988730bae)) (q (w 0x38c0da89ae8057 0x1a942bb8a6d1256 0xac044ce550c72 0x14da015c00d0002) (w 0x392c1b38a630ab6 0x5bc07f85d5022e 0x40444b88731132 0x22402980010056))) (q (q (w 0xd9a061c00d0002 0x5a423488991676 0x64419c8be5002e 0x225c061886105ea) (w 0x34000802b0202 0x334c378400180a6 0x37041ac80f5078a 0x5e3538d671c8e)) (q (w 0x138c33f83c505b1 0x29da015c6a709ca 0x30e19380538d76 0xbcc57f8359073d) (w 0x19fc54e40c583a6 0x15bc47680c5078a 0xae2b7802b01ea 0x31634d835103fd))))) (q (q (q (q (w 0xae2fe84f30055 0xc04086872d1a4d 0x49404a40e3879e 0xafc20b40958afa) (w 0x327a078c2f305e2 0x844056410185d6 0x33d466788c8820f 0x22d2088c0010bfe)) (q (w 0x17f42ff88b71982 0x4d6219804e824b 0x21a209cceb30021 0x2c7c46841479d7a) (w 0x5bc564800a82c3 0xd741ad800101be 0x582005c359164e 0x42fe81111982))) (q (q (w 0x37ec1e5803e82c3 0x2cba01fc6a71642 0xc66f8dbd1cce 0x2c9c0b0800b007e) (w 0xd6c0008359001a 0xaba005c4cf06ba 0x85c5198dfd085e 0xfe19582b90086)) (q (w 0x28ca021c0c11a51 0x165a0b0c52f1b52 0xdcc7558593044e 0x3043a487bd02c2) (w 0x36141ae835b0142 0xc20c6c6cb0a5e 0x16a4675819f034a 0xc60e98afb0f36)))) (q (q (q (w 0x337c2d8832d0319 0x2c01f84cf0006 0x2e000835b06ba 0x17fc0c6832d19bd) (w 0x391c0ce846c8327 0xd741ad80a10572 0x17f40e981fd0046 0x2bac02141959ad2)) (q (w 0x65e1ae835b0e0a 0x65c0cf881f1151 0x74c0fe8023032a 0x2b445685fd1ad2) (w 0x41ac8407020e 0x16c400141958016 0xd7401f818d035b 0x24820c6c07f06b6))) (q (q (w 0x20ac0fe884b0396 0x29e436e87ed0492 0x1fc0c6823f065a 0x14bc0058359001a) (w 0xd6c1ae8195007e 0x40ca81930002 0x3af458f88708017 0xd642038129001a)) (q (w 0xd7a0c9c00b031b 0x8aa0cac2390ed6 0x5720d8c52f01be 0x3a2c51986dd148a) (w 0x1d6c19841c18a5e 0x7f40d7c1af0e5e 0x1b2c2978d850b6e 0x12e20e0c1c1060e))))))) (q (q (q (q (q (q (w 0xbc20ffc7cd148a 0x70205cc2c10172 0x14bc0ff81b1035a 0xd7c05f876a8383) (w 0x1b7412481fd03a2 0x87c29781ff0142 0x23c2b24203843a 0x362a108c3b107fe)) (q (w 0x7f417781d101ae 0x28410182470496 0x6c40e0852f03fe 0x1b74016815c8383) (w 0x74629780f91466 0x12e20d7c5ff035d 0x80e29782ef02ba 0xbc4259815d1449))) (q (q (w 0x7ec101810d073a 0x14bc6c285b7035e 0x74418381b10d96 0x7ea0d7c1c10bfe) (w 0x6f2012c02f004a 0x73401284b90042 0x74418381af16d2 0x6c4365852f1b0a)) (q (w 0xd7a010c1c10bfe 0x10bc1d887710ec6 0x17fc2978a330dba 0x1ecc10840258002) (w 0xd7c3b2876b0ee6 0x9412582b511ca 0x42ff84cf0a5e 0x28ca012c21d043e)))) (q (q (q (w 0x2392017c0f9005a 0xbc12582ef005a 0x133c0e08021004a 0x64c297800b0002) (w 0x9c48388688043 0x23c0b485910ab6 0xbc468980f51d56 0x1b5451286b70206)) (q (w 0x16dc0ae83211a46 0x36141ac800d03a2 0x17fc2fe86cb0a5e 0x382c106802d00fe) (w 0x198408140258002 0xe6426c8271079a 0x1dcc3c18cff0762 0xd7c3b287690ece))) (q (q (w 0xb4012821f043a 0x382c10685fd0bfe 0x84094807f0926 0x4050800b0326) (w 0x18cc57988b68017 0x1adc32e86f7004e 0x1b5c29982ae8043 0x8c021402f8db2)) (q (w 0x251c1d1839703fa 0x1ef40008359116a 0x142a047c8b90182 0x3e645b863901fa) (w 0x160c010808f0f36 0x2c1ac83c30d4e 0x2ec28940fd8002 0x158c6228953092a))))) (q (q (q (q (w 0xd741ad80a101fa 0x22e46e587b30e4e 0x160c010808f17ba 0x2c1e188a70d4e) (w 0x229c092800106b2 0x36b2047c00b0002 0x23c6638a5105f6 0x2c45c8dcb0f66)) (q (w 0x9241d181fc811f 0x8439486d7116a 0x1fc45386a70b06 0x2ee1e1832d0002) (w 0x33041e28a51114d 0x17fc45b88b505a6 0x23a07ec0010bfa 0x229c1da88650176))) (q (q (w 0xd6400580fd00fe 0x1b1449980108017 0x317c353856f0de2 0x18e41a48da2811f) (w 0xac46840bb8912 0x10c30080ac8207 0x22a40118ba3019a 0x2bec0fe80490cca)) (q (w 0x35a40e98dc10bc2 0x31cc31986390632 0xd6404788ad0aee 0x2011c0010142) (w 0x6fc16d40438206 0xac75988c08093 0x18e433e866d0002 0x1bc436280110de6)))) (q (q (q (w 0x4a42b786a718be 0xaa4189402b84ee 0x2bec20288690db2 0x1adc0068add0002) (w 0x1bc437986390c66 0x9dc094856f0d4e 0x18e4021802b8056 0x4a4662856f0de6)) (q (w 0xd6400582770046 0x19f436281388047 0x2a43788cf50cda 0x400686a70ade) (w 0x2ec18c404398be 0x400685fd0086 0x1a9c2b78adc8087 0x7f40ce884a8177))) (q (q (w 0xeb4495831903a6 0x8c11f80bb0aee 0x341ac800b0086 0x8e49f800b8002) (w 0x18cc1e280f519a9 0x74c1f2840b05e6 0x8c07c80bb8d4e 0x3d62c1800b0002)) (q (w 0x3e659080bb0bc5 0x2e0a081c0010b06 0x2844e180c31d0e 0x496365852f1b0a) (w 0x19f436281390005 0x1bcc378863f0cda 0x49409cc6a70002 0x2ec1d3852f03fe)))))) (q (q (q (q (q (w 0x3d4081800100fe 0x4941d340f58016 0x21920c9cd7f1ace 0x160c07a419d876a) (w 0xc34732827481eb 0x74c08782f2835f 0x43c10041b19ad2 0x2c641418b830106)) (q (w 0x6c445b81af116a 0x22e41bf80a101ea 0x41bc825f064a 0x21a2087c0230016) (w 0x46b388d11666 0x6f416b8062837b 0x5341b4887080c7 0x536000800d0006))) (q (q (w 0x5320dec1af0005 0x21a2031c07f00c6 0x94454b414d86d2 0x4366b481d3021a) (w 0x1fc08681bd0299 0x400580630d4e 0x36140ff80830b06 0x18c365852f0326)) (q (w 0x43c00080f50016 0x229a041c10f033a 0x2c0418129127e 0x24fc12f408380fe) (w 0x2c0008379065a 0x18c08140f58106 0x37f2031c07f0252 0x4e409441038572)))) (q (q (q (w 0x1b6c0948583021b 0x2c00680630206 0x1fc07a8083047e 0x3d4094819d0002) (w 0x5a42e3408380fe 0x3d6041800b06fe 0x2aec188867d18a1 0x6c418c86a51caa)) (q (w 0x3d41bf81691a62 0x15dc00580830002 0xac07c40f58106 0x403f81290ade) (w 0xac5ab814c8057 0x15bc005800107f6 0x20c03f80f50252 0x20e66081108057))) (q (q (w 0x3d65128d25055d 0x8e015802301f9 0xc8406c816511a1 0x270c0f789b91296) (w 0x3e62fe88cb19ea 0x17143d1813f0251 0x21a407c83691d7a 0x3f42fe800b001a)) (q (w 0x3e601180010056 0x19bc06c8ad70159 0x26e44a5886707ae 0xc346db8bd30be2) (w 0x344e181cb03de 0xac2ff85fd0016 0x18e435280230002 0x330400140d981f2))))) (q (q (q (q (w 0x44600084cf021f 0x72c6e2838705d9 0xbda09cc30d0d36 0x219c3e0836915aa) (w 0x83429783a90272 0x3640888129080e 0x3f401180f90d4a 0xac2ff800b001a)) (q (w 0xdfc0a640238002 0x2c18c85c702d2 0xac02180010bfa 0x6bc454400b8046) (w 0x10c00580a901b3 0xac2ff802304ee 0x2172005c001001a 0x3a8a011cb2114aa))) (q (q (w 0x1ef40b083771d56 0x2f843a387030f3a 0x16c42c6402b8a5e 0x8c0af40438056) (w 0x74c1ac83751ada 0x8e000800b1ace 0x8c46886930409 0x19043cb4023801a)) (q (w 0x2a63538e8101a2 0x8e474680f71875 0x235c1cd40f78142 0x62c57c80f71b7a) (w 0x3401180a902de 0x5a011c0010016 0x40aa80f78b06 0x1fc00080230006)))) (q (q (q (w 0x3a0467d881e8047 0x3e420188a881f3 0x8c45588ad015a 0x8e03f800104be) (w 0x97c011818d00c5 0xfc20b40238002 0x35fc061812504c6 0x14bc2c786cb1b0a)) (q (w 0xa341408042807f 0x163c3658d8500fe 0x400580438a5e 0x199c15f80f48187) (w 0x2dbc02940f58cc2 0x343c07a82ed082e 0x163c3658d8503a6 0x340a340538a5e))) (q (q (w 0x3e40d6805281f3 0x2c01f80c30252 0x82029c07f0002 0xd6c1b8802f0b06) (w 0x219414386a706b2 0xafc62280f48043 0xf9420582ed08a2 0x74c45c80a10042)) (q (w 0xbe43282871a1e 0x343c0178ba10061 0x22e445b88a7076a 0x2c03f802300a6) (w 0x250c05440238002 0x101c46888ab1d02 0xa34140802a805f 0x3e4015c52f0b1e)))))))) (q (q (q (q (q (w 0x340fc8cf5005e 0x2c2fe85ff1196 0x5746c640538002 0x382c1068025005a) (w 0xac02980258252 0x232c017852f0b1e 0x7cc0fc8cf501fa 0x3401185fd0bfe)) (q (w 0x4d2011c00b0002 0x294c01380110cda 0x16b40d78ad90b06 0x1a94005827f0002) (w 0xcca016c0230c72 0x440f5862506ee 0x3ab449e83590ab6 0x9fc6fd8ccf01a2))) (q (q (w 0xa017c6390d4a 0xb401788c91c32 0x1fc011800b001a 0x386442a402d8002) (w 0x41c05681af1636 0x8c2eb800d005a 0x1bca016c00100fe 0x18c09483590b06)) (q (w 0x1fc0118639005a 0x13a016c00104be 0x15e42c8801108d2 0x2b640d7810d0ab6) (w 0x14bc011863904fe 0xb401f80430252 0xc03f80010016 0x1fc0058001007e)))) (q (q (q (w 0x846bc402f805a 0xed4307832b1c32 0xe9c0058281005a 0x1fc45380230bae) (w 0x9a010c02f0002 0x188400886c50af2 0x18e456c81af11ea 0x12c44818742807f)) (q (w 0x170c2e0877703ee 0x169c32a81a50c2a 0x18e413f850b091a 0xa1c14088b910f6) (w 0xe9c005828d0fde 0x8401f88b50bae 0x8c016807f114e 0x283a021c02f0002))) (q (q (w 0x19540d2861515de 0x142c24681cb0b4e 0x10c5f0874316f6 0x1fbc010803f116a) (w 0xe9c1468281050e 0xbc43d88b9114e 0x9fc000807f005a 0x8c31c85d70016)) (q (w 0x175c06c81068043 0xd644e18110805b 0x8c203802d0106 0x2c01081f30bfe) (w 0x98c5b7402d8002 0x444012402f9386 0x163c01581d1005e 0xb4365852f1b0a))))) (q (q (q (q (w 0x840f985ff0046 0x8407e80010016 0x82011c2330043 0xeac5f44025813a) (w 0x398418c80310cb6 0x33418e8b1b091e 0x8c45680ad07c2 0x9fc355828d0502)) (q (w 0x401082770016 0xd1448983908047 0x9fc1fd801706b2 0x21c475785870016) (w 0x8c094856f0136 0x4010800d04ee 0x18e472a801a802f 0x23442fe80168037))) (q (q (w 0x26c4388eaf0036 0x3401181290ade 0x9dc005827f0002 0x9fc17240178042) (w 0x2aa011c0170016 0x15dc0b1814900e6 0x27fc0c1891719d2 0xf84247801704fe)) (q (w 0x2c14686ab004a 0x4a2005c0010042 0x8400582770046 0xabc1d2881c8017) (w 0xd641f2401792a6 0x867568b210c66 0xd741ad832b09a9 0x7f403681968047)))) (q (q (w 0x2f12012c1d31ad2 0xdc411a80170a62 0x8c00185b1004a 0x227c1ac835b06ba) (w 0x16bc0e9800b10e6 0x12200bc00102de 0x1b6c19082b70d36 0x2ec1e082ed0006)) (q (w 0x229410a80171906 0x2c00686ab0042 0x74c35384cf06de 0x227444c85830002) (w 0x178016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14228070440),(1,1026874047126208553),(2,119989651124392436487471108),(3,16979255381),(4,4612140932571314167849),(5,14228070485),(6,1736867),(8,14631420108),(9,15503253544),(11,69521499737576675662954561),(13,1040455223410557101),(14,9798992004),(15,792724804889280552),(19,137454457438398),(20,61029270994966),(25,1876181),(26,4161183751),(27,8744783630414852522182),(28,6936718953624573739141),(29,170158797496146445116884420550341129740320),(30,139104932773974),(32,7231862344207974834228),(34,119860593295533),(38,7637843850511506276487),(39,1071982619355881648),(43,2040001),(46,125354191388688),(47,8191223660772775305358),(48,17614360195763416514307347751828004868),(52,29140413759493),(53,3911007016940120309782),(58,9195020328),(60,9195003944),(61,9731907624),(62,309517049934625066598818914345),(63,66527433515093),(68,127008693829672),(69,15101239504),(70,127008492609576),(71,15101255870),(72,68177841807427),(73,135254829965474),(74,986377388769288244),(77,16980386007),(78,1843415),(79,7859159749997756579892),(80,67),(81,981902929958592674),(83,986405429000274068),(84,1139536614235848756),(86,138552828133500),(87,15101239456),(90,936843839980765224),(91,15101296855),(92,2550308883),(94,68177841971287),(95,14942277077604128309252),(96,1751958533525987372),(98,1031422182813761588),(99,137454054760658),(100,123709958037649),(101,81922609545268),(103,468401852191678500),(112,127003392024616),(113,257521753752053890361208266773),(114,10000425012),(116,117107988783156),(117,10000310324),(119,14295408692),(120,3910997999294297194518),(121,123710025072726),(123,968331101401948201),(125,170161290143531123540903015246019990650901),(128,982955826473932659667153264663),(129,68723033874473),(130,1040432680737505320),(132,529901207450737291282978316430),(133,1843413),(135,8523364089305783238697),(138,74962108710752326002180216),(141,118761685901447),(142,828759099466383400),(143,57181517570118),(144,990895282853142580),(147,986407080080089250),(148,14362001472),(150,999903580948439182),(151,74961702819330658663039017),(152,16980304034),(153,15101255815),(155,887265758219247657),(157,2535563674878206250424884085129269),(158,123709823836320),(161,1103488024330076322),(162,139103053660244),(165,136897519861824),(167,123154966519841),(168,76170850058410522416980130),(171,68725651234869),(172,37782843027600637939752982),(173,37480611406061045452939286),(177,999887088072663092),(179,562985691106353184),(190,828757448319205416),(195,12953198727),(196,4575346525265165926444),(197,2751725575),(199,2040039),(200,12953460776),(202,163427430323335017709246136324),(204,47834393460768),(207,463926289976598566),(211,4612154448320548741165),(212,2109620688964945342835172097466404),(213,10773132750418941878276),(215,127008962502697),(217,6494033127949890265128),(218,102266460979240),(219,90718635196456),(220,125905154768936),(221,1117010363385380884),(223,125905692565556),(225,125905155432500),(226,9187446902900583858229),(227,1026915284114505769),(228,139102516093015),(231,7859236316688711581841),(234,1117016417478754424),(237,1117018609722662951),(238,14631444613),(239,127005338427432),(240,9298194958170220077161),(241,95668719894569),(242,126455045472297),(243,139102650998946),(244,105565531840553),(246,1012672734978306524923184807953),(248,990910679573217332),(250,118478567708925634168864814),(259,101716034101288),(260,91820295004200),(261,15503843504),(263,15101288656),(265,828759099600830504),(266,136352328261673),(269,7674575205773469614132),(272,12953550993),(273,9150521906049252991096),(278,116561051025472),(280,8032143720095996112946961548836881),(283,1121520017039089871),(284,1823994134176776196),(286,102266259734690),(298,170161290143531123540902929677075100090372),(300,123709353992340),(301,138554371768461),(302,125907236134964),(307,1182079702824743918615197957918186139373699076),(310,40877675840954088595761761595001479190),(315,123703179010133),(316,56631493320757),(317,32040260898990309553471508),(318,139096341921879),(322,53882311630898),(324,14429814946),(325,15503966401),(331,97318524297256),(333,549493036447866899),(334,990898032773185684),(336,4990044757898965057589692461219880),(338,11879686184),(341,125908041441425),(342,106114751537192),(344,11879456808),(350,13758898349),(353,12550823988),(354,12013690932),(356,15052975560844552863820),(357,116556286443604),(358,118761551675525),(365,9002857885867223318580),(366,9002857885867223187508),(367,9002839868169239298100),(368,9002857882567748780084),(369,13892944034),(371,74357424381469331744473255),(372,15973752895),(378,106115287646248),(379,135253756313790),(380,136901613223976),(382,136903559659584),(383,136352328261685),(386,106115490070690),(389,1139536058171293783),(390,15504023718),(391,262474118076930293647676858374),(395,123709823869143),(396,8486515701484524347494),(411,32038969482774016138862596),(412,869295894025207860),(413,932349587208978577),(414,15503843494),(415,1098981124422664244),(416,15502729255),(417,32039855012066195602448405),(418,106115557072948),(421,9335178503470135394356),(422,544992186538917895),(425,16979959860),(426,16980090932),(432,490925348289355796),(433,106115691282594),(434,119860458823823),(435,15503966295),(438,74961518356394068535197816),(450,1031442525322494004),(453,37782916828106973918961705),(457,846764700742025268),(458,127008022847654),(460,47834259382294),(461,14905446628855235551270),(464,15503999174),(470,1818799),(471,8486511197329034125408),(475,117112150016204),(487,468396903785209861),(492,16711983320),(493,69521056542781569648369686),(495,16980435159),(496,9150598488138068394000),(500,1139537163924217958),(502,125908041441320),(503,1139533865389334624),(504,16443621598),(506,1139536064412590180),(509,8302003164270700249129),(510,8301904132362797957282),(512,1139532766280695860),(515,8322211925),(519,15053020595190753755202),(520,138553767764175),(523,3910998008641085620268),(524,932334193106534532),(526,136904567349432),(533,802221719300356454291347898377),(534,9335047914476721348704),(543,262470492037476332792856092678),(548,1787965340110987268),(555,15503966398),(556,136903425425472),(557,247607957346947703477348139014),(561,136354408792184),(572,138555176222816),(610,563017027187785773),(611,563003286044237856),(614,9261364524272049627284),(616,2515281263461055152098503842873376),(622,8486529200182671515712),(627,123709890871429),(628,14497276039),(632,1121517267924459716),(645,15503999191),(648,68723839295520),(651,463922444504784918),(653,53329065574417),(655,16712114228),(684,1108007568621101203),(716,136903760986196),(725,76472675126447617643716628),(727,562985690569449504),(738,12953559092),(746,5838733332),(763,16510574782),(768,68723839246356),(775,68723839246372),(777,53332421566486),(782,563005484933161020),(791,1139523418150256802),(839,136903559659604),(840,16980549684),(843,16443416628),(845,16443547700),(855,562985691710398505),(858,16711876792),(872,57181517570055),(877,12819202210),(889,15973728446),(895,16712106200),(897,1751958533056086060),(898,1769972931565568044),(902,3252489),(904,3350793),(905,2150150839201171137847782577160196),(906,468400752277372945),(907,3285261),(911,1117010919383163000),(913,846777894210412596),(917,3350817),(919,3252517),(920,16980435119),(928,9002839868169843277876),(929,1783483730447679532),(931,1819512527466643500),(936,3285297),(942,15369609380),(951,16980418613),(956,3318085),(957,864770299802419233),(960,3252551),(964,14942340130748496445506),(966,14610298737421724516418),(968,103915527094324),(971,1139514621251829812),(978,3837377684774383362065),(984,17593662578695),(992,127007351906466),(994,1022420481855488052),(1005,3984965149811403989012),(1006,14429610036),(1008,1108007566808727604),(1009,7859141735599918301236),(1027,123709555343565),(1031,1013430876934635713),(1034,136354073288824),(1038,3837386691975785865248),(1039,16980418612),(1041,16712106197),(1043,118211795263540),(1045,97317651882036),(1048,1117012568181407864),(1058,66498779337645338905329716),(1060,999903582894784564),(1061,95669055668276),(1063,1098981675520647220),(1064,1139534415548137524),(1066,139103724388404),(1067,12818505781),(1070,16980418780),(1078,2150190453584585937947240675246101),(1111,722988418740655753939327975428),(1126,15101255893),(1137,51682885672982),(1139,125909249400884),(1143,563003286044123168),(1150,1794261),(1156,1013427576855248936),(1157,29140413915141),(1159,16712106209),(1161,1134995625105686592),(1166,1116981226327769152),(1168,855780697969049745),(1169,32040039506532928642973762),(1173,127008492585122),(1174,14430150863),(1181,968390481070620756),(1184,563003285440167968),(1187,110016861820443816769265708),(1189,3557064724),(1191,139103590645948),(1192,139104663568468),(1193,262470492037476332793191841836),(1195,68723839180817),(1198,968383332164452484),(1207,1108004270019068039),(1208,118761551667347),(1211,16712106168),(1226,1139544861043294370),(1227,4026966036),(1228,118761551667348),(1238,139104731644126),(1244,4026966052),(1248,16980336855),(1253,860256252667011104),(1255,3800484171886811750438),(1257,97311141625888),(1258,563000536660975669),(1261,53332622934081),(1269,16711868629),(1272,6308945990),(1277,309517049934625056153391317009),(1278,73752924623181822760534108),(1279,68725181521973),(1281,1787965337157812228),(1286,999903583431557270),(1291,1139534415615606868),(1307,14765744338),(1308,139103590695076),(1312,105561505751093),(1316,53332152950804),(1318,7181320242),(1321,135255903920318),(1327,3557081110),(1329,5838544903),(1331,29139205685253),(1332,6912925703),(1334,135255903944891),(1338,1117016417612955768),(1340,436884902009708561),(1345,2040021),(1352,563003285440168001),(1353,106115557081250),(1355,563003285440184340),(1366,9076870067985173766183),(1370,1121517267924459668),(1373,16779108574),(1378,563003286044188704),(1386,1695937),(1389,1040455223477338247),(1390,1108007566875918498),(1391,436884902143975441),(1393,1108007565802176674),(1396,563003284902903825),(1399,218257487486980),(1402,106115355779234),(1404,46731995906053),(1407,495453140527947798),(1411,562985691710398496),(1415,8389484636),(1425,436900846203306001),(1426,1026926830597570722),(1428,16980287681),(1436,10805051408),(1439,8412688191693260423366),(1444,3837386693622905561120),(1445,118761685926095),(1449,137454927274174),(1452,936845490254913669),(1455,106115489988768),(1459,1108016364176818321),(1464,136905708314840),(1466,16980287693),(1467,936844940499099788),(1469,130857387614374),(1470,16779231407),(1473,262463237744544753136515039236),(1475,1117010915222388856),(1478,459414994304696340),(1480,35737282281494),(1490,15504023750),(1491,56629211316271),(1494,14610384306913283522592),(1500,1842020080779714564),(1502,25389877416323669033009156),(1505,55531511914501),(1510,123709555335328),(1511,68726724976693),(1513,15503769766),(1521,129757875929264),(1525,468429892825489444),(1528,1013431976446263501),(1536,4575283464424686755886),(1549,122609238278208),(1553,563003285842878496),(1554,563000535318634528),(1556,15101255873),(1558,712771),(1560,999903583431557262),(1562,9187469459386929922181),(1565,53330676203540),(1567,81920126361622),(1574,428359293447726618612752400430),(1580,35736879546385),(1583,15101190334),(1585,923334691372802184),(1588,563003285440045109),(1593,15973753022),(1594,1695934),(1595,51682885386247),(1597,127008962683044),(1600,16980557999),(1601,563003284097843253),(1602,9187478468785342161058),(1605,16712106199),(1606,436884902143926289),(1613,16980582615),(1622,563000534513369133),(1626,47834259144711),(1628,262469584826535226615670341654),(1633,139104597156028),(1635,6308946005),(1639,16980435134),(1640,12751593567),(1644,1013430876934627488),(1646,29139809861637),(1647,53330676514864),(1657,35738288988177),(1658,1035953266741813289),(1659,1116968032187777040),(1661,12684271669),(1665,477438192128532521),(1668,5839044627),(1670,47831507533831),(1674,123709958095061),(1681,5838782483),(1685,6308945958),(1694,1022438075987951764),(1695,252559716987521837668862312452),(1696,7896165820435117408342),(1697,1769950940997263366),(1704,262470492037476332790507159556),(1706,495453140527923222),(1707,269902968640626434002379194434),(1708,454899300049502253),(1710,5838979125),(1711,851233660249382929),(1715,56629010014249),(1718,544994385696464934),(1719,17614238573116594006839822205619388460),(1721,8275485590898055752009130818682912),(1723,1842008535035191302),(1724,2398355985748044619813),(1725,468430992672546863),(1729,15101313237),(1731,56630687973383),(1737,1013431426019229760),(1742,1135015968889602150),(1743,1843420),(1744,16980435157),(1754,2040033),(1757,14966947936),(1759,12027628455864977121286),(1761,127008961650707),(1765,1819512527936544812),(1768,68726724984883),(1769,16779108577),(1777,47834460594229),(1778,76171477247726622942167160),(1781,16980582607),(1784,262474421489161483201370275844),(1789,16980304079),(1795,135802438254779),(1798,53332153114677),(1802,55529364168745),(1806,56630687735849),(1812,16980435031),(1814,1139544860908699810),(1815,114362028630178),(1818,1134986279256858657),(1821,136351857418281),(1822,1116998823077412880),(1824,9335151509363719110844),(1827,56628405936150),(1829,2147663877),(1831,53332152754193),(1838,12953518242),(1842,15504023687),(1844,1010196854899879905402200621122),(1849,1139533859148005463),(1865,14905446628855168466976),(1866,3557031941),(1872,144294180267732053650733324581469654499332),(1874,8449613206687674122437),(1881,134155788370125),(1885,7674638256168252833927),(1886,14429986978),(1892,1139547059529613432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753631 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x337c2d782810075 0x1dbc44d402182de 0x2c44f80011a06 0x330c09580108047) (w 0x1b6c17182c3063e 0xd4c348834b0f2e 0x3435f83ad0046 0x1752011c00b113a)) (q (w 0x3a4a012c1d3079e 0x9411c402b8736 0x21cc44f85af0056 0x436881d31a46) (w 0x8c452816f0016 0x5c44b8899113a 0x156c69540238016 0x5c44b81d30046))) (q (q (w 0x5e0058001113a 0x251a011c1a30351 0x30401387bd0d6e 0x40c0d18d7906b2) (w 0x22942c1860f0656 0x5c005889f07be 0x18bc00840258002 0x1cc41b5857d0b0a)) (q (w 0x1a940068ccf135a 0x370c38940278c72 0x40c0d181a11136 0x9c452860f0656) (w 0x2c44f8025112e 0x225a012c001002e 0x22640128017021e 0x2c8a013c00b0002)))) (q (q (q (w 0x40430987890abe 0xc941ae8dcb0e86 0xa3453c8c8d15d2 0x502015c1710b5e) (w 0x2c43c880cb02a6 0x121c0438b771d76 0xd9c2be85850022 0xac3f581751056)) (q (w 0x940138855114a 0x4439889f001a 0x5e00b800b1132 0x226c62f8a1710b9) (w 0x46b38d0306b2 0x285a012c00b113e 0x941a9885105c6 0x9600588a5001a))) (q (q (w 0x1afc0128dd31139 0x9600b800b114a 0x5c1fd8359011d 0x18cc17440278002) (w 0x225c07f8aff05e6 0x5c00581d3004e 0x93416d40278002 0xfc400d8215049e)) (q (w 0x15dc55d86810c72 0x6c1b388968037 0x31cc49583590d5e 0x9c44e86390aee) (w 0x2c00686ab004a 0x5e00b800106de 0x294c008847f009d 0x1a940d781e304de))))) (q (q (q (q (w 0xf4c732830d0c72 0x22742ff889b174a 0x2c00080170bfa 0x146c11087ea802f) (w 0xd142d8826d01c6 0x1a9c49d80f70006 0x17f4439800d099e 0x74c005801710c2)) (q (w 0xda4668400d8002 0x225c07f8d2b15fe 0x22742fe81d3001a 0x2264000801710c2) (w 0xa2c430400d8016 0x342c1800b002e 0x2c00b822c8037 0x34ac55684da804b))) (q (q (w 0x115c5a9855b0cfa 0x18e435280ff004a 0x2c00d8897001a 0xd64154838c801b) (w 0xfec49d812f068a 0x5c43086ab01ee 0x4005889d0bfa 0x34ac01483da8037)) (q (w 0x74c00d889701fe 0x34000889d0bfa 0xda463940018016 0x218400680010c72) (w 0x30ea000c00b002e 0x5bc15c8ba704ce 0x3629f80108017 0x3a544cb83230015)))) (q (q (q (w 0x5400e400b82de 0x28a007c019001e 0xb34093895d12e2 0x1384007892d09de) (w 0x2bbc52f401589de 0x127c3538014802f 0x2ca00ac5830002 0x660ba8c6306ca)) (q (w 0x11ec008401b8562 0xac46318019004b 0xa67208a38804f 0x20c2013c175004d) (w 0x326c6fd89c103ce 0x6c3fc402b801e 0x20c200dc81519ee 0x2d2c093836d1332))) (q (q (w 0x3c24f84ef0e3e 0x14bc4518525005b 0x1bc2015c02b11b6 0x322c33685831396) (w 0xbe01586a302de 0x1a8c073896f0389 0x2ad461a849f09ee 0xa940224031893e)) (q (w 0x19c45a58289146e 0x149427b86a30d5a 0x3a92015c02b001e 0x3c098403b8b02) (w 0x10e017803f91b6 0x63c0178c9b11a1 0x1844e740458086 0x1f6a024caf90232)))))) (q (q (q (q (q (w 0xc8c02482811802 0x68c0b782d50652 0x326c45240498bf6 0x13e29280d3156a) (w 0x16ac452813709e1 0xbc021804f0a4a 0x13e022802b0bf6 0x2324642803b09e1)) (q (w 0x326c0078525114a 0xee027802f0086 0x23241b781e90839 0x37c024404f9936) (w 0x13c64d889311ae 0x10c022803b0a5a 0x201a015c02b005e 0x8dc18b80110906))) (q (q (w 0x27ac44c802f89ea 0x2dc201dc02b0a4a 0x27fc23c404389ee 0xee015803b1936) (w 0xac45e8525016d 0x1b2c0a5402b8076 0xc201dc4cf0056 0xc601584590a4a)) (q (w 0x116432852f10e1 0xac01d803100ae 0x1a8c021403189ee 0x2344297889c8077) (w 0xac75e886e8087 0x203a018c00f0062 0x21bc29284f30912 0xc401780310056)))) (q (q (q (w 0x1504008402b8a4a 0x1e40d9402f8aa6 0x1260078ebc8063 0x2bbc193832f0e85) (w 0x49c2a98010809f 0x3c277802d125a 0x228c634803e805b 0x12445e886f005a)) (q (w 0x126007823c805b 0x1e42029c00f06c5 0x3c5494061801e 0x1b60078ae280c7) (w 0x1062041c00f15b9 0x3c3e0408f801e 0x2ae00787e08147 0x2bd2058c00f0fc5))) (q (q (w 0x3c5b340b3801e 0x2ee0078338816f 0x2112060c00f1055 0x3c04940c3801e) (w 0x32e00784008127 0x2c92066c00f1095 0x3c71640d1801e 0x38e0078e2e81b3)) (q (w 0x397207ac00f0db5 0x3c14e40f7801e 0x17e007805e81f3 0x50a07ec00f02a1) (w 0x3c1444101801e 0x41e00788548207 0x2572086c00f0609 0x3c4ca410f801e))))) (q (q (q (q (w 0x466007821a8223 0xa82092c00f05c5 0x3c1fe4127801e 0x4be00781b48257) (w 0x222098c00f0709 0x3c04a4089801e 0x3e00780a8812b 0x2a60168c2910dd)) (q (w 0xb209ac9d51145 0x4d646d8135119a 0xac09a809b0059 0x46c047402b8152) (w 0x23e2a28010805b 0x7a40e282a50061 0x13a45be855905ce 0x1a8c0c781030b06))) (q (q (w 0x19c433686b500ae 0xae01584f70dfe 0x49c379864700c5 0x32e2018c6a5030a) (w 0x133204dc0ff0572 0x3441c840a98cda 0xcc0bb80d186d2 0x228c723886f0322)) (q (w 0xac45880ff1c1a 0x33ec1c84103919e 0x215c05788a30322 0x2474723802b1162) (w 0x21bc4678103117a 0x40e01588b101fe 0x5dc07b80fd16bd 0x46e0b687b081fb)))) (q (q (q (w 0x228c019819101f9 0xac4588e291c1a 0x49e71d80f681fb 0xaf402940fd81fa) (w 0x82c31e88310256 0x3dc71d81910cb2 0x3f445e8489041e 0x442029c86f0206)) (q (w 0x44207ecb7508c6 0x101c76489510aaa 0x40e2ad88b111b6 0xac4588a4900a5) (w 0x4ae298861c8223 0x45c5dc8135881e 0x5bc19588d3111e 0x231c458855f0aba))) (q (q (w 0x14c63488a30066 0x44406d802b0206 0x19c6bb8134826f 0x1fe44e9801880cf) (w 0x44409b806500ce 0xcc47e88c7102a 0x15742af8c691146 0x22c4469888f02de)) (q (w 0x14c01581030656 0x37c01581ba8033 0x6445e8d831146 0x14944ea41358ab6) (w 0xac08181690b42 0x360c451848900a6 0x4d42ad8019117a 0x123415882228033))))))) (q (q (q (q (q (q (w 0x22c66388a28207 0x6401584891162 0x132045c111117a 0x155407e404d87aa) (w 0x22c06f88a312a2 0x34f41d088ce81fb 0x136c1d983c5078e 0x45a088c4471062)) (q (w 0x164c292811100ce 0x131c06988d3111e 0xac458816f0032 0x236c1958033118e) (w 0x23f400d805301fa 0x19e04580df1146 0x20c422388ef081d 0x103a088c8d3111e))) (q (q (w 0x2ee408884251646 0x234c447801b00ce 0x5bc00c84c701b6 0x3f446d802b1162) (w 0x37c45188fd00a6 0xcc4638e150116 0xcac04580df1146 0x6602980fd11b6)) (q (w 0x22f412c8a751b05 0x34c06f88a30032 0x118c22b40198116 0x24a029c3690146) (w 0x156c1b4810d1c0e 0x2b5401780f880cf 0xe0c506408b96be 0xf445940a38166)))) (q (q (q (w 0x1e403a801c807b 0x6401582fc80eb 0x64015868e80f3 0xf44ff807881f3) (w 0xae07c802b0032 0x6402b8a8310c1 0x3e602b801880f3 0x124c00380450969)) (q (w 0x1e407c802b01be 0x2f346c985a4800f 0x640bc84ff0912 0x62003c00701f2) (w 0x51406c40459506 0x1a7c3458deb1902 0x1e600c8045114a 0x156c2af8c4d0105))) (q (q (w 0x442128df113e2 0xd641ae8c750bee 0x144461180db01aa 0x5bc61d869f160e) (w 0x11444e889f1132 0x3fc050800700f2 0x11600c818f0056 0x660228db50031)) (q (w 0x640158de3000d 0x1d0c1878016800f 0xfa446840178142 0x22cc59488628033) (w 0x1d0c20b84488057 0x11615c8157195a 0x22aa03ccdd105a1 0x544594083802a))))) (q (q (q (q (w 0x2f3c6ab815681b3 0x3f600a88a681f3 0x436003810b0631 0x22b2088c2b910d9) (w 0x5443b4135802a 0x4e673988be826f 0x3fc4a5815b132d 0xd8403c413f8572)) (q (w 0x91c4a54079865e 0x15440064141932e 0x50e00a88a8801b 0x9a00fc07b003d) (w 0x54003414580f6 0x1c6d08000828f 0x51c45588b30293 0x38d4156801e8297))) (q (q (w 0xc44dc81390336 0x45c26d855b0136 0x9a469f8a6300a2 0x35452f83590396) (w 0x2e3407f8d5d01b6 0x133c00c8091017a 0x1c0a5827d10e2 0x1fec0648138803f)) (q (w 0x136c0b5816f0ab6 0x34fc5318051022e 0x36c06a8a5f06ba 0x2445c680ff1aba) (w 0xc600384cf015a 0x1c0a5827d003e 0x26e40cd8d40803f 0x225c01583291ab2)))) (q (q (q (w 0x38a400f814101be 0x1c15c81470032 0x136c2ad80928057 0x297c4388d3f00a2) (w 0x3fc01880db01aa 0x1a94449821d171a 0xac00388b30032 0x9200fc01f028e)) (q (w 0x52400c40258902 0x33ca015c007028e 0x31ec464403186b2 0x2464dc8e150336) (w 0x6040488321071d 0x393c71d83590ff6 0x6400f86ab1aba 0x1c0a388b3015a))) (q (q (w 0x2ba049c02b10e2 0x2b404981391226 0xac00381471166 0x3541948b828127) (w 0x30ec0488a5f06b6 0x235c44980ff1aba 0x6400f816f19ba 0x51c01588b3015a)) (q (w 0x4e200fc093000e 0x22cc056801f0216 0x7e00381470056 0x2015c1470251) (w 0x246003802b0392 0x442049c001000d 0x2e9c05083290646 0xd6c08840c98572)))))) (q (q (q (q (q (w 0xe041bd89b90482 0x2840b7800b0192 0x22b2005c2b9174e 0x51c003800b017a) (w 0x3ca048c091003e 0x13e4244859b16ea 0x41f781c9085a 0x2460488007002a)) (q (w 0x342064cb590039 0xc1c22d85b10322 0x350c3b2835f043e 0x9e4368813f1af6) (w 0x235c44982b91aba 0x784438817701b2 0x7c00385d70002 0x24446b800b0122))) (q (q (w 0x42c45f40d1803e 0x1c048800101a2 0xacc0c380c881a3 0x387406840c982f6) (w 0x24400380d9003e 0x105c01a8016803f 0x3a5419b8116802f 0x90408e80651906)) (q (w 0xbfc66f819b04fe 0xdbc00386ab0c1e 0xac0b7801f0656 0xae00380a1026a) (w 0x45c2c58b0f0089 0x9a469f8a6318ee 0x3fc06d80d514be 0xae45c68c2d1aba)))) (q (q (q (w 0x3a8201ac01f0056 0x30b474a835b01aa 0x2904641832b171a 0xd40b7816706de) (w 0x32201ac01f0056 0x219c02e87f1091a 0xdbc520800a80bb 0x8a414d81948017)) (q (w 0x10fc2ea40918c16 0x1142af858b0a62 0x357461680910276 0xae4034861304f2) (w 0x3fc52f81d703b2 0x3262988e688123 0x36c6bb8bb90235 0x3440648d7281a3))) (q (q (w 0x24401540d195d2 0xd4005801f006a 0x2424431400b803e 0x31c008402b914e) (w 0x96466c80a9076e 0xaa01ac54909f2 0xae0058007002a 0x5ca01ac1790069)) (q (w 0x1cac040828f014a 0x1e9c3d587170ea2 0x3e4218844b0a6a 0x131404d80170dae) (w 0x45c283865f09b6 0x12c0228cb500a2 0x297c1348d3f008e 0xae46168d5d01fe))))) (q (q (q (q (w 0x2e3406f80db01aa 0x5e015800b003e 0x11e03c809b132d 0xd7c29a83ff01f1) (w 0x350c6bb87650f56 0x114142804701be 0x1a452f81d903ae 0x30b46ae80ff04f2)) (q (w 0x7c01580170572 0x30a445640178016 0x2bc44f402b90d6 0x22e40bf802b04ee) (w 0x2c003801710d6 0xae0698034802f 0x1d400e8adb0219 0x13e401a80ed01ce))) (q (q (w 0x11600384cf0002 0x3547508145029d 0xd6c47e80691ab2 0xae46ae80ff0c02) (w 0x21ec0008033116a 0xdbc520832b008a 0x7c0058017000e 0x1c0158000808b)) (q (w 0x10c4164402b8c02 0xaec5e78d77050a 0x53c7508255069a 0x36c06a88fd028a) (w 0xdbc520887b0656 0x22d42d481a70956 0x175c00083af0066 0x5c00580450056)))) (q (q (q (w 0x5c3008007003e 0x3cc68a402b803e 0x1c000854904b2 0x1c07e80d30056) (w 0x23a005c02b0016 0x180400b402b8a72 0xaa005c00b003e 0x15dc0198d150822)) (q (w 0x5640278e14802f 0xae406782b91216 0xcc0a181a30bfe 0xae0038137026a) (w 0x2022c75d0021 0x2c00f80070056 0x11e197809a8057 0x12e003810b0001))) (q (q (w 0xe2c00484310045 0x13e19580070bfe 0xcac45a887f0041 0x2c00f804f0066) (w 0x86255804b0056 0x68c0048beb0045 0x7c02380070bfe 0x84255802b0016)) (q (w 0x280c23582308013 0x299c06a80d11a1a 0x174037851b02da 0xcc00488b510fe) (w 0xac005801f0042 0x49c52040098096 0x2c00f86ab0012 0x42003c093000e)))))))) (q (q (q (q (q (q (q (w 0x1c2e280a7039e 0x17c0b181088013 0x942c280970676 0x3bc0c088fd0012) (w 0xb7a004c00706d2 0x2e00382c501d2 0x36fa00fc0ef0069 0x126c6918d090732)) (q (w 0x3fc05087811406 0x1c00f88b68043 0x21a400487f2803f 0xb40174009899e) (w 0x1c24f81f10fba 0xae4ab89528047 0x1c47386850189 0x11e0198000805b))) (q (q (w 0x171442787230039 0x84c08e8055000e 0x1a6c0dc82f50322 0xd54014404b800e) (w 0x149429788db0c3e 0x6e401988a30d36 0x1f144fe4029800e 0x16c31f8466809f)) (q (w 0x740878011009a 0xef403a8503170e 0x133c09887dd1246 0x6e43ae855b11a6) (w 0x255c6e5404d800e 0x22c42ae89fb0f12 0x11a44698ae9009a 0x164c4518a910896)))) (q (q (q (w 0xa6014803302de 0x13600381750231 0x11a401487f919ee 0xa601988a31522) (w 0x187c51c86830229 0xa420388db1162 0x228c0dc804b10de 0x236a014c0070066)) (q (w 0x228c292852f10ba 0x1a6c027404b8066 0x4b416e404f800e 0x745c388490132) (w 0x6fc0e180cd01ea 0x133c491850f009e 0x1a6c427855b11a6 0x393c458404f800e))) (q (q (w 0x1446af804e80a3 0x164c22580a115d2 0xdbc10a804b02de 0xcc02388a31522) (w 0x5d40b18222809f 0x156c02787f90182 0x5bc548859308d2 0xa401988a30096)) (q (w 0xa600380470142 0x236c4588007001d 0xcc4518029080e 0x253c46d400f808e) (w 0xcc45185250a5e 0x12e03385928053 0xa4025816d1c79 0x3c003886f0b8a))))) (q (q (q (q (w 0x49417b400f808e 0x1a6c75988e701ea 0x207c4524029800e 0xf2025c0070066) (w 0x1a6c02584071916 0xb2025c00f000e 0x19f45be80cd187e 0x166400380ff0052)) (q (w 0xcc430869f07b2 0x1a6c17c89768067 0xc43f6404f800e 0x1b433e82ab0de2) (w 0x11a42ad83ad0052 0x15c0198a91158a 0x322c34f804f02de 0x38a018c0070d36))) (q (q (w 0x6fc12e82e107d6 0x19f4342806d0de2 0x156c0698029075a 0xc424989db096a) (w 0x14bc34d869f07b2 0xc600380570066 0x34c155877b0225 0x1c12e802d07d6)) (q (w 0x33433e8b7c805b 0xb4014c0070052 0x218c07f869f07b2 0x3c02b80310076) (w 0x101c01e400f8096 0x1cc03b801c805b 0x14bc587807c8063 0xf600382de8067)))) (q (q (q (w 0xb82025c00705b9 0x1c1c94051800e 0x16e00380ee80ab 0x6aa02fc0070589) (w 0x1c28f4067800e 0x1b6003869680d3 0xb0a037c0070d35 0x1c0df4073800e)) (q (w 0x186003806080ef 0x1f7203cc0070e81 0x1c1a94081800e 0x24600380aa811f) (w 0x2ef2049c0070b89 0x1c0014097800e 0x26600380b08007 0x209a04dc0070175))) (q (q (w 0x1c06040a5800e 0x2a600380c2814f 0x332055c0070195 0x1c02040af800e) (w 0x2c600388ae8083 0x58a05dc00701c9 0x1c08340c1800e 0x31600380ea8187)) (q (w 0xbe2063c007067d 0x1c0dc40cb800e 0x33e00382f4819b 0x482068c007036d) (w 0x1c0be40d5800e 0x27e003809e81b7 0x22f2003c0070129 0xee00780470076)))))) (q (q (q (q (q (w 0x31d42fb80770089 0xbcc34f83590052 0x63c45b804f03a6 0xec453800f01fe) (w 0x3e0078047117a 0x3a014c0c50039 0xeb4057403b813a 0x1d7453a83ed008b)) (q (w 0x13e06684891b6a 0xd6462f81d51b3d 0x22c407f81db05e6 0x11c037890f009e) (w 0x3da007c00f0076 0x1cc024403b819e 0x2b40168ec8808f 0x13e00088a28093))) (q (q (w 0x22c2037c0fd1179 0x402440778002 0x29427780228093 0x2560ef83948047) (w 0xa014c0bb0051 0xa3438a40a5801e 0x36c0238098815b 0x7244384047820a)) (q (w 0x1e40e3409990de 0x231c1fa88c880f3 0xe40e340bb801e 0x62c72580208073) (w 0xf44273402181fe 0x2fc409e801d167e 0x122427981790102 0x3162b8800f0266)))) (q (q (q (w 0xe6007803900a1 0x156c05180591861 0x48c01c802911c6 0xe4405982a900e6) (w 0x24c0bf80f70202 0x3c03c803c8073 0x1c0c3968066807b 0xe64574802a80b3)) (q (w 0x23f4013849b0fe2 0x392c0328a63012e 0x30ec5c881170a22 0x4255816f1846) (w 0x3c0a188c301fe 0x9c00b88b4804f 0x3c0a1830b0002 0x28446380150176))) (q (q (w 0x15f40554027801e 0x23c092800d0022 0x19e06c800d96ea 0x1fec33487a50311) (w 0x25c0a282c10936 0x5bc25588fd09a2 0x3fc0b78e4b1876 0x184c5a4881d00d6)) (q (w 0x2f40e485a902de 0x1ae07f85f914d2 0x72403580170271 0x401380a100ce) (w 0x2d414b80ae80cf 0x19c01f88b080d7 0x133c0068ec8807f 0x3603388db007e))))) (q (q (q (q (w 0x51438289570fd9 0x8c47e813503ea 0x16a40b7881d1692 0x3ec13d403f8bf2) (w 0x19e0b785f90a5e 0x1444033803f009d 0x4d400680a102de 0x1b2c00b403f804e)) (q (w 0x19c062807680cf 0xfe01f80fd001a 0x2b7a011c0231161 0x2bbc08d406786ba) (w 0x1d1c2978bc3017e 0x5bc28880670e86 0x20408187f912ae 0x13c45888d30142))) (q (q (w 0x9c006803f0046 0x19e03582228047 0x22c4011809d00dd 0x7b44a94023807e) (w 0x35ba01fc5290192 0x2ba401f8593184a 0x16a42888b49103a 0x2eb201fc1710bf2)) (q (w 0x1c4388870d0192 0xb0424d8a4d007e 0x2d2408b8e4b012e 0x16a40b7881d1876) (w 0x17e453480ff00fe 0x1643bc842a807f 0x2d2408b8e4b1b96 0x53c4ab85110332)))) (q (q (q (w 0x22e447e81450fde 0x1fc02d80ff006a 0x13c2fc80a1007e 0x9c00685f900fe) (w 0x124c6c340358046 0xcb45748952807f 0x145a02cc35d02de 0x4ac015406b8abe)) (q (w 0x27ec035835d00b2 0x144447e801b01fe 0x5c45e816f1846 0x3436580270142) (w 0x6e011803511a6 0x16401f861d1aa1 0x3742888c2313f6 0x157c0b78a9701ae))) (q (q (w 0xae249852f13b6 0x1c060802500cd 0xac3fc8cf702ea 0x2a5c4ed80d30ab6) (w 0x124c46980a10a5e 0x34011801b009e 0x379200dc035004e 0x22f42bb8179001e)) (q (w 0xd400686cb0036 0x6e4ab8742801b 0x2f4c19e802f0151 0x77c030809e8047) (w 0x17c2518023040e 0x2f8a012c01300b6 0x31c020812f04b6 0x7406883bb03ba))))))) (q (q (q (q (q (q (w 0x1b4009802500ea 0x8a00ec00f00b6 0x384251800b0412 0x7403680470026) (w 0x4005c8fd0186 0x1fca00ec00d0106 0x51453180050036 0x45c2888b911c96)) (q (w 0x232c00f88fd02de 0x407f80150032 0x34ac1a084da800b 0x6607f83670ab6) (w 0x7400680a1000a 0x12c1038050800b 0x19bc34280610052 0x142c04a801316f6))) (q (q (w 0x22c400688cf0c72 0x2c4674013800a 0x27ea005c005001a 0x1c2fb87f906b2) (w 0x18a401b83d30022 0x234c4a084690caa 0x34c2c385010d4a 0x124c2678049152e)) (q (w 0x233c31c82cb02de 0x29b4057812f001e 0x156c3528639011a 0x133c024852f13b6) (w 0x284009800b0596 0x1e0068005119e 0x22f40068089119d 0x25da002c005000e)))) (q (q (q (w 0x14003c0cb00d2 0xd0c39780b0800b 0x1ac2ea8e4b0f1a 0x16a407f816d15d2) (w 0x1ec246804c8017 0x1374309800b0fca 0x219c07f801910d2 0x264007800510d6)) (q (w 0xec02780a1000a 0x2e00280150252 0x2c006c03b10dd 0x5c432400b800a) (w 0x724005803b000a 0x13c00280150252 0x33c48e809a8023 0x2c002801110de))) (q (q (w 0x12ac000800c8017 0x1600380050016 0x74c1798d7b01e1 0x17c01e4007800a) (w 0x5d40268b590062 0x22a005c0a7091a 0x36049805b02ee 0x4624680310099)) (q (w 0x2e4401085af0e85 0xc07f816f0a22 0x12009c00f000a 0x4c6ce4017815a) (w 0x29341e281cb03a6 0xb0424d8d090172 0x30ec6868e4b012e 0x1400180ff02de))))) (q (q (q (q (w 0x67c0034013801e 0x47c57f85db00ba 0x33d400481d31ada 0x3fc72780130032) (w 0x1400181c90142 0x31640024007801e 0x2400587ee8013 0x3fc355836f042a)) (q (w 0x260028015114e 0x16c004800d10c9 0x12003c00700da 0x1940264009814a) (w 0x3fc72781170ff2 0x5bc47e8815000a 0x21ba004c0091506 0x1c0048a83001a))) (q (q (w 0x2441188bc8013 0x1e085806d000e 0x123405b86331aa9 0x3fc0e980170fd6) (w 0x1bfc2fd88610b32 0x226c03480570d3e 0x1c02780010596 0xa003c005001e)) (q (w 0x2600780051c9e 0x14007800300dd 0x3625580068017 0x4e02a844101a9) (w 0x21bc005807d080d 0x445e888f11a6 0x560068005000e 0x21c0098b7700c1)))) (q (q (q (w 0x52009c01102ea 0x3040084019813a 0xf840c185770037 0x3403b80ff18b2) (w 0x21bc00a8019000a 0x322a00ac00d0002 0x22a200cc01500d2 0xb446188b500fa)) (q (w 0x1c00280150032 0xcc001401d801e 0xe0078007000a 0x2140ba80550021) (w 0x5c02280910fde 0x6434f802d0006 0x54050801d0bf6 0x7e002800703a6))) (q (q (w 0x4a00dc1750035 0x5c6dd87ef08fe 0x17ec0e98003003e 0x28400e8019005a) (w 0xe0038005002a 0x276c3f9855b0035 0xc45b80430012 0x6401686cb031e)) (q (w 0xe0068007002a 0x302004ce4f0009 0x123400880131836 0x219400487e51672) (w 0xe001801910c6 0xe0018db50029 0x3c0068001118d 0x2e614800a801f)))))) (q (q (w 0x3c2fd807f00ee 0x34001800700ae 0x2c458400f800a 0x2e0018057001e) (w 0xacc0f2892100c5 0x1fe40c383690442 0x2c00785d70012 0x26002800300ae)) (q (w 0x2c07f83690071 0x15c0078009117a 0x160028003000e 0x140008053119d) (w 0x1800d00ae 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  intro h12 h15 h27 h28 h44 h58 h59 h63 h64 h76 h78 h79 h91 h100 h116 h120 h127 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753631 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3987,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1874 37),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4088,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1187,(R u100 Z2050 100),(R u121 Z2941 121)⟩,⟨(R u27 Z528 27),(R (R Z1444 u76 76) u91 91),(R Z2272 u76 76),Z3322⟩,⟨(R u78 Z817 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1048 21),(R u101 Z1901 101),(R u120 Z2791 120)⟩,⟨⟨(R Z374 u136 136),Z4119,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1219,(R u121 Z2096 121),(R u121 Z3027 121)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1500,(R u101 Z2320 101),Z3415⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R Z2485 u128 128),Z3697⟩⟩,⟨⟨⟨Z87,Z4031,Z87,Z87⟩,(R u21 Z1077 21),(R u101 Z1940 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u1 Z420 1),Z4141,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2161,(R u121 Z3137 121)⟩,⟨(R u78 Z718 78),Z1533,(R u78 Z2362 78),Z3519⟩,⟨Z928,Z1758,(R (R Z2562 u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨Z479,Z1339,Z2217,(R Z3205 u128 128)⟩,⟨(R u79 Z773 79),(R u79 Z1582 79),(R (R Z2406 u15 15) u63 63),Z3604⟩,⟨Z972,Z1817,(R (R Z2616 u59 59) u179 179),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3992,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1018,(R u37 Z1880 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u78 Z291 78),Z4092,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1194,(R u120 (R u100 Z2054 100) 120),(R u121 Z2945 121)⟩,⟨(R (R Z562 u76 76) u91 91),(R u21 Z1452 21),(R u37 Z2284 37),Z3328⟩,⟨Z830,Z1644,Z2437,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4014,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1057 21),(R u37 Z1907 37),(R u120 Z2795 120)⟩,⟨⟨Z395,Z4125,Z395,Z395⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨(R u78 Z654 78),Z1511,Z2332,Z3449⟩,⟨Z903,Z1712,(R u57 Z2490 57),Z3747⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u127 Z2852 127)⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1282 u91 91),Z2167,(R u121 Z3150 121)⟩,⟨(R u78 Z722 78),Z1539,(R u78 Z2368 78),Z3525⟩,⟨Z934,Z1785,(R (R Z2567 u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4072,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1140 21),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z495,(R u27 Z1355 27),Z2221,Z3209⟩,⟨Z777,(R u127 (R u79 Z1589 79) 127),(R u127 Z2411 127),Z3610⟩,⟨Z989,(R u100 Z1853 100),(R (R Z2620 u59 59) u179 179),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z331 79),Z4098,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1205 u56 56),Z2064,(R u121 Z2976 121)⟩,⟨(R u12 Z576 12),(R u21 Z1462 21),(R u37 Z2291 37),Z3359⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1656 u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4021,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1062 85),(R u37 Z1913 37),Z2804⟩,⟨⟨Z403,Z4130,Z403,Z403⟩,(R u120 Z1227 120),Z2135,(R Z3102 u116 116)⟩,⟨(R u78 Z702 78),(R Z1521 u14 14),Z2343,Z3493⟩,⟨Z920,(R Z1735 u36 36),Z2541,Z3753⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2181,Z3168⟩,⟨(R u79 Z762 79),(R u78 Z1543 78),Z2372,Z3548⟩,⟨(R u27 Z944 27),(R u100 Z1796 100),(R Z2591 u116 116),Z3825⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4077,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1157 85),(R u100 Z2042 100),(R u121 Z2933 121)⟩,⟨Z505,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2252,(R (R u127 Z3260 127) u128 128)⟩,⟨Z797,Z1608,(R u79 Z2415 79),Z3632⟩,⟨Z995,(R u100 Z1862 100),(R Z2642 u116 116),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1040 u116 116),(R u101 Z1894 101),Z2771⟩,⟨⟨(R u79 Z343 79),Z4115,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1215 120),(R u57 Z2076 57),(R u121 Z2980 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u85 Z1482 85),(R u101 Z2310 101),Z3380⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),Z2462,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),(R u101 Z1936 101),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u1 Z408 1),Z4135,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u78 Z706 78),Z1527,Z2356,Z3501⟩,⟨Z924,(R u100 Z1752 100),Z2553,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z469,Z4159,Z469,Z469⟩,Z1335,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z769 79),Z1553,Z2376,Z3599⟩,⟨(R u27 Z956 27),(R u100 Z1800 100),Z2604,Z3870⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4084,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1168 85),Z2046,(R u121 Z2937 121)⟩,⟨(R u12 Z516 12),Z1435,(R u100 Z2260 100),Z3317⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u127 Z2420 127),Z3639⟩,⟨Z1002,(R (R u100 Z1868 100) u116 116),Z2649,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3988,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),Z2700⟩,⟨⟨(R u78 Z284 78),Z4089,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1188,(R u120 Z2051 120),(R u121 Z2942 121)⟩,⟨(R u27 Z532 27),(R (R Z1445 u76 76) u91 91),Z2276,Z3323⟩,⟨(R u78 Z818 78),Z1637,(R u127 (R u79 Z2427 79) 127),Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1049 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2792 120)⟩,⟨⟨(R Z375 u136 136),Z4121,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1220,(R u121 Z2100 121),(R u121 Z3028 121)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1501,Z2325,Z3417⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),(R Z2486 u128 128),Z3703⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R u120 Z2842 120)⟩,⟨⟨(R u1 Z421 1),Z4142,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1268 121),Z2164,(R u121 Z3138 121)⟩,⟨(R u78 Z719 78),(R u78 Z1536 78),(R u78 Z2365 78),Z3521⟩,⟨Z929,Z1763,(R (R Z2563 u58 58) u178 178),Z3814⟩⟩,⟨⟨⟨Z139,Z4069,Z139,Z139⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨(R Z484 u14 14),Z1340,Z2218,(R Z3206 u128 128)⟩,⟨(R u79 Z774 79),(R u127 Z1583 127),(R (R Z2407 u15 15) u63 63),Z3606⟩,⟨(R Z983 u91 91),(R u100 Z1845 100),(R Z2617 u179 179),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1020,(R u37 Z1882 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z296 u69 69),Z4093,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1196,(R u100 Z2055 100),(R u121 Z2973 121)⟩,⟨(R u12 Z566 12),(R u21 Z1456 21),(R u37 Z2285 37),Z3351⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,Z2439,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2796⟩,⟨⟨Z396,Z4126,Z396,Z396⟩,(R u120 Z1224 120),Z2117,Z3052⟩,⟨(R u79 Z660 79),Z1513,Z2335,Z3475⟩,⟨Z904,Z1729,Z2511,Z3749⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2168,Z3158⟩,⟨(R u78 Z723 78),(R u78 Z1540 78),Z2369,Z3545⟩,⟨Z936,(R Z1787 u36 36),(R Z2588 u116 116),Z3820⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4073,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1142 21),Z2020,(R u121 Z2930 121)⟩,⟨(R u78 Z502 78),(R u27 Z1358 27),Z2222,(R Z3210 u128 128)⟩,⟨(R u12 Z794 12),(R u127 (R u79 Z1595 79) 127),(R u79 Z2412 79),Z3611⟩,⟨Z990,(R u100 Z1855 100),Z2639,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1037 u116 116),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z332,Z4099,Z332,Z332⟩,(R Z1206 u56 56),(R u57 Z2067 57),(R u121 Z2977 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1470 u157 157),(R Z2299 u173 173),Z3373⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1657 u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),(R u101 Z1932 101),Z2806⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,(R u120 Z1228 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3103 u116 116) u128 128)⟩,⟨(R u78 Z703 78),(R Z1524 u14 14),Z2346,Z3495⟩,⟨Z921,(R u100 Z1749 100),Z2547,Z3755⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2188,Z3178⟩,⟨(R u79 Z765 79),Z1544,(R u78 Z2373 78),Z3550⟩,⟨(R u27 Z945 27),(R u100 Z1797 100),Z2592,Z3854⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4081,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1159 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2934 121)⟩,⟨(R Z509 u76 76),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u100 Z2254 100),(R (R u127 Z3261 127) u128 128)⟩,⟨(R (R Z801 u14 14) u15 15),Z1609,(R u127 Z2416 127),Z3633⟩,⟨Z996,(R (R u100 Z1865 100) u116 116),(R Z2644 u116 116),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u116 116),(R u101 Z1895 101),(R Z2776 u56 56)⟩,⟨⟨(R u79 Z344 79),Z4116,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1216,(R u57 Z2080 57),(R u121 Z2981 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u85 Z1487 85),(R u101 Z2311 101),Z3385⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),(R Z2482 u128 128),Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u101 Z1937 101),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z411 1),Z4136,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1242 57),Z2154,(R u57 Z3112 57)⟩,⟨(R u78 Z714 78),(R u78 Z1529 78),Z2358,Z3503⟩,⟨Z925,(R u100 Z1753 100),Z2554,Z3795⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u12 Z473 12),Z4165,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1336,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z770 79),(R u27 Z1554 27),Z2382,Z3601⟩,⟨Z959,(R u100 Z1801 100),Z2606,Z3871⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4085,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1170 85),(R u120 Z2047 120),(R u121 Z2938 121)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1438,Z2261,Z3318⟩,⟨(R u79 Z811 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2421 79),Z3641⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R u100 Z1869 100) u116 116),Z2651,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3989,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u78 Z287 78),Z4090,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1190,Z2052,(R u121 Z2943 121)⟩,⟨(R u79 Z551 79),Z1447,(R u37 Z2278 37),Z3325⟩,⟨(R u78 Z819 78),Z1638,(R u127 (R u79 Z2428 79) 127),Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),Z1905,(R u120 Z2793 120)⟩,⟨⟨(R Z376 u136 136),Z4122,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 Z1221 120),(R u121 Z2102 121),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1504,Z2329,Z3446⟩,⟨Z899,(R u101 (R u65 Z1703 65) 101),(R Z2487 u128 128),Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4035,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),Z1957,(R u127 Z2849 127)⟩,⟨⟨(R Z429 u137 137),Z4143,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1271 121),Z2165,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u78 Z720 78),Z1537,Z2366,Z3522⟩,⟨Z930,Z1765,(R (R Z2565 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨(R u78 Z491 78),(R u27 Z1352 27),Z2219,(R Z3207 u128 128)⟩,⟨(R u79 Z775 79),(R u79 Z1587 79),(R (R Z2408 u15 15) u63 63),Z3608⟩,⟨(R Z986 u91 91),(R u100 Z1846 100),(R (R Z2618 u59 59) u179 179),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3996,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1026,(R u37 Z1885 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4094,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1199,(R u120 (R u100 Z2056 100) 120),(R u121 Z2974 121)⟩,⟨(R u12 Z567 12),(R u21 Z1458 21),(R u37 Z2287 37),Z3353⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1654 u128 128),Z2444,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4019,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R u37 Z1910 37),Z2797⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,Z1225,Z2122,(R (R Z3099 u116 116) u128 128)⟩,⟨(R u78 Z698 78),Z1515,Z2340,Z3488⟩,⟨Z906,Z1732,(R u121 Z2516 121),Z3750⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1305,Z2169,Z3166⟩,⟨(R u79 Z754 79),Z1541,(R u78 Z2370 78),Z3546⟩,⟨(R u27 Z941 27),(R Z1788 u36 36),(R Z2589 u116 116),Z3821⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4074,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1144 21),Z2026,(R u121 Z2931 121)⟩,⟨(R u78 Z503 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2250,(R (R u127 Z3258 127) u128 128)⟩,⟨(R u12 Z795 12),(R u127 (R u79 Z1599 79) 127),Z2413,Z3612⟩,⟨Z992,(R u100 Z1857 100),Z2640,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1038 u116 116),(R u101 Z1891 101),Z2753⟩,⟨⟨(R u79 Z334 79),Z4100,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1213,(R u57 Z2070 57),(R u121 Z2978 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1475 85),(R u101 Z2304 101),Z3375⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1658 u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R (R Z2828 u56 56) u63 63)⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,Z1229,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3104 u116 116) u128 128)⟩,⟨(R u78 Z704 78),(R Z1525 u14 14),(R Z2351 u14 14),Z3496⟩,⟨Z922,(R u100 Z1750 100),Z2548,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u37 Z1973 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u12 Z462 12),Z4157,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z767 79),(R u78 Z1545 78),(R u78 Z2374 78),Z3551⟩,⟨Z946,(R u100 Z1798 100),(R Z2593 u116 116),Z3866⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4082,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1166 85),(R u100 Z2044 100),(R u121 Z2935 121)⟩,⟨Z512,Z1431,Z2255,(R (R u127 Z3262 127) u128 128)⟩,⟨(R u79 (R u78 Z805 78) 79),Z1614,(R u79 Z2417 79),Z3635⟩,⟨Z999,(R u100 Z1866 100),(R Z2645 u116 116),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R u101 Z1896 101),(R Z2777 u56 56)⟩,⟨⟨(R u79 Z346 79),Z4117,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1217 120),Z2086,(R u121 Z2982 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1490 85),(R u101 Z2316 101),Z3412⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),Z2483,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z414 1),Z4138,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),Z2158,(R Z3129 u63 63)⟩,⟨(R u78 Z716 78),Z1530,(R u78 Z2359 78),Z3505⟩,⟨Z926,(R u100 Z1754 100),Z2557,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨(R u12 Z474 12),Z1337,(R (R Z2196 u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z771 79),(R u27 Z1558 27),Z2383,Z3602⟩,⟨Z968,Z1808,Z2610,Z3872⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4086,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1180,(R u100 Z2048 100),(R u121 Z2939 121)⟩,⟨(R u12 Z521 12),(R (R Z1441 u76 76) u91 91),(R u100 Z2263 100),Z3319⟩,⟨(R u79 Z812 79),(R (R Z1630 u64 64) u160 160),(R u127 (R u79 Z2424 79) 127),Z3642⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R u100 Z1870 100) u116 116),Z2656,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3991,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1017,(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u78 Z288 78),Z4091,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1193,(R u120 Z2053 120),(R u121 Z2944 121)⟩,⟨(R u79 Z556 79),(R u21 Z1449 21),(R u37 Z2281 37),Z3327⟩,⟨Z823,Z1643,Z2435,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4013,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1052 21),(R u37 Z1906 37),(R u120 Z2794 120)⟩,⟨⟨Z392,Z4124,Z392,Z392⟩,Z1222,(R u121 Z2106 121),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u78 Z651 78),Z1507,Z2330,Z3447⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),Z2488,Z3746⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),Z1958,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z434 65),Z4145,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),Z2166,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u78 Z721 78),(R u78 Z1538 78),Z2367,Z3524⟩,⟨Z932,Z1782,(R (R Z2566 u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4071,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1133 21),Z2009,(R u57 Z2928 57)⟩,⟨(R u78 Z492 78),(R u27 Z1353 27),Z2220,(R Z3208 u128 128)⟩,⟨(R u79 Z776 79),(R u127 Z1588 127),Z2409,Z3609⟩,⟨(R Z988 u91 91),(R u100 Z1849 100),(R (R Z2619 u59 59) u179 179),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1029,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4097,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1204 u56 56),(R u120 Z2057 120),(R u121 Z2975 121)⟩,⟨(R u12 Z570 12),(R u21 Z1461 21),(R u37 Z2290 37),Z3357⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1655 u128 128),Z2450,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),(R u37 Z1911 37),Z2799⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R u120 Z1226 120),Z2126,(R (R Z3100 u116 116) u128 128)⟩,⟨(R u78 Z701 78),Z1518,Z2341,Z3491⟩,⟨Z908,(R Z1734 u36 36),Z2537,Z3752⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,Z3167⟩,⟨(R u79 Z755 79),(R u78 Z1542 78),(R u78 Z2371 78),Z3547⟩,⟨Z943,(R Z1789 u36 36),(R Z2590 u116 116),Z3823⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4076,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1156 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2932 121)⟩,⟨(R u78 Z504 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u100 Z2251 100),(R (R u127 Z3259 127) u128 128)⟩,⟨(R u12 Z796 12),Z1606,(R u127 Z2414 127),Z3613⟩,⟨Z993,(R u100 Z1859 100),(R Z2641 u116 116),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1039 u116 116),(R u101 Z1892 101),Z2770⟩,⟨⟨(R u79 Z335 79),Z4114,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1214,(R u57 Z2074 57),(R u121 Z2979 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u85 Z1478 85),(R u101 Z2307 101),Z3376⟩,⟨(R u85 (R u65 Z873 65) 85),Z1659,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4025,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u101 Z1934 101),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨(R u78 Z705 78),(R Z1526 u14 14),(R Z2354 u14 14),Z3500⟩,⟨Z923,(R u100 Z1751 100),Z2551,Z3757⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R Z1983 u167 167),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u12 Z463 12),Z4158,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1325,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z768 79),(R u78 Z1546 78),(R u78 Z2375 78),Z3598⟩,⟨(R u27 Z954 27),(R u100 Z1799 100),Z2594,Z3868⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4083,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1167 85),(R u120 Z2045 120),(R u121 Z2936 121)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1433,(R u100 Z2257 100),(R u127 Z3263 127)⟩,⟨(R u79 (R u78 Z806 78) 79),Z1620,(R u127 (R u79 Z2418 79) 127),Z3637⟩,⟨Z1001,(R (R u100 Z1867 100) u116 116),Z2646,Z3913⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u21 Z1046 21),(R u101 Z1898 101),(R u120 Z2790 120)⟩,⟨⟨Z372,Z4118,Z372,Z372⟩,(R u120 Z1218 120),(R u121 Z2093 121),(R u127 (R u121 Z3026 121) 127)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1496,(R u101 Z2317 101),Z3413⟩,⟨Z896,(R u37 (R u1 Z1678 1) 37),(R Z2484 u128 128),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u101 Z1939 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R u1 Z415 1),Z4139,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2160,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u78 Z717 78),(R u78 Z1532 78),Z2361,Z3517⟩,⟨Z927,Z1755,Z2560,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4066,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨(R u12 Z475 12),Z1338,Z2201,Z3204⟩,⟨(R u79 Z772 79),(R (R Z1577 u15 15) u63 63),Z2387,Z3603⟩,⟨Z969,Z1809,(R (R Z2615 u59 59) u179 179),Z3899⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z4087,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1182,(R u120 (R u100 Z2049 100) 120),(R u121 Z2940 121)⟩,⟨(R u27 (R u12 Z522 12) 27),(R (R Z1443 u76 76) u91 91),(R u100 Z2266 100),Z3321⟩,⟨(R u79 Z813 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u127 Z2425 127),Z3644⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),Z2662,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
