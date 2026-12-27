import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2752305 : Store4 := (node (node (node (node (node (lf 57349) (lf 1925307) (lf 1126020867820241050) (lf 3375425)) (node (lf 684626317392527492) (lf 99517749035156) (lf 1612349146651181094) (lf 3211631)) (node (lf 1237015) (lf 1630403) (lf 1007715) (lf 10469531676)) (node (lf 29140078370853) (lf 1695823) (lf 17249059068) (lf 12080144436))) (node (node (lf 1089541) (lf 3288719399) (lf 121510733455517) (lf 3424585)) (node (lf 1204243) (lf 12416622745) (lf 136904835915945) (lf 3449251)) (node (lf 1253401) (lf 1026937276964839618) (lf 3080313) (lf 1597470)) (node (lf 6641602578041397330052) (lf 14430150867) (lf 3547567) (lf 15302418532))) (node (node (lf 7231862348606289805445) (lf 3288719401) (lf 6107619359) (lf 3359063)) (node (lf 46732801122323) (lf 12550824091) (lf 8389501029) (lf 9663963152)) (node (lf 7969714099905612644488) (lf 127008023044231) (lf 16980599003) (lf 1335363)) (node (lf 8486285992611741450374) (lf 990910679573217476) (lf 3178789) (lf 14227955796))) (node (node (lf 1122313) (lf 11289668610479358230546) (lf 13134568224772871192612) (lf 3162467)) (node (lf 117108257235091) (lf 8523341883) (lf 7449927759) (lf 10201096216)) (node (lf 990878240020267148) (lf 1794255) (lf 140754468946140) (lf 16912449571)) (node (lf 8560118009301034123428) (lf 118211594469526) (lf 3162411) (lf 138553766936676)))) (node (node (node (lf 286739) (lf 401453) (lf 6241869853) (lf 3506497)) (node (lf 95118293082253) (lf 12819308711) (lf 128108608643271) (lf 3408241)) (node (lf 47830836387863) (lf 5704884293) (lf 679987) (lf 125354795368476)) (node (lf 88253503491431971867082756) (lf 14027448519) (lf 3187075) (lf 125356405981236))) (node (node (lf 2483200005) (lf 7449600047) (lf 139103053717661) (lf 3162443)) (node (lf 10403094675) (lf 16711622809) (lf 136355080093864) (lf 3187075)) (node (lf 1261021641035644936) (lf 1630279) (lf 141303956185273) (lf 15435874334)) (node (lf 1368103) (lf 14430134419) (lf 3326217) (lf 1925187))) (node (node (lf 4764803079) (lf 401453) (lf 2883676) (lf 3244381)) (node (lf 29138736029701) (lf 483357) (lf 8389500973) (lf 117657408552976)) (node (lf 7969822190145161560200) (lf 22012280900) (lf 9372081034554964132026) (lf 14362001443)) (node (lf 1333088032240467976) (lf 990910679573102740) (lf 3309861) (lf 139652204838996))) (node (node (lf 22541666164741) (lf 1532083) (lf 130307766132901) (lf 3391845)) (node (lf 86321931657349) (lf 11732696719070832476190) (lf 69826438291503) (lf 125354526933016)) (node (lf 10805805208) (lf 1053962173398220994) (lf 8523735103) (lf 98967321215016)) (node (lf 8560118009301034107016) (lf 136903762026649) (lf 3309867) (lf 136354877866086)))) (node (node (node (lf 1335429) (lf 892973) (lf 6241820701) (lf 3227973)) (node (lf 113261375774854) (lf 12819259543) (lf 131407143297191) (lf 3506545)) (node (lf 10268893331) (lf 6778560517) (lf 2056371) (lf 136349911810076)) (node (lf 95119098552453) (lf 13893165199) (lf 3260675) (lf 136351522422836))) (node (node (lf 11074084997) (lf 12819226791) (lf 1040475) (lf 3293515)) (node (lf 14161207443) (lf 136901614182553) (lf 909419) (lf 3416479)) (node (lf 88520954929289) (lf 5839052807) (lf 140754200232120) (lf 16912449566)) (node (lf 10847144907794593103878) (lf 51132995510293) (lf 3211543) (lf 16644595832))) (node (node (lf 10134560903) (lf 401425) (lf 15504023779) (lf 3318163)) (node (lf 46731190509573) (lf 1024053) (lf 139104127590605) (lf 138548129792016)) (node (lf 119857237680274) (lf 22012264456) (lf 8389615709) (lf 15435874339)) (node (lf 101716168335525) (lf 119311441748167) (lf 3309863) (lf 15772336214))) (node (node (lf 2751602697) (lf 29140480991253) (lf 1062977070778040484) (lf 3359079)) (node (lf 117108257235077) (lf 516145) (lf 131407143362735) (lf 136349643374616)) (node (lf 319523) (lf 7315628109) (lf 141304358887615) (lf 117659019165736)) (node (lf 10994736881380318609442) (lf 136354006204568) (lf 3391797) (lf 16644923512)))) (node (node (node (lf 1597575) (lf 15906218149) (lf 68725718556749) (lf 3293511)) (node (lf 7674566190327676371080) (lf 101167016493206) (lf 1071984270166769830) (lf 3252619)) (node (lf 14429659287) (lf 125908377247941) (lf 137454121795762) (lf 1335326)) (node (lf 125905424130181) (lf 5839167571) (lf 3416479) (lf 14228676692))) (node (node (lf 13221601413) (lf 16040583343) (lf 712735) (lf 3424597)) (node (lf 15944596496403) (lf 483379) (lf 1958123) (lf 3408255)) (node (lf 119307817394325) (lf 98531217821735768159698950) (lf 8389615707) (lf 12080021539)) (node (lf 15503532199) (lf 1531274456545656852) (lf 3424537) (lf 17047249022))) (node (node (lf 11208417415) (lf 97318457409680) (lf 59930162274341) (lf 3473761)) (node (lf 83418980732527781374738436) (lf 8389042205) (lf 1067481769849749676) (lf 10200834072)) (node (lf 6241361941) (lf 1679555) (lf 141304224768221) (lf 1335403)) (node (lf 128104447402121) (lf 118761685926086) (lf 3424553) (lf 126459138850916))) (node (node (lf 92919001325703) (lf 101716973625493) (lf 1892455) (lf 3178861)) (node (lf 117110136348821) (lf 581699) (lf 202317522370608) (lf 10469269532)) (node (lf 1368227) (lf 15906480325) (lf 140754603163838) (lf 15771959336)) (node (lf 1433763) (lf 1007707) (lf 3277117) (lf 17047576702))))) (node (node (node (node (lf 155653) (lf 1053944579064430754) (lf 1810525) (lf 3408193)) (node (lf 756688309476966532) (lf 101167217803412) (lf 1612345298024710182) (lf 3285391)) (node (lf 17044108140563) (lf 1728707) (lf 1007699) (lf 13087506460)) (node (lf 55528357437477) (lf 647239) (lf 17249059064) (lf 13087703092))) (node (node (lf 1409359877) (lf 7449485359) (lf 139103053766813) (lf 3457353)) (node (lf 1543675923) (lf 16711622837) (lf 136904835899561) (lf 3473785)) (node (lf 13745439023113) (lf 954875284410613892) (lf 3080313) (lf 14227767326)) (node (lf 8412490009117514285188) (lf 14698586323) (lf 3383707) (lf 15435874371))) (node (node (lf 1105927) (lf 401455) (lf 5839118367) (lf 3408215)) (node (lf 15944596496389) (lf 16845856923) (lf 7315693645) (lf 92368640737296)) (node (lf 7969822190145161576596) (lf 963883583311200390) (lf 16980598971) (lf 1597603)) (node (lf 1384489) (lf 990910679573217428) (lf 3195173) (lf 15772319828))) (node (node (lf 22541666164743) (lf 1482931) (lf 1603340847750348836) (lf 3309923)) (node (lf 99516339626131) (lf 4228243487) (lf 7449927727) (lf 13087473688)) (node (lf 990879889489035404) (lf 1925327) (lf 139105000063196) (lf 16912769148)) (node (lf 8560081976655523119240) (lf 136903762043093) (lf 3195179) (lf 139653278580836)))) (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 68725718605909) (lf 3522881)) (node (lf 112710479126669) (lf 12819308695) (lf 131407277777063) (lf 3441009)) (node (lf 47830433718279) (lf 6778626117) (lf 1666398938913718322) (lf 126454307012636)) (node (lf 88255274378863047984037892) (lf 16040730831) (lf 3195139) (lf 126455917625396))) (node (node (lf 4630683653) (lf 11879702695) (lf 139103053652125) (lf 3195211)) (node (lf 14161191059) (lf 101716973658265) (lf 136355080077480) (lf 3219847)) (node (lf 153933305790472) (lf 5839118407) (lf 141303956054201) (lf 876574)) (node (lf 56628003282983) (lf 14698569875) (lf 3178773) (lf 1597547))) (node (node (lf 2617434119) (lf 3288670225) (lf 1859683) (lf 3277149)) (node (lf 46730922074117) (lf 1024059) (lf 7315497005) (lf 125353990062096)) (node (lf 102814874558611) (lf 180324605132808) (lf 2072701) (lf 14362632278)) (node (lf 1333091880732508168) (lf 1761367) (lf 3326245) (lf 125358687682646))) (node (node (lf 1677795333) (lf 1466515) (lf 128108474179749) (lf 3424613)) (node (lf 99516339658901) (lf 17114325179) (lf 110621361574202983892762670) (lf 126454038577176)) (node (lf 10805772432) (lf 1679437) (lf 1720444884832075838) (lf 11274838056)) (node (lf 385069) (lf 136354006221012) (lf 3326251) (lf 138553901154406)))) (node (node (node (lf 1597573) (lf 11879686309) (lf 8389369933) (lf 3162439)) (node (lf 97316510998665) (lf 12013854871) (lf 1071984270166999238) (lf 3539313)) (node (lf 118207768879251) (lf 55531042086981) (lf 1859795) (lf 138548935098396)) (node (lf 125905692598437) (lf 16040714383) (lf 3293443) (lf 138550545711156))) (node (node (lf 13221568645) (lf 11745419407) (lf 745503) (lf 3342667)) (node (lf 14161240211) (lf 1116994424494424216) (lf 876643) (lf 3441021)) (node (lf 119307817394327) (lf 6912794631) (lf 136904768684216) (lf 17046683678)) (node (lf 11745435815) (lf 1531274456545771588) (lf 3227927) (lf 16912449603))) (node (node (lf 11208302727) (lf 97318524493969) (lf 8634112179769926238370) (lf 3375457)) (node (lf 46732801187861) (lf 368669) (lf 139104127590573) (lf 139647641436176)) (node (lf 119859250954395) (lf 647245) (lf 8389501021) (lf 15436374118)) (node (lf 128104447402149) (lf 119311441748119) (lf 3326247) (lf 136353804124246))) (node (node (lf 2751668233) (lf 3557072917) (lf 1044961022799544484) (lf 3408231)) (node (lf 117110136316053) (lf 21475344432) (lf 1076488969238724782) (lf 138548666662936)) (node (lf 417827) (lf 14027432133) (lf 140204578824383) (lf 125355600674856)) (node (lf 1433773) (lf 1794139) (lf 3473717) (lf 16912449643)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 68725718556701) (lf 3342663)) (node (lf 7674638247921714299016) (lf 104465954029718) (lf 1071983720075411622) (lf 3375481)) (node (lf 14429642899) (lf 117111747289221) (lf 2039929) (lf 11274616862)) (node (lf 99517413499013) (lf 6107603027) (lf 3449251) (lf 14362001475))) (node (node (lf 11074183301) (lf 16040452239) (lf 1040463) (lf 3473749)) (node (lf 29138736029715) (lf 1007675) (lf 1925347) (lf 3473791)) (node (lf 119307817394313) (lf 127008023109831) (lf 8523833435) (lf 12080930868)) (node (lf 127004935774343) (lf 119311307530389) (lf 3473689) (lf 117661971955796))) (node (node (lf 13355901063) (lf 1466419) (lf 1603340847750594628) (lf 3490145)) (node (lf 83418980840616371454885892) (lf 11658900732827557789724) (lf 1135037413930401964) (lf 10939990040)) (node (lf 88521223397517) (lf 1794253) (lf 141304224653533) (lf 1925283)) (node (lf 128104447385737) (lf 118761685926038) (lf 3457321) (lf 15301697636))) (node (node (lf 84122371432581) (lf 101167217918116) (lf 56631493189671) (lf 3260781)) (node (lf 117110136283269) (lf 680003) (lf 202317522370608) (lf 10940022812)) (node (lf 1466531) (lf 13758931085) (lf 140754603065534) (lf 136350717116456)) (node (lf 1532079) (lf 16846135515) (lf 3326269) (lf 138555109113976))))) (node (node (node (node (lf 155655) (lf 1417261) (lf 6241869909) (lf 3440961)) (node (lf 86321394720901) (lf 12819308723) (lf 1612349146650951718) (lf 3342703)) (node (lf 47830433718291) (lf 1859779) (lf 811091) (lf 116558702215196)) (node (lf 55528894308389) (lf 7449731143) (lf 17249042680) (lf 116560312827956))) (node (node (lf 2483101701) (lf 4228243495) (lf 139103053717709) (lf 3490121)) (node (lf 3422724115) (lf 12416524441) (lf 136355080093924) (lf 3506553)) (node (lf 1261021641035644936) (lf 1026932878448541828) (lf 3080313) (lf 14362001438)) (node (lf 8412526037914533249156) (lf 14295916691) (lf 3178761) (lf 15436636262))) (node (node (lf 1543577607) (lf 3288703017) (lf 8523538463) (lf 3473751)) (node (lf 29139004497941) (lf 1126004372998078618) (lf 7315693613) (lf 98965710602256)) (node (lf 7969822186296669536392) (lf 1035941177349128326) (lf 17114816731) (lf 14227767331)) (node (lf 22542605918217) (lf 972894631594852500) (lf 3227941) (lf 136353669906516))) (node (node (lf 1677795335) (lf 12550840499) (lf 125909316706469) (lf 3342691)) (node (lf 117108525670547) (lf 8523341871) (lf 8523735119) (lf 116558433779736)) (node (lf 4228112407) (lf 1794243) (lf 140754468831452) (lf 17046683683)) (node (lf 8560118005452542083208) (lf 119311441764505) (lf 3244331) (lf 15435915366)))) (node (node (node (lf 1106053) (lf 368677) (lf 6241820749) (lf 3547567)) (node (lf 95118293049477) (lf 12416508055) (lf 128108608413863) (lf 3457393)) (node (lf 10256524826167014998022) (lf 6778691653) (lf 2056419) (lf 10469859356)) (node (lf 88255274414894044026257412) (lf 14027448463) (lf 3227907) (lf 12080472116))) (node (node (lf 9463472261) (lf 12819243183) (lf 1135028616763637916) (lf 3244363)) (node (lf 10403111059) (lf 136901614280873) (lf 1925227) (lf 3375485)) (node (lf 153933305774088) (lf 6912860231) (lf 140754200363224) (lf 1925150)) (node (lf 56627600613383) (lf 8043744303020015894674) (lf 3227925) (lf 1925315))) (node (node (lf 4764917767) (lf 401449) (lf 6913040483) (lf 3211615)) (node (lf 46732801155093) (lf 434221) (lf 68726792429645) (lf 15771762704)) (node (lf 120407060603027) (lf 180324605132808) (lf 68727732019293) (lf 15301640227)) (node (lf 1333091880732491784) (lf 5839052823) (lf 3211559) (lf 126458199326806))) (node (node (lf 2751537157) (lf 12550824083) (lf 130307497435301) (lf 3457381)) (node (lf 117108525703317) (lf 17114325167) (lf 140203773452495) (lf 10201423896)) (node (lf 1335331) (lf 6241755205) (lf 141304358985967) (lf 13087604776)) (node (lf 876591) (lf 119311374647448) (lf 3277107) (lf 139653412798566)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 6241755165) (lf 3211591)) (node (lf 97317584773257) (lf 104465954128038) (lf 1071984270166999206) (lf 3359091)) (node (lf 10268893319) (lf 55531042021381) (lf 1859763) (lf 139648446742556)) (node (lf 99517145063557) (lf 14027440332) (lf 3326211) (lf 139650057355316))) (node (node (lf 10000375941) (lf 16040452263) (lf 712783) (lf 3375445)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1007723) (lf 3359103)) (node (lf 119307280507017) (lf 56630687948871) (lf 2056315) (lf 11274616867)) (node (lf 127005338443943) (lf 1531274456545771540) (lf 3277079) (lf 16913031292))) (node (node (lf 13355786375) (lf 97318390276241) (lf 1876069) (lf 3408225)) (node (lf 46732801122309) (lf 1024045) (lf 130307497500845) (lf 85772107743256)) (node (lf 119859250946194) (lf 12175328519692063703106) (lf 1711436586065690716) (lf 876579)) (node (lf 101716705222823) (lf 119311441649815) (lf 3375401) (lf 138552827412566))) (node (node (lf 79790579942186610048679940) (lf 1387137825643986964) (lf 1062975421309026468) (lf 3457383)) (node (lf 99516339626117) (lf 1597507) (lf 1144045712696787118) (lf 139648178307096)) (node (lf 811043) (lf 15906513101) (lf 140754603163886) (lf 126455112319016)) (node (lf 1532077) (lf 761947) (lf 3506485) (lf 16913358972)))) (node (node (node (lf 1597587) (lf 1062946280693858444) (lf 105181121517887267174711324) (lf 3375433)) (node (lf 7674638256168252850312) (lf 104465551376534) (lf 136904835916005) (lf 3408249)) (node (lf 14429642887) (lf 125907840311429) (lf 3080313) (lf 12080021534)) (node (lf 125906229502117) (lf 5704933395) (lf 3482023) (lf 14362894422))) (node (node (lf 13221666949) (lf 1450033) (lf 647199) (lf 3490133)) (node (lf 46730922074131) (lf 12819325083) (lf 2056427) (lf 83572547584016)) (node (lf 119309428072601) (lf 118211393151111) (lf 8523833403) (lf 548899)) (node (lf 15503581351) (lf 117112149942421) (lf 3490073) (lf 125358553464916))) (node (node (lf 13356032135) (lf 3959857203) (lf 1603340847750594596) (lf 3514795)) (node (lf 86321931657363) (lf 1564735) (lf 1957999) (lf 92369177608216)) (node (lf 720662262378037388) (lf 1925325) (lf 1153060609606910172) (lf 16643981347)) (node (lf 101716705222793) (lf 972895731106496662) (lf 3506473) (lf 15772450916))) (node (node (lf 92919001325701) (lf 101167217918100) (lf 61029808136231) (lf 3309933)) (node (lf 6641530511650192507012) (lf 811075) (lf 24696963120) (lf 92369446043676)) (node (lf 1859747) (lf 15906611405) (lf 140204511707326) (lf 138549740404776)) (node (lf 1925295) (lf 14698569883) (lf 3326271) (lf 139654620758136))))) (node (node (node (node (lf 286727) (lf 3288703013) (lf 8389369947) (lf 3473729)) (node (lf 95117487743109) (lf 12416606359) (lf 13208364209366475784230) (lf 3375473)) (node (lf 17044108140551) (lf 1613893) (lf 811059) (lf 117658213859356)) (node (lf 55528894275589) (lf 909391) (lf 3162371) (lf 117659824472116))) (node (node (lf 4630585349) (lf 7449468967) (lf 121510330736797) (lf 3539273)) (node (lf 10134659219) (lf 16711622825) (lf 128108541542568) (lf 3539321)) (node (lf 153933305790484) (lf 1026937276495052932) (lf 141303956185305) (lf 15301640222)) (node (lf 8412526040113556504708) (lf 14698602707) (lf 3293449) (lf 876611))) (node (node (lf 2617319431) (lf 3288703017) (lf 12913288354633530064926) (lf 3539287)) (node (lf 46731190542357) (lf 483381) (lf 8389501005) (lf 116557896908816)) (node (lf 7969822190145161576584) (lf 4765294601) (lf 17114816699) (lf 14228414548)) (node (lf 1333091880732508196) (lf 990909030104334484) (lf 3260709) (lf 138552693194836))) (node (node (lf 2751537159) (lf 12148170899) (lf 130307766132933) (lf 3375461)) (node (lf 117110136283283) (lf 8523341855) (lf 8523735087) (lf 117657945423896)) (node (lf 88521223381137) (lf 1925339) (lf 2089087) (lf 17046986878)) (node (lf 8560118009301034123400) (lf 136903762043033) (lf 3260715) (lf 15772467302)))) (node (node (node (lf 1204357) (lf 7315234853) (lf 8389369941) (lf 3178821)) (node (lf 918828891648401540) (lf 12819259559) (lf 127008828350631) (lf 3482023)) (node (lf 10256777031044682629126) (lf 5704818693) (lf 2056403) (lf 15771861020)) (node (lf 99517413531813) (lf 16040714439) (lf 3252619) (lf 15772057652))) (node (node (lf 10000343173) (lf 11879702671) (lf 745559) (lf 3260747)) (node (lf 12013723795) (lf 136901614280857) (lf 893035) (lf 3391869)) (node (lf 88520954929301) (lf 6912925767) (lf 140754200363192) (lf 16643981342)) (node (lf 10846892702916925472774) (lf 1744981) (lf 3277077) (lf 16643981379))) (node (node (lf 4765048839) (lf 3288670225) (lf 106993846205060452603936802) (lf 3293535)) (node (lf 29139004465157) (lf 434205) (lf 110016824868412175078228012) (lf 136349106503696)) (node (lf 120409073885339) (lf 22012280840) (lf 8389615725) (lf 15302156388)) (node (lf 97318121824421) (lf 1540278906820018198) (lf 3227943) (lf 14362173526))) (node (node (lf 1677860873) (lf 1482805) (lf 1062977070778040516) (lf 3506533)) (node (lf 99516071190661) (lf 139650796044462) (lf 140203773452463) (lf 15771828248)) (node (lf 303139) (lf 7315497029) (lf 141304358985919) (lf 116559507521576)) (node (lf 876603) (lf 136354006220952) (lf 3309875) (lf 16643981419)))) (node (node (node (lf 1335431) (lf 11611185293) (lf 8389369885) (lf 3227975)) (node (lf 6493974569610265067656) (lf 104465954128022) (lf 1044962122311188646) (lf 3391859)) (node (lf 118207768879239) (lf 97926681115943859833552900) (lf 1728691) (lf 286750)) (node (lf 125906229469349) (lf 1728595) (lf 3350935) (lf 14227767363))) (node (node (lf 11074117765) (lf 12819226767) (lf 1040471) (lf 3391829)) (node (lf 1220629) (lf 516155) (lf 1941739) (lf 3383707)) (node (lf 88520954912905) (lf 56630687883271) (lf 8523849851) (lf 11275624488)) (node (lf 11342766215) (lf 1531270608053633044) (lf 3408153) (lf 17046683715))) (node (node (lf 13355835527) (lf 97318457409704) (lf 59930162520133) (lf 3440993)) (node (lf 83417800140907063963435012) (lf 1024029) (lf 139104127393965) (lf 10200793112)) (node (lf 1286173) (lf 1695949) (lf 141304224768237) (lf 1925155)) (node (lf 128104984289447) (lf 118211661586583) (lf 3408169) (lf 139652339056726))) (node (node (lf 84122371432583) (lf 99517816152213) (lf 1062977070777794724) (lf 3506535)) (node (lf 117108525670533) (lf 565315) (lf 24696963180) (lf 10469228572)) (node (lf 1351843) (lf 14832738501) (lf 1153061709118554302) (lf 11275165736)) (node (lf 1925293) (lf 745555) (lf 3522869) (lf 17046683755)))) (node (node (node (lf 873787397950718084) (lf 1433647) (lf 139103053766869) (lf 3408201)) (node (lf 7674638256168252833928) (lf 12416622761) (lf 128108608659625) (lf 3424633)) (node (lf 963853893275631750) (lf 125908377182341) (lf 3080313) (lf 548894)) (node (lf 125906229436549) (lf 5839151123) (lf 3514795) (lf 15301640259))) (node (node (lf 13221798021) (lf 3288719401) (lf 1040415) (lf 3539285)) (node (lf 29139004465171) (lf 16845889723) (lf 1941613) (lf 9663922192)) (node (lf 6789122479188201341064) (lf 127007486173319) (lf 17114833147) (lf 1597475)) (node (lf 15503515783) (lf 121510599237781) (lf 3522841) (lf 126458065109076))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 1603336999258325028) (lf 3539297)) (node (lf 99516071190675) (lf 4228341791) (lf 8523735143) (lf 98966247473176)) (node (lf 990879889489084556) (lf 1695939) (lf 140754468946156) (lf 16644333688)) (node (lf 6789194545579406164104) (lf 118761685827734) (lf 3522857) (lf 136354743648356))) (node (node (lf 92919001391241) (lf 828761849185206420) (lf 1612349146651181126) (lf 3342701)) (node (lf 7822122132367603810436) (lf 1614019) (lf 24696946736) (lf 98966515908636)) (node (lf 1351717) (lf 15906480269) (lf 141304359002361) (lf 139649252048936)) (node (lf 1532067) (lf 16846119067) (lf 3350935) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3c2b184290e21 0x16e435086569003 0x201613182969007 0x3d4403c1950505) (w 0x155428183b29013 0x166c2ce86b30c76 0xc34231866b0cda 0x1ac4334480b8982)) (q (w 0x1902407c689101b 0x1ac435748118d6e 0x1252409c6550d5f 0x137c2b548158a2a) (w 0x20662878574902f 0xf0c01e80e5003d 0x14fc2ae481b8782 0x207e1cc83b4903b))) (q (q (w 0x208606f80ef003d 0x1a22411c6b70d69 0x209627b85550d5e 0x11fa40ec57f1039) (w 0x1adc34d4827889a 0x18d2414c5210d6a 0x18aa31ac6410d6e 0x1a0c33d482b8d56)) (q (w 0x20b629f85608cf7 0xeda417c6b70ca5 0x1a5428548318c6a 0x15fc29645a38b46) (w 0x20ce282845e8d2b 0x195441ac6b10c6d 0x20be4178640906f 0x182441cc65d0cb5)))) (q (q (q (w 0x20f635086389077 0x80a41fc53f0abd 0x5dc0c781970fba 0x210e35b86009083) (w 0x1ab2422c5430589 0x16c408646ad8d6e 0x1bfc0798704821b 0x212625f8562908f)) (q (w 0x3cc3e4484b8806 0x167c352484d8f2a 0x18c232dc65b0a42 0x7c41aa85e90ca2) (w 0x21460db8298909f 0x39c429c26704f9 0x215e073801e90ab 0x17aa42cc18f0505))) (q (q (w 0x1a722f5c1f10b2e 0x148442dc5f10d62 0x217e0db829a90bb 0xa5a430c6550891) (w 0xb74179486384d6 0x16ce34c85b290cb 0x211c07580ed0f09 0x219e21483c2908f)) (q (w 0x21a6210842706d1 0x21ae15082a50ed1 0x17c2436c2130405 0x1ec400f45f18d62) (w 0xa943bb47b18ebe 0x18f432e85f490df 0x18ea438c3b704ea 0xedc439c66d0d1e))))) (q (q (q (q (w 0x20dc224487588be 0x12660dc8498906f 0x1ad243bc2eb0405 0x21e617988439086) (w 0x18f243dc8370771 0x15fc297463d8cba 0x21fe156852e90fb 0x22060bb817903c9)) (q (w 0x1a7a441c4bf0ac9 0x221e30288858d42 0x1a72444c2f30a3e 0x14841db888b906a) (w 0x223e35b8670911b 0xda2448c5170531 0x14241db48938846 0x17a62f481f0912b))) (q (q (w 0x100244bc0f904f9 0x205a0a6c3ab029a 0x1c8400f43ab9086 0x5ec14c47218e32) (w 0x98c13e484382f2 0x454088801e9133 0x21a6434881a9137 0x215a44ec6a10d65)) (q (w 0x1a2427f485781f6 0xaa415186de913f 0x3a406e801e9143 0x229623886e89147) (w 0x1b72453c4bf0982 0x2dc0a248a98372 0x176435086049157 0x22be1bc84da915b)))) (q (q (q (w 0x229a458c2a30a65 0xb3c36f48a782fe 0x71c45384fe9167 0xb4437948a7849a) (w 0x143c40d8429116b 0x1b7c02e81790602 0x71a40dc8b30daa 0xe8443448b782fe)) (q (w 0x1740bc83010686 0x22e6183834890d3 0x15f445dc4370de9 0x123429984910512) (w 0x21a419d86e71036 0x206e37788b30daa 0x16742ec868d114d 0x9bc45048a78b36))) (q (q (w 0x206e24685331036 0x1b5c459c2e705e5 0x61425f88a4917b 0x1a340e384ff02fe) (w 0x181c2cd859d0bb2 0x1a8431048a58c0a 0x22f2460c657117f 0x1b7412688a5914a)) (q (w 0x15ea461c8a1054e 0x14fc2ba48c58512 0x232634c858c918f 0x136a465c00b0bca) (w 0x233623784730432 0x136c10a821903d1 0x176635085d8919f 0x18b2468c403078d)))))) (q (q (q (q (q (w 0x23261aa800b1192 0x146414b82bf0a91 0x15bc14b48d384d6 0x1b5a46ac26b0a32) (w 0x98c13f48d78872 0xf8c46b86e691b3 0x20dc1d9481b9036 0x103c37788cd060e)) (q (w 0x187a46dc6e50de6 0x23761a486370d62 0x236c374830d0766 0x1b941cc86f3081e) (w 0x230c37a48db8652 0xd5c29988db0afe 0xc041e5834307da 0x123c246805d0352))) (q (q (w 0x229436f48c39036 0x22a412681a904c6 0x15fc37a848f091a 0xda41d385410a32) (w 0x1b9c18086ef0676 0x11ba452c48f1186 0xc1c18686e909a2 0x9b42a185189153)) (q (w 0x166c30288bc9187 0x1b7412683490c42 0xca445288a90372 0x206c372848f091a) (w 0x224a452c57f0dea 0x61422f48938856 0x16562cb85949153 0x22ba2cbc2670169)))) (q (q (q (w 0x11c40f48473042a 0x116a457c2ad032e 0x18dc33483b30a0a 0x236e30f88bd8b32) (w 0x146246fc0e3003d 0x229c32c48e184d2 0x6a437984490cae 0x1bcc207848f091a)) (q (w 0x6e436e881b0dca 0x38c42948a5914a 0x229e0c281c690a7 0x2262471c2690405) (w 0x150428c48e581ea 0xda426b820291cf 0x15942b085410a86 0xfb429648939126))) (q (q (w 0xf2c452848d11d3 0x2284297481b9036 0x23b6452848d11d7 0xb3c37988930da9) (w 0x9d2477c6ef05a2 0x204c22448f182fe 0x23ba479c5551027 0x5e419d88ed037a)) (q (w 0x206c37388a50602 0x2296462852e9037 0xbca462c3e30a59 0x151c10148ed849a) (w 0x23d612681ca91df 0xd3c312859f0bba 0x1dc447cc07311ef 0x23f621c871c91f7))))) (q (q (q (q (w 0x177447fc65d0c49 0x16fe2d085be9203 0x1cc0d4832911ed 0x6e4482c76f1207) (w 0x2426039834e920f 0xeca485c1010255 0x31c37f490d861a 0x20f641e86b2921f)) (q (w 0x163c2c6c58d0015 0x244626085548b1f 0x166e31c859b0d66 0x23ca31cc0730259) (w 0x116a489c5370982 0xecc28289158982 0x16662cc86370cd2 0x206a334c43f0e39))) (q (q (w 0xa8c3b449179206 0x14bc0dc82d1122e 0xa8c3ca4919891a 0x2476039834c9237) (w 0x49a48fc30d0f11 0xdbc2aa49218202 0x6f447182969247 0xd74469492582f2)) (q (w 0xfc00f832306b6 0x9ea469c46f08e2 0xafc28c492784c6 0x5e4101892504d2) (w 0x16842ef4929837a 0x1124460834a8bbf 0x24ae133801e8697 0x234a496c1b50405)))) (q (q (q (w 0xc0429983d507a2 0x16862d085f691a7 0x249a2fbc8cb03e1 0xa8c46948cb833a) (w 0x2362469c05d02f2 0x2304224492f8546 0x1b0c037834a9263 0x8cc115809b11f2)) (q (w 0x146446985470406 0x99c1ae837306f6 0x7c19180830752 0xc1c01f8197033a) (w 0xca4180846f08e2 0x20e02e81a902f2 0x99c28c853511e5 0xc040cf801f0752))) (q (q (w 0x8ae25f805d02f2 0xde4191803d125d 0xc04041822b08e6 0xb443b440838a96) (w 0xca404181b911f2 0x206c247848d0352 0xee2041c40f075e 0x8ae3f1830d11ba)) (q (w 0x15f2119c5e503e1 0x20f41da434b85ba 0x18b41aa43738aaa 0x9f40ca892a8bcb) (w 0x1a3c346483d8506 0x13fc469c6590d1b 0x24c41a748f38892 0xd22499c0731257))))))) (q (q (q (q (q (q (w 0xc34460c4491182 0x103c4998773126b 0x206c04183290372 0x24ce18683488107) (w 0x24de3f0857f0fc5 0x24d43f04939926a 0x1f8a49dc329118e 0xca449c893b126a)) (q (w 0x158428882809277 0x3340bf8795127b 0x177409681c9016e 0x18942ce859f0b76) (w 0x1dfc039834d0c46 0x1c541868893036a 0xc043ff87f90fc6 0x100c0d481790652))) (q (q (w 0x124424688a50822 0x6e43be459d8676 0x167e19481a911f2 0x3343ca82ad1079) (w 0x6e43bf483d816e 0xca447c859f0afe 0x124449d859d0352 0x80c1d488c28b3b)) (q (w 0x22960cc8193003e 0x1c54461c41110f5 0x146416081611277 0xc8c1d3803d0072) (w 0xc1c41e820306d2 0x156c2ab84d309a2 0x6d4452847108e6 0x15fc3fc88f90efe)))) (q (q (q (w 0x6a40bc83290602 0xcec247848d00ba 0x20f61d7859d0b3e 0x1c5406683071185) (w 0x744449879508e6 0x14bc0bc81b510fe 0xca447c41b58ff2 0x6d4481877e83a3)) (q (w 0x16742cf883d118e 0x123c248848d0602 0x203430f41b58676 0x20f612688a68b3b) (w 0x9f243fc28d07b5 0x10fc38d48938076 0x240e0668274914b 0x16ec311c68f0c45))) (q (q (w 0x243e066890e927f 0x21ea4a0c93f0259 0x104437f4943860e 0x251e0428162928b) (w 0x22924a4c2a3124d 0x6d419481a911f2 0x20e0dc881b0106 0x6d6039806f0d85)) (q (w 0x25060398941069d 0x4b44a5c8030891 0x253e1518804929b 0xeda4a8c4d308e1) (w 0x20d42db4953860e 0xeca4abc3b712ab 0x161c0054959881a 0x1cc0e445878b12))))) (q (q (q (q (w 0x9f401d88de8b13 0x237e13182a31292 0x16ec4adc68f0bb5 0x167e2cf881a92bb) (w 0x23524afc5a11205 0xec00f80ab014e 0x98c151894904fa 0x23be25e88ee91ab)) (q (w 0x1c7446ac17911a9 0x10e4247805d0602 0x237c16b871492c3 0x5e418089610f2a) (w 0x2554093496180ba 0x10dc4b04955876a 0x5bc0b9890292c3 0x2586168896092c7))) (q (q (w 0x237c4b2c2d70e0d 0x1e1c02e81790602 0x167c48c896105a2 0x23e43bf459f8106) (w 0x6a447cc1b911bf 0x246621b83290afe 0x18142dcc6a10b71 0x259e179812712c3)) (q (w 0x6e40e8c1d10ee1 0x20c2cf81a91232 0x14fc2bb459f9036 0x12342cf88e89233) (w 0xd0a041c3af0106 0xcec47d459f8602 0x10dc46f48e98652 0x246440d81a90652)))) (q (q (q (w 0x1244246852f0512 0x23a42cf48df8372 0x237c0dc890507c6 0x20c40d805d0352) (w 0x1c8a46fc48d0a5a 0x20c48348e9887e 0x6a40e849059036 0x241e1d083da83a3)) (q (w 0x1234299828d03a2 0xf8c47d41d18372 0xca421b81b903a2 0x10e438d41d18352) (w 0x80c2ab88e091f7 0x206c0e8890492d3 0x206c0d4832911f2 0x11ca0e8c8df0afe))) (q (q (w 0x2584095481b863e 0x23e6151889891bf 0x1740bc830110ae 0x245c0dc876e90af) (w 0x4b2041c08310ae 0x1742cf48578192 0x245c1f18868922f 0x245e21c873090d3)) (q (w 0x49a49fc93f0255 0xc7c1e449618176 0x25b648b87d492d7 0xb3c389496f83a2) (w 0x1fd44b7833b10d2 0x746168890503a2 0x1dfa434c0b7078d 0x25c63b8896f886e)))))) (q (q (q (q (q (w 0x25ce1d2826b0a31 0x7444bac8fd0f0d 0x21fa041c33b0106 0xc041a183e30742) (w 0xd0c1f1853300ba 0x123448280830602 0x2284299408380ba 0x274045839483a3)) (q (w 0x1122045c167012e 0xaa4041483b9076 0x241621b879490ff 0xf9c3c987870afe) (w 0x20c246887f0a66 0x25dc410889892ef 0x174180817910fe 0x48424688eb0106))) (q (q (w 0x10dc3ff48218106 0x150c2a3887f8faa 0x25de208871291d7 0x12344bcc3e70a65) (w 0xd224bdc0830552 0x177441e497d8c3e 0xc341a486250cba 0x1a64033858c8c4b)) (q (w 0x3541aa862d11ee 0xedc202840d0182 0x25f435886370766 0x1fcc3d987610732) (w 0x163418388cc8b1b 0xca40d486250fc2 0x1f542468821091e 0x2622c6c1b90efa)))) (q (q (q (w 0xd5c2c6462d80f6 0x17418083430702 0xeb44b4458d92f6 0xfc007847112a2) (w 0x1462190c3210646 0x684134800f075a 0x11cc2ab84d30406 0x10dc3e5496988de)) (q (w 0x189437e497d926e 0x104421b822a92ff 0x23da115c97f01a6 0x2606364897f80e2) (w 0x5540b084031269 0x1b2a4c1c1390456 0x26c4c0898312fe 0x4ec00780410426))) (q (q (w 0x260209cc1f50272 0x234043897d0456 0x4cc4b889290272 0x15fc29983910712) (w 0x16341ab832112d2 0x6f40d483290552 0x3c1d6817904de 0x6e44bd834306c2)) (q (w 0x123424780831042 0x1dc209cc05d0602 0x25f411586cb9302 0x23ac101808d010e) (w 0xd409f82930a32 0xaa40bc81a9005a 0x14641348154805b 0x228c0ae81630ab2))))) (q (q (q (q (w 0xd602e830102f2 0xd4043c22b12f9 0x4e4016862d0d96 0xe441c4800f075a) (w 0xd5c19089690afe 0xd840d483290b1a 0x20c4bd805d0686 0x208413781b9037a)) (q (w 0x5e4180848d091e 0xd60a582ee805b 0x58420184371271 0x6a404388a3006a) (w 0x174180832902f2 0x18943e5408d8afe 0x1dca09cc3290ee2 0x4fc030893511ee))) (q (q (w 0x23c2b181670806 0xbbc28781f509b2 0x2344518035016a 0x9ac14b8139010e) (w 0x25a4016889b003e 0x5e42c6857f0642 0xd841ab81bd04de 0x25ec02e83010686)) (q (w 0xca441081b9091e 0x20c154848d0352 0x15fc21b87c8805b 0x25ec01687c70f76) (w 0x20c154848d0a5e 0xd61f48532805b 0xb41b189790685 0x17418082a9006a)))) (q (q (q (w 0x1752016c083091a 0xb0428c40878d6e 0xb44016408d8586 0xd54415864c8273) (w 0xaa401a422b888e 0xb0e15485328583 0xabc299432187ce 0x4e44bd89748687)) (q (w 0x17418088d48273 0xb42a58581091e 0xaa4297402d8272 0xb60168083091a) (w 0x4b2041c2a30a5d 0x72c2ed868f0b76 0x123e16887fe8273 0x1566239837908e1))) (q (q (w 0x4aa2c6c4bf09f1 0x17562ed868f0b76 0x1adc33345db8396 0x9d4283845c8c4b) (w 0x19361f185328c5b 0x72a09cc0730271 0x5c08f46b780e6 0x141423f46cb8036)) (q (w 0x189435a4821879e 0x7cc0fa82ee8d6b 0x226e22884969057 0x3408f48a3893a) (w 0x13bc10148d5801e 0x98c449894891d7 0x46c1d483dc9127 0x24e608d87b09253)))))))) (q (q (q (q (q (q (q (w 0x4924b4c1090e45 0x1ab433841258b7e 0x9940d1827a8d5b 0x1ac4339497b83ea) (w 0x16c02e829892fb 0x29c01d87b092ff 0x2606131827d124e 0xd324c1c38f09e9)) (q (w 0x114424a49858b3a 0x2626350868a930f 0x224414b82310381 0x18d41e7498b8a2e) (w 0x207e1cc832f103e 0x3bc0a4803104fd 0x263e280847e931b 0x116a335c6a10cd5))) (q (q (w 0x1a3c33a46a190e6 0x18de4be86368ceb 0x19c2439c1191085 0xca424d4087810e) (w 0x6a44bec4dd0ce3 0xf7424682989323 0x19b24cac1191327 0xbc0a1466d8d1e)) (q (w 0x100c1e4468f828e 0x266624e8532932f 0x18824cdc0eb0505 0xd4427f86219312) (w 0x2676288827c9313 0x1a6a34fc89d0d3d 0x222c1da489d9022 0x1894320488b8a3a)))) (q (q (q (w 0xcbc18683cf08be 0x8b44364625889a 0x21b607983c48c83 0x1654005499f8742) (w 0x268603883508b2b 0x21da4d1c1bf0531 0x67c13f487785da 0x269e11a8294934b)) (q (w 0x98c40282310531 0x26ae2a182031353 0x15f24d6c44d0901 0x183430549af89ba) (w 0x183643b88048c17 0xcbc4d8c44d0905 0x26d610982569367 0x3fa4dbc0ab0a31))) (q (q (w 0xa524dcc015001a 0x14dc2b549bb80b2 0x26fe1738888937b 0x27063f582d70e15) (w 0x1f824e1c60b05e5 0x85c0d149c5861a 0x15224e3c177006e 0x12e42794549897a)) (q (w 0xd16180834489e7 0xeb2229c30508a5 0xbfc19143ad8606 0xc9617f83248647) (w 0x702193c2ff064d 0x12e427a41c182f2 0x136625b84d889eb 0x68a26dc4b709b5))))) (q (q (q (q (w 0x5dc0d041a382ee 0x6960bb81a48343 0x267a0d3c177034d 0x5dc320499f87ca) (w 0x260e25c89828c83 0x6ba267c4af099d 0x5c40d841af82e2 0x9860b982608363)) (q (w 0xce218bc2f7062d 0x5bc0c4433985f2 0x13ae25884ea8313 0x62a227c4b3089d) (w 0x5bc0c6418b82de 0x224e1518892831b 0x25ea467c4b7119d 0x164c005497b83fe))) (q (q (w 0x162e2c5800a8b27 0x7c2005c5910015 0x178c0f845918bc2 0x7c62f381f08bc3) (w 0x9822f1c5ed04c1 0x18a41aa42618bde 0x17b631583548bcf 0xd522f7c62f06a9)) (q (w 0x18cc1aa46298c62 0x18ae332844e86ab 0x113a317c663089d 0x1a5c285444f8cc2) (w 0x19742de450b8d62 0x184e35486128b7b 0x179a2c8c6a90b21 0x1aa422745e78d52)))) (q (q (q (w 0x170e35585c2889f 0x17822c5c6ab0b15 0x1aac2f645e18d56 0x16b634c85ac8bdb) (w 0x173a2e2c6990b89 0x1a6430845cf8d32 0x185e34c86168c23 0x2a2e3c6830b8d)) (q (w 0x1a0c0f8400b8d06 0x17be34185ee83e3 0x18622d3c6510b4d 0x194432746198ca2) (w 0x164e32885928c63 0x17f2314c6510c51 0x17fc2e545fd8bfe 0x174e2ff85d28b97))) (q (q (w 0x17ea2d4c5ff0b51 0x1eb400f45fb8bfe 0xd7e1af801e8bff 0x7a181c303003d) (w 0x1cfc00f42ff85fe 0x193e3d5801e8c67 0x7a17ac2f5003d 0xc1400f43018602)) (q (w 0xd661ac801e860b 0x7a1b2c365003d 0x1e8400f46518eda 0x19863cc801e8cbb) (w 0x7a331c7b5003d 0x1e7400f46658f72 0x1a5e3d2801e8d07 0x7a34cc6e3003d)))))) (q (q (q (q (q (w 0x1c0c00f46a98f06 0x7600e8368803f 0xda2355c74306d1 0x641b440138026) (w 0xda63ad86aa8033 0x114a2ffc75b0bfd 0x5b4319445382fa 0x193e3ac864e8c67)) (q (w 0xc1217ac74105e9 0x5d4315430582fa 0x18be0ba862e8c57 0x1942227c175089d) (w 0x1d3c32e46518e6e 0x19863a386608cbb 0x1992331c7630cc5 0x1d2c34146658ece))) (q (q (w 0x1a5e3a986968d07 0x1aa234cc6db0d31 0x1bec00f46a98e76 0x1aae492829a803f) (w 0x18b2358c4a3115d 0x12fc23a462d830a 0x1c0e0c284628dc7 0x1cfe16782d10e25)) (q (w 0x4c00c801d0f61 0x4443d847438fe2 0x6e424b4753822a 0x96611682588eb7) (w 0x213a3b6c877052d 0x117c257820b06de 0xcbc3c5478388ba 0x110c22086288f33)))) (q (q (q (w 0x1e8626f878a8f3b 0x22223d2c30d0fc5 0x6dc18147ab84a2 0x6e424a47ad9122) (w 0x1ee6336845c8f6b 0x9ea457c4bf1001 0x25ec13289258076 0xa0c4e3816292f7)) (q (w 0x11742808554938f 0x23224e4c80d0d5e 0x21ea464c39d0736 0xd424e5c411018e) (w 0x130c47949cd9262 0xa0c0bf845e939f 0xee41d980b70a0a 0x274e10c84d893a3))) (q (q (w 0x275641a880d13a1 0x17da4ebc3e30a61 0x15e22fbc1ab035a 0x26fc39149d98a7e) (w 0xec10c81a293b7 0x1584288827b04fa 0x38c33049dd8aca 0x278626184f693bf)) (q (w 0x13fa4f1c0c30259 0x934425c4491096 0x20e42c189e58a7e 0x1494351868d0d4a) (w 0x27a626e857493cf 0x276a4f5c56909f9 0x12c427c49ed849a 0x5bc0e349ef895e))))) (q (q (q (q (w 0x1a4c4f549f182e2 0x43c00585b493d7 0x32c05e804b0b6b 0x16fc096812b0396) (w 0x133a4f9c5df13e2 0x165233ec6290cfa 0x27cc06580bd020e 0x27ce2df812d0256)) (q (w 0x14944fac95b0d45 0x27e620283b293ef 0x13fc441c4031105 0x40c09349fb8892) (w 0xdf426c49fd817a 0x1a9441c884a93ff 0x14fc29286a30d1a 0x280e0bf82809403))) (q (q (w 0x1a344fd4a05816e 0x149435288390d46 0x1cba4fdca010b06 0x10fc3974a0185ce) (w 0xb6c0f885f8940f 0x17e620689ce83e3 0x16e40968a050399 0x2c2d74a058bb2)) (q (w 0x282e01f83249413 0xf0a506c53f1095 0x28462148a0f81f2 0xbca509c37d0ac1) (w 0x1ff2500c60b1402 0x27ee4fd8a15940e 0x281432b868b1095 0x98c4fd853f00e6)))) (q (q (q (w 0x281626f847e93f7 0x13fa50bc4110891 0x28661a881cd08b2 0xc341a84a1b80e6) (w 0x643324a1d80e6 0x4aa50fc7f90026 0x13da510c063020e 0x1d32511c4af0962)) (q (w 0x28960b7817508ba 0x4aa513c38709ed 0x2dc4684a2980e6 0xd440968449060e) (w 0x4743324a2b80e6 0x27ee12689fa945b 0xbf43cf89150f65 0x103c2244a2f85ee))) (q (q (w 0x28ce1c384fc9463 0x6c251ac9ef06aa 0x60c0e3845d089a 0xb6c03181eb098a) (w 0x28d42e985fb13e6 0x17e41378449080a 0xadc2ef89f1142e 0x20e430587e105e6)) (q (w 0x1a744068a2f0d4a 0x1494351868d0d4e 0x149435288391462 0x1ef426084fe85b7) (w 0x1a3412682db0f8e 0xb6e4fd85250d46 0x286a2fcc4b50aa9 0x1a9c2ef86a511fe))))))) (q (q (q (q (q (q (w 0x17ee29286a30d1a 0x16fc16d83a11455 0x1a9441c88ff0d4e 0x9342fd42db8a4a) (w 0x1c4216dc2db0f96 0x47449c45fb85ae 0x27ce26088f29273 0x27ec16d87fb0fbe)) (q (w 0x1cc4c44a17849a 0x3e41e383071313 0x105c3e287110742 0x93450b8403081e) (w 0x1f7c3e987fb0982 0xeca16dc9fb05b6 0xa024fdc2fb05ee 0x12cc22e4a1784c6))) (q (q (w 0x17e625785f89437 0x28ae0b8816f0391 0x28c626683131179 0x120a504ca0901b5) (w 0x8844d6404d809a 0x32c0964a358446 0x19b43514a3780d2 0x1134291845d1473)) (q (w 0xe0c1c3847e9477 0x136025804c947b 0x4ac51fc5bf0d4d 0x113422d4a418a46) (w 0xdb41b884629487 0x2f405c841c948b 0x17942f7858f0c96 0x29261b8845a948f)))) (q (q (q (w 0x1072525ca3f0a49 0x11340264a4d8c92 0x29461d083c6949f 0x286a529c4bf0ab9) (w 0x28c5044a1b895e 0x295e01f82fe94ab 0x722507c3a1141d 0x6432e4a598052)) (q (w 0x198a52dc013003a 0x25740e64a5d81f6 0x23fc352495d825a 0x29864fb81cc94bf) (w 0x298e1d080f9078d 0xbca52bc17714ad 0x16cc0874a6585c6 0x12bc259845a94cf))) (q (q (w 0x14f629e856a94d3 0x1a8a535c4290ded 0x29be2918a6d8cea 0x17a2401c8030255) (w 0x1a0a122c23f048a 0x1f4400e80130032 0xbcc45681ca94e3 0x29d61d083e094e7)) (q (w 0x29de2dd862306a1 0xd5253cc3110699 0x256c0e64a7b8616 0x29fe4ea865494fb) (w 0x404540c32907bd 0xf141bb83249507 0x10fc3ff4a858786 0xbba544c731150f))))) (q (q (q (q (w 0x224c0d1497b92f6 0x163a545c2a3124e 0x288651089fd146e 0xc92546c3070699) (w 0x10c43144a8f8026 0x10c42f24a918876 0xfd42234a938876 0x27e61cd89f8888f)) (q (w 0x287e3fc801d143d 0xf0a54ac6231239 0x20fa54bc3a107c6 0x4042ed4a998afe) (w 0x98c14a88050352 0x16e448582989537 0xbcc53986050352 0xa8c54d82dd1217))) (q (q (w 0x29ca54dc24d04c6 0x1cc54d4a9d8352 0x100c45e42db85b6 0x14fc54c8561097e) (w 0x12f42ba87f89537 0x5ec0bb827a953f 0x2a7e25c8a9e9543 0x404551c32907c1)) (q (w 0x16662078598954b 0x2a9e07c80fb003d 0x2a9a554c0e70601 0x12ec2294aa781ce) (w 0xf5c421898a88a7 0x2496492827c9557 0x2a62556c23909e5 0xeac1794a139426)))) (q (q (q (w 0x137c39443ab8a6e 0x2ac61d48302955f 0x2a2c2af82191291 0x1c92559c57f0a7e) (w 0x103c4054ab5887e 0x2ade1c183489017 0xbca32dc65b0891 0x27ec3cb4a35946a)) (q (w 0x2aee19483d89573 0x78a55ec3790649 0xbdc1a44abf80c2 0x83c0c44ac185f2) (w 0x124c01684949587 0x2b1e1f38530958b 0x2b2626f85371049 0x13f2565c3991115))) (q (q (w 0x4641ed4acd8d1a 0x8d424881c0959f 0x22441ee4ad180ba 0x23ca56ac11915a7) (w 0xea41ed4ad784a2 0x234e469844895b3 0xc3443d4adb89fa 0xcbc4f4847e95bb)) (q (w 0x2b86269856295bf 0x11ba571c39707c1 0x269a572c49d08a2 0xe841ee49a78472) (w 0x2ba6071865095cf 0x253a575c1bf1145 0x15824ddc2631376 0x2b12576c53f0afe)))))) (q (q (q (q (q (w 0x14ba577c49d08a2 0x113448a4af1893a 0x15e44d388ee922b 0x21d2579c8770af6) (w 0x208257ac44d061a 0x2b9a410c811111e 0x113422e4ae7823a 0x2ba607a8ae895ef)) (q (w 0x20a629b88290ad5 0xfde1fa83f70769 0x147257cc89d0a41 0xb744de4afb9472) (w 0x3344464afd89ba 0x1462446c2f705f6 0xf41e14aff88a2 0x2a542dd4b018782))) (q (q (w 0x27ee20789fa952b 0xd32581c0c5024d 0xee2582c2f705f2 0x2b02583c0c70822) (w 0x3bc17a4b098c46 0x2be657c83ce9617 0xf3a586ca5f0a41 0xd32587c2fb05f2)) (q (w 0x117a52fc52114be 0x22a251cc5231472 0x2c12588c2fd05ee 0x2c4e0398b05961a) (w 0x158a58ac46d078d 0xf8c1ed4b178852 0x2c6e157827c9633 0x276235ac6b508b5)))) (q (q (q (w 0xddc1e24b1d8afe 0x19b422f43778786 0xcec1ec4b1f8be6 0x2c8e12582f29643) (w 0xf6a592c49d0a59 0x1362593c3d900b6 0xf8c5934b2986f2 0xc8c2394b2b8742)) (q (w 0x116c40784f6965b 0x2034126889e901f 0x2cbe26a81a0913f 0xbdc17d80cd076d) (w 0x2b042ce88a89663 0x128424e876b0f3e 0x28ba454c2fd05ee 0xbdc17c83490b3a))) (q (q (w 0x15d45568578945f 0x2c365868ac0955b 0x21b4599c51704f9 0x2cde19e83e0966b) (w 0xf9459cc0ed10cd 0x12fc58b4b3b8742 0x148444e8b0e967b 0xbec4ab8126913b)) (q (w 0xea405a495785ee 0x2c3e08980df04ce 0x13f259fc21b09b5 0xe9c5934b4184a2) (w 0x2d1607082f49687 0x19dc5a3c8ff1581 0x22fc3024b4988fe 0x2d3612684fc9697))))) (q (q (q (q (w 0x1c7a5a7c68d09f5 0x137c5a44b518872 0x2d125a4c2fd05f2 0x3b454b4b4581e2) (w 0x1e403e82f496a7 0x2d5e1a283d896ab 0x1eba5acc3a707b5 0x2d761618b5b961a)) (q (w 0x7925afc26b0531 0x10dc3db4b618372 0x2d443cd4b638afe 0x2d9e1e283a116cb) (w 0x1e6c5b182d90f65 0x2dae08a890696d3 0xbd43c0870116d2 0x38407880f301da))) (q (q (w 0x18ea5b3c53116ce 0x2d8c3d989fb1612 0x25fc1ef4b098a62 0x262e567898b0a2e) (w 0x1e5c584879b0232 0x1d04251899916ce 0x2d6a584cb5b16ba 0x2c265848b5d8552)) (q (w 0x7325b1c8650539 0x219414d4b6784e6 0x1ebc1f38b6496d3 0x1eda584cb09161a) (w 0x10dc20184bf103a 0x20d4406890d08b6 0xbec560861f145e 0x20763cf82fd05ee)))) (q (q (q (w 0x14c2517c57f0a61 0x100c5294b6587d2 0x142a5b6c45b14a7 0x2bec5884b6f84e2) (w 0xa943c087af0ed6 0x241a5b8c2a10552 0x2dce08c890787ca 0x1eca5bacb510f36)) (q (w 0x27ec22d84031092 0xbdc41a880d1572 0x1e0255cc79705fa 0xedc58880b71132) (w 0x149434e8835101a 0x2c463cb82f705f6 0x6e43d18a6f1361 0x6a417c8b110ed6))) (q (q (w 0x77c11e8b689363 0x182c406845f02fe 0x2d5429286a70d3a 0x26c43b5829904d6) (w 0x2dd417e82f71622 0x2d443cd8b710232 0x1c024d8cb090f3e 0x145c1ed4b118822)) (q (w 0x2d561f38119052e 0x21ea454c8a9094d 0x51405b80e91622 0x6dc0ec8ad905ea) (w 0x46417b85331152 0x2dc44d887af07ce 0x2d443cd8b090f3e 0x2b64585892e9153))))))))) (q (q (q (q (q (q (q (q (w 0xf9c08c81b703a6 0x2b0455c861e83a7 0x74c25389950a1e 0xa3c29988a90f02) (w 0x1ebc3cb8b5507ce 0x2c243cf8b711362 0x1e8a0e9cb510f36 0x22441ed428f9692)) (q (w 0x2dc408c81d31153 0x1ebc1f38b090f3e 0x74e5a8879b1362 0xe841e28b6b1689) (w 0x1e6c4d887af07ce 0x22620e9c1d316a2 0x6e414c499581d6 0x2ae6079827e9363))) (q (q (w 0x512584c0f31131 0x2b52585c033007a 0x270a56ac05300aa 0xa8458449c385ba) (w 0x2dd440e87969613 0x127456f87a2903b 0x1ecc2bf853f0a5e 0x2b0430f883513f6)) (q (w 0xbf421b87b7103a 0x2d1c33b8b750f2e 0xb0c251898a8f47 0xf9c58583271332) (w 0x1d043d1879b0232 0x158a0e9cb7503a6 0x74c5ad43278806 0x1e8e537848283a7)))) (q (q (q (w 0x207617e82f91409 0x74a4c5c5cf0361 0x85c0d041d396ba 0x74c58986e0842f) (w 0x4c00e866093f7 0x1982502c7c30032 0x2ac2537c0df01de 0x2ac61ef83db0682)) (q (w 0xd32560c39915f1 0x7164d9832f038a 0x2b7e1b883f506a9 0x6ba57cc03f0341) (w 0x2c4623f8483044e 0x9fa589c4510eb5 0x2d1613182a301f2 0x2d1e06080d50b29))) (q (q (w 0x4c00c801d0d31 0x39c2cb4b498dde 0x21dc48c4b51874a 0xec01781de96ab) (w 0x2da61d383d896bb 0x11d25b5c0ef04f9 0x127c5894b7189aa 0x2dd621c87169627)) (q (w 0x1ce25bbc4370e91 0x24041a84b7985a2 0xf9c5ba874896f7 0x1f456c863296fb) (w 0x2e0616b86f896ff 0x27c25c1c1190e91 0x22b612682f3115a 0x10fc3b24b858e6a))))) (q (q (q (q (w 0xb443b04b878afe 0x1d225c3c717170e 0x98c58d4b898872 0x2e1e05b8b870e72) (w 0x1892525ca4b024d 0x9344f846258732 0x22625c5c5df13e3 0x6e414a4b8d816e)) (q (w 0x201e5ae8806971f 0x2d7608e84450e91 0x2d74319811b16ed 0x1d945c282a3100e) (w 0x8c411682ed0e2e 0x8b616e82a31352 0x29c319811d16ed 0x224c151826304fa))) (q (q (w 0x21dc0c78ab2900f 0x98c0b6875704f6 0xafc4db4b5d8546 0x80c3198453136f) (w 0x5b40c781b70372 0x25ec5bbc2630eae 0x9ec3b288070532 0x98c116827d1126)) (q (w 0x2e12116cb5d0546 0xb7413d822d032e 0x18ca116c2a304c6 0x253c4dd80a71126) (w 0x98c13e82a3045a 0xc341db422d8546 0x49c2db8835100f 0x1d9443b88cb0e9a)))) (q (q (q (w 0x1c5c3a48399088a 0x1d1431989bb023a 0x1d5c0b680f901ea 0x29c05b81010546) (w 0x9f411687611702 0x24aa116c2630546 0x65c5bb497b8652 0x1cd416e88ac96bb)) (q (w 0x224c13d829916ba 0xa8c4d4826304fa 0x1b62116c22d129e 0x2aaa456c22d16fa) (w 0x2ac406f897f0f5a 0x9f45b583df07b6 0xa8c131816d0232 0x2e24456822d0db2))) (q (q (w 0x4641ee422d8e2e 0x5bc0b885888e2f 0x1eb608e88508b13 0x292a456c29f1131) (w 0x2d7614c8ab18202 0x39c36c8633036e 0xa7c45680b701e6 0x2dde116875d04c6)) (q (w 0x2df628f8b8b0d4d 0x1cd24fbc9f70b11 0x1d745bb8b8196fa 0x1d725bbc745045a) (w 0x22b439a822d16fa 0x2dde3a28b7701f6 0x8b43ae829f1701 0x2e16186845e96fb)))))) (q (q (q (q (q (w 0x9ea5c4c17502de 0x2e243a68b8b832e 0x98c292869d101a 0x2ddc116875d16fa) (w 0x8b6116875d1702 0x2dde34e880d1711 0xb744444b7d8a3a 0x2e265c4874c9723)) (q (w 0x2d525c9c5250eb9 0x98c5c54b9589ba 0x29b42404b8b853e 0x249a536c4df0a3e) (w 0x28fc0964b97853e 0x6f44c34a3f8a42 0x2e6605b8a4a930f 0x29b60ba817114d9))) (q (q (w 0x18ca5cdc51704fd 0x18ce0098019003a 0x27c25cec19d12a1 0x9444254b9f92b6) (w 0x2e8e26e857a9743 0x167a5d2c3790645 0x4fa5d3c495071e 0x2de25d4c11500f2)) (q (w 0x137427b4b79845a 0x2eb615385329757 0x1d7442ec85d12c5 0x2ec616786f8975f) (w 0x216e290885b04e9 0x2ece0b9816f01a6 0x2ed61bf821b09b1 0x216a5dbc40d0891)))) (q (q (q (w 0x8b439c816f02e6 0x9d45c386d890b7 0x1ce40b7817312c6 0x10a42b04b87845a) (w 0x1cc5bd85889773 0xe8405b83c5060e 0x16265ba874907c6 0x9d24f5c9eb05e5)) (q (w 0x1ce40b781730b12 0x2e7c2f94589845a 0x2eb22c4c589173f 0x1cd45ba874907c6) (w 0x2de43b04bbb8b12 0x275a5dfc57f177b 0x1d245df8bc1854e 0x2efe2c4873516ea))) (q (q (w 0xf045e1c4030891 0x203441c845f060e 0x137c24086730cee 0x1d343a88bbf0eca) (w 0x1cd45dd84a30942 0x5d40b781710b12 0x2dd43a483e30742 0x8b416787388b13)) (q (w 0xf8c1d08b390df2 0x162436c8b750e92 0x2eb439a4589977a 0x128c5c44677973e) (w 0x14ba5c4c5890e8a 0x299c5494bbb854e 0x2eec2bf8765087e 0x49c207840d0ec2))))) (q (q (q (q (w 0xf9c36c80cd0892 0x1cf400480070cee 0x1d2411687390eaa 0x16f42c4874516ea) (w 0x1cd45c485f51072 0x1e2f9866d173e 0x1c2c48b870e89 0x258c15486d88013)) (q (w 0x16243a2822d0e72 0x258c39c45f3800e 0x1c2c48745045a 0x1d242f98ac6800f) (w 0x1c36c800916ea 0x263ab8632800f 0x1d722c4c0071725 0x2e0a2f9c00714da))) (q (q (w 0x143c1ed45f596ea 0x19de5ba87490c67 0x19dc39ecbc30ac1 0x17d42c486a51072) (w 0x134c5ca84f68cef 0x1d5c0b6883f097e 0x299e01f83228eab 0x1594238846f0856)) (q (w 0x80c2a188e094db 0x1374249898707a2 0x29b425f84d309ee 0x1d942f9875108a2) (w 0x1d343ab816d0eaa 0x1be4351868d16fa 0x1a9c2d0827501a6 0x5cc003875d0a3a)))) (q (q (q (w 0x19dc1f2874502de 0x8b439c8b750e92 0x10a442e87448eab 0x8b439c80070eba) (w 0xcec278849290bb 0x134c26882030012 0x1d942f987510aca 0x143429f85430a82)) (q (w 0x2dd43a4875702da 0x15843aa86d910ba 0x263aa86d910ba 0xe841e3830708c1) (w 0x33434e8745101a 0x5bc42d8521016e 0x1d745ba874902ea 0x12fc1168739000e))) (q (q (w 0x2174004874d0aca 0x216a004c7550db2 0x1b6400486f9018a 0x1ce4003875d0eaa) (w 0x1a742c44009845a 0x5bc0b982750be2 0x16220b6c22d0e72 0x19dc1f2874516ee)) (q (w 0x2dd43a4849f0e9a 0x1c3ae8b810012 0x117c24f874c88c3 0x1a744fb880d0e6a) (w 0x10a452883070b12 0x31406686f90e8a 0x5b405b84610db2 0x2dd43a4817502de))))))) (q (q (q (q (q (q (w 0x8b439c80070eba 0x27a424040098012 0x5d40b8869b111e 0x1c3ae851f0a7e) (w 0x243a885f30eca 0x1c5d9875c8013 0x1d820b6c22d0e72 0x15f2004cb790012)) (q (w 0x13741f081e90516 0xca4030846708da 0xd4451284f7047a 0xc1c25f884b0692) (w 0x10a429f8a51162e 0x23fc34e880d177a 0x1a8c34686a51072 0x258c3a283a1016e))) (q (q (w 0x31437c8b750e92 0x162435385a104ea 0x1c3ae89f70e6a 0x8b439c816f02e6) (w 0x5c600480070b06 0x59c03f82a5027d 0x14fc39a8ba10d82 0x9d405b858313e2)) (q (w 0x177c2d088390d1a 0x1a9c35286a30df2 0x5bc0b9858902da 0x17d41168739000e) (w 0xf943a280090db2 0x2dd43a481710db2 0x1c5d74009977a 0x2dfa0b6c22d0e72)))) (q (q (q (w 0x17d4152814515aa 0x5c60048b750e92 0xe845bc88670ec1 0x5b406287450df2) (w 0x1d2405b81710db2 0x8b439c800916ea 0x5b6003875d10b6 0x17d40a081671761)) (q (w 0x27dc03886d90d82 0x177c51580610012 0x1a9c2d08275016e 0x1d740b687350a3e) (w 0x8b439c8173000e 0x74c370400782de 0x5b617e862e8013 0x113a0b7c2fd0c55))) (q (q (w 0xdfc59f417185fa 0x5d615189ba82e7 0x220e9c3a11631 0x3cc537422d9662) (w 0xdfe446800885fb 0x2ea2227c4af15bd 0x10645184461854a 0x162629f8a1288cf)) (q (w 0x222f9c4af0cf9 0x15fc54d45f592ae 0x16262bf85888c57 0x18be202840d06a9) (w 0x159449e850f1629 0x19de07c84290ac2 0x143c10c8b29078d 0x3e42b0893d0aca))))) (q (q (q (q (w 0x2dbc1db467d8852 0x243444187028d83 0x148c34e8835101a 0x1b865da81628db3) (w 0x14620c3c18704e9 0xa8c29846f988a6 0x27741df827c8e6b 0xe7c08283ce8e73)) (q (w 0x2c7c13a4745865e 0xfc23583248e93 0x1d46197847e8e9b 0x1f7452d4755889a) (w 0x1d7629f85188eaf 0x6ba3b0c5051115 0x6dc0f24765808e 0x272432a485b80f2))) (q (q (w 0xf3a42ec4c10892 0x130c22d4883865e 0x2aa2445c5050616 0xe9c1f0488d81f6) (w 0x106449183b2927b 0x35a491c6af106a 0x255e00385870b56 0x1f5a4b1c2070319)) (q (w 0x1cca4ddc43f0872 0x26ec39289dd886e 0x15b62b685189377 0x23ae24d84b911d5) (w 0x23224f8c57f118d 0x131c1da83b9061e 0x13f24fbc0070aa6 0x18b2113c221044e)))) (q (q (q (w 0x82c2f94a13901a 0xf7a512c4f709fa 0xf7a02cc05900ba 0x4aa515c05100aa) (w 0x22f434e4a318212 0x17de00385f694b7 0x161a3c1c0070f05 0x1c0054587800e)) (q (w 0x162e003858a8017 0x1652464c0071191 0x1c2c74595800e 0x164e00385928b1f) (w 0x17aa2f4c0070bd1 0x1c11945eb800e 0x164600385908467 0x16d22f0c0070bc1))) (q (q (w 0x1c42745b5800e 0x9160038244909f 0x28820f8c00703e1 0x1c5234a21800e) (w 0x28260038a08948f 0x2d1a52ac00714a9 0x128c5d64007800e 0x1bc41f287d294db)) (q (w 0xf8c1f486e694df 0x6dc0f34a6f94de 0xf9c3724a9b80f2 0x3a43d84aa98f76) (w 0x17bc3254ac781ba 0x164c2e881ae8bdf 0x2aa2026c0a3009a 0xa62554c51b14de)))))) (q (q (q (q (q (w 0x6143b84adf902a 0x2a42004b158f96 0xdc0aa81608153 0x6ba0b0c00f0076) (w 0xd5258cc2330b9e 0xcac1a44b1f8b2a 0xea408d83da9663 0x2d1e0c28274967f)) (q (w 0x2dd60f3803103c1 0x24b25bbc0c50e09 0x261422d492d82f2 0x2de615089a8930b) (w 0x255a086c58b0219 0x10bc2f24b7d8146 0x6cc4714b7f886a 0x2692471c29b0eda))) (q (q (w 0x15f25c0c0ef0542 0xc2458f4b8390ee 0x202e0c2880a970f 0x157a5c4c1a90ce1) (w 0x11c25c9c4b7097a 0x12dc1ae846f14ce 0x6a424d4a678976 0x24245c486b6972b)) (q (w 0x7325cfc4bb0972 0x15943fa49019202 0x2ea625b8403081e 0x7325d7c4770fb9) (w 0xeec28c4bb1830a 0x146405585fe9767 0x12ec25e892504fa 0x2ef608c8298976b)))) (q (q (q (w 0x27d629189f50395 0x5225dfcb930fe9 0x205a5e2c147014e 0x4943534bc78a6e) (w 0x2f263268a66824b 0x2d5e59583a116ad 0x213a540ca810909 0xe8428c44c98992)) (q (w 0x2f2e13184bb097a 0x1a2c2ef88bf173d 0x1c3a5cfc4ff0d26 0x11ba5e6c7f5162e) (w 0x7dc57cc47115f2 0x196a5e7c4bb096e 0x4542cf4bd18806 0x2f56173872c97a7))) (q (q (w 0x12ec25e83970a31 0xc1c1868bae97af 0x270c3534baf896e 0x2f6621c872c9387) (w 0x182c5edc8b30e59 0x2efa5eec5250d4e 0x7dc12b4bbf85a2 0x1fc25f0c1fd17bf)) (q (w 0x2f962508be38a4a 0x11c25f3c8890fe1 0x8040fe87dd1082 0x1ed2420c4bb096e) (w 0x2f6a3dac4bb0972 0x1474353860b047a 0x2f843da84a10fe2 0x15f44e18be497d3))))) (q (q (q (q (w 0x12e425e8be90ff2 0x1ed65f087b5047a 0x12f416782d11799 0x2f3653389c3896e) (w 0x1a74406817f1709 0x1ed43f387dd089a 0x1f0a5f0c9c30f86 0xee25f2c9c3175e)) (q (w 0x2f845f2845f04e6 0x12dc25e85630806 0x148434e880d106a 0x1ed43f387dd089a) (w 0x270c3e182d10fea 0x6542ff4bcd979a 0x2f5c080888297c3 0x1f9c14f82630532))) (q (q (w 0x1a6c40887d10f6a 0x2f5e5e6878f0a3a 0x98c3d68be103c9 0x98c14c811b053e) (w 0x2f5c5e6878f053e 0x46409586ee97c3 0x77413182990202 0x16fc5eb8be100c2)) (q (w 0x2f343c7851d0d4e 0x2f5e2bf8bba83bb 0x5fc28b88d110b9 0x9f422a832511a3) (w 0x210407c88090506 0xb5c3c7870f055a 0x2f5c3fa835d05a2 0x1e3c4f988409013)))) (q (q (q (w 0x1f0c207823d05a2 0x1fc45eb87f51012 0x10dc3e8480983ba 0xd425f0c3e713e7) (w 0x117c0bf81e500c2 0x180c302880d117e 0x2f6c3da87e7089a 0xfb45e487dd061a)) (q (w 0x1fe415387c3047a 0x4840ee87f11012 0xb1c16685ea97b7 0x2f6c5f086ee97cb) (w 0x20243fc81dd0fe2 0x2f864e1878e97b7 0x1fc45ed83e313e5 0x2eb440487f903ba))) (q (q (w 0x1cb20eec1dd0fe2 0x1cc5394809887e 0x2f6e2ca861a94e7 0xb2c5f4c2d5109d) (w 0x7dc0ee825697d7 0x3742ff41dd83fa 0x2fbe26087f497db 0x2fc625c84bd0ae9)) (q (w 0x128c2bf8bef0fb9 0x2f9e11e8be697df 0xc1c3c780f90791 0x1c3c3e1845b1386) (w 0x100c20b840f101a 0x13fc479844d0d12 0x149c5f787dd0fea 0x8f45f384a30afe)))))))) (q (q (q (q (q (q (q (w 0x2fc412b87b50fce 0x7760fe81f703ba 0x270e25c84bd0af9 0x7760ee8be785ba) (w 0x2fbe29c840b0aa9 0x1fe25f8c2d10f1d 0x7760ee88099012 0x7325f9c3991219)) (q (w 0x73c2384bf580e6 0x77425d84b703ae 0x1a162f5868497ef 0x7f40fb81d704ad) (w 0x22dc2384bf983ba 0x12ec25b88410ef2 0x11540ee81a9047a 0x22dc5fb8bce916f))) (q (q (w 0x149435385df17f2 0x2fe6271884e916f 0x229c3bc81d71799 0x177c0ee81a9047a) (w 0x22dc3ee85250d4e 0x22dc5cb878e916f 0x7dc12b81dd039e 0x104456e48b783fa)) (q (w 0x1f0c2ff80f50e1e 0x146405b83bb0156 0x12f45d68263125e 0x22dc3f881cf0976) (w 0x6dc0ee81d71082 0xf9c5d643bb83ba 0x22dc3f881dd03ae 0xedc139845e8bff)))) (q (q (q (w 0x11343398835101a 0x2fdc3ee830d1366 0x1f0c2ff87d10732 0x6a43da87e7006a) (w 0x7540eb88b70fe2 0x17fe1dd878f03ba 0xeec3c780cd10f5 0x75432687c3175e)) (q (w 0x1fc40ee81d7039e 0x73e2ff86ef116e 0x100c20785630fe9 0x1f0c25b84bd039e) (w 0x7740eb81d50c9a 0x1fe20e7c8b70fe2 0x1fd45eb81d5886e 0x1fc40ee81d705a2))) (q (q (w 0x1f441dd878f116e 0x73e0fe8bdf039e 0x75e25d84b708e1 0x21e45380871359) (w 0x20c0eecbbf0f1d 0x1fe44bc89f283fb 0xeee15481fd0afe 0x7560fe857f03a9)) (q (w 0x158c2018a7f0891 0x17fe18684b7097a 0x1e3c066832710f5 0x2f243ee830d0bfe) (w 0x7543e8864d0f86 0xeec37784b7097a 0x100c4e78a9083ab 0xb340d585630bd2))))) (q (q (q (q (w 0x9343ee8087058e 0xa9c3c78779179e 0x1f9c26f81d50546 0x12f42bf87f9158a) (w 0x12ec25b84ad0972 0x236a043c1fd0f52 0x1f7449984c1061a 0x25e43e88a67065e)) (q (w 0x12ec25c8ac50fce 0x1fd401a87c3081e 0xa0a01ac2a9010e 0x3e4192827d11a2) (w 0x115404387f506ba 0x11242cc86548357 0xeb20fec30d03ab 0x2ed40d580e30f5a))) (q (q (w 0x224c545851904fa 0x12f40fb845504c6 0xb5c38784bb06ce 0x24220d5c0870fea) (w 0x1f4419780731202 0x93401a86ef0c9a 0x75c3bc817f14ce 0x1f9c0d587dd1082)) (q (w 0x2fc425d84b9158a 0x174201ac0870fea 0x75e58881ab8b26 0x1fd45f882a30069) (w 0x19b422d4035810e 0x1f0c5a9870e810f 0xeee201840f082e 0xd425084bd1559)))) (q (q (q (w 0xbc440b45ff86c6 0x19d434386bb09f2 0x14dc26f84c1111e 0x2f1c18686b485e3) (w 0x1f444eb8bd50f86 0x1fe426f82f10eaa 0x2e4c3fa84c10bfe 0x1f9c25187dd089a)) (q (w 0xd22178c0350942 0x2d5a2cec45b0b3a 0x103c0ea436386c6 0xd8c3e181d5861a) (w 0x28bc3fa8bd90fa2 0x149c25187dd0942 0x202401a877905e2 0x129c2608b9e85e3))) (q (q (w 0x13f21b1c1c308aa 0x22fc346890908fa 0x29cc17986050c0e 0x12743f3857d05ba) (w 0x27c43fa83630fba 0x93401a84b9097a 0x181c4f5436385e2 0x1ad64ad85df0bff)) (q (w 0x6143c7843705b5 0x1cc35a81cd08aa 0x188427e46bb849a 0x1f9c18384df06a2) (w 0x1aec3ee849d08ea 0x1fe435a81cd02fe 0x12ec25b807306c6 0xd8e178824d006a)))))) (q (q (q (q (q (w 0x211c14181610345 0xb5c201840f0e1e 0x130416888f30f1e 0x12e40fb89f10fea) (w 0x9340e183670402 0x11541b186ef05e2 0x80625b8a9882c3 0xcbc07688b90791)) (q (w 0x105c3e887c30e1e 0x112420183bb081e 0x181430488bf1072 0x15f429382dd05e6) (w 0x12f410087f5153e 0x1bbc178824d0972 0x12743f3856706c6 0x202401a81610fba))) (q (q (w 0x1314261884e82c3 0x14a415181dc8403 0x112201ac03502c2 0x2b0c22d41619072) (w 0xac52a41dd88be 0xd441b6844885e3 0xc2c524844886c7 0xeee170853c86cf)) (q (w 0x1fc43bc824d17b9 0x1cc1a844b7806a 0x188612684fe8977 0x12de25b8be70ff1) (w 0x14e629c83f50aa9 0x16522bbc5850aed 0xbca35ac1050216 0x1494353860b096e)))) (q (q (q (w 0x1de412680350fe2 0x1aee2738232896f 0xa7c13187ad1769 0x1ed610584f68ef3) (w 0x12da3eec37109ed 0x1de65ec87d10ef2 0xd42b385831751 0x149435288390892)) (q (w 0x213a3f3c0350fe2 0x202616387f58486 0xbcc21e8841859a 0xfdc16e872d116f) (w 0x1e3c3fc80cd0afa 0x12e425e87790fce 0x1a9c30587a9095a 0x20e45db869d106a))) (q (q (w 0x1fc437785250d4a 0x2f2c3e844ad806a 0x2f8425687c317b2 0x17a2256c4ad0f86) (w 0x2a44170c2e505c2 0x12f64c788168973 0xa72377c3991245 0x3dc4b5477985de)) (q (w 0x1f9e28084808f53 0x1494353860b11d9 0x894114848091a3 0x2406078814491b7) (w 0x23c2491c03517c5 0x6dc3d681df04b6 0x12b403c81cf054a 0x23c610884fe839f))))) (q (q (q (q (w 0x2fb2419c30d1065 0x26524b5c4ad01d2 0x12dc25689798556 0x2dc0e7896a931f) (w 0x23c5e18162839f 0x7dc09f807d00fe 0xbca047c4ad06ba 0x270c16e81f784a2)) (q (w 0x1cb4366843f0ff2 0x73c04784ad02ce 0x2f643e884ad054a 0x1a9c2d0860b096e) (w 0x1fc429286a51072 0xd64c7878f006a 0x104449181610d49 0x1f0a01ac0350e1e))) (q (q (w 0x1f442568035120e 0x2f643e8811917b2 0x3542c74035895a 0x18c0858128811f) (w 0x73e0848a4a82c3 0x2b021aec383079d 0x6b419b81cb008a 0x12b629186a70bbe)) (q (w 0x12d40f785e30b45 0x20d41cc8806896f 0x1c6a366c5230d3a 0x12cc25b470f839e) (w 0x42c031812a896f 0x1e3e16582328e5b 0x148c35288ff1439 0x1f46317865a8f87)))) (q (q (q (w 0x1ad400584b7086a 0x1c6a005c3990216 0xc4c1d944b78212 0x10bc2ca862f06aa) (w 0x4ac1e78049086a 0x1f0c3b587770016 0xe6436680cb017a 0x20d435385bf04de)) (q (w 0x148c34d88110d3a 0x73411081b08017 0x1ad431746cd8392 0xe641da84351496) (w 0x1f0e291869d106a 0x6c23f8c04f0391 0x6340e587f983d6 0x2422483c6cd12c6))) (q (q (w 0x1a9447f8923879a 0x263e525896b8a46 0x164c2e685c9120d 0xcbc19889958b16) (w 0x2f444e83cf00e6 0x177c34d88110196 0x25ac1cc85230d4e 0x2e137800b131e)) (q (w 0x72a44ec0731461 0x4b24b5c1c912c6 0x1a9c2df87c3004e 0x1a7441a8399076e) (w 0x2c38747c38a46 0x12de00584b6931f 0x4ac02485950fa1 0x1a9c2df87770ed6))))))) (q (q (q (q (q (q (w 0xe0c4c780bd0196 0x204425b8399079e 0x2e00585230d36 0x1c7225bc0cd0e39) (w 0x16fc31c47d1839e 0x9824c7c5230d4e 0x227425b42618b26 0x2c29186a70b7e)) (q (w 0x33438749ad931e 0x2e00589ad0ed2 0x2262387c5d3120d 0x273e07589c38542) (w 0x5c40b785c10e1d 0x1c3e150829882df 0x27ba4f5c18d038d 0x1a8c34689ef849a))) (q (q (w 0x262c11949f38a46 0x29264e78714943b 0x26aa533c9cf0ded 0x6fc24b49ab806a) (w 0x29660118a5894e7 0x29fe01180290399 0xa843794a9f849a 0x2b0e131870e9583)) (q (w 0x2d4e25a84b30b45 0x2652524ca490de9 0x1fca4cac02b061a 0x9041194b5785a2) (w 0xdc42674247848e 0x106420585e49727 0xb7c17182328817 0xcbc1a38994973f)))) (q (q (q (w 0xd542e981b0932b 0xd3a195c32b065e 0x1243f84ba9808a 0x12c02281c88fe3) (w 0x13fa0e4c7f1079e 0xb341b687f18be6 0x28cc1da83b707ee 0xdbc27f4baf849a)) (q (w 0x85e01b821686df 0x7225dac36f06a9 0x2ed4139c00704e6 0x27bc34d88110bbe) (w 0x1a345d7824d1466 0x1a9c34e88350d46 0x2ed621783990a46 0x2ed41d982730c5d))) (q (q (w 0x27bc34d88110bbe 0x1a345d7824d1466 0x1a9c34e88350d46 0x17ca139c3990a46) (w 0x2413945f3859a 0x5e414a42738016 0x97c2ca4baf82f6 0x18b413a8315089e)) (q (w 0x18b60c283b5076e 0xe0c221810d079d 0x9d4316831504be 0x6140048399076e) (w 0xecc5228b7e8c5b 0x354060858f061a 0x61450d81c90c5a 0x2c004839904e6))))) (q (q (q (q (w 0x20d435385a10bbe 0x1a6c408869d101a 0x241a139c2d10a46 0x18b61e78883068e) (w 0x241e1c18ba9079d 0x19c4b5804b079d 0x18a42e4833112d7 0x292250dc001120e)) (q (w 0x104438e8a4993ca 0x20d441c868d076a 0x148c34e86a50d46 0x10dc21c87310732) (w 0x22625d4c2730016 0x2efe3c98bb59582 0x11042218a1b163d 0x17242e8862c978f))) (q (q (w 0x1e7450d862d8146 0xdbc220802b178e 0x26541e7436f849a 0xac0048399021a) (w 0x286c314862d0f3b 0x241cc802b0612 0x23640bf81c88c5b 0x2d4c15080a504c2)) (q (w 0x2dc00481ef0dda 0xe6431681ef9022 0x204421784350872 0x104452442618056) (w 0x10dc1cc82610766 0x1a8c34688fd1072 0x20d434d86a511fe 0x148c35385df0d3a)))) (q (q (q (w 0x2c5d484390e62 0x134c0d0426184e6 0x80e01a820291b3 0x1ac2355c0350d55) (w 0xd446646b1806a 0x190601a8640919b 0x183243bc03510ed 0xd43b6460d806a)) (q (w 0x4e01a80128edb 0x7200cc0350031 0xd4547401d806a 0x286e01a8af2932b) (w 0x2e0a524c03516a9 0xd44964a8f806a 0xd601a88e2925b 0x13dc27f822309d5))) (q (q (w 0x2bce2fc87f291c7 0x178a107c20f0319 0x171c0b885a30572 0xfe429c820f0b82) (w 0x9844d685f90c5a 0xac1d8869d0d5e 0x23fc48381c9000a 0x177c34d88110d4a)) (q (w 0x70c13985230d4e 0xd1c0b741718732 0x28c05283cf0b46 0x9cc4d683990f3a) (w 0x204435385df0386 0xfe401585230d36 0x70c4d682730c5a 0x1a6c40886a70bbe)))))) (q (q (q (q (q (w 0x5c429186a511fe 0x24051810c82df 0x7be0f7878c821b 0x5c40b7810d06b9) (w 0x177c01581ef1022 0x9cc291869b0d4e 0x4361cc81c3135a 0x179c2e3838312d5)) (q (w 0x35c0f785ab0b5e 0x204400480050002 0x12b42e3896282df 0x35c4ab85af0392) (w 0x26b400482730732 0x204435385df0386 0x2b2a06bc5230d36 0x4c3544171881e))) (q (q (w 0x7be150827c8393 0x26b4004827306dd 0x1a6c40886a70bbe 0x1a8c34686a511fe) (w 0x148c34e88350766 0x220a107c3990386 0x83c08680d70146 0xac16b869b1022)) (q (w 0x148c34e88350766 0x11ec0b640d78732 0x9140c685a3038e 0x171416582d50aa2) (w 0xf3c1c1840b0c52 0xe644ab8b7d014a 0x177c4d6800904e6 0x148c34d88110d4e)))) (q (q (q (w 0x2a7c20c81c307ea 0x35c1fa841902de 0x177c4d682730732 0x70c291869b0d4e) (w 0x96c0f740d785ae 0x35c376878d16a6 0x1a6c13989ad0732 0x5c405b81c30a46)) (q (w 0x2fca06bc1c304c2 0x148c06b869d106a 0x4364d38a8e81af 0x104438e8a670dad) (w 0x10e413989ad01ae 0x9345c840d78386 0x5be26f8b4c82db 0x2e06b800b0db9))) (q (q (w 0x7220b8c6351105 0x9fa0e4c01d0032 0x19420f7c17b02ee 0x1b5a107c013003a) (w 0x2140204261896e 0x9ce16887308083 0xae6150829f0015 0xd7616382cd0bd1)) (q (w 0x1bf21b7cbab151d 0x113422f43f985ae 0x43629f810c8817 0x10663c480cd0dd1) (w 0x11ee37b81670d7d 0x12b600d80110e41 0x21dc1ac81b70529 0x2a840c7819709b2))))) (q (q (q (q (w 0x214c4728b970ac6 0x1b5225bc53f04c6 0xedc17b84b70f86 0x2c39888ad016e) (w 0x103c21c84030732 0x147434e88350822 0x104453382b90cb6 0x21da005c65b0872)) (q (w 0x6dc38744b790b2 0x16be0908bbe8aa3 0x49a005c00b11f9 0x45442f45c78212) (w 0x18b6168800a8bc7 0x1b5a130c26f04c1 0xdfc21c82610f86 0x8a417442618016))) (q (q (w 0x9443d584fd056e 0x1a8c34681670d7e 0x212427b42e98a3a 0x18d629f857d09ba) (w 0x21dc44482051011 0x1a3431a870f85ba 0xba231ac51d0d46 0x2421a862f0bfa)) (q (w 0x98421c865b0242 0x1184256863485d3 0x18b4398871b05d2 0x10d41fa800b081a) (w 0x196c20181210012 0xba621c826101ae 0x1c8400b870f0bc5 0x374074871b054a)))) (q (q (q (w 0x10d420680d705d2 0x196c1fa81210012 0x1bdc00582610872 0x2e32d84390822) (w 0x26ea130c44d1621 0x2e00582e98796 0x1c52230c8dd076d 0x21dc01a44ad859e)) (q (w 0x7400c801e806b 0x42437b45e38026 0x38c07a86988bfb 0x98c2a8462d8daa) (w 0x1c3e11e81de8c6b 0x9ac4d8479d89fe 0x83e00c820e8f57 0x13f23e1c4110e29))) (q (q (w 0x98c4d8480989c6 0x217e162820290b3 0x165246ec30f170d 0x15aa483c0bd0196) (w 0x1141a6495789ce 0x1a6c4088331079e 0x1ca24b1c6a511fe 0x10dc005496b9626)) (q (w 0x97c0c582748017 0x8340c549ad859a 0x6e424087e494cf 0x2a7e25984b10352) (w 0x2c4c3ed830d08b5 0x12c425787510fca 0x35c00587770966 0xa6408083cf0652)))))))))) (q (q (q (w 0x20444478a9f1597 0x147434e869b101a 0x98c06b87770732 0xae6005878d0572) (w 0x2b2a5a9c1cf0e55 0x2a7c12d8811101a 0xe6425a869d0a16 0x147434d888f0966)) (q (w 0x2a7e00580d70eee 0x21bc37680cd16a5 0xae406b800b153e 0x12845d384968017) (w 0x125c4c1849481af 0x1c4406386f08573 0x26162608984818f 0x23f254fc4390e5d))) (q (w 0x8e44c14acb971a 0x2d56222872e96a7 0x63c13d4b7d8016 0x6dc14a88771707) (w 0x22b407180f50f62 0x2df43fe875f04c6 0xb878016 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089819494550180372486),(4,548888),(5,8120885333),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(22,136904701436071),(26,9408668234492650209430),(32,59243416400319521383055493),(38,59485042142220358107737827984432865284),(44,118761685573767),(65,140754200363189),(67,1914089222039158852),(69,62266173671216612128178312),(70,124258908332187),(71,119989023840511190087385094),(84,9224362949183414640787),(99,9150287705672744869909),(107,75264155684703894810968198),(134,77078355881694106637140130),(146,1697870804890583048),(156,216195324652494868),(166,1126020867819806867),(176,10330568516986596392967),(182,12818784297),(183,202318663180329),(184,1535784103621312534),(185,16913375373),(186,136901949825159),(195,11363649242107861958661),(196,10773132750418941878276),(197,10773348923201055662084),(198,10773348927599370608644),(208,810742502202318980),(209,1026915284316102788),(210,1026919682362613892),(211,1026919682631049348),(213,1328598175166021636),(215,1324083581899038726),(216,1324114368627269638),(218,92368640614409),(224,1035923583082487942),(226,886464203846024866999950450725),(228,981897982156111924),(231,544983385748217876),(232,1121523865060016152),(233,136903627808918),(234,8389435477),(235,7261357683376656222098046144528388),(238,881501563282706316697627066372),(247,101167217795220),(248,37480611379034499618013212),(251,21475344401),(254,68726255485013),(256,269902968825080357342314709038),(257,102266259734690),(263,981897982156013608),(267,98967322140813),(275,24696447015),(277,311992929754936902669436469278),(278,186922681524277),(281,1783483730447679532),(290,1819512527466668073),(291,1783483730447704105),(300,105015240130704),(304,108209708004950944006864902),(313,16911867934),(327,15436079171),(348,9371990951566763212966),(352,136904768659609),(353,136904768684185),(365,1026920226614485017),(368,1819524075560099884),(372,2080855),(376,207994783005536658841307095046),(378,80273342496835),(382,815235655193903188),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(395,11953940565911115702276),(400,136904768675993),(401,116561924366468),(402,125358017388676),(403,139105000063069),(405,2150158273491089234897139394732038),(412,12027736550504854511622),(417,1121523865061073049),(418,126457663250566),(421,140204511707199),(426,15053020595190753755202),(428,923326993851793540),(430,222108462784558),(431,932334193106534532),(433,193536058826760),(434,986377388634980484),(435,1603474988169183309),(436,119860593524899),(439,13577952193605706989676),(441,37783433354950489835978772),(443,972894631594926228),(447,66526158282805),(469,572025879065509936),(470,981902380739747986),(477,210015244632123),(507,186923084324884),(508,92369446740008),(517,1603338098971279396),(524,8412526029114077519893),(547,12913288356282797506590),(551,1837528577592639554),(553,15436906723),(560,382851053001408532),(563,1878069770868924493),(573,725163654659670032),(583,139654889193525),(588,1071984270166769833),(598,139648446742581),(603,77076068485430615517446292),(604,4685950418068598939692),(605,180324470693913),(606,115465624213971494951764030),(612,2535571103424878000936832075251758),(615,13429788191944442740780),(620,130307430383788),(621,138554371571884),(629,13503584176538181550126),(633,131407076245678),(634,139654017433774),(645,1878068121400131634),(668,208915598770267),(670,1720444884026376251),(676,1144052860663316666),(680,6678523088335531065479),(684,1044961022799618212),(694,9482775003198496850098),(699,9408974522153567109310),(707,1751936540138848260),(708,140204713124045),(709,1769950938648330244),(710,202326045212720),(711,1787965337157812228),(712,1751958533056086060),(713,1823994134176776196),(714,1842008532686258180),(715,7748447747163028619411),(716,1878069770868924484),(717,1535796200598184028),(718,486444291670458436),(719,117661570228358),(720,3547445),(721,1860053722890649650),(723,3318025),(724,3350793),(726,3252501),(727,1134991228670017588),(729,3252503),(730,25994340227052891329839108),(732,3449113),(734,3514649),(735,3547417),(737,3219749),(738,3252517),(739,1261055726500126740),(741,3350821),(743,3252519),(745,3350823),(746,163279154626568),(748,3449129),(749,1771072099553237975048),(751,3547433),(752,1769972931565568044),(753,981897982155915292),(754,14610298737421724516418),(755,14352044320389790793794),(756,1819512527466643500),(757,1842030525603495980),(758,14499618272979467206722),(759,12876304794493026664514),(760,3416373),(761,307042076661112988414421516341),(762,46733740654612),(763,2150190453584585897409895756611588),(764,208915598762076),(765,136349911851128),(766,702609372504858647),(767,237522966798384),(773,3547457),(774,9408668239440653861014),(776,3252549),(777,3187015),(779,3252551),(780,3318087),(784,24696946729),(785,3481929),(786,3800484190580992409622),(788,14942340130748496445506),(789,126039925673850285035528260),(790,6678405983748827086872),(791,15053020596840490975298),(792,3318111),(793,138003206561942),(794,815244451555491975),(795,2941269),(796,153934379556884),(798,3514709),(800,105015844151461),(806,1121523864994226360),(807,80273342496875),(808,756685010740740136),(813,991324),(814,1026900988382969956),(816,954843394345042004),(817,1134987379439861884),(818,1143994578694602878),(820,12080635956),(821,3449189),(822,3481957),(824,1071983720075149383),(826,3481959),(827,9445872502353392214173),(829,3285357),(830,9445872501803636400285),(833,963850593599782998),(834,1652879341253935148),(838,3481969),(839,7969822190145161576581),(842,1148557009912398040),(843,1035908187637710950),(844,684627416702812184),(847,3121529),(848,1535786853340037188),(852,810728206269186100),(853,1040435979876663446),(854,3121511),(855,3416445),(856,76171514145718916993065096),(858,15089828501747556081668),(859,1333091880732508185),(861,14610393324560650289196),(864,8458606640825314068308624958464037),(869,117658684162199),(870,89471357796387604540751878),(876,5192923292768438699446070017433641),(880,8744783632610385698964),(881,1031448572636463213),(887,15385147574503235821645),(892,1126026365982359730),(897,13134568224770857803817),(903,6789163018732612681777),(907,972895731106496665),(912,80273342496798),(918,1261055727171215367),(922,140754200232117),(924,5192923325111484595279336037564584),(926,193531228430586),(927,16912711733),(929,1117012568181407864),(930,1540287703248216083),(932,30528992813381748808515604),(934,128106796458149),(936,1612349146651181143),(937,1116976830361927800),(938,1612349146651205719),(939,1026940575633997924),(941,1044962122311188649),(942,1148557008368713906),(944,544989986912116756),(946,1324083581899038729),(950,9408668237791386419350),(956,9371783756843356307606),(961,59152694578462176571797440854736879652),(967,1783494179029368876),(972,1035926876180766772),(974,111227964567564616685650028),(976,1035926878865449012),(977,544992186337902630),(978,1144039658134085701),(980,8449599696438547423365),(981,1040432680334966931),(982,968375086901174407),(984,1116972980930379896),(986,202317521887277),(988,1914089222039158820),(993,1144000075715551317),(1000,6641372849922596085780),(1006,202317522247757),(1011,1612356293946564646),(1016,7464233773500023745942317349339180),(1018,262470492037476332793191866412),(1020,1324114368560160774),(1024,76473782579684614331105333),(1025,194065480204296),(1026,104465954152598),(1027,1531279404348096532),(1028,202317052117039),(1029,563005484463202345),(1030,3416421),(1031,495455339417452612),(1032,3383639),(1033,3121244),(1034,1071984270166614182),(1035,1720444884832018494),(1036,140754603065555),(1037,8560320698775009263749),(1038,196821105041475),(1039,3800443658184345960468),(1040,15237506057473788264470),(1041,3383679),(1042,563017031013466204),(1043,1612349146651205702),(1044,572025880273862718),(1045,17047216301),(1046,140754603188444),(1047,2892119),(1048,1544781406935744532),(1049,1603336998386032676),(1050,3416405),(1051,2793564),(1052,3514721),(1053,2629724),(1054,1333121018595975206),(1055,140754603188460),(1056,32039854985043497655377969),(1057,12349366422),(1058,1139515171880190106),(1059,689132662241525788),(1060,139104999932013),(1061,1657518193899421744),(1062,9371635122109512581172),(1063,262470492037476332793191841836),(1064,828760199313670279),(1065,101167217746067),(1066,117110337872019),(1067,1261037034399662085),(1068,1040432681140428950),(1069,8560118005452407775367),(1070,68726255484964),(1071,75564874290398735776366746),(1072,3407964),(1073,104465953898643),(1074,21476401200),(1075,9335025395928627650708),(1076,990909030104334357),(1077,101715093651496),(1078,7969952822025031950489),(1079,101715094102056),(1080,25692699239112873404039188),(1081,118209849352345),(1082,30528992889958886600376340),(1083,140200551743650),(1084,25703202864),(1085,50583239688212),(1086,1148557009912398008),(1087,139654889914492),(1088,1044936279962443912),(1089,1540287703248683030),(1090,3449209),(1091,3088705),(1092,8120680496),(1093,195719848419405),(1094,7859209291242790887558),(1095,3383655),(1096,116010826121366),(1097,16711590021),(1098,1531270607113969684),(1099,959367887847833757),(1100,12349513876),(1101,1044962122512515238),(1102,1261055727171264537),(1103,23958749225),(1104,136901613223960),(1105,1121523316177813670),(1106,11275329576),(1107,10920927384338698674214),(1108,972895729361404054),(1109,7969822186296669437973),(1110,12148088980),(1111,76473782579671963706171445),(1112,136904768684213),(1113,175930383663135),(1114,138548666081304),(1115,792313664997619406736013565983),(1116,22013321286),(1117,139648177987608),(1118,15385071001765033975876),(1119,3449161),(1120,6174588996),(1121,46733807820820),(1122,1153058409375523029),(1123,140754603188462),(1124,262468981064678267941168398340),(1125,125906430894253),(1126,9298203974172413624516),(1127,76171071437359852419358856),(1128,8120680489),(1129,3022940),(1130,117657945956485),(1131,10201260056),(1132,76473302878739515617616004),(1133,1612345298024652847),(1134,262470492295739758674184388614),(1135,176473294159880),(1136,137454121795771),(1137,13578452024990328733774),(1138,101167217746053),(1139,1139534965237235890),(1140,14228119636),(1141,631419243840446821342454792354),(1142,21475344425),(1143,1148555905367113890),(1144,24696455213),(1145,7248511024),(1146,162730472685576),(1147,38485658746888),(1148,16711590036),(1149,11275001896),(1150,12080308276),(1151,3514697),(1152,65289853400911829846261893),(1153,11363577184513824161817),(1154,139650057035828),(1155,15089819494548301324294),(1156,180324604911641),(1157,55617155022412750564565000),(1158,1531279404817883218),(1159,810733700538114069),(1160,1711436586065633372),(1161,69827377799260),(1162,1603350193733673028),(1163,16912449623),(1164,1153061709319880894),(1165,1144051206965936180),(1166,1477219165248233497),(1167,1026919676791791668),(1168,153941761531924),(1169,1477228509284999191),(1170,101167217918085),(1171,12349513892),(1172,118761685827731),(1173,6174588936),(1174,1040433780048076967),(1175,136901345706132),(1176,2695260),(1177,180326685646918),(1178,55531511914566),(1179,9482747975546707083364),(1180,1117010915222388856),(1181,9371648620261259378708),(1182,120410953269398),(1183,180871340670984),(1184,38485658640404),(1185,108308070047764),(1186,810733701075476532),(1187,8117288054694178070661),(1188,16711590052),(1189,2302044),(1190,50579212763144),(1191,136901949825174),(1192,9335097462319832473764),(1193,1531332180906229780),(1194,3394583760612538630164),(1195,1720444884831682607),(1196,1531270608053706820),(1197,3481897),(1198,1771072098453726330888),(1199,15975263202941212065817),(1200,1261037034399776787),(1201,1697904893777969159),(1202,117658214178902),(1203,279249566853939220),(1204,954810955395702807),(1205,1031433177661227038),(1206,16913186940),(1207,139649251729448),(1208,139652339400744),(1209,137454121820307),(1210,14362771508),(1211,1134992876326592597),(1212,99517144998041),(1213,13355417608),(1214,1040455769877504071),(1215,109413756452999),(1216,9150413822407310622840),(1217,139654017376430),(1218,4612140935870520262664),(1219,1071984270167023791),(1220,486426146372919321),(1221,1787985130246430726),(1222,65288783476258500376731781),(1223,66523205148692),(1224,1040455766186188839),(1225,576949881743031782161312530582),(1226,1026940575633998021),(1227,972894630654935133),(1228,1121523316177961144),(1229,828761848245624985),(1230,138001058799764),(1231,968391031027835033),(1232,180324470693905),(1233,1040432680938946695),(1234,8449437547608159715461),(1235,131403989008559),(1236,101167217893526),(1237,76473819184912146277613718),(1238,762659319474213644781349920772),(1239,140204511314031),(1240,1040432680939102358),(1241,1612345298226176038),(1242,97318457376933),(1243,8338788611661828890771),(1244,954848893111279751),(1245,2080982),(1246,1720444885033402430),(1247,69827108929567),(1248,138553901416550),(1249,12147957908),(1250,1135032458745126981),(1251,564567155623429272985993978004),(1252,15385147566807594008612),(1253,46733807820825),(1254,6174572552),(1255,12147990681),(1256,881516073455075025397207441476),(1257,130307430383781),(1258,126037305911851280644087876),(1259,1153058408234655928),(1260,140754603188414),(1261,954832948111769648),(1262,17046364190),(1263,64079746868077093224218708),(1264,202317522313293),(1265,1261023840260128773),(1266,1657518194033664041),(1267,1157564209099120681),(1268,140754603163759),(1269,6004316229888901275515296751599620),(1270,954832948111769641),(1271,24696938537),(1272,140204713124078),(1273,8121049129),(1274,544961945942671368),(1275,6896328783198528966301915363311622),(1276,186923084324932),(1277,8120721449),(1278,1261054626988498963),(1279,130307430523052),(1280,1950194986617077808),(1281,99517748903973),(1282,981901280825409620),(1283,16644038776),(1284,207993875794555023565875363844),(1285,125358017388709),(1286,1657518194033664048),(1287,8117540288163510395037),(1288,9335025395928627847325),(1289,126041880375618785197236244),(1290,17047683192),(1291,12148048020),(1292,111233277801779255799259144),(1293,9445881484811286446242),(1294,32040297616812779986280454),(1295,1144034165945630846),(1296,119996218156275477900419097),(1297,3014763),(1298,911161349673182041492268089410),(1299,24696946767),(1300,153934379556886),(1301,118761685328007),(1302,9371914346387263750270),(1303,1148557009912266936),(1304,1261055726500126728),(1305,24696709168),(1306,13209309965288424849455),(1307,1261054627659587589),(1308,544991086826258468),(1309,544994935452770340),(1310,196819494387791),(1311,66522131365896),(1312,66522131382280),(1313,1603340847884836932),(1314,1603336998922854436),(1315,168797668150216573936684183442075429158916),(1316,9445881522748464136354),(1317,66522131382292),(1318,119688231353262817271185436),(1319,1612345298225651719),(1320,990910129817288852),(1321,1153060609605869661),(1322,207993875794555024665588318212),(1323,108312969494662),(1324,1333088032240345093),(1325,13909331475868269846596),(1326,76170185763930494244798588),(1327,66525151657992),(1328,544961945942654984),(1329,8117535783463230546077),(1330,175925082054687),(1331,1315106069458231300),(1332,195720251220036),(1333,1139532216054038556),(1334,136904567357609),(1335,977398225181523992),(1336,981902380337037398),(1337,1044962122311188615),(1338,118211795796118),(1339,18858147848),(1340,1477236207812411397),(1341,123314344765348847867699266),(1342,1914056232663285768),(1343,1333091880732368901),(1344,108206830817305544302059558),(1345,118761684787223),(1346,8412688192243149996164),(1347,139654889177119),(1348,17047715964),(1349,1121521663688933544),(1350,180333127974920),(1351,1148555359906267298),(1352,1824027675187576898),(1353,1783495278541242434),(1354,1265549982761820185),(1355,1121517267924459668),(1356,140204713124076),(1357,8560118009301034016903),(1358,752135225852895240),(1359,16643981399),(1360,12349513891),(1361,118211594076231),(1362,118211593429015),(1363,959366236432547868),(1364,1121515609998917656),(1365,69521167678161807784345734),(1366,1153061709118488782),(1367,126452360929310),(1368,83021248274452),(1369,9408979025202096021672),(1370,14362337366),(1371,22012354628),(1372,7859141737249454194841),(1373,118761685925959),(1374,130307430326404),(1375,8560081976655523119113),(1376,1135008823070654488),(1377,99516943638678),(1378,1121527164670107874),(1379,9150292209824074612856),(1380,572025879401390172),(1381,101160908652565),(1382,28522168368),(1383,118761685926041),(1384,131404995559591),(1385,7969961822626411495574),(1386,7969961814927749488775),(1387,7248510993),(1388,118761685434515),(1389,7382728752),(1390,55531511914516),(1391,8781695141205238923414),(1392,1139548160047939757),(1393,118210788769875),(1394,1121526065091354820),(1395,972895731307823239),(1396,6678478045741919027240),(1397,1121523316177813639),(1398,140204713124060),(1399,136905171460325),(1400,1153058409308528824),(1401,208924121587804),(1402,3800484189481279455252),(1403,1603340847884836900),(1404,71335183677961894102401192),(1405,2924665),(1406,1720506462113882237),(1407,1126026915805282482),(1408,990910679573217413),(1409,1261037034668236822),(1410,8120721416),(1411,1531270607113789465),(1412,14295670937),(1413,7969880750134456926341),(1414,991299),(1415,968373436022988947),(1416,108209708004949294739423238),(1417,127008962560169),(1418,8412679160296561352741),(1419,1139548160517644445),(1420,32038674249289998237229062),(1421,1121495824964198548),(1422,140204713124030),(1423,262470492037476332790507159556),(1424,1040450275608510671),(1425,175926021529617),(1426,1153058409308528856),(1427,118761685926023),(1428,130307430326444),(1429,136903627808903),(1430,70126147164364328817426564),(1431,71637304344289428509073540),(1432,180325746073668),(1433,116010826244244),(1434,65289853454972069885452436),(1435,968389382498336903),(1436,9335025395928627650713),(1437,1139528917520195737),(1438,1139548158973681773),(1439,14497276051),(1440,24696963089),(1441,120411020517511),(1442,1121513417351659677),(1443,11363649242107862130708),(1444,981897982155882520),(1445,2695489),(1446,24696963113),(1447,233653603762224),(1448,959366236768223379),(1449,139654017376447),(1450,136347965653079),(1451,16912310325),(1452,120411020517526),(1453,2031683),(1454,6789203551126372425748),(1455,101166211055763),(1456,8560329682881567031432),(1457,1441249748434731056),(1458,1153058408100200601),(1459,10920711208807335895048),(1460,120411020517574),(1461,828761849185116293),(1462,881490688558824548731148017732),(1463,126035018141776923609833493),(1464,8449626711987856973988),(1465,14430150809),(1466,8560118009301034123397),(1467,7822122094977765023765),(1468,99517547618454),(1469,19931889672),(1470,136347965382741),(1471,1783483732394082370),(1472,1031423832416788613),(1473,828761849185280169),(1474,1603336999258464292),(1475,74960190033170585770188885),(1476,1071983720074371111),(1477,15369412777),(1479,1040435979876712617),(1480,12818784304),(1481,13429788191944442880044),(1482,1071983720075411495),(1483,12148088996),(1484,81921736646678),(1485,950360688592978068),(1486,9335097462319832539309),(1487,1783483730783207455),(1488,1657518193899421713),(1489,140754602672239),(1490,130306356584580),(1493,24698019948),(1494,136904768684201),(1495,12752191651),(1496,10920927384338698674184),(1497,9224389969681868800149),(1498,1135006621832806424),(1499,23623016525),(1500,1153060609606721693),(1501,140754200363177),(1502,968375086901149849),(1504,1153058408234655913),(1505,2883805),(1506,7969822190145161552008),(1512,1810553),(1513,963883583310864535),(1517,1472713363241877508),(1522,224857241853998),(1524,309517049676330112222436474926),(1525,37782842978067640652152878),(1527,1711436585126027349),(1530,1333091880732491801),(1532,2251609940426824538008949281472556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752305,get4 s2752305 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752305 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c3a985510f61 0x98c005889901de 0x29c46a80fe8aa3 0xd25c6c3cb075e) (w 0x15444568b8d1706 0x1d7c5be87fd170e 0x21d22a8c2630016 0x128424b844b0f4a)) (q (w 0x21dc3f18af50fda 0x47c0ba81b712fe 0x25245c5817f031e 0x38c13183990796) (w 0x1832365c3cb0d96 0x6dc3328949031e 0x3d4365829902f2 0x25e421b889901c6))) (q (q (w 0x1b2e2a882631596 0x21da4bcc2ef175d 0x224c4a48665031e 0x2bd60538263052a) (w 0x1a5c331841b103d 0xc14181875d003e 0x2bd40dc88930cca 0x2264053810104c6)) (q (w 0x2b2c2a886cb086e 0x3408a80fe903f 0x2a8440f40ff814e 0x1b2c1d7889901fe) (w 0x80c4db866481ff 0x2e2c0c78453006a 0x6dc13e88931292 0x253c4d4829902f2)))) (q (q (q (w 0x154421b80ff10b2 0x1d6a07fc8fd04c6 0xa6c250881516a6 0x14ba2a8c2990a2a) (w 0xa7c3c846cb8942 0x3fe00580ff054e 0x243240fc8371219 0x80a0b8c39902e2)) (q (w 0x166c48649b789a6 0x18ec28080868b37 0x21e260890d0b36 0x136a2cdc411103d) (w 0x2b2e239847106f2 0x1a4a57ac4390e4d 0x92427f4b538c16 0x207e207881e96fb))) (q (q (w 0x13e2417c82f0891 0xf45d24207840e 0x80a5c1c47308e2 0x9f41418265031e) (w 0x131e26384c884cb 0xeca264c8d309ed 0x2d4c17946a18d42 0x2e1e26e8a2491a7)) (q (w 0x1cba5b6cb6d0765 0x29dc0954b8d8016 0x2e9619188cc94ef 0x1b02350c30d0d41) (w 0x220c3128643106a 0x1896226830d0732 0x142c1db827108bd 0x3fa138c835101a))))) (q (q (q (q (w 0x13b42cf450b85a2 0x2d565aa87fc8d83 0x35a5d3c2d10ff5 0x15c440a40d78372) (w 0x2ea60dc89b10536 0x24ca043c30d010d 0x25fc1804bbf8c3e 0x2f262508ba8978f)) (q (w 0x1182285c50b122d 0x11861cc830d065e 0x2eea5e5c58f173d 0x44414c4bcd8946) (w 0x1b2e15386ca979f 0x2c7a5eac5cf16fd 0x1d0a19ac337066a 0x13fa19bc56309a2))) (q (q (w 0x94c1014b1f8d1a 0x2c54f425384aa 0x2f66167871097af 0x142c5eb857f05d1) (w 0x2f7e21c873297bb 0x2db25f0c2a70a61 0x190c29a8835101a 0xc341cc88830c4a)) (q (w 0x14d45b64625889a 0x9c641a880d04e2 0x26cc41384e30099 0x113431282710ce6) (w 0x3541978399061a 0x1b2c21c8728809b 0x1360e1804c84e3 0x1182312cbcd15e9)))) (q (q (q (w 0x241388625009a 0x9c61f68be0809b 0xf2c1d7804d0242 0x2f742858bd701fe) (w 0x11860698714809b 0x21d2285c4bf0e05 0x6a445146258a0e 0xbdc46e46738652)) (q (w 0x2db611a829a91bb 0x236623788d908e5 0x80c49684ef0929 0x2f5e1548530925b) (w 0x95a5eec68909f1 0x8be04f8099045e 0x2a624dbc543136d 0x10142f94be1897e))) (q (q (w 0x234c5a645f3881a 0x27c458e84dd05ba 0x2f8e47d824d05d2 0x26de2b089b70ac9) (w 0x2f9e03381ad0395 0x15925f6c4bf0c41 0x23625f8c20309ae 0xb3c38448d98646)) (q (w 0x2fde16786f697e7 0x1ada5fdc2cf0da9 0x134c2b24bfd8352 0x3006033834e97ff) (w 0x29fa601c24306b9 0x261a602c02316f6 0x262c5cf4c0789de 0x13845fc498b85c6)))))) (q (q (q (q (q (w 0x3026074894697f3 0x2ce05983fd0759 0xff613488e1058a 0x21625c0c2631701) (w 0xa9442d4859853e 0x2a6e1528a9a90b7 0x2f2217dc2fb1191 0x7bc13248c9854e)) (q (w 0x99614f84b683df 0x131a086c1f30219 0x12bc10044b7895e 0xcd617c83348403) (w 0xcaa263c4b117f1 0x864594432b8662 0x158c28b83c708da 0xa0c214827d0a22))) (q (q (w 0x19dc33e433181f2 0x4360fc810c88db 0x1b6217cc2f90655 0x12bc4fb432b861a) (w 0x19f6039895c8cef 0x1ada36cc60910c9 0x1345f149f78bbe 0x2ca61f68bac809b)) (q (w 0x2d8a5e4c5110539 0x13454f4be38352 0x13ae34284ea809b 0x732342c2910eb9) (w 0x20ec0fb4b7b96f6 0x12742768ac49077 0x1f9c40b4bf988a2 0x302e13482528fcf)))) (q (q (q (w 0x1b3a606c29503ce 0x90c2f54c0f9076 0x2c0264c118492 0x304e0668126809b) (w 0x158260ac4390ded 0x17c45094c178a1a 0x1cc0c2895c9427 0x306e57a8c19849a)) (q (w 0x284c5ee4c1d91f6 0x197c506879497bb 0x16ec2df84370d1a 0x1da41268073025a) (w 0x93433e4a0d983a 0x307602381b08cfb 0x1bd260fc5e10b9a 0x10a421b8c2195da))) (q (q (w 0x13437282cf0daa 0xb341128c1e9847 0x73412682f3058e 0x20f630185d7107a) (w 0x28343788c230dbd 0x25043398138941b 0xca45464673849a 0x307e3398a0c951b)) (q (w 0xbe2611c3a311c1 0x11241b1822707ea 0x197c12689410272 0x16ec2df86230d1a) (w 0x307c3f78073025a 0x107c212820e844f 0x80c611820e85f3 0xbe42ae8bff09a2))))) (q (q (q (q (w 0x14fc6038bf90afe 0x1cdc3b7849d12de 0x114402682270ef6 0x219a113c8d7141a) (w 0xf221b1c0e5074a 0x157618f881b0076 0x73c506c04d0e45 0x14442c6856297ff)) (q (w 0x222416e8229052e 0xd7437b823f0852 0x1c743958593059e 0x4040828bff0e3e) (w 0x584096812700d2 0x1a9c35185bf0d1a 0x146c15981cf0a42 0x89c0e7871b044e))) (q (q (w 0xace5dc86d482c3 0x1b7421b89e50de9 0x1a8c34686a51072 0x6f4101458d8a42) (w 0x89c0b0858c93cb 0x89e60182f282c3 0xc6423a458d85c2 0x9344df4c0389a2)) (q (w 0x2a7616e8a9c983f 0xf2c3e284a11651 0x1b2c5ec4b29809a 0xa9c46485509847) (w 0x308c39785518372 0x308e21481010212 0x1122612c6cb153d 0x252c0934c278cbe)))) (q (q (q (w 0x308e2018c231853 0x128406b805b0eb5 0x2dd410c81a681af 0x8f44b34c2b83c2) (w 0x158c14a82dd1856 0x35c286851508a2 0x128415385510202 0x309454f81b90796)) (q (w 0x2ca60b08b291846 0x308e20f84250e85 0x1284153887d1209 0x2ca60b08b290f22) (w 0x178e20f84250bc5 0x10a4612c4370e29 0x8e44908bc89857 0x305c24a875b1306))) (q (q (w 0x16fc0dc8c2b0ac2 0x29ac2b04c178d4e 0x2ffc1678c170a7e 0x148435385bf0b8e) (w 0x2c5c2f14a6b8fa2 0x5fc0f182150ac6 0x205413a892d09da 0x96c0bd851504d2)) (q (w 0x78a12dc53f0372 0x21dc58b8219042a 0x96c14e86f70e32 0x184391853f0372) (w 0xb3c093812d0202 0x1a9c2df85a10b8e 0x160c3e8804d0a42 0x5845948a6b0a36))))))) (q (q (q (q (q (q (w 0xc14180875a84b7 0x1f4602d859e8bc7 0x10d435a8a7b0691 0x112403583cd07ea) (w 0x1cac3938127025a 0x23fc35385bf0e3e 0x73c28e86a51072 0xb2416985e8839f)) (q (w 0x58424f81ce925b 0xd720b0cb2904b6 0x235a0e7c58d03d6 0x394354416182c2) (w 0x96e16782b283d7 0xda400c801d05fd 0x164a159c31f0632 0x1636095836980ca))) (q (q (w 0x2eea535c60f062d 0x2d9a2a8c4a10aa2 0x93409585bb12b6 0x2ca629f8bb894f7) (w 0x1124340844f11c5 0x2cc44b1858b0b2a 0x219c1e48397060e 0x32405b83cb07de)) (q (w 0x20e447f84290176 0x1484351868d0d4a 0x238e0628c148d03 0x238c23c8b0d0d01) (w 0x1a0654f8161086e 0x1c8a471c07314f5 0x13434089638872 0x29ee2ef8b668d03)))) (q (q (q (w 0x238c53d86271245 0x3052491c073049a 0xba42bf80c51652 0x1dba174c68102c2) (w 0x4242bf86cb11c6 0x10dc3e481610e46 0x586174804d0d02 0x16ac06c42e991fa)) (q (w 0x1aea06cc0090b0e 0x91c27f84fd0996 0xac60242478bca 0xba617488d68997) (w 0x1b0a12dc53f04b5 0x1eaa2d5c24d04a2 0x17a340c2a50222 0x17e19f849b0726))) (q (q (w 0x1c1212cc82b04b1 0x54416246bb859e 0x1b0e1d18518858b 0xd3a2dbca130b6d) (w 0xfa45eb47ab927e 0x24fe05b812891c7 0xbca594c4150891 0xa5211fc2e5047e)) (q (w 0x2a8439d4b31837e 0x12fc5d184f896cf 0xbcc16e8bdf107e 0x1a3412686a70c16) (w 0x10dc47d85250d46 0x2e8e012818c907f 0xd422f7c5ef0839 0x2c5a036c06d0622))))) (q (q (q (q (w 0x1ad2370c4290dc2 0x1a44f14bb980d2 0x20fc28d89e693c7 0x1144254483f91f6) (w 0x12fc0bf847508ee 0x268427f81cd060e 0x291a127c24f00e2 0xaac0f744a9882a)) (q (w 0xc5a4f3c71d01e6 0xc5e1a78349004e 0xd3c1b38bd50ec9 0x1d544d9844d09c6) (w 0xb3c2f74755865e 0x130c0bf879c97ab 0x1ca40dc8bd5148a 0x112435f807f0eaa))) (q (q (w 0x1c9c39582a51742 0x240e1804d0a96 0x10e421784350242 0x1a6c447869d101a) (w 0x1a34352883911fe 0x14fc41f85250d46 0x279c131810c8d7f 0x1afc0e1886b0e3a)) (q (w 0xf2c4dd883f0872 0xc5c3088b7e821b 0x25aa308c34906da 0x196c3088329065e) (w 0x1cac29286a511fe 0x484004883f009a 0x43608684550872 0x1a9447f86110cb5)))) (q (q (q (w 0xdc42f746118a3a 0x1a9441c844909ee 0x184235fc6a30d1a 0x235a308c32f0eaa) (w 0x90c58c4755821a 0x223c47f86108f3b 0x20e434e880d0d36 0x20fc0e185250d4a)) (q (w 0x12cc3a84611809a 0x1a6c44786110962 0x1ca421c871f0a4a 0x43608682e90872) (w 0x2dc0c789210ed9 0x98c45689271542 0x149435385bf053e 0x26ec3aa883f021a))) (q (q (w 0xb3c3ca410d8796 0x1d46197891c8c23 0x292a3aac84d0de9 0x3ec34c483f818a) (w 0x24760358a7891af 0x75e197874503ad 0x1c0a490c24309f9 0x274c14047039092)) (q (w 0x9345fa48498ac6 0x67c18f847492d7 0x227e44f8af693cf 0x1fa40c2853f115e) (w 0x4343c887df0ef6 0x129c160810d16aa 0x29164918940915f 0x96e19788fb04b6)))))) (q (q (q (q (q (w 0x1dd437589231835 0x22ea12dc8af04b6 0x1fb2491c32f148a 0x25bc4918a79886e) (w 0x22ea12dc8af04b6 0x1dea491c6f10afe 0x29144b74bff948a 0xcbc4918bff0afe)) (q (w 0x22be12d88af021a 0x1fa453cc57f14f1 0x23f412d810d115e 0x22be0868a9e84b7) (w 0x2ffe12d84a70106 0x12a2602c3e90685 0x23dc061892b035a 0x1edc3fb87151282))) (q (q (w 0x152c21b8435085e 0xa8c198832f00e6 0x15fc4b78c051246 0x4345ff84a7115e) (w 0x29e45ff40c384b6 0x30e08680c30fd2 0x188c4ad824d1431 0x238c17441ad8d1a)) (q (w 0x1ce212dc0c3115e 0x96c151853104c6 0xddc505425b915e 0xa0c58d851710da) (w 0x1992254c0f307d2 0x226444980e7086e 0x14c617482a302ea 0x145c58b83791091)))) (q (q (q (w 0x14ac50883c90a1e 0xcc621480f90662 0xde606182dd0a61 0x14c6039824d1215) (w 0xf2c4b884370dea 0xba41bc82630546 0x13f21bcc57f0186 0x1a2445383491322)) (q (w 0x1c0a2ebc5d70c3e 0x1e5412685d7101a 0x144c1838437126e 0xcc459c83c90a1e) (w 0x15fc2a5842901da 0xabc254433187d2 0x10dc30887148953 0xf2c4b8857f0662))) (q (q (w 0xde4254857f0186 0x2602061c8af04b6 0x242c16e88051662 0x2f8c35b433184c6) (w 0x16ec2de895b0c12 0xe3c2794379849a 0xf8411a84910c3f 0x15e42bd850f1792)) (q (w 0x166618685988923 0x49c09580bb06d1 0x1e9c29286a70b7e 0x12844648bba86d3) (w 0x1ce62bf8b568e07 0x212606681d30f81 0xc7c2108b211329 0xf8c1e283c306ee))))) (q (q (q (q (w 0x3143e0870d0742 0x474376864f019a 0x21b605b81190236 0xaa4457ca2f16ad) (w 0x212437688c987ce 0x2dc47c878d10da 0x13e2424c7f70f9e 0x12bc5098689049a)) (q (w 0x1ce4592486d8962 0x21d239cc86d0fb6 0x61418687490a12 0x1d2433987da8e93) (w 0x1bb439c83e30f82 0x12cc38187771192 0x19cc3bb47398fee 0x21f45ab4673854e))) (q (q (w 0x464376849d0ce6 0x21b620788248ce7 0x21f432687f30f82 0x21d625884b5095e) (w 0x16de3bb85b7024d 0x21d625788750942 0x12bc43a82a70b6d 0x46437686730fb6)) (q (w 0x16de3fb87390202 0x105c3e080f90e19 0x12d42578825081e 0x128455946738962) (w 0x115433987f310fa 0xf4c4a746738546 0x2bc457785710ada 0x19cc3ed84511332)))) (q (q (q (w 0x1e3413182a311f2 0x1fdc3e788490b6e 0x193c5cc89a48adb 0x46408d811d0dda) (w 0x288a2dbc2630202 0x148c35186738d1a 0x1f942b687398fde 0x20961e988908adb)) (q (w 0xda42e880730ec9 0x1c3a1b4c12b03da 0x21dc3bb88890336 0x16dc14a82db05ba) (w 0x6a41b4878d04c6 0x12cc25887590902 0x46c08e864f0042 0x4ac030869b111e))) (q (q (w 0x40429086a70b7e 0x66e3e787f70ada 0xf821b4c0fb1349 0x120419481a9104a) (w 0x148434d888f08fe 0x15b40cd84b30962 0x6a4569419b8f9e 0x223c23f84810652)) (q (w 0x12cc25885210d36 0x219c2018af28e1f 0x1c343e087a90742 0x49c58180b7019a) (w 0x1a9c34e85bf0d5e 0x16dc3c647658a42 0x47432781010eca 0xd1c41345b78236)))))))) (q (q (q (q (q (q (q (w 0x2034447812b14d2 0x1a9c34e869b0b7e 0x4042db87db0a46 0x1f3c258819b0e1e) (w 0xf8c457419b8ada 0x1ac1ce81aa8b6f 0x12041a88807035e 0x19bc44788ff0c7a)) (q (w 0x167452183330cce 0x21f425187db061a 0x12bc0e182d10fe6 0x1e9c25984b103da) (w 0x19cc2dd41ab819a 0x6ac3bb8073025a 0x1fdc2db87c1019a 0x1f04507870c8357))) (q (q (w 0x1124201840f082e 0x1fcc51186911072 0x1fca0d7c7cf145e 0x12d4257857f10da) (w 0x2bb43f941ed8962 0x17e22dbc403081e 0x274a2dbc5b71026 0x252454c858908d2)) (q (w 0x16dc3f9463d8106 0xf8c3e081ed0c7a 0x1fbc0d5878d035e 0x15b43fb87cf0336) (w 0x16fc53d812c8337 0x1cc1268a230d26 0xa9c15187770f1a 0x66e376819b0e72)))) (q (q (q (w 0xaa443789f30fdd 0x6be1f38a2e8357 0x7b63fb81ab0e72 0x103c24386ad15e5) (w 0x22a43e083290352 0x12cc2588b7307be 0x2bca243c7f30232 0x1fbc207851d0d3e)) (q (w 0x121c1f283e70f82 0x66c0d581ed0fe6 0x1caa0cdc7cf0ada 0x59409341ab887e) (w 0x66e0d5819a83db 0x13e20d5c1190539 0x15042b044878982 0x15b657d8a428967))) (q (q (w 0x23fc0958aa5069d 0x16de35386a50b7e 0x19ce0bd817d0a31 0x1a7e3c2804d0f0d) (w 0x1ab6086804d0cc1 0x290a244c48908a5 0x5e44f2470f861a 0x28fa39cc4510936)) (q (w 0x1343a341b5836a 0x200a3b2c8730e96 0xe2c1ca47a780e6 0x4b401383b88717) (w 0x20d432f85bf0196 0x46c17f47a98caa 0xb543c74803823a 0x158c29f85828f1f))))) (q (q (q (q (w 0x9c17d48138aca 0x4b41dc83b5008a 0x1242414825824e 0x11e527812b008e) (w 0xea4135811b0169 0x1984531801e904f 0x2126201840f082e 0x19fe2f5867f099d)) (q (w 0x9bc16b884704f9 0xa6402c82fc90db 0x226415482630232 0xaa409087bb1552) (w 0xb443e342fd92c6 0x21d624e847290df 0x2aa2457c6931095 0xb443c248c992c6))) (q (q (w 0x8e456f42fd85fa 0x23de0f981bd0d56 0x1f1c517843f0f91 0xbf639182a905fa) (w 0xbf617e81211191 0x13da464c4390f75 0x27a4410490b898e 0xa9c2508b609043)) (q (w 0x216c03e85e29247 0x1a0415281b903ca 0x14ac13e897490b7 0x1b7c298876892df) (w 0x1b2c057828b112e 0x25c62bd89ba8a63 0xd8412d842d0a62 0xe3c5778325078e)))) (q (q (q (w 0x16c2cf8357001e 0x2c636580b1014e 0x1b9c3c382db0ee1 0x2c416e897084b7) (w 0x2bc4b786cb04b6 0x16c2cf838f15de 0x201a057c3e9014e 0x125a058c7490a0a)) (q (w 0x1a7a12dc17902fa 0x1cea216c787021a 0x7e405b80cd03de 0x2bdc10581c68a63) (w 0x203435385df0306 0x137c34b41838d3a 0x5f40bc849a8417 0x7e415489788d3f))) (q (q (w 0xabc55041ff83fe 0x1d7c2b381fe92df 0x15fc5b2876483ff 0x93432847658552) (w 0x25e6168876292e3 0x1aa40ff86650eca 0x4400b875f12de 0x21ca0ffc6db0036)) (q (w 0xe843394765854a 0x25be476865090e7 0xd3c11e8abf0e6d 0x5e40bb84fd169a) (w 0x1a8c34686a511fe 0x1cec42382809303 0x5dc0bd82d105ae 0x26461b68348908f)))))) (q (q (q (q (q (w 0x21ca423c8470ec5 0x127c3a748738a7e 0x269621f8718932b 0x211e356800b108d) (w 0x2ae24e9c2e70e31 0x5dc23849e58542 0xc6426d49e982fa 0x6c42381fe93e7)) (q (w 0x211e36d80170022 0x1942505c4d108e9 0x5e40d5876502da 0x6c008868302f6) (w 0x304047416d802e 0x7fc423816c811f 0xe741da416d8db6 0x6ae1688b6682f7))) (q (q (w 0x7fe0be81770ab1 0xe0451282cb109d 0x90c1b8849f09e6 0x13f427b87370492) (w 0xfd4351868d169a 0x1d040fc865b0a3a 0x156622a84dd0eb2 0x28c1e6804f0b69)) (q (w 0x1adc53f890902ca 0x22fc179812b025a 0x1a2c30585bf0bbe 0x1cc1268b4d0d26) (w 0x15643af84a30ca2 0x1d0400b80110036 0x13f22acc16d09ba 0x130458f476591a6)))) (q (q (q (w 0x24245a582f2908f 0x5dc37148d3849a 0x14fc2be46e382fa 0x1d9c507c57b0b0a) (w 0x15a616e84dd0ad2 0x1d0442782df0455 0x24cc4ca4a118eb2 0xe041c184f31302)) (q (w 0x21cc2be87471422 0xfd40fc87670a7e 0x1cdc16e86a511fe 0x13f41218249169a) (w 0x1a8c34684f706e2 0x1ab4341865b0a4a 0x260600b801b0022 0x26563ac87410971))) (q (q (w 0x15ec3a7855913d1 0x26043b185850982 0x12fc1b889950ece 0x15a427e84f70492) (w 0x1a8c346865b05ba 0x6c00887b10a4a 0x289c4274569802e 0xb2c20985530e9f)) (q (w 0x1a341fa87590e82 0xbcc12182490d46 0x260629286a70c16 0x18a41ae8b970e75) (w 0x26563ac874102ee 0x21cc32e89330e8d 0x13dc3b383070dc6 0xe1c1c1843b156e))))) (q (q (q (q (w 0x1b8e00b80110036 0x137434f820b0ecd 0x198435f832910e6 0x265420a840d1322) (w 0x1d8c35686830dc6 0x93412187371302 0x182c47f868d05e6 0x1a9c35286a307ea)) (q (w 0x4400d85250cb6 0x82e3ac8741002e 0x1c6234fc9710ec9 0x2eec34f46ad8872) (w 0x15fc00b80110036 0x100c298887a8dc7 0x129c2b0830d054e 0x1d1c37185590cba))) (q (q (w 0x15fc4f8887309ba 0x1a0c0b687670a7e 0x6c105875f0d5a 0x14c64d280170022) (w 0x128419488d30ca1 0x4400d84950936 0x5b40be8179002e 0x6c250869e82db)) (q (w 0x19ca0bec0170022 0x260c29f869507a2 0x5b426e817d04b6 0x6c35686830a62) (w 0x1d7c0fc80170022 0xab44b7416d8416 0x6ac00b80110036 0x197c30582d10e76)))) (q (q (q (w 0x5b43b1820b0ebe 0x6ae0b6897882fb 0x5dc0d58b450e75 0x103c33084170df6) (w 0x5b43b1817d0892 0x1d7c00b801b0022 0xa8c5d740178416 0x2c744bc416d8e76)) (q (w 0xb742b489d30ece 0xb742b4816d002e 0x3340584017802e 0x5f628087b882db) (w 0x1aa20d5c24d12b9 0x19ac38741f985a2 0xb3c354420b8d66 0x146c1f883d887a3))) (q (q (w 0x1a5c387865c8a63 0x195440686cb179a 0x12fc2b084030892 0x14c43a18a990afe) (w 0x14fc18183010242 0xd941ac835f075e 0x4641f04531802e 0x156600b83030602)) (q (w 0x19442ac85310d31 0xf82298c2f3049a 0x294405b8a4b0202 0x5c181830105fe) (w 0x149435288391786 0x267c1e8801e8ad3 0x15fc5e0401f9676 0x7c34c85690e86))))))) (q (q (q (q (q (q (w 0x194417f85310cc2 0xd641af82f3049a 0x231200fc01706ca 0x15fc39e43d18afe) (w 0x182441c85318a7e 0x14843d8465d803e 0x7c30288850cba 0x7c1688662803f)) (q (w 0x19ae424865a8cbb 0x5c17f865d0d52 0x194232ec01f0cc6 0x1d5c12688cd0946) (w 0x1954305859905e6 0xf8c33084490cbe 0xd941ac835f060a 0x198c00b82ff1092))) (q (q (w 0x7c181830107b2 0xd941af865d0e86 0x198c0fc801706b2 0x19ac331401f803e) (w 0xc0c17f83050eba 0x19463d8801704c6 0x163232ec2630eb9 0xb8c2df85e913fa)) (q (w 0x197c3d482d505be 0x40434c84490e42 0xf8c4a783e70cc2 0xb7417a864f0ca2) (w 0x19743318849003e 0x5c17f83050606 0x5c181830107b2 0x1ec20fcc1f905eb)))) (q (q (q (w 0x7e43318b1d0ad2 0x292a2b4c01f05ba 0x1aa42b48661019a 0x198c58e87b105ea) (w 0x40400f82dd03f2 0x5c181830107c2 0x7e61f38bd6803f 0x7c34c42f58afe)) (q (w 0x10fc390401f8ab2 0x126a00fc01f0cca 0x12842f1455997fa 0xc0c18087168ad3) (w 0x2f406585928b1b 0x124c11a84f48c9f 0xf8c1e24235892e 0x197605b89968ca3))) (q (q (w 0xed41b9817d0c75 0x105c55383c682fb 0x5fc5cb43738806 0x15a2335c4c11392) (w 0x128c4664569802e 0x19ac35887568ce7 0x1124495865500c2 0x19943ae866306e6)) (q (w 0x1a5c1978305086e 0x9bc07f86610ad2 0x7c53882ff0606 0x5c1b2835906be) (w 0x10e4390430584c6 0xd641af801f14e2 0x2efa1b2c01706ca 0xffc00e43738b32))))) (q (q (q (q (w 0x15a6228833b0a32 0xbc609582f10259 0xcda335c19f142d 0x308c1e3850f0746) (w 0x13417487c504f2 0x2d441d2808c866f 0x13c415983368d2f 0x150c2a082030e72)) (q (w 0x13b42c1469f8ebe 0x11ac23483370abe 0x1ec40df849b092e 0x67c228869f12e6) (w 0x93453e4337833a 0x1a7e44e80730b76 0x2e9a356c5450d85 0x1f4c090879105d2))) (q (q (w 0xc1c54a46b1853e 0x1ac43bd8473113a 0x1ac619487d308a2 0x127c3bd80730f55) (w 0xca43e981090d62 0x17443fc818c8d63 0x4142c385930b82 0x4b4095804b0052)) (q (w 0x93403986b7039a 0x140c28086a08097 0x3bc34145018aaa 0x45431a458781be) (w 0x44408a86828ba3 0x170431081888c6b 0xc0f885910a9e 0x236c51a40038576)))) (q (q (q (w 0x1d341e242bb889a 0x20cc1d9437786ee 0x512350c835101a 0xaac1f3834303b6) (w 0x2cd423584a883b7 0x21341f482af180a 0x75a1a1c7950f92 0x204444788ff123a)) (q (w 0xcbc22686670cde 0xab45998a8483af 0x19943d689ba88d7 0xab423580e704ee) (w 0x26ea13bc197032a 0x1e543e4827707c6 0x17645fa42778ffa 0x17540e642ad8c0a))) (q (q (w 0x12a6209844888d7 0x9f405b867d0efd 0x246c37a817f04c6 0x1ff43ca834304ee) (w 0x934039846a84ef 0x12b4214848e8687 0x27c1c680968bab 0xe3607684ac812f)) (q (w 0x1942337c3a10ca1 0x19461d0803f0076 0x19441b18b2b0cc9 0x1ff421c87d707c6) (w 0x9dc256848f0e66 0x19f629082778f92 0x65c3bf898f04ed 0x2cfc07e46b3816e)))))) (q (q (q (q (q (w 0x2b9a07ec3bf0852 0x10843328a1f067a 0xb6438a80e5084e 0x1e541df80fd0ffe) (w 0xcf6168879481fb 0x8cc10f8583136d 0xb34096806b0b1e 0x1fdc3b386650086)) (q (w 0x97412f851b0f6e 0xec07e833d0ffe 0x5fc05b879504ea 0x39425640fd8dea) (w 0x1a9c2df85a101fa 0x1bd435987950cfa 0x213207ec2770f92 0x3f63e480fd071a))) (q (q (w 0x200a10fcb730f91 0xe3c1ef425d8ece 0xf841948348867b 0xe363e483a1060e) (w 0xe321dfc6a50cf9 0xe3633e86a511fe 0x3f41c68bd114a1 0x16da07ec7c904ee)) (q (w 0x16f41df438d80e6 0x3f408080730256 0x28b210fc21f0dea 0x1dfc0cc83bf8236) (w 0x1bd207ec0fd043e 0x87e1e5899f05b6 0x19f63f6844d1471 0x1d5437a83e51509)))) (q (q (q (w 0xf2c0d2826f05b6 0x1f2407e877f0742 0x1e542ea8a50834b 0x69401f803b043e) (w 0xee3e480fd0efe 0xd04332826b0ef1 0x69c1f081f303ea 0x97433e81b910b2)) (q (w 0xc1c3f183a102fe 0x9dc07e803b007e 0x19f43f141a58f92 0xe845e883c0843f) (w 0x97613b87c9034a 0x1c543ff8429078d 0x9d416780b705a2 0x19f629286a70b42))) (q (q (w 0x196c58885d3089d 0x17921a3ca3d068e 0x28c2da858f0866 0xc441a38a3f1482) (w 0x28ec51e80470616 0x1fdc3f6821f089a 0x223c35385bf0f6e 0x11e3f185230d36)) (q (w 0x21643ca85d5078d 0x28fc52080b70202 0xb442c78a4c843f 0x1e54308867d04be) (w 0xe843db810110b2 0x5fc1e581c3008e 0xfd403283110616 0x1f8c1f286f50cb6))))) (q (q (q (q (w 0x9dc07e803b034a 0x292a1a3c7c904ba 0x196c201834710d2 0xf2c0e18047043e) (w 0x9741f286f502fe 0x9dc07e803b034a 0x216210fc7c90742 0x117a1a3c195077e)) (q (w 0x1e5433e8507043e 0xf2c0bf8047068e 0xf9437a81c30742 0x974291869d101a) (w 0x3f401d81a50fc6 0x57201dc7c904ee 0x2fd2023c0a7015a 0x1484056c6a70bbe))) (q (q (w 0xee01d89ba81fb 0x164a0aec45110e9 0x3b438a41a58176 0x97621083c2843f) (w 0xbca13bc40f1295 0x197c30582d5173e 0x103c16582450892 0x28dc51481070b26)) (q (w 0x9de13b8a2113fa 0x17a21a3c40f0cb5 0xf722eac23f1522 0x8ec04846118226) (w 0x19f658e87928477 0xf74359c32911a5 0xb743b486df0516 0xf8c251867d0552)))) (q (q (q (w 0x15fc4eb88c50742 0x12241ee467d8f26 0x14fc142828b0a32 0x1e4c2bf89d7118a) (w 0x2c7433e83a107c6 0x2a62142c9750f26 0x93456d448989a6 0x1b0e54c87928cfb)) (q (w 0x1cec4db84030991 0x27c426e82390afe 0x1b0c3c984bf163a 0x100c31588608d87) (w 0x1b8e2bf853f0ac2 0x1b0c3c2891f0f12 0x1e52142c2850f26 0xa1614286c38cd2))) (q (q (w 0x140c42783090765 0x20d441188170a7a 0x92412186550ca6 0x10ec2188adb0892) (w 0x260c56f43b389be 0x1eaa29ec3d511ee 0x1bee1ec81010652 0x1cc1d083e303a6)) (q (w 0xd4403383388e2f 0x59441447419266 0x2d613680b48e87 0x9b65b48b430689) (w 0x163a11dc3930475 0xe4e035834580ca 0xcb446e47478b6e 0xf8c1d083d88e9b))))))))) (q (q (q (q (q (q (q (q (w 0x1cb417884ba8eab 0xd841ca42f180e6 0x208c25e475986b6 0xf8225ec4df111e) (w 0x11fa149c5170526 0xe5c28283d90652 0x1d9e18489588ebf 0xd241a880490671)) (q (w 0xe741cd874c8ef3 0x1d841da83b90906 0x1a6c447869d106a 0xd041ee44838a46) (w 0x9ac08d829887bb 0x7ae07b81ea8e9b 0x2cac0e980a70601 0xd142f247618eaa))) (q (q (w 0x1ec62a28aac868b 0x2fa218fc31f14a1 0x1ee616582f305c6 0x1cec2b184d710ed) (w 0x1fe63c9853f0806 0x204a40bc43d0e39 0x15f426e84f7097e 0x1e5429f84030ff2)) (q (w 0x1494351868d0cd2 0x1fe614287910f26 0x15ec26e855309ed 0x1e5429286a30d1a) (w 0x1d3a2bdc7f90cd2 0xb2c16a85530486 0x1a342bd82dd05e6 0x149435386a30c16)))) (q (q (q (w 0x1e343c08585080e 0x1e443fc854b06d6 0x2c043b08a968af7 0x15ec3a7c3a107c6) (w 0x15d22bdc73b0806 0x152c26085851756 0x26c11b80908ff3 0x294426e80390afa)) (q (w 0xc7c3c487f90d7e 0x1e343c081eb003e 0xd84351868d02ae 0x5341d7875907e6) (w 0x1da41298061087a 0x16dc03786c500e6 0x1cec3a787910a3a 0x1b7c33487950e3a))) (q (q (w 0x100c200814f16e6 0x56c04e414d8742 0x4741f080570136 0x1b143b48253029a) (w 0x16dc030806f00e6 0xe842008759029e 0x1e445b986df0a3a 0x15e39d84030e9e)) (q (w 0x2761d0811d166d 0xd9c2be844b0d09 0x1e4c35f85ef09ba 0x7c18f87890ff2) (w 0x4045258a090142 0x55c1d7878d0f02 0x1a9441c869d101a 0xfd41c086a30d1a))))) (q (q (q (q (w 0x14742db806500d6 0x7ac33487950742 0x15ec02b81c9013a 0x1cec201874f0f22) (w 0x161204ecb730dbe 0x26442ba85ef0a96 0x2741f08329071e 0xebc3c6878107ea)) (q (w 0x55c33487950742 0x1e4428e86a511fe 0xe0439d84030e9e 0x15e2bd80570392) (w 0x8ac16587f50f71 0xe04209840705aa 0x151429f81c90f26 0x1474353860b00ae))) (q (q (w 0x1e541e5878d0f02 0x100c3a787910cd2 0x292a02bc57b0e76 0x8ac52387470206) (w 0x19403583cb0bca 0x105440b85250b6e 0x1e343c084170812 0x1d3c3c886690742)) (q (w 0x15c37f873b0806 0x19ba02bcb730dbe 0x22fc09380b71172 0x112432f86570b7e) (w 0x40402b8b730dbe 0x1e443aa81d30652 0x28653783c2813b 0xc8a0a6c23909e9)))) (q (q (q (w 0x19820a7c03906f6 0x1eea0adc1150222 0x13745ca41c992c6 0x7ae1268b4d0396) (w 0x1e1c37380c50e0d 0x3cc13785ae846f 0x40c0838bca86f7 0x40c083858e8787)) (q (w 0xb8c16f85908803 0x1ecc08687968af7 0x21dc0a684948b5f 0x98c1fe827d0512) (w 0x9f414685968cd3 0x8e414e468584c6 0x1bfe0de89870d7f 0x114424b838f0cd1))) (q (q (w 0xe9428781f50036 0x9f2334c0ab0752 0xff2144c2630512 0xea41d2850f08a2) (w 0xa24334849487fb 0xa2622880ab07fa 0xa2428c88ef0571 0x7ec00d845104c6)) (q (w 0x9e456543fd83ea 0xff434280a7100a 0x14640468543057e 0x98c22881f50512) (w 0xa2616b8704811b 0x67414080e71705 0x98c22881bd0406 0x5321fec08d0036)))))) (q (q (q (q (q (w 0x2ac14e85190ae6 0x125c1c78263014e 0x2ae22883fd092a 0x167a334c19d0501) (w 0x19a410186ff0236 0x125c24a838f0156 0x5400d808d07fa 0x13d200dc26308a2)) (q (w 0x125402d833f0dfe 0x114413181bf092e 0x19840268682811b 0xa02046c01b011a) (w 0x234055c19f1706 0x1ff2046c26308a2 0xc0219fc7c90016 0x5e40df80ab8156))) (q (q (w 0x98c22884950926 0x2cc42f41798036 0x1d7429f84ef10ee 0x98c2288b9d011a) (w 0x67c191408d82f2 0xd6c26d88cd08e2 0x11444778519075a 0x2ce046801b04c6)) (q (w 0x11440ce8b830cd1 0x260c24b43ad84c6 0xff60bc8451037e 0xff4180835f0469) (w 0xeb4059801b08a2 0x11c418e84da8167 0x1144059819f08e6 0x125a046c3ad011a)))) (q (q (q (w 0x6f427886ff0fa2 0x5e41318451011a 0x206c17f408d802e 0xc040cf80b388e6) (w 0x114424a8493037e 0x5e604680170036 0x2cc1afc19f06c9 0x19a41de84728167)) (q (w 0x15cc43b8519033a 0x16c37f829d1306 0x114405981bf092e 0x23400b801b04c6) (w 0x6c059408d82f2 0x1cc52f40b388a2 0x2ce00b80b282f3 0xa021d6c34114e5))) (q (q (w 0xbfe17f803d14ae 0xbfc239819f003d 0xeb400d826304b6 0x2aa12dc451011a) (w 0xeb4059801b04c6 0x6e046825b08a2 0x440bb81ff1659 0x2341d680b30036)) (q (w 0x21dc2a4401188a2 0xd6c15f84d509a2 0x23613c88268037 0x282a055c3a711cd) (w 0x2ce0cf8013063a 0x149435288ff0691 0xd34500862682ef 0x1bc43bd824d00e6))))) (q (q (q (q (w 0x5de18381770ffa 0x1cbc12682ad1165 0x7fe3fe86f10ef6 0x93e36e824f0d79) (w 0x165c0a9842b1025 0xafc0bb847504f2 0xa7428c875d09a2 0x46c1d4801d0542)) (q (w 0x2ac059801f0e9a 0x127c24e826308a2 0xd04008848d0652 0x19a443b41778676) (w 0xa7428c814b0a92 0x46c1d480e30b2e 0x96e00b826308a2 0xc040cf80f50501))) (q (q (w 0x123400b826304b6 0x96e1ad83410022 0x18b2156c5fb0ff5 0x49c37982ff85ae) (w 0x149435385bf016e 0xc040cf8281055a 0x98c14e81010236 0x442468017093a)) (q (w 0xef60bb825b0682 0xbc11781b5049d 0x23fc35385df016e 0x1494351868d0d4a) (w 0xea418181690502 0xdd400d82ad0a32 0x1144234817309aa 0x5c24f849d04c6)))) (q (q (q (w 0x5dc12d83410022 0xc7423a401b877a 0x2224156402f833e 0x21dc16e821d047a) (w 0x67423a814f002e 0x146415f854910ee 0x6c017801f0752 0x5c24e826308a2)) (q (w 0x96c1ad83410022 0x2f1a00dc3bd02ee 0x5c131874d124a 0xa02017c011091a) (w 0x11440cf8475007a 0x23423a414f84c6 0x7c19183a90ad2 0xd041318451029e))) (q (q (w 0x1552017c01b005e 0x1df437e808d8836 0x1a9447f8908829f 0x23431641698a4a) (w 0x53c0b4808d8de6 0x14d4292869d0d5e 0xea40718519055a 0x263c046417384c6)) (q (w 0x14d434e86af029e 0xe9c15685190a4a 0x5cc180801301ea 0x12fc2348281016e) (w 0x98c228801b005e 0xca400b849f093a 0x5dc19d83410022 0xbe3a6801e8037))))))) (q (q (q (q (q (q (w 0x1f12046cb810542 0x6c3b786e502d2 0x127c24e8341011a 0x6e008848d0652) (w 0x23619481690dc9 0x2e04150815b0531 0x98c3b787c5011a 0x44246849f093a)) (q (w 0xa845e78bc6811b 0xc020a7c2631702 0xa6444c80a7124a 0x5c246826312fe) (w 0x263c373415b8022 0x1b9a0b9c00b0ee2 0x2c2928771015a 0x1dec34f872e815b))) (q (q (w 0x127c24e87d30de2 0x1dc412680ac82ef 0x6d624f81770016 0x8be37886b10e5d) (w 0x5c246814f093a 0x56c05b81730022 0x12340a7801b011a 0xa040088017093e)) (q (w 0x5fc0da415b84c6 0x12340a7808d02b6 0x6e00d8011002e 0x28c41e7839f0725) (w 0xb2c119871b0212 0x1b743bb876b0652 0x16fc086877d029e 0x149434d88110d4e)))) (q (q (q (w 0x93412482430ef6 0x5c246849f093a 0xdda046c01b0022 0xe5c0adc28107de) (w 0x40402d83cf111a 0x2044194849d04c6 0x6c0a785250d36 0x2d8c0088017091a)) (q (w 0x98c29286a70c16 0x2360468011091a 0x53c0b9c17f02ed 0x6d60088017091a) (w 0x249a127c3790259 0x127404681b5045e 0x4400b848d029e 0x1b9c0b487d2811b))) (q (q (w 0x127c24e808d0ee2 0x5c246814f0652 0xdf4009408d8022 0x53e18f89e707f6) (w 0xc641e3842702a5 0x2d4434b856907fe 0x14640a783010236 0xd0419d83a1111a)) (q (w 0x98c228801b011a 0x46c1f0401b802e 0xa02046c3a10036 0x4741f0414f833e) (w 0x53e07d814e82a7 0x54c0a7808d003d 0x23600d82630742 0x80c39c81bd0d7d))))) (q (q (q (q (w 0x53e00d801704c6 0x39c13186970cd2 0x98c0ad415388a2 0x4441d2808d093a) (w 0x54e073801102a6 0x5a62a4836109e9 0x234008849d02b5 0xd7c140415b84c6)) (q (w 0x56e150815a836b 0x9f20b9c1730501 0x158a0adc26302b6 0x11143ea422f884a) (w 0x1b5a12dc2e71052 0x177c12d871b12d6 0x5dc11785250d4e 0x11a401d83030032))) (q (q (w 0xa84140817f033e 0x137427789a709e2 0x127c13187390406 0xebc00d8011002e) (w 0xe8c2878153011a 0x280c530417782b6 0x1c6c36b8073049a 0xab626e8b4c845f)) (q (w 0x71c0d482bf8936 0x1a9c35185df0d1a 0xc8e36e8523049a 0x13dc27e8243096d) (w 0x21dc221857d09ba 0x1114220877d0efe 0x25ac3b58771021a 0x1a9c35185df0d1a)))) (q (q (q (w 0x114450183230a4a 0x4400b849f04c6 0x56c287808d0036 0x98c1178177056a) (w 0x98c0b98011093e 0x1df215ac08d0022 0x23d43b843238096 0xdd60ce8b7086bf)) (q (w 0x21dc14e81150569 0x98c0df849b09ea 0x7ec1ab801b002e 0x114418c837502ee) (w 0xc0c5c082b486fb 0x54c00b815b06fa 0x56e228831906ea 0x13d42a388770589))) (q (q (w 0xad600b826303f6 0x292c36b825b0de9 0xb165aa87d284b7 0x269c13c8c0304b6) (w 0x23ac0a782030202 0x6fc24d84dd056a 0x3ec07980f906b2 0x1274131815b016e)) (q (w 0x23400d8011002e 0xdd41ad835702a6 0x5320adc4510632 0x1ab40a6425b90ee) (w 0x1edc025414d8032 0x177c2df87d70efe 0x1f52025c5250d4e 0x177c2df87b30646)))))) (q (q (q (q (q (w 0x149402588290d4e 0x173c0d8835e84f3 0x1e6c12380731242 0x14ec13c810d0ee2) (w 0x12c1dd856b096a 0x1a8c2ef88230d1a 0x6c629286a70d36 0xa2c14080b7049d)) (q (w 0x6c1318331066e 0x934039808d0fa6 0x4424e849f0ef6 0x14dc43c856a848f) (w 0x1ff412682470ff6 0xe0427681b10ef6 0x11e422a82dd029a 0x56c24f826304de))) (q (q (w 0x6fc24d84dd0086 0x1274046801b08a2 0x1cc49f414d8022 0x6c4173871b045e) (w 0x9bc27a83810096 0xb1429286a70b7e 0x2e640bb404b89ba 0xb1402581f303f6)) (q (w 0x10c24f847908aa 0x23400d84510936 0xa740808011093a 0x12e13181bf029a) (w 0x53627686ad0031 0x23402588bb0dcd 0x6c0df849b029a 0x12e228826302b6)))) (q (q (q (w 0xa84046c1151345 0x19aa025c2630096 0x54c025836501f6 0x5361f889288097) (w 0x98c0a68a030159 0x28a437340ad849a 0x12744e180ac82a7 0x12c00d8011093e)) (q (w 0xa840468364815b 0x54a0adc2631702 0x98c0da8101023a 0x147435385bf0016) (w 0xa720a9c0ad02b6 0x6a402f849b04b6 0x7340e3836500c2 0x11440bf819f033a))) (q (q (w 0x285c00d801704c6 0x1a9c2ef80ad02a6 0x53202fc24d0a3a 0x6c008849d1386) (w 0x122c2bb40ad8096 0x53c43b8547053a 0x4400b849d04c6 0x126c57e829c829b)) (q (w 0xd940a681bf0efe 0x1144140819f033a 0x2b43be801b04c6 0x44005849f0ee2) (w 0x54c08e81b482a7 0x147434d8823015a 0x98c005805f0ee2 0x2fd202fc011093e))))) (q (q (q (q (w 0x1a9c2ef81539406 0x226415086e50a3a 0x98c02f876f049a 0x17e008849f0096) (w 0xb5c31681bf057d 0x1a3405b898f0de6 0x56a0bbc5250d46 0xe5c4a941b181be)) (q (w 0x15cc107851906ea 0x1dfc49e814d09da 0xa7426e82dd1052 0x1bf457481bf0936) (w 0x1dc434e883505ae 0x1dbc3be800b0a3a 0x6c131845102ee 0x2dc008849f0096))) (q (q (w 0x1b720a6c05f0362 0xbfa0bbc1011496 0x2ac437386f3023a 0x14720dac0b70016) (w 0x6d43728073024a 0x6c40a6810102ee 0x4424f805f016e 0x3d41b2405f8096)) (q (w 0x6c444c40e381c6 0x2b40b941258542 0x4402f812504c6 0xa7443b81fe815b) (w 0x67c0ce8365037e 0x49400b826302fe 0x536008849d093e 0x17c13180ad0502)))) (q (q (q (w 0x5ce46f88b2815b 0x40450b817f08d5 0x1bc4039824d015a 0x17c24f877b024a) (w 0x7aa056c011093a 0x4a42dd895b0d1a 0x1dec03984510202 0x98c1bc4177816e)) (q (w 0x2b405b8177025a 0x1dec09286f100e6 0x4424f849d00be 0x1cc127405f8036) (w 0x1dec13180b7015b 0x127409286f1093e 0xea40a641778022 0x53c2a182810a32))) (q (q (w 0x98c22881770cd2 0x12c3e2804d0fa6 0x536008849d00be 0x16ec276895b0ab1) (w 0x2cc0b9812b0ffa 0x46c08e83650e5e 0x1cc055814d0202 0x13412686f10fa6)) (q (w 0x11443e2877b024a 0x4424f849d04c6 0x53602f804b0036 0x80a0a7c28d124d) (w 0x54423a84d3108a 0x9ec071803d0516 0x53c24d84f10502 0x4741b2819f0166)))))))) (q (q (q (q (q (q (w 0x5c13184510156 0x1b9a01ec05f0036 0x54a059c6e5009a 0x2ac40a7c0b7049a) (w 0x149435385df04c6 0x1343b841518166 0x5460a881538ede 0x4424f815b007a)) (q (w 0xf60a6805f0096 0xf408d811102a1 0x17c0258011093e 0x53c056403d829a) (w 0x1a9c2ef82630166 0xf7a0a7c1530a4a 0xf4092814f07e2 0x6c025805f029a))) (q (q (w 0x46008849d093e 0x6e28c85730539 0x11ba01ec2d10fa9 0xb64383404b8566) (w 0x2c3c3405f8faa 0x1f4a092c7850f22 0x1df20a6c7c5009a 0x2cbc0ae414f85a2)) (q (w 0x127422882b30096 0xc3452d85248097 0x56e134864082a3 0x163a0b9c0e711ad) (w 0x20220bbc9e30e5a 0x19c20d8c78f0486 0x46431a41b58896 0x5ce079817283d7)))) (q (q (q (w 0x18420fdc1671811 0x10ac5f841ff8752 0x91e2bf863c845f 0x1a82127c4af0cfd) (w 0x2204606425b861a 0xad62fc878e84f3 0xafe37980cd0f25 0xd92162c01710ed)) (q (w 0x1343de42ff8026 0xc8e29b89108607 0x1792198c1190ed9 0x4343df43379442) (w 0x93c27b4359809a 0xdd63d3844886bf 0xde611282290909 0xdf61cc88311105))) (q (q (w 0x257a1cfc0cd100d 0x5b43a4863f0a0e 0x21c20b6c0cd030a 0x221c59143a78c4a) (w 0x3bc06f8662877b 0x1b621fec5d107f7 0x100c0fd43ff8b7a 0x175c2258b848857)) (q (w 0x61431d88350cda 0x18c2ed4443861a 0x1ec03b866280c7 0x45c089866280ef) (w 0x268c24187ea80f7 0x2dc06f86630086 0x6a43f9889916d6 0x245c3ea81190532))))) (q (q (q (q (w 0x11a6131837b0f8e 0x98c07780df178d 0x14941de86d088df 0x232c4e3877d02ce) (w 0x104438980eb04ca 0xb743b183310806 0x1f541318119052e 0x11a41bd87c7122e)) (q (w 0x1ea1deca870663 0xaac1de4469832a 0x24bc3fd42ab8e62 0x11a40ed43bd8556) (w 0xaac3fd89170faa 0x271443d41db877a 0x76e1fe81da8557 0xed41cd839d11b9))) (q (q (w 0x3ac4bb439b8772 0xef61bd87c7027e 0x14c1fec2630531 0x1f5408b865b077a) (w 0x14e0908ac1122e 0x2ed208bc0310cc5 0x14e090805307f6 0xcc60908ac10661)) (q (w 0x50c0a38ad507f5 0x14c3fd83e7055e 0x1f5408c89170faa 0x45c5cd4053922e) (w 0x4dc1ed8a2b0752 0xabc1f380530262 0x14e3fd89170faa 0xee41648309049d)))) (q (q (q (w 0x138c32a883505a6 0x9344798adb0892 0xaac22a89990fd6 0x104448b87d507ce) (w 0x51405b80eb0e26 0xf9c15781db0efa 0xdec3e389170faa 0x1f543fd80530232)) (q (w 0xcc45444053922e 0xdc417d405380a6 0x45e18683b9100e 0x4c60938bb90259) (w 0x10d421784a906a9 0x102c00185a2826f 0x2943a0844d09c6 0xbec2ca86170b36))) (q (q (w 0xe1408b83550bca 0x1e14186893313f2 0x130c26286df16e6 0x18845a6807300ce) (w 0x23fc34681ad00da 0x1a943518835101a 0x1e34292869d0d36 0x1e4c21683cb0f02)) (q (w 0x25d2001c2850f22 0x1304479878500ae 0x1a22036c24d0006 0xc26084ff0b32) (w 0x1e12001c06d049a 0x1e22036c40f00ae 0x2a340ae40a58006 0x2fd40d4817f1146)))))) (q (q (q (q (q (w 0x1cc45f85d90396 0x1b6036828483b7 0x90c35785c50569 0x23cc32a82d50312) (w 0x1e2422484c110ba 0x70c036828514da 0x2cfc35441898042 0x2c9c1b242ab8f5a)) (q (w 0xa9c155851704d6 0x82c28041898312 0xdd4541892a8417 0x1b44bd83de8557) (w 0xaac36f811900c2 0x6243b4806d00c2 0x2dc2948144855f 0x1e5441a839b1032))) (q (q (w 0x13843d0865500ce 0x2b6c224892b09ba 0x1e14157806d0f1a 0xf7c19483db16e6) (w 0x1e2424e878b0232 0x6243b4824d0006 0x1b7c03982aa855f 0x6243b4806d055e)) (q (w 0x9de13b871c8557 0x74204ec09d0f0a 0x6243b4809d0556 0x146c14287810f1a) (w 0x5dc5bf409d92ea 0x4b45148a55020a 0x1cc3c0878d0e5a 0x2741f3897482ef)))) (q (q (q (w 0x1e5406b87028313 0x2d340ed868a83a3 0x76e1268aef09ba 0x159c0e88769014a) (w 0x2963c389050dbe 0x1da20e8c655176d 0x2c4a155c6df03b6 0xaac157c70307aa)) (q (w 0x1e1436181fd0f12 0xa1405283e300da 0x7f43c240a5813a 0x27414283e300da) (w 0x25fc05786a883fb 0x2e3c2b8849911aa 0x1e5438186cb054e 0x7f43c383ed086e))) (q (q (w 0x27400187690942 0x29422887890a2a 0x119c0e840038312 0x2be19688c0814b) (w 0x7720e8c1fd0f11 0xd3448e806503ae 0x11343c089310ea2 0x7f6266859c83af)) (q (w 0x7f41aa85cb03ad 0x11343c0878d015e 0x24aa0ebc285085e 0x179441787450726) (w 0x10bc0eb830b086a 0x1eaa0ebc7810f1a 0x9820fec6b50726 0x19142df867502ee))))) (q (q (q (w 0x7f400287450c8e 0x104c1aa85d30bca 0x75c20387810f1a 0xc444c24005850a) (w 0xa14226800500d6 0xfb43cc83af086a 0x1b7c04e81d10f0e 0xc3c587890312)) (q (w 0x5de13b8768800b 0xd400fc11b003d 0x11dc3d681930332 0x128c33988cf0a2a) (w 0x23bc2be4035854e 0x21dc13c81b309e6 0x64c26a847683a3 0xc1c01a835703a2))) (q (q (w 0x1bc45f86c50692 0x1124495865700c2 0x1cec25186c3054e 0x62436f82850a96) (w 0x1e1c03680050006 0x1e043c6817711fa 0xf8c3c281890dbe 0xa1404e88fd0f0e)) (w 0xb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136904701280308),(2,136901277827124),(3,15089819494550180372486),(4,548888),(5,8120885333),(8,15504023733),(9,119860593524869),(11,163),(12,119860593524871),(13,77077839562028819506577558),(14,119860593524883),(15,118207634522244),(22,136904701436071),(23,968375086095581316),(29,139649050722388),(30,138552827101237),(32,59243416400319521383055493),(35,720662262176702604),(37,41376907172466382389112919395623305348),(38,16979255381),(41,138550613057660),(43,968391029953372212),(44,118761685573767),(47,1135024764311224373),(49,1771072099553237975047),(54,1121514516795596852),(59,9297848144166682435708),(61,9298127371192272715900),(65,140754200363189),(67,563005484933226578),(69,62266173671216612128178312),(70,1040432680938971271),(71,14647097636781151133702),(75,7637744768020833730696),(78,136903694647348),(80,66498779337617298539855896),(82,68726255427661),(84,9224362949183414640787),(85,1139534965237276850),(86,801723199795699732),(87,56631023493188),(88,12544240880417660805140),(89,1139528367697231896),(90,7748474768760792842387),(97,1139536064345866327),(99,9150287705672744869909),(107,9187519004480455909527),(108,25388475337673277540712452),(113,99516339626118),(126,544961945942655001),(127,92914571714612),(134,139102516093015),(139,6896289168210393001981406527668228),(146,1117010369560608820),(152,123622995624126564679229460),(155,15054128499942419521602),(156,216195324652494868),(166,1139547059529613432),(167,138549739823144),(168,544994935318478933),(169,1139528367697362984),(173,105015374389413),(174,1121523316177797284),(176,76473081297118850762317849),(180,9372081034555299414190),(182,454910295165706265),(183,202318663180329),(184,3800484193329906098198),(185,959366236432547864),(186,136901949825159),(188,544974042382540825),(189,1531274456545263635),(190,309517654545131344502293037076),(193,13909308957866978517030),(195,11363649242107861958661),(196,136901278507060),(197,10773348923201055662084),(198,10773348927599370608644),(205,876630),(208,810742502202318980),(209,1026915284316102788),(210,122406174444903459155132420),(211,1026919682631049348),(213,184667377609375752),(214,233652999233544),(215,9408979025201223631001),(216,1783627770967703655),(218,1071983716048068679),(224,1035923583082487942),(226,886464203846024866999950450725),(228,14363033684),(231,1819630179841818677),(233,136903627808918),(234,8389435477),(237,1121523316176527385),(238,881501563282706316697627066372),(245,84122774044758),(246,1261042532360593428),(247,828761848916811924),(248,37480611379034499618013212),(251,21475344401),(252,140754200223897),(253,990878239953133701),(255,972895730300821651),(256,32946955232168386186657838),(257,102266259734690),(259,1657385143259996197),(261,4612172463818771497045),(263,981897982156013608),(267,98967322140813),(271,9371905340287721914396),(275,1819630178432172085),(277,311992929754936902669436469278),(278,186922681524277),(279,77380587431177754084917405),(281,1783483730447679532),(282,9371990951566763475142),(283,7896017197252722999317),(285,16040190086),(287,175930383654953),(290,1819512527466668073),(291,140204713124021),(295,37480722248663321169739820),(297,837766848812695697),(300,139650795970704),(301,1878056576125411364),(302,8080646798916378140820),(306,9408699764637844127892),(310,1035948325315731662),(312,9445854479708478316696),(313,16911867934),(322,136901278269492),(324,116558702551124),(327,15436079171),(329,118210789007527),(342,24698019881),(343,77078208519438739812573353),(345,1031444175731146949),(348,9371990951566763212966),(349,1612464595372122159),(351,9297969744653746610197),(352,136904768659609),(353,136904768684185),(354,17114325164),(365,1026920226614485017),(368,1819524075560099884),(372,1139537711398584407),(376,6653323622716983638897375146377241),(378,1148557009912258713),(380,9335047913926496157736),(381,32039670540121858879045636),(382,136903425990740),(383,981897982155833478),(384,896305396087570564),(385,1139536064278200407),(386,9187293793158442303620),(395,12102523333613953056838),(399,8449599695888791535749),(400,136904768675993),(401,1711437685778587740),(402,125358017388676),(403,139105000063069),(405,633901769136772302178475221033),(410,262474421489161483201370275844),(411,46525130010744942251767831227258888217),(412,12027736550504854511622),(414,1076479072627450006),(415,1144050659022061655),(417,22542404493334),(418,2150158270771006118223683747127300),(419,8389599317),(421,140204511707199),(426,15053020595190753755202),(428,1139537157682937943),(430,222108462784558),(431,911161349673182033794344271916),(433,1139529467276009619),(434,9798992004),(435,1603474988169183309),(436,8449568153646822473861),(439,13577952193605706989676),(441,68726255427654),(442,50580286545942),(443,8597155632980245651604),(444,1612345296145604655),(446,3800421139085556629524),(447,66526158282805),(453,16040730828),(454,1697975271111860249),(457,1787965337627672585),(461,102762605791365006471888902),(463,12544240880419607060505),(467,30528513261094473681895444),(469,572025879065509936),(470,1044962122311327879),(473,38387305946429447580696638),(477,210015244632123),(479,1144032512986611838),(481,262463237929012188375112933380),(488,9408979025202364735701),(494,8523368657784918950023),(507,186923084324884),(508,92369446740008),(510,101167217819798),(511,18859155504),(512,14647012049144898576388),(517,1603338098971279396),(524,8412526029114077519893),(533,707149263868567645),(545,103069448972819486122311721),(547,12913288356282797506590),(551,1837528577592639554),(553,15436906723),(560,9371648620261259255829),(565,1771072098453726347272),(566,1153060607123431581),(567,7342632903184512917653),(573,725163654659670032),(579,1657393389731881008),(580,1148557009912373421),(583,139654889193525),(584,1153061706769350806),(588,1071984270166769833),(596,23623344205),(598,139648446742581),(601,140754468700379),(604,4685950418068598939692),(605,180324470693913),(606,1860056472005165118),(611,33551491928950896100589612),(612,7382859868),(613,26391030702085),(615,13429788191944442740780),(620,130307430383788),(629,311994441502579288907440308268),(634,139654017433774),(645,13135149189122788597801),(664,193531161321721),(668,208915598770267),(670,628943666177883989524696465574),(680,136904701190294),(686,70126147164368727669645445),(694,544994935452770372),(701,1751958533391613983),(707,7896021699202881994838),(708,140204713124045),(709,1769950938648330244),(710,65289927088808932613865604),(711,1787965337157812228),(712,1751958533056086060),(713,1823994134176776196),(714,1842008532686258180),(717,55531042127901),(718,486444291670458436),(719,117661570228358),(720,3547445),(723,3318025),(724,3350793),(725,11275468849),(726,3252501),(727,558512880086581315),(729,3252503),(730,25994340227052891329839108),(731,1697975271111729160),(732,3449113),(734,3514649),(735,3547417),(737,3219749),(738,3252517),(739,1261055726500126740),(741,3350821),(743,3252519),(746,792320012448468193897617915945),(749,1771072099553237975048),(751,3547433),(752,1769972931565568044),(753,70126220694607953212260484),(754,14610298737421724516418),(755,14352044320389790793794),(756,1819512527466643500),(757,1842030525603495980),(758,14499618272979467206722),(759,2515281262251981731506388558430236),(760,3416373),(761,307042076661126503061728542773),(762,46733740654612),(763,2150190453584585897409895756611588),(766,702609372504858647),(767,237522966798384),(773,3547457),(774,9408668239440653861014),(777,3187015),(780,3318087),(783,131407076188334),(784,24696946729),(785,3481929),(788,14942340130748496445506),(789,126039925673850285035528260),(791,15053020596840490975298),(792,3318111),(793,138003206561942),(795,2941269),(796,153934379556884),(806,1121523864994226360),(807,14942245541958624911366),(808,1121514519010779269),(813,991324),(814,972894630654484501),(818,1143994578694602878),(820,1031423832416952468),(822,3481957),(823,1121514519011033236),(826,3481959),(827,841837009667694601015505616902),(829,3285357),(830,7382728745),(832,127004935659667),(833,963850593599782998),(838,3481969),(839,7969822190145161576581),(842,1148557009912398040),(844,684627416702812184),(853,1040435979876663446),(855,3416445),(857,109405568049177),(859,1333091880732508185),(861,116558702215221),(864,9408915964910768808070),(865,17047126068),(870,89471357796387604540751878),(880,76473782489599973843509396),(881,9408979025193572409412),(887,15385147574503235821645),(892,1126026365982359730),(893,7969961829221265514504),(895,8560329707621182726294),(903,1603340847884836949),(907,1121514519009763353),(912,80273342496798),(918,1261055727171215367),(922,140754200232117),(926,193531228430586),(927,16912711733),(929,4686036011203483131927),(930,1540287703248216083),(932,3726683702385613021204),(934,118209849376915),(935,1121517267924459682),(937,1116976830361927800),(939,1026940575633997924),(941,1044962122311188649),(942,1148557008368713906),(943,13208841652500433789011),(944,9187446939736102576260),(946,7382482992),(947,186922681647181),(950,9408668237791386419350),(956,12102532341912853659716),(961,59152694578462176571797440854736879652),(974,32038674262800797119340550),(977,544992186337902630),(978,1144039658134085701),(980,1589821251701121029),(981,38484584873992),(982,968375086901174407),(984,1153061707776221390),(986,202317521887277),(993,1144000075715551317),(1006,202317522247757),(1011,115465624213971494951698470),(1016,7464233773500023745942317349339180),(1024,76473782579684614331105333),(1025,968382232652865668),(1026,104465954152598),(1027,1531279404348096532),(1028,202317052117039),(1029,563005484463202345),(1030,3416421),(1031,495455339417452612),(1032,3383639),(1033,139104865845468),(1034,1071984270166614182),(1038,196821105041475),(1039,68726255427666),(1040,1022615853111144877463259627542),(1041,3383679),(1042,6896712543703496560642099014475796),(1044,572025880273862718),(1045,17047216301),(1046,140754603188444),(1049,1603336998386032676),(1050,3416405),(1051,2793564),(1052,3514721),(1053,6174523409),(1054,1029998152983246860128593715236),(1055,544964693916327958),(1056,32039854985043497655377969),(1057,12349366422),(1059,233654610337840),(1061,1657518193899421744),(1063,262470492037476332793191841836),(1064,828760199313670279),(1065,101167217746067),(1066,117110337872019),(1067,1261037034399662085),(1068,127005741097110),(1069,8560329674634894262425),(1073,104465953898643),(1074,21476401200),(1075,9335025395928627650708),(1077,101715093651496),(1078,6789217068524472606804),(1079,138552692867125),(1083,140200551743650),(1085,50583239688212),(1086,1148557009912398008),(1087,139654889914492),(1089,1540287703248683030),(1090,3449209),(1092,8120680496),(1093,195719848419405),(1094,7859209291242790887558),(1095,3383655),(1096,116010826121366),(1097,16711590021),(1098,1531270607113969684),(1099,959367887847833757),(1100,12349513876),(1101,1044962122512515238),(1102,1261055727171264537),(1103,486445391383175204),(1104,136901613223960),(1106,11275329576),(1107,10920927384338698674214),(1108,972895729361404054),(1109,7969822186296669437973),(1110,12148088980),(1111,1945748570051133488),(1112,136904768684213),(1113,175930383663135),(1114,138548666081304),(1115,792313664997619406736013565983),(1116,22013321286),(1118,15385071001765033975876),(1119,3449161),(1120,6174588996),(1121,46733807820820),(1122,1153058409375523029),(1123,140754603188462),(1124,117661971939359),(1125,125906430894253),(1126,9298203974172413624516),(1128,8120680489),(1130,117657945956485),(1132,5132024103121443089840328007811204),(1136,137454121795771),(1137,140754200207513),(1138,101167217746053),(1140,14228119636),(1142,21475344425),(1143,1148555905367113890),(1144,24696455213),(1145,7248511024),(1147,1044962119492427926),(1148,16711590036),(1149,11275001896),(1150,12080308276),(1151,3514697),(1152,65289853400911829846261893),(1153,11363577184513824161817),(1155,15089819494548301324294),(1157,911156513711604122249974988844),(1158,1531279404817883218),(1159,810733700538114069),(1161,69827377799260),(1162,1603350193733673028),(1163,16912449623),(1164,1153061709319880894),(1166,1477236207812550661),(1167,1026919676791791668),(1169,1121523312151003272),(1170,101167217918085),(1171,12349513892),(1173,6174588936),(1174,222108462727197),(1175,136901345706132),(1177,180326685646918),(1178,55531511914566),(1179,9482747975546707083364),(1180,1117010915222388856),(1181,9371648620261259378708),(1182,120410953269398),(1184,38485658640404),(1185,108308070047764),(1186,810733701075476532),(1187,8117288054694178070661),(1188,16711590052),(1190,50579212763144),(1191,136901949825174),(1192,9335097462319832473764),(1194,3394583760612538630164),(1195,1720444884831682607),(1200,1261037034399776787),(1201,14227791956),(1202,117658214178902),(1203,279249566853939220),(1204,954810955395702807),(1206,16913186940),(1209,137454121820307),(1214,1040455769877504071),(1217,139654017376430),(1220,486426146372919321),(1221,32040297639329678275895302),(1222,65288783476258500376731781),(1223,66523205148692),(1224,180326148710470),(1225,576949881743031782161312530582),(1228,1121523316177961144),(1229,828761848245624985),(1230,138001058799764),(1232,180324470693905),(1233,1040432680938946695),(1236,101167217893526),(1237,76473819184912146277613718),(1238,762659319474213644781349920772),(1239,140204511314031),(1240,1040432680939102358),(1241,1612345298226176038),(1242,97318457376933),(1244,954848893111279751),(1245,2080982),(1246,1720444885033402430),(1247,69827108929567),(1248,138553901416550),(1249,12147957908),(1250,1135032458745126981),(1253,46733807820825),(1254,6174572552),(1255,12147990681),(1256,881516073455075025397207441476),(1258,126037305911851280644087876),(1259,1153058408234655928),(1260,140754603188414),(1261,954832948111769648),(1262,17046364190),(1263,64079746868077093224218708),(1264,202317522313293),(1266,959366238378950809),(1269,6004316229888901275515296751599620),(1270,954832948111769641),(1271,24696938537),(1272,140204713124078),(1273,9298226492169678004396),(1274,544961945942671368),(1275,1950085029682266137),(1276,186923084324932),(1277,8120721449),(1278,1261054626988498963),(1279,130307430523052),(1282,981901280825409620),(1283,16644038776),(1284,207993875794555023565875363844),(1286,139102448705566),(1287,140204377489598),(1289,15385071001762416369684),(1290,17047683192),(1291,12148048020),(1293,9445881484811286446242),(1294,32040297616812779986280454),(1297,3014763),(1298,911161349673182041492268089410),(1303,1148557009912266936),(1305,24696709168),(1310,196819494387791),(1311,66522131365896),(1312,66522131382280),(1314,391851654045311001),(1315,168797668150216573936684183442075429158916),(1316,9445881522748464136354),(1317,66522131382292),(1320,990910129817288852),(1321,1153060609605869661),(1322,207993875794555024665588318212),(1323,108312969494662),(1324,1333088032240345093),(1326,76170185763930494244798588),(1329,8117535783463230546077),(1330,175925082054687),(1331,1315106069458231300),(1333,14315123807345938309124),(1334,136904567357609),(1335,977398225181523992),(1338,118211795796118),(1339,37385073246216),(1341,15975119085003753037832),(1343,1333091880732368901),(1344,108206830817305544302059558),(1346,8412688192243149996164),(1349,1121521663688933544),(1351,1148555359906267298),(1352,1824027675187576898),(1353,1783495278541242434),(1355,1121517267924459668),(1356,140204713124076),(1357,1044931881915850887),(1358,860279341270245384),(1359,16643981399),(1361,118211594076231),(1363,959366236432547868),(1364,1121515609998917656),(1365,69521167678161807784345734),(1367,126452360929310),(1369,9408979025202096021672),(1370,14362337366),(1371,22012354628),(1373,118761685925959),(1374,130307430326404),(1377,99516943638678),(1378,1121527164670107874),(1379,9150292209824074612856),(1380,572025879401390172),(1382,28522168368),(1383,118761685926041),(1384,131404995559591),(1386,7969961814927749488775),(1387,7248510993),(1388,118761685434515),(1389,7382728752),(1390,55531511914516),(1391,8781695141205238923414),(1392,1139548160047939757),(1393,118210788769875),(1394,1121526065091354820),(1395,972895731307823239),(1397,1121523316177813639),(1398,140204713124060),(1400,1153058409308528824),(1402,15301640279),(1404,71335183677961894102401192),(1407,1126026915805282482),(1408,990910679573217413),(1410,8120721416),(1411,1531270607113789465),(1412,14295670937),(1413,7969880750134456926341),(1414,991299),(1415,968373436022988947),(1417,127008962560169),(1418,8412679160296561352741),(1419,1139548160517644445),(1420,32038674249289998237229062),(1423,28522151984),(1424,1040450275608510671),(1428,23622950941),(1436,9335025395928627650713),(1437,1139528917520195737),(1438,1139548158973681773),(1439,14497276051),(1440,24696963089),(1442,1121513417351659677),(1443,11363649242107862130708),(1444,981897982155882520),(1446,24696963113),(1447,233653603762224),(1449,3023169),(1452,120411020517526),(1453,2031683),(1454,6789203551126372425748),(1455,101166211055763),(1462,1076464776895651990),(1463,126035018141776923609833493),(1465,14430150809),(1466,8560118009301034123397),(1467,7822122094977765023765),(1468,99517547618454),(1469,306271165692018696),(1470,24696946733),(1471,1783483732394082370),(1472,125906229338245),(1474,1603336999258464292),(1475,911196106807004796144908337218),(1476,1071983720074371111),(1477,15369412777),(1478,136345281011742),(1480,12818784304),(1481,13429788191944442880044),(1484,81921736646678),(1487,1783483730783207455),(1488,1657518193899421713),(1489,10773348927599370608649),(1490,76170886956420412948971652),(1491,138555109081141),(1492,77682892794679635838574742),(1494,136904768684201),(1496,10920927384338698674184),(1497,9224389969681868800149),(1499,23623016525),(1501,140754200363177),(1502,968375086901149849),(1505,2883805),(1506,7969822190145161552008),(1507,7342632901535245418628),(1512,1810553),(1513,963883583310864535),(1514,2515281262251981731506388558430261),(1516,136349911810101),(1517,1472713363241877508),(1518,33249444991014926211686420),(1519,17046683735),(1520,140204713123949),(1522,224857241853998),(1523,1333122117772058631),(1525,37782842978067640652152878),(1526,24698003497),(1527,1711436585126027349),(1529,125354795368501),(1530,1333091880732491801),(1531,10469416990),(1532,1148554809681158351),(1533,85772107948056),(1536,180324604911623),(1539,1148545463832322223),(1541,806241651421102225),(1543,1116971880478900286),(1544,224857241894961),(1545,1261054628464893974),(1548,454892702174224404),(1550,1324114368627269641),(1551,69827108872223),(1552,9335174018560729006104),(1554,139648446423068),(1555,3539036),(1556,50579212779540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752305 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c05e858f0361 0x196441a868d0736 0xccc19684490caa 0xf8c0368785000a) (w 0xc3c588fd0f0e 0x1e043c681890dbe 0xa72001c09d050a 0x23bc470400587ae)) (q (w 0x41c48340358406 0x17941c9812d0256 0x1e42036c9fd06aa 0x204a037c003068e) (w 0x289426e8a8f09a6 0x1cec1a48933123e 0x1a3447f853f0f02 0x1e4c28e86a50d46))) (q (q (w 0x57a04ec0030f22 0x204c362821b02ce 0x2a3c1758ba102aa 0x14fc001873b0afa) (w 0xa5a0bbc4490806 0x13742b88b4d10d6 0x145c1d4882d02ee 0x274194893d07c2)) (q (w 0x10cc08c86a30d1a 0x1124201843d176e 0x49428e86a51072 0x1e440378793075e) (w 0x20e422489450006 0xc3c8851d0d4a 0x2edc21e806c80df 0x1bc36f806d8866)))) (q (q (q (w 0x1a9c35285bf1072 0x1e443c0878d0a3a 0x1be38e86c30006 0x1e443c380570cb5) (w 0x23f403787850006 0x88411184848007 0x1a6c44783791112 0xd843d840578a4a)) (q (w 0x2e040f5880480df 0x4960738a5c813b 0xc0a0bbc4110f8d 0x21404d4189821a) (w 0xd244be84fc810b 0x75e1ee836483a3 0x27920fec99d0005 0x37c1b2421b84c6))) (q (q (w 0x47400f422184fa 0xc4878b76803f 0x98600587c88447 0x1c1213bc0530de5) (w 0x1f3213cc40f082e 0x10443dd428586b2 0x6260c487ca8557 0x11440ae89f308e1)) (q (w 0x17520d0c1a1093a 0x197c1668bb7058e 0x4b42de85bf0c12 0x25b215ac073019a) (w 0xa164c2c307ce 0xbf437242d385a2 0xc0e0ed877085d7 0xc2e24e8451075a))))) (q (q (q (q (w 0x2912188c01105a5 0xc575830b0652 0x1df2185c77d0022 0x29b4188833183b6) (w 0xd3418886f2869b 0x1bca1a6c49d0586 0x35c2a842c98592 0x127418882c881af)) (q (w 0x2fe4025801c8623 0x11444b981690a8a 0x440d081f503e6 0xd94168830a8097) (w 0xc4409083ed0096 0x2b14008800301ae 0x12e1a6849d08a2 0x13d400d802d07c1))) (q (q (w 0xea437f8ba506ae 0xeb400f836504d6 0x1144562804b07c6 0x15e200dc34d093a) (w 0x145c1e982970a56 0x301c01a88ef10ee 0xcc2025c49d08a2 0xb44164416985a2)) (q (w 0x5740cc816982d2 0x127418e80110006 0x8ec56241a18036 0x26c006849d08a2) (w 0x12742288ac50716 0xcc49181688137 0x11440d088cd14ae 0x6c006800f093a)))) (q (q (q (w 0x1f5a00dc0110006 0xabc29e4169956a 0x6e45368b1301ae 0x68624e8451054e) (w 0x181a11dcad10a79 0x1aac16e82f3169e 0x2bfc04d83d30b56 0x12fc2ab8257055f)) (q (w 0xcc01c847112a2 0x2bc456284dd14ae 0x3c4cc83ed075a 0x6c0d0801111b2) (w 0xaba007c451093a 0x155c10b8031136a 0x2b940ae84bf09a6 0xd5c46c8293001e))) (q (q (w 0x8ec24b8235037a 0x13744cc8af107da 0x6c24e8451158a 0x1cf2007c0110342) (w 0x8ee27d86911072 0x26d404dc09b0b56 0x57425f82170062 0x236456284dd15ca)) (q (w 0x127400d81a10022 0x95c04d403188a2 0xe42388951097e 0xea40188a570066) (w 0xf8446c852b0a1e 0x6f41468357067a 0x2b1426e8497046a 0x3c00881a10036)))))) (q (q (q (q (q (w 0xc624e8451075a 0x93401cc8a50efd 0x2d642a0852b0476 0x236400980ab050e) (w 0x7cc57c84bf09a2 0x1374018833b1306 0x6c24e8451158a 0x3e00780110342)) (q (w 0x4e0a981db0165 0x3c34a84890095 0x5c24e81a10026 0x1340b4400f8036) (w 0xb0c1f382fd10fa 0x6c24e800f0552 0x4e0d08302801f 0x156c4b9855d06c9))) (q (q (w 0x13d40f98af90aae 0x23141d683a11642 0x127400881a107c6 0x4c373403188a2) (w 0x4e008801b05d2 0xb0400983d10061 0x12742288ac5001e 0x145c002400f8036)) (q (w 0x4e4318364800b 0x14543ad83d501ad 0x2ea42b882950037 0x2eec5d681b9054e) (w 0x6c14d40318942 0x2eb40dc82a7052a 0x8f43b2401b8942 0x12e00d84dd05ba)))) (q (q (q (w 0x29c41581ef034d 0x7840f380510bc6 0x6e400b804b16ea 0x260c3ad85151362) (w 0x3c018801b0472 0x962018c2a70942 0x2f1c0f380370132 0x216c3408133026a)) (q (w 0x259a01bc1b9002e 0x160417486e7046e 0x2eec11e801b05ba 0x25404980470942) (w 0x29c45681a71246 0x235408f82591056 0xe4401b801b0202 0x16c1ea859f0712))) (q (q (w 0x12841538bad0036 0x20ac13e81a6806f 0x2dd40f08301014e 0x6e41538017006e) (w 0x6e02d84a10036 0x248c0f082550101 0xde0dc82a70942 0x84c0f380611255)) (q (w 0xfb41e38403006e 0x5c18083250d02 0x12845d681b9054e 0xde2cf83570652) (w 0x11e46a819110b5 0x11c18080a7006d 0x1434289801b151e 0x2b7c40a805b07aa))))) (q (q (q (q (w 0x2eb40188499092a 0x5c00782a70372 0xca4571401b8942 0xde54881ce8063) (w 0xd74170850312ad 0x208c41a82cd100e 0xdc54886010c06 0x11e186887b081a)) (q (w 0x21c194839707b1 0xbc2025c40f06e6 0x18842dd868b117e 0x130416d82d7035a) (w 0x189a028c26f00e6 0x20603889a114f6 0x1632043c2cf0005 0x24e1d08a8501c2))) (q (q (w 0x24c58580f10cdd 0xe841f4800f07ba 0x25644c80028127 0x37c0f589a306c9) (w 0x17aa04cc26301de 0xb5c384409b85aa 0x5d44158a8a8157 0x38607d889881af)) (q (w 0x1c1a078ca9d0531 0x1eea08fc705009a 0x54c3e580b302da 0x4d600f81d68267) (w 0x24e00b81190125 0x10a41b18b010269 0x4d4135899282bb 0xf3423541a1803e)))) (q (q (q (w 0x1f540c28073148a 0x6f6168824d0fc2 0xf1c27f850f1679 0x8dc18386930852) (w 0x6ac5bd8a7b016e 0xba458a813300e6 0x4ce001824d037a 0x3c15182a90036)) (q (w 0xb4417486f28357 0xc15481ab0dce 0x5840a741ab8546 0x6c0d586dd0ee2) (w 0x58615180030552 0x2f72098c131026d 0x61441e41ab897e 0x10a454b41bd849a))) (q (q (w 0x76e36a82eb03af 0x2fe05b80bf0182 0x2dc06780d503b5 0x36616780d8819f) (w 0x130c54c8a930de9 0x118a0edc009097e 0x163c06c81db061a 0x33c05f81850012)) (q (w 0xbaa05fc2d10de6 0x2dc183866f061a 0x6140338b7a819f 0x2fc06786e9049a) (w 0x66c23c81bd101a 0xa8c00181610796 0xaa436e800f0dd2 0x110c05840cf8036))))))) (q (q (q (q (q (q (w 0x76e37482eb01b3 0x146c53783a102b9 0x2fec0ed81e18796 0xb4412686f3019e) (w 0xaa400d800f0dba 0x33e0b082a30006 0x33c1518c190005 0x1e7c15a87e283b7)) (q (w 0x13b42ba41ef8f7a 0x158421187570427 0x7bc2bf853f0b12 0xa8c001800f03b6) (w 0x33c0b083cb0336 0x7be3b5804683b7 0x15842118213041d 0x83e2bf853f0b12))) (q (q (w 0x1dbc10780470efd 0x3c0ed876b0ee6 0x66c15180030036 0x17fa023c1610796) (w 0x9340398a7b035a 0x3343de87c903b7 0x108c1098a04842f 0x15fc29f85890ac2)) (q (w 0x11c066876f042e 0xa8c001801b001e 0x2f845094047819e 0x1bf2109cbf3037a) (w 0x11e41098217859e 0x66c001801b001e 0x11c11181610796 0x1dfa11ac2a3019e)))) (q (q (q (w 0x7be3b9876f03de 0x1aec167816d0e11 0x11c111823503de 0xa8c001801b001e) (w 0x33c0b083cb0336 0xf6c0808374808f 0x117c18383c10806 0x17c44068b470a0e)) (q (w 0x21c3848185037a 0xa8c001800f08f2 0xe841f183cb0336 0x7be0678161008e) (w 0x31438481db0e29 0xa8c001800f03de 0xf8c0ae41ef819e 0x7bc10b415d8742))) (q (q (w 0x57415180030036 0x27320f7c161008e 0x19bc201830700e6 0x66c10980b7152e) (w 0xbe441642138796 0x7bc2bf82131642 0x11c1f183a102ba 0xc00d800f08f2)) (q (w 0x11e06781610546 0x33c0238717029d 0x6c151800302c2 0x1cc37d83da82c3) (w 0xf8416e86b283df 0x5b43f042138922 0x58410bc86f05a2 0xc00d800f029e))))) (q (q (q (q (w 0x11e02380cf0546 0x2f0a067c3a103dd 0x98c44b41619072 0x7bc0ea876e83df) (w 0x53c00182d70dfa 0x21a0f7c77d0ee6 0x1bf40d08651124e 0xf8c1d0815d0c9a)) (q (w 0x83c4e586fc82bb 0x1c6c186843f0efe 0x1dcc0f7815d0ede 0x1df40d7803882bb) (w 0xf9c04982eb0096 0x3c3b9815d0dba 0x1d32025c0470036 0x22420aec1ff005a))) (q (q (w 0x68609a8365037e 0x11c454802d07bd 0x6fe21f86f4805b 0x2fe033880d017d) (w 0x7be01683e7037d 0x2acc001862b0379 0x66c00d847903de 0xf2c554830d0096)) (q (w 0xb41f3800f0dd2 0xdcc018881e83df 0x2aa437481ef0de6 0xf2c007802d07ce) (w 0x7560ea86e88063 0xb4c0f7c173125d 0x7560ea82eb0ca2 0x7840f780870da9)))) (q (q (q (w 0x2fc5bd41e18ca2 0x11e412681bd01b2 0xbac18683cb0336 0x7c0ea86f303c2) (w 0x4643748185023a 0x2fe025800f0062 0x2fc0018ab3037d 0x47400f81d50de6)) (q (w 0x6c00780310232 0x1b5c04c88988063 0x1c423d40bf8796 0x6141868b7b059e) (w 0x6843478727049a 0x464049815d05d6 0x2fc001804b07ce 0x1b5c00780470062))) (q (q (w 0x76c09640318062 0xb6c0d680030b76 0xa049c0730f92 0xf2c0b680bf85b6) (w 0x366025800f0062 0x1f8c49b85170425 0x106416882b5015a 0x3643cf82db0006)) (q (w 0x12c1e5819b001e 0x22ba056c0310242 0x85c2ef86590a7e 0x24c0018bb1035a) (w 0x1ef416d824d00e6 0x3c01683e3015a 0xb6018804b0796 0x24e08081850685)))))) (q (q (q (q (q (w 0x1ef2056c3cb05b5 0x2b400180930e2e 0x12c007802d0062 0x604027898a8127) (w 0xd0c4a089670bb6 0x1cc0b68727049a 0x11e404980bf019a 0x40401883cb0336)) (q (w 0xb6025800f005a 0xb400d81210265 0x142a018c00f04de 0xf2458b880d060e) (w 0x3b4214850f037a 0x2aa416787071672 0xbac061819b0dce 0x24e16889168097))) (q (q (w 0x11e4025803d807a 0xc4007801b005a 0x2b616887e08097 0xbac02587cb0186) (w 0x3c00d802d0062 0x1f2c02680ac8097 0x6f4215825a81b3 0x1c1c0b3813f03d6)) (q (w 0x2c436480b701a6 0x2dec221806100e2 0x134059819b049a 0x614405830d12da) (w 0x11e402583af01b2 0x3c023802d0062 0x1d2428283a68063 0x1dc406181528097)))) (q (q (q (w 0x3c018802d029e 0x224c11040318036 0x1dc2046c263011a 0x35c1b240b191f6) (w 0x384131827d01ce 0x1b9c04c827c8187 0x35e13180d385b6 0x1cd42c0804d12c5)) (q (w 0x30c06b808d07da 0x5f2046c0030162 0x252413e817f016e 0x103c1cc84c104c6) (w 0x142061c91715ea 0x1b52028c2d70e02 0x2ac02880d785ae 0x98c4b188971612))) (q (q (w 0x245c0588ab30186 0x2c404680d31566 0xb4018800304c6 0x3e00d800f008e) (w 0x6e18681850095 0xb638280f513bd 0xf02018c24d090d 0x1c92023c3a107c6)) (q (w 0x2744001404b809a 0x2361d1825c80a3 0x1dba061c40f13a9 0xfd42f740d3861a) (w 0x386214870681b3 0xbfa099c3f90ef9 0x30a00cc01d0032 0x20d41cd401d861a))))) (q (q (q (q (w 0x57644582fa829f 0x5b620f84250031 0x29aa0c0c3930255 0x13c3ce41a18bce) (w 0x75647c8002837b 0x76e3be857f0071 0x11a0f0c41f0965 0x231a023c16d0566)) (q (w 0x25820f7c3d9071e 0xd542f285950802 0x249400141ff887a 0x1ac0648128841f) (w 0x1314103845c8253 0x84e0058770840f 0x19453181ff0005 0xd241a7891d060e))) (q (q (w 0x100c35385bf062e 0xebc35288ff1322 0x23fc4c885e70c1e 0x10f41fa81ff8d4a) (w 0xca429287770ed6 0x85e007877b0e36 0x2942043c88d010d 0x100c39b80871172)) (q (w 0x149435288ff0652 0x1bf41a0800f0ef6 0xb7c2f54087842e 0x1c6a10bc2cd05c6) (w 0x1dac043876f00da 0x20e435385bf0eee 0x3c3bd85250d4a 0x33441240878162)))) (q (q (q (w 0x1dec043865a8443 0x7fc32d4087801e 0x20e4036876f087a 0x1ddc35385bf0d4a) (w 0xca421c87710ed6 0x18a449641ff8a4a 0x10cc0ff86fd1652 0x10f4043877500ae)) (q (w 0x149419486a51072 0x21e38d876b0eee 0xb4407cc0f90005 0x6020ffc54b0266) (w 0x6c438d840113fa 0x19643d485bf0d1a 0x1b740c0c4490cbe 0x1dd43bb876b07ce))) (q (q (w 0x6c63b7840f001e 0x1dd43bb876b0301 0x6063be840f001e 0x17455542238ede) (w 0x46456788a907be 0x6c436e800f0552 0xa02ec2230efa 0xe4c42b41b184fa)) (q (w 0x8d607580028447 0xb4400180eb0265 0x7fc3b740eb8efa 0x3ac0c086dc83ff) (w 0xa075c77d03fe 0xd841364181929e 0xf6419488c083ff 0xc1c54b84030742)))))))) (q (q (q (q (q (q (q (w 0x3ac02e83e30cde 0x8de131800280bb 0x75211cc2670005 0x3ae3be80eb05a2) (w 0x7563f9810d0f81 0xa0c7c18f0005 0x9fc001425784f6 0x98e402800284bb)) (q (w 0xa133c2a30005 0xa0400140f381e6 0x9ee141800284db 0xa07ac0f50005) (w 0x39c00140df81be 0x3be077800281cf 0xa07dc0fb0005 0xa7c0014195832a))) (q (q (w 0x9fe150800284fb 0xa0cbc1970005 0x67c001419d833a 0x69e13781a6833f) (w 0xa140c9270005 0x239400142839292 0xa364978002850f 0xa041c0830005)) (q (w 0x26a4001429f8c1a 0xa8e4c680028543 0xa157ca630005 0x2a9c00142b3942e) (w 0x5d60ba8002856b 0xa164c8cb0005 0x2d1400142d3961e 0xbc6456800285b7)))) (q (q (q (w 0xa17cc46d0005 0x2e0400142ff96f2 0xc0e4d580028603 0xa185c9cf0005) (w 0x216400143119586 0xc765c58002862f 0xa132c2650005 0x214c00143259336)) (q (w 0xcf64e180028663 0xa1a1c86d0005 0x1cd40014247848e 0xba613782e8869b) (w 0xa182c3050005 0x9bc15f435790aa 0xafe334800284df 0xa0b9c1730005))) (q (q (w 0xda400140e381c6 0x46008800286b3 0xa1b0c3fd0005 0x11bc001405380a6) (w 0x27604e800286c7 0xa10dc21b0005 0x22c400140998132 0x9de13b800286d3)) (q (w 0xa1b9c5870005 0xb40014125824a 0x30e0618002805b 0x61a001c01d0005) (w 0x240a00ec315112a 0x9c01283b70a12 0xa940f5813e804f 0x1f1400787be830f))))) (q (q (q (q (w 0x72c5c4834e862b 0x1084213801886f3 0xe16305803686f7 0x1c8a1c4c10d1419) (w 0x1343e6404b8096 0xb2c04d4315862a 0xe3e13f82628137 0x2fa1c8c04d122d)) (q (w 0x3843ea43a38022 0x82a070c2d1059e 0x5a2105c4c1081e 0xb443ea82b1145e) (w 0xb3c38343a78fa6 0xa6460581de876f 0x61c06e8683036e 0x59c03f874b03d6))) (q (q (w 0x3a44a18040877b 0x1f2a020c07f077a 0x26ea0ccc19915ba 0x128c0d382191532) (w 0xa6413482531536 0x61c06e8683036e 0x1d2c020819903d6 0x1fc167870702ce)) (q (w 0xac41d381211552 0x10616887d50fa6 0x2434057833302b9 0x1f2c0aec30d126a) (w 0x10fc3eb887d0946 0x112432a8835101a 0x1f3c02080d50e4a 0xac41d381211552)))) (q (q (q (w 0x1f543e9800f0f9a 0x149c2b0404185a2 0x144413482531536 0x37434181b70532) (w 0x100c0fd81eb030e 0x59c16887d50082 0x1d2c03f82cf0e0e 0x1063e983a70562)) (q (w 0x12fc26f8a990fad 0x1f341288ad715b6 0x2bb40b44187801e 0xb443ea81870806) (w 0x10602086c90fa6 0x3bc1b981eb10a1 0xac40208095046e 0x122452440418fa6))) (q (q (w 0x294c11d41878afe 0x129c0c384dd15b6 0x14fc3a582a910fa 0x1f4c00787d70afe) (w 0x10fc0208771049a 0x66616880418faa 0x8dc0d8823512c9 0x1f4c15480410332)) (q (w 0x66620883b28083 0x1f5a020c0410e49 0xa040ce829f183e 0x3bc18e877103d6) (w 0x1c94020874b012a 0x8ee17d839e833b 0xd92120c2411011 0x443f4425381ce)))))) (q (q (q (q (q (w 0xe7e024859486e7 0xe9e47d8b730ee1 0xabc07c803f0565 0xf8201fc8fb0ee2) (w 0xe8439b803f1006 0x21c47d8771055e 0x2f441d382d10dba 0xd9a01fc54b0266)) (q (w 0xc7c3ae87730896 0x13742be801f0522 0x2adc2f7837109ee 0x292c05b83c7060e) (w 0x23fc41c868d0202 0x1a8c1fa83e1101a 0x196c043869d0d4a 0x1dac3bb853f0a3a))) (q (q (w 0x10a40ab83a1075e 0xfc3be8b3b0dba 0x4ce01c88fb0ee2 0x291c1e38307156d) (w 0x1ac0328127016e 0x23fc53a85b70202 0x100c20a84090b7e 0x196c04386a70d4a)) (q (w 0xe843b587770a3a 0x1bf401f88fb0ee2 0xe9c36e403f8266 0x7bc023403f807e) (w 0x7fc1e884a7008f 0x3c452877f0afe 0xfc3bd83e30742 0x2c401f877b00ba)))) (q (q (q (w 0x176075877a807f 0x1dea027c04f1631 0x210417940878cb6 0x182c219843d176e) (w 0x149435288390d4e 0x7be18483488267 0x1c6a157c7b51465 0x103c04343a7887a)) (q (w 0xfc3b7877d01d6 0xecc57680868767 0xc2a1dec8a50efe 0x15f436e82dd0266) (w 0x8ac37e84dd00da 0x10142068411144a 0x16fc41c868d077a 0x147435386a50d46))) (q (q (w 0x152c29f8aed0ef6 0x11543b587770766 0x1dbc452877f0796 0x84c099c3a7007e) (w 0x54c02e803f0ede 0x9b202ec03f0266 0x10c1cd4133833e 0x100c07580868087)) (q (w 0x172043c05d0a96 0x1374264415397a2 0x84e54c89f1097e 0x17420181530ef6) (w 0x2f6a02ec0870efa 0x1de41ce804901aa 0x1d9c0f783b906a2 0x17401c40878612))))) (q (q (q (q (w 0x176047839a8073 0x9b20a9c4df0ebd 0x81c427439b816e 0xeec218843b13c2) (w 0x223c411868d0576 0x197c32986590c16 0x1dcc226876b0eee 0x2ada103c4df0072)) (q (w 0x149435288ff01a6 0xaee01f80390ee6 0x13f412189f90401 0x1652100c3bb09ee) (w 0x9408b81dd0182 0x170c2258b8508b6 0x1de430a861b0926 0x80426e84df0eea))) (q (q (w 0xd441a480490652 0xfc3b7876b0eee 0xaec01c87730796 0x20d428d84ab01a6) (w 0x1a6c411869d101a 0x1a8c34686a511fe 0xe43b9803f0a4a 0xaee5e185628403)) (q (w 0x23e0478ab70bc9 0x23c41a8ab7022d 0x124261883513f2 0x35400e41178692) (w 0x1df429f82ba803b 0x1a9441c84bf0982 0x1dfc01c87730a4a 0x12404742018402)))) (q (q (q (w 0x27e41a8840d0692 0x1a9447f876b0eee 0x116c282880702a2 0x20340698201106a) (w 0xfc3b785250d3a 0x2dc15980390ee6 0x118c282817f100e 0x20d4406820108b6)) (q (w 0x34c3b785250d3a 0x23e01c8773007e 0x54632a880d040d 0x112420181db0ac9) (w 0x137c40784bf02a2 0x3ac10586e30efe 0x1dcc3ba844d01a6 0x23c3bd8039001e))) (q (q (w 0xe6058803f0ede 0xed201fc4110cb5 0x3cc19e408f82a6 0x157c4ff85608163) (w 0x63c00f876c81a7 0x3ae11b8281041e 0x137c44788230fcd 0x14e4209884e82a3)) (q (w 0x1ba426083230596 0x1bac357801105aa 0x137c273869d05a2 0x24414851f070e) (w 0xe20edc2dd0dda 0xb4407c82f111a2 0xb5c36a86e50403 0x474071420785ba))))))) (q (q (q (q (q (q (w 0xe2132c265062e 0x182c168826511da 0xb5c36a86db0d4e 0x1b9c16e81db0dea) (w 0x81e29282070016 0x13e424081bd08fd 0x2fbc18984c70062 0x245416582010dca)) (q (w 0x24374844d0982 0x1a74357880d0dda 0x1a8c346869b111e 0xc7401c41bd8a3e) (w 0x99616886210403 0x1af40c980890439 0x8f412682510072 0x1a3413284bf1722))) (q (q (w 0x1bac0de851f0d46 0x1b6c43b8205040e 0x35c16e81db0dea 0xd24011839e837b) (w 0x5dc38941db86a2 0x1343eb417784f2 0x1b0424b42078f92 0x134364421d892a)) (q (w 0x129c43e42658d8e 0x9e60078ab50fae 0x137456d840315d9 0xe4126874b030e) (w 0xe14349418784f2 0x61c0b44279969a 0x137c33e803882d3 0x12ea0c3c00f0f9a)))) (q (q (q (w 0x9e4345836d117e 0x1e6c3e78187169a 0x146c02086e70072 0x61e00787cd09be) (w 0x4b423e8acd0b75 0x93403989410272 0xbcc16e89d88567 0xe412686930c16)) (q (w 0x13744f842bb8afe 0xaec54c84bf09f2 0x5a413381870fae 0x9c20b4c039049a) (w 0x158428d804101c2 0x91c2bf853f02d2 0x9fc0ce40e19376 0x61e0f4803882d3))) (q (q (w 0xbfa0cbc1970071 0x1e401c419d8232 0xf9c0898ad880f3 0x7960f280388227) (w 0x7a608c827f053d 0x83a138c00f0f99 0x54214fc27d046e 0x1c8215dc1a905ba)) (q (w 0x9f43d6829f0662 0x7c18b42f1846e 0xf2c1d18039053e 0xd8415d826285ff) (w 0x3ac14f8733003e 0x7c13140eb8e32 0x934179820f05ba 0xbfc39480eb0072))))) (q (q (q (q (w 0x1494353869b0c16 0x2dc04a40eb846e 0x3c39482bb8566 0xb740cc872285ff) (w 0x1bdc56c826307c6 0xa7c1788305003e 0x1ccc17f80390f5a 0x1cbc00782470e52)) (q (w 0x1c7c395823701d6 0x14944fb86a681d7 0x67c1cd4199849a 0xa74080801f024e) (w 0xbcc16e81990352 0x1494353860b0b7e 0xe4397824d017e 0xf2c075827d04ce))) (q (q (w 0x2772075c731046e 0x1c941c4872f048e 0x81a075c73101d6 0x10f44274199821a) (w 0xd7a178c2cd053f 0x2adc1c38243061a 0xdc11582c71466 0x23fc305800b059a)) (q (w 0x16fc03686a30d1a 0x147435288390d4e 0xc161c885ae85ff 0xb20eac39103a9) (w 0xa1418a402d856a 0xc5e3778390862b 0x27218ec27f06c5 0x9fc04c409d84fe)))) (q (q (q (w 0xcf625884ea8133 0x283a1a1c2d10685 0x32c013435f801e 0x2061258080804f) (w 0xd8e11b88430ed9 0x2dba158c2b10071 0x11340b8870f0a9a 0x188c0e2803901fe)) (q (w 0x102c1be86450cea 0xe644418643101a 0xe207fc30d0722 0x64401c417184aa) (w 0x63e0c780388323 0xe20e2c4a30071 0xa9c01c4255893e 0x1fe03f8038854f))) (q (q (w 0xe203ec07d0071 0xa9401c4195832a 0x9f613e8038854b 0xe20ecc1d90071) (w 0x6ec01c41b38366 0x6e60dc80388377 0xe20c9c1930071 0x77c01c41b7836e)) (q (w 0x79e0f3803883bf 0x70201cc1e30071 0x70c0d141c18386 0x70e0e184a68347) (w 0x78e1f382b10a65 0xbe152807d005d 0x162a1bec2a51779 0xd921c2c5c3135a)))))) (q (q (q (q (q (w 0x5ec2c94389836e 0x10ec317417b8c9e 0xce21cfc4490737 0x1d42d28613156e) (w 0x204a024c3510092 0x2d7c1b2433997da 0xa9403e807903b2 0xc6c07b83c683b3)) (q (w 0x138427b43a78742 0x51c08a83648767 0x43437243bd978a 0x1e41b243c18de6) (w 0x3741b243bd877a 0x6dc08e829a879b 0x50c56a83cc87a3 0x1a3c1e6c119028e))) (q (q (w 0x2ec12f827487a7 0x454088836484bf 0x2d60a580b484eb 0x71417680590381) (w 0xaa41908299052e 0x78a0a5c00f0232 0x3dc3b041e3838a 0xf5e153853287ab)) (q (w 0xc6621383190791 0xe2023c3a1008d 0x1f44804039847a 0x22a40d48a808793) (w 0x9ea1ecc4df111e 0xd921f4c0ef032a 0xa321fccbc715ce 0xba146c0fb0ca2)))) (q (q (q (w 0x8c40e0402f8372 0x9ac08d874d052e 0x18ec33689148463 0xa640ad81e687f7) (w 0x6cc101415b8536 0x21dc134829b03cf 0x65c13d43fd8eda 0x102e12a889a8813)) (q (w 0x8dc1a144158372 0x21dc0ba441984fe 0x107e0ca818f06ca 0x26f20adc15b03c9) (w 0xe4a0f2c2e509d2 0x2cfc1b242e58e8a 0x4ee03c807d0276 0xcae0c288330655))) (q (q (w 0x10cc3148165044d 0x196a210c43d176e 0x108e29f8327864e 0x10f4314834b044d) (w 0x108a1a5cbb70866 0xa9408c83fd09a6 0x146c2c284a5002e 0xf8419487a28847)) (q (w 0x144c225837d0352 0x11c2212c1190a2a 0x1d720c9c4d30326 0xd92213c26b0752) (w 0x61a03ec07900fa 0x1f419382150432 0x4641fe853f084e 0x10942118017054a))))) (q (q (q (q (w 0x1e0a0c3c51b0b0a 0xb7c3bc845708b2 0x13dc27e8a2505c6 0x17b426e82270c2a) (w 0x103421e834b0c52 0x23fc41c868d07ea 0x1a8c32d860b101a 0x1494353869d0d4a)) (q (w 0x152c0c387290f7e 0x2428d85850a7e 0x61e1e5819b0242 0x76615281d9028d) (w 0x3a410cc2cf023d 0x44403e83650292 0xaac08f4111822a 0x1f406e865b0872))) (q (q (w 0x12c15281470286 0x862088c2a50222 0x2e84132411f82ce 0x1a9441c853f023e) (w 0x44429286a30d1a 0x16140c3811187d6 0x63c140411f8a36 0x21ac08c83630287)) (q (w 0x52606f8094828f 0x8dc43582a30779 0xc440778388830f 0x8664358149012a) (w 0xd94132c19504b9 0x61c10c8115025e 0x8dc0a383eb0292 0x45628d811f10d6)))) (q (q (q (w 0x89a08fc51307b5 0x51e1e1812f8b26 0xd2c21e8433170d 0xdfc60986d7176e) (w 0x20e435385bf0c16 0x1494351868d0d4a 0x1c3c08b83508293 0xdfc60986eb061a)) (q (w 0x1a7440686a70b7e 0x61e29286a511fe 0xbfa151c4210dad 0xdfc5db82ab87ee) (w 0x52415182ff819a 0x182c29f854b06fe 0x20e434e88350d4e 0xc9e22a85250d4a))) (q (q (w 0x17bc1a5c3291321 0x112421e843307be 0x23fc3cb8723059e 0xe2629286a51072) (w 0x1ba4151801d030d 0x20d435385a10c16 0x149435288390d3a 0xe2419382ff06fe)) (q (w 0x20e434e88350a96 0xfc4151c5250d4a 0x61c0a442ff8a36 0x113c5be8b9e8293) (w 0xe4c2c98595044e 0x112421e80650176 0x1b943918a411496 0x1a9c30581490f2e))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c34686a51072 0x40400f80210a4a 0xf2c0cd82ff0293 0x146c2c2853f0a96) (w 0x3341554187822a 0xaae3cd87bb176e 0xcbc21789910bdd 0xc1421a8449059e)) (q (w 0x20d42a582ab009a 0x1a9441c88ff0d3a 0x2cc1428a230a4a 0x1a8c34681870557) (w 0x45428d85850a4a 0x6dc08e8360822b 0x9f40a1418784fa 0x6c4053836485ff))) (q (q (w 0xb1414a81b7041e 0x9f411b82ff07fa 0x89a053c017022a 0x10cc31489d905ba) (w 0x111a08ac43d176e 0x196c31880190702 0x5c37b8227045e 0x45429286a70c16)) (q (w 0xf2c09080090ace 0x1a9441c81f500de 0x1494353860b059e 0x4560f989d905ba) (w 0x1fc0b38089012d 0x7dc11786c70032 0x454167823d0e0a 0x1494353860b05e6)))) (q (q (q (w 0x7cc0fa89d905ba 0x5c152811907fa 0xf2c0cd80a700de 0x22da037c51b0222) (w 0xfd4248873105ba 0x1a9c305865b081e 0x14943528839176e 0x46409080090223)) (q (w 0x66c03780a710de 0x1be037803d0796 0x14fc17f820101a5 0x862069c06f014e) (w 0x72208ac06f0232 0x34c0298115068e 0x524151405380de 0x22d2037c53f0a96))) (q (q (w 0x8b408881011826 0x1a7441a86a70b7e 0x66c037886f0a4a 0x146c1f880a70796) (w 0x1a34155406f80a6 0x1bc01e85250d46 0x50c50d405380a6 0xd52037c27d046e)) (q (w 0x5c03740d39822 0x76a029c0a700a6 0x23c2037c0c10762 0x141451e40a78412) (w 0x446511806c8183 0x101c20985531215 0xb8c16f82f0822b 0x2edc21e8629044e))))) (q (q (q (q (w 0x20d411686a70c16 0x1a9441c84330d3a 0x1b5c0a4c5250287 0x1f3c0a187248413) (w 0x7a10cc00b0a42 0x9f417f876d041e 0x50c36b422f846e 0xa94017815a8547)) (q (w 0x11441d681b90232 0x66c10482ab84aa 0x12449942098796 0x7dc393801d061a) (w 0x1a9447f860b0286 0x1a9c2d0869d106a 0x464152829b05ba 0xa8c29283cb0336))) (q (q (w 0x6e423c82090a4a 0x1261e5819b00a6 0x97c27e817f0071 0x1840cd8143021e) (w 0x1684351868d008a 0x9c1c285b10d4e 0x1142d08835045a 0x28fc52586a70d3a)) (q (w 0x115406683cb0a4a 0x6e412a849509ba 0xd201cc05308a2 0x11440c982c5000a) (w 0x6e412a889b180e 0x20d44038726800b 0xe7406685250d3a 0xf2c0cd81430b6a)))) (q (q (q (w 0x1a7441a8027045a 0x11429286a70b42 0xe40668a3f1496 0xa5201ac2190092) (w 0x9f40dc82ff058a 0xd40298039846e 0x14c00b8004806b 0x1c12024c0350f8e)) (q (w 0xb3c0b880910116 0xbb4363833b0682 0xff403e8ba107c2 0x4643a685170536) (w 0x14fc00b82a506fa 0x1a8c34686a51072 0x14c0dc80350a4a 0xd9c26e81b48117))) (q (q (w 0x97a0b8c9e11322 0xd3c27b839308b2 0x2adc1c183870c92 0xfd40b885ef083a) (w 0x22c372865b059e 0x1e5c3e080530372 0x1a9c2d087bd0f8e 0x20e447f869d101a)) (q (w 0x1494351868d0d4a 0x1261688049006a 0x1243dd803512c5 0x12a45bf4035806a) (w 0x15402d815a8093 0x114412a889b043a 0xd401c40558372 0x2db4547403580a6)))))) (q (q (q (q (q (w 0xa4a01cc1f305da 0xa6c14b857d0c3e 0xb74156857c80b7 0x22e126853f05e6) (w 0x56e026819b0291 0x2f94119862f00b9 0x13f45f3824109c2 0xb3439482c7049a)) (q (w 0x177c4fd804d0336 0x1a3434e88350d4e 0xd40ad85250d46 0xe601c805a82b7) (w 0xf2c0cd814904e5 0xdba02dc15b007a 0x56e29f84bf09a6 0xe20c9c3331801))) (q (q (w 0x182c04541b58a22 0x1494351868d0d4e 0x21941af408b806a 0xd412684fd09ba) (w 0x1a8c346860b00b6 0xa5a02dc5250d4e 0x8dc13f811910ca 0x1a9c305824d03e7)) (q (w 0x82602d80350a4a 0x7c417180eb0dad 0x15f426e84f90422 0x93417982dd056e) (w 0x1a8c34686a70c16 0x1a344f782090a4a 0x16c01a85250d46 0xcda01fc03f0a7e)))) (q (q (q (w 0x138439881f18866 0x1fac3d98bb709fa 0x1a344f7803f0de6 0x1a9435185bf1072) (w 0xd412685250d4e 0x10f40f8403f8412 0xe8c01f41f1976e 0x22c379805b0796)) (q (w 0xfe1a380350412 0x10cc1718183109d 0x1c943e581a9087a 0x1e6c13f809d052a) (w 0x20e45db82370f9e 0x27616e82b70d4a 0x27437381f10e49 0x1e6c3e6824d1112))) (q (q (w 0x1a9c2df86a51072 0xd400587cf0a3a 0x9fc04c81b0813b 0x8dc04e83a30dce) (w 0xd4005803f00b6 0x16e5d181c6807f 0x22e01f808b0f8d 0x47400f802d0265)) (q (w 0x16c4fa402d846e 0x1154016829d0352 0xb742bd80bf0b82 0x8dc0f982f30dca) (w 0xb4416a860b0bbe 0x149414486a702ae 0xfc12683cb0f82 0xfc0458723006a))))) (q (q (q (q (w 0xfc391803f1192 0x89401889ea805b 0x172c04d8a7f0452 0xbcc09b813105aa) (w 0x177c2df860b049a 0x1a3435288390d4e 0x18a2018c5250d46 0xd62198bb7087a)) (q (w 0x307201fc119071d 0x61445381cd044a 0xb7c01a85e880b7 0xb7405d812e806b) (w 0x1374080857d1496 0xdc419484f714ea 0x23fc353860b1322 0x194351868d0d4a))) (q (q (w 0xb41d085b700d6 0x19ec5c9408b8a42 0x291c26e87dc8133 0x152c16e81ed0afa) (w 0x179204ec3f50a7e 0x40420083e10696 0x7c5518990825f 0xebc0ab80f70bde)) (q (w 0x4c61e5819b0742 0x4ce5b9800917f6 0x1ba42d4844f0ad9 0x7c010831f00ea) (w 0xd24194833307c2 0x4cc528830706a2 0x1a9447f80090742 0x196c20183f50a4a)))) (q (q (q (w 0x10f436b413396e6 0x2e84375854b0266 0x1a3429f802d16e6 0x149435288390d46) (w 0x452099c017045e 0x1a8c16a82cb0d1a 0x1bac379851d0cb6 0x240168b730266)) (q (w 0x89c0d28126822b 0x194035809d025e 0x2c3422483f50b6e 0x16fc305802d0742) (w 0x1a8c34688ff0d4e 0x14943528839087a 0x8bc1e5819b0267 0x113404c4137802e))) (q (q (w 0xecc27082af0c96 0xb3c2f7841d147a 0x1ca422483f50116 0x223c01683af0e3e) (w 0x1a3435288390d36 0x66c09b85250d46 0x8bc29f854b0796 0x89a045c115002e)) (q (w 0x164c04cc249173e 0xdc405d84ff0726 0x4bc16785ef024e 0xf2c0cd843d05a2) (w 0x23fc35385bf0c16 0xfd458686a30d1a 0x19435288390892 0x4be29285b700d6))))))) (q (q (q (q (q (q (w 0xb41d083af04e6 0xad416b8124826f 0x8dc13e81870362 0x454045802d026e) (w 0x45608181468117 0x1a9c30582cd1496 0x41c03581258a4a 0x1a9c2df8a4b025a)) (q (w 0x9f413241378a4a 0xd120a3c01f046e 0x10f409584a90176 0x1a9441c8a4b0866) (w 0x149435385bf0252 0x5c0da82968253 0x6960d381de8307 0xd9418380e514a1))) (q (q (w 0xf8419483410692 0x17ba072c3a1003e 0x196c1fa81a782e2 0xebc0ab86d7087a) (w 0x241e5819b0372 0x1ba447f869d101a 0x1bcc3528839000a 0x22c29286a30d1a)) (q (w 0x6d600b802d16e6 0xa741a0826b06c9 0x7360dc801f07c2 0xb45b981b517f5) (w 0x2a400c41b585a2 0x204c55e84d714a2 0xf8443b834106ca 0xe8428d801f039a)))) (q (q (q (w 0x5b404580050a7e 0x1c9a054c017005a 0x4cc2248ab7034e 0x1a74406802d075e) (w 0x1a34352883911fe 0x641f985250d46 0x3dc52883070636 0xb3c00283cb0336)) (q (w 0x2a45ad808b0372 0x146c016816d036a 0x4cc37b4005802e 0xf2c0cd82cf000a) (w 0x4bc3984005836a 0xb41d083af000a 0x1840ef4005836a 0x186179812b047a))) (q (q (w 0x182054c0d90cb5 0x149435385bf0c16 0xa2c080801f0322 0xd7c1f082dd10ee) (w 0xb4400284ed0676 0x22c0dc83a1036a 0x51a002c017005a 0x1d341b0836501f6)) (q (w 0x140dc827d030e 0xc7a002c02d0116 0x2e442be406181ee 0x14fc1268b4d09ba) (w 0x1494351868d0de6 0xe34002802d16e6 0x1401685250742 0x1cc53d898e8117))))) (q (q (q (q (w 0x36629286a7049a 0x4be01683a10719 0x91417982e30135 0xb2c21e83550c52) (w 0x12a4353860b0866 0x26e29186a51072 0x141e5819b0dae 0x22c0168b730012)) (q (w 0x1409785228117 0x6e414d40058116 0xf243a681348117 0x4be15281190372) (w 0x2872009c01f0025 0xadc10682250bee 0x1adc5fa82f314fe 0x1f22099c98f049a))) (q (q (w 0xda09ac43f0286 0x4d43998723176e 0x20e4353860b000a 0x1a8c3468a230d4a) (w 0x1f0c3e441358a4a 0x4d600481348287 0x51e06e80e90cc9 0x5b627b8371006d)) (q (w 0x1edc3e481110e65 0x20e435385bf000a 0x1494351868d0d4a 0x8ec0c5825e8223) (w 0x9c03280a70726 0xe7c51f8a930b96 0x1a9c2d080cd176e 0x1a9441c869d106a)))) (q (q (q (w 0x2c3429286a30d1a 0x288c21f87230876 0x44429286a30d1a 0x299c12f4111826a) (w 0x2a4c11d85c50726 0x4d603280270876 0x6461528119027d 0x66c00281490e65)) (q (w 0x5bc39441498796 0x149421f86a30d1a 0xde20d3c1490222 0x17426e8067049a) (w 0x21c2188a93144a 0x114422a84790876 0x2d3431084e50be6 0x1a3422a869d106a))) (q (q (w 0x23fc35385df0d46 0x27ec16885250d4a 0x69c1e5819b0222 0x1bc1cd40878292) (w 0x6160c2801b04b6 0xcac0d3c43f0e4d 0x2034002851b0b06 0x21c0a485250d3a)) (q (w 0x6143f041b58222 0x1a744fd81b505a2 0x44429286a511fe 0x21c0a483cb0336) (w 0x1034202829e810f 0x1bc20a4c2e305be 0xe20c2c11915da 0x5c29f829b0372)))))) (q (q (q (q (q (w 0x5541ad83948073 0x57c04f809701ba 0x59c044807f02c6 0x7d411e82510d9e) (w 0x1954344884a8113 0x96441581a4812f 0x3a40a383d1036e 0x1f40ec814502ce)) (q (w 0x78c08981190642 0x27e3fe86f507ce 0xd940db8891159d 0x46403e814501d2) (w 0x13fa06ec3e70226 0x22fc3468351022e 0x20d43028607003a 0x25c179830d0be2))) (q (q (w 0x2b8437880890fbe 0x14fc0c283fd15da 0x1bc200ec0170012 0x72044c2a7054a) (w 0x2240c2803905ba 0x101421e80d2803b 0x6e40e84039881a 0x1fa445f868d023e)) (q (w 0xbcc26386050c0e 0x1f7c18680390eca 0x100c1fe820515c2 0xb1c29f840d080a) (w 0x259a04bc0170f5e 0xfc404b81010072 0xb1c09083af0f5e 0x25e2018aed019a)))) (q (q (q (w 0x18242dc883900d9 0xe4179406d8c0a 0xa9c3d7803980da 0x1cba036c2c7012e) (w 0xa9c397409795da 0xb8c166803481d3 0x304c2fa85bf0cbe 0x1b40b28035819a)) (q (w 0x76201801d012e 0x1ccc01cc2c70071 0x9a40f3406d8f6e 0xf0c14b829b040a) (w 0x8439980350202 0x1b416e83d10026 0x1ff43db82a7013e 0xf2c0cd8017003a))) (q (q (w 0xff410283c2803b 0xf4400981010042 0x5c01c82dd006a 0x4c06e86f28027) (w 0x1ffc3d982a70e62 0x66c207801d0ff6 0x2abc3b240138796 0x76163843b01a6)) (q (w 0x81425c4021851e 0xa6c13481b30406 0xd600b82dd052e 0x304c2de8609006d) (w 0xa3c01080350202 0xf2c0cd872f001e 0x1034202801c8043 0xe608c86d6803b))))) (q (q (q (q (w 0x241e5819b0039 0x66c2068035001e 0x1cbc01c80090796 0x4c20684050042) (w 0x76009843f01d2 0x860fb8b531681 0x20d42dc80270259 0x180c30284010be2)) (q (w 0x1794069822712ce 0x9e06682c70c52 0x20d42dc81350259 0xdc30186050be2) (w 0xd6066819b081a 0x152c2f7843d0e5d 0x743d787ef02ae 0xc7c4018a7480db))) (q (q (w 0x2644098832914a2 0x25e00b83530806 0x23fc348815b1001 0x14fc3d7854b012e) (w 0xa442be4097802e 0x1d7419484dd14ea 0x114c226859d101e 0x1fa429f83a10fbe)) (q (w 0x1a3441c817081a7 0x181c304880d117e 0x278206ec6030c0a 0x1de419e88ff0d22) (w 0xb3430c82c70486 0x3a61a9822705e6 0x34048808502d5 0x1b8426c8033042a)))) (q (q (q (w 0x13bc07b8b1714a2 0x15f40e684ed0716 0x6e406e80e905ba 0x25c3ef80d308f2) (w 0xe843f784030796 0xdac1b683710a7e 0x1f1459d87fd00da 0x3650383f5003a)) (q (w 0x23a4019caed0f91 0x74006840300db 0x7400b874e803b 0x2f64006c403001a) (w 0x21621f86f6803b 0x104415881af0286 0x24401a86d48123 0x50c1e584110e02))) (q (q (w 0x7435d840315da 0x100c00e874f001a 0x2dcc378400d802e 0x3b4050401d8f8a) (w 0xd61d083cb0de2 0x1d3a048c00d174d 0x14ba04bc0170806 0x10fc00940a1838a)) (q (w 0xb4404b87c702ee 0xb44398800d0122 0x87c37a400d801a 0x24653d865e8027) (w 0x17bc1b683711311 0x34219843d049a 0xebc16887af0fde 0xce204bc2cf0e5e)))))))) (q (q (q (q (q (q (w 0x33431c85bb0d1a 0xb443fd80970f8a 0xd7204bc00d0806 0x18a401380d385c6) (w 0x2cec5ec4027887a 0x1bc416887c50ff6 0x19c53d4097812e 0x18bc03780070c4e)) (q (w 0x1ebc3f7872f087a 0x1e0068097049a 0x181c34682cd0fe1 0x85c1794067849a) (w 0x1fbc21e862f00ce 0x93420684050f5e 0x34003872f0036 0x6aa003c09705a2))) (q (q (w 0xb341638563098e 0x13845a6401b849a 0x19e30380670d1a 0x3c21f8aed0fd9) (w 0xf4a037c4030e52 0x1ca204bc3e70552 0x1bc3f540dd887e 0x1be003800f05a2)) (q (w 0x1f1c05b8a9700d9 0xb4420180b7152e 0xacc379406d800e 0x1f1c54b80ed01d3) (w 0x2bb4159801281ef 0x4e0ab8033152e 0x2cec21f82b30dad 0x23a420180f70026)))) (q (q (q (w 0x4e20180f70026 0x10fc5fb40338e7e 0xcc2018aed095a 0xb44006806d0026) (w 0x1ea009c06f000e 0x59c03b8141128e 0x2dc08980810da2 0xec4137840307ce)) (q (w 0x1b608c80968067 0x1ee369807782ce 0x100c57686f50102 0xce01983b1019a) (w 0x334004840d04f1 0xf2c0cd808189be 0x20423040338066 0xcc0bb870d15da))) (q (q (w 0xce20883af0806 0xf2c0cd80270e61 0xb8c17840818f66 0xb3416384c70042) (w 0x1b439881670da2 0x10143d980810de6 0x861e5819b081a 0x2bb43db80270e65)) (q (w 0x6a013c3cb0336 0x9c00486f50a7e 0x464319801a804f 0x9c090800907ce) (w 0x103420284030042 0x145c567401b8066 0x3a4010c3e70296 0x6c01987ff0fc2))))) (q (q (q (q (w 0x1b657687b6804f 0x522040c2b31841 0x1ccc03382f3059a 0xf2c154819b035e) (w 0x204126840d080a 0x100c00d802700da 0x137c13c401b8066 0x10fc36b4027881a)) (q (w 0xf2c0cd802680cf 0xacc004401b8036 0x1c5200dc0330036 0x1c043868aed004e) (w 0xebc208801b02ee 0xb4400684030026 0xf5a003c06f000e 0x54118400d838a))) (q (q (w 0x2241e64013801e 0x22408c868f0242 0x20e40f840158242 0x1ac08a872e8037) (w 0x30a4166812d008a 0x112432f860b0b7e 0x9e00387ef0f5e 0x19409581070e5d)) (q (w 0x89c069872e8067 0x32405d80330b26 0x197c30585bf004e 0x1c3f787af0892) (w 0x5c10140278de2 0x11600b83028067 0x7a2036c0170639 0x5c1ea406f802e)))) (q (q (q (w 0x25e00b83f88103 0xff2069c017083d 0x10c5634017802e 0x10f4021c7ef016e) (w 0x2f640038655106a 0x1fc09f83e50f8a 0x3041da40e9804e 0x3a2021c0b70086)) (q (w 0x3a60138bd902ce 0x1c41d82dd0305 0x1b3c0138119054a 0x112408c82a501d2) (w 0x28543978027000e 0x9c090801c81d3 0x4ec0218144803b 0xa9400a8835111e))) (q (q (w 0x112432a86530232 0x9c00380e9003a 0x2e7a00ac7e917b2 0xbcc0c982cd00ba) (w 0x195c3058835117e 0x1124270865f0caa 0x93400e872f15b6 0x1fbc3d78007002a)) (q (w 0x29ec0a740158fd2 0x197c32a8333065a 0x1c412584491256 0x10e20587de803b) (w 0x10a017c079005d 0xd040dd887b061a 0xf943e280b7158e 0x9c0b38c0e8087)))))) (q (q (q (q (w 0x22a038c00717b2 0x9c09e807105ba 0x10c0c84071802a 0x1c40138bd9002a) (w 0x9c00a802f000e 0xed41cb83dc8087 0x512038c0b7158e 0x20d403882a5005e)) (q (w 0x9c00384490caa 0xd2017c01517b2 0x1f141d08b2106f6 0x545ec80270242) (w 0x9c08c8043005e 0xd4c02d84ce804f 0x164419e85cd0cf2 0xb8c16882cd0bc2))) (q (q (w 0x182c2ef82f305be 0x112456d88f30cbe 0x1cbc017c24d087e 0x5423c87ef000e) (w 0x66c01b4015804e 0x1124184865f0c16 0x23a2013c28f10f6 0x9a01ac01507c6)) (q (w 0xf2c0338027819a 0x540038035001e 0xed40608220806b 0x16fc41a888f0612) (w 0x197c32a865310f6 0x1fdc3e48449019a 0x1c01a86f50fda 0xd600a83e3001e)))) (q (q (w 0x182c16681150e45 0x253432f806500d6 0x1f043cb84491852 0x17240c589028087) (w 0xed40bd80a70a12 0x1942d088350d1a 0xc3c32f86550cb2 0x11244a682f7061a)) (w 0x10e021805b90f6 0x1c600a83e3000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15385413288531457646644),(2,17114521721),(3,118205553811509),(4,548888),(5,8120885333),(6,136904567357480),(7,2040039),(8,15504023604),(9,1121514517064474665),(10,136353871233077),(11,1148519071593185320),(12,14631420108),(13,1062237182425321885787064885273),(14,32040334663444755816718353),(15,14429642884),(16,1148554809546825881),(19,69517920515214350194483225),(22,17114497145),(23,3911169161369508716575),(24,309521583738490004338695807001),(25,12483674284),(26,9371923388771293134901),(27,11806488222606006173749),(28,118207633670168),(29,139649050722388),(30,16913186869),(31,118210251923508),(32,117658012811350),(33,7821833847558310666260),(34,9335183005970116821044),(35,5192928284428608773088873471992021),(36,14611406642173390282818),(37,139102583947294),(38,16979255381),(39,32039153918680209994088487),(40,881516073454714732478745575476),(41,1148544363044741160),(42,9408879935014238093352),(43,66527366266927),(44,118761685573767),(45,3394583744670626684948),(46,8052958443916356020440079561826310),(47,1135024764311224373),(48,8449599695888791609477),(49,1771072099553237975047),(51,10201587736),(54,109411675840564),(55,1148536114023440436),(56,65592158354506422862159892),(59,1121514515252584593),(61,76775976992437901766672400),(62,84122438541352),(63,84122371432488),(64,1121514519010713749),(65,140754200363060),(66,10470023196),(67,968390476238069813),(68,101712878960664),(70,986407079945412756),(71,7261944502623939001515501605789716),(72,13023640033210224779272),(73,16912146485),(74,12349243444),(75,65289927318509558187573380),(76,122116119043594083042205727),(77,4612231012260845527071),(78,33617660110068614650814195261028244817741300678660),(79,5152264409160797548632422589202456),(80,1153058409173942312),(82,68726255427661),(84,307045703659905739588696031260),(85,125354795573348),(86,138553766740021),(87,56631023493188),(88,14295441460),(89,1139528367697231896),(90,7748474770410060284051),(95,1026867997530464281),(97,126037305659649701041438772),(99,9150287705672744869909),(103,972895731306536985),(105,9408960964618594189352),(107,85772108537880),(108,66524010586137),(110,15436079206),(111,84122639949876),(112,139104932773974),(113,86321663098932),(114,99140440595071775955722372),(115,117107988783156),(117,68173210828825),(119,84122639835188),(120,57732997090140868472807432),(121,117108257234996),(122,86321663090740),(124,117108525670452),(125,117107988668468),(126,544961945942655001),(127,463926292795531286),(134,139102516093015),(136,968390476237807656),(137,136903627317395),(146,2454434025279412140054424301125636),(148,309521583738395421598286028822),(151,69823436044575709332709416),(153,6491103970245708531132136725561350),(155,36573917050352873504972820),(156,216195324652494868),(161,1144030864054665309),(166,1139547059529613432),(168,1860056472005099558),(169,13208841652501574639699),(174,881516070577031669127582490628),(176,3514589),(180,1031441972680376372),(182,911220587665577501621326725173),(183,202318663180329),(184,7464808253849360137390817656152141),(185,959348643239198744),(186,136901949448244),(187,138552693456989),(188,544974042382540825),(190,309517654545131344502293037076),(192,136901949571124),(195,118206560108584),(196,1139536064412590180),(198,10773348927599370608644),(199,95118829191208),(201,180326819504135),(202,90718635196456),(203,125905154768936),(204,9372085517806377836631),(205,876630),(206,118209245290548),(207,125905155432500),(208,2150183033198864486649485104529412),(209,1026915284114505769),(211,15301861476),(214,233652999233544),(216,101167016345652),(217,11745419304),(219,11208286248),(220,15503515688),(222,860271100101074968),(223,139648177528856),(224,1035923583015108649),(225,128108541542441),(226,136904835899432),(228,14363033684),(231,1819630179841818677),(233,136903627808918),(234,68177841971287),(235,9335174015816043831444),(237,15090913870360015446034),(238,881501563282706316697627066372),(240,140754468692181),(241,1121522215726293032),(242,1720444885033345071),(245,84122774044758),(247,180325611839558),(252,140754200223897),(253,990878239953133701),(254,138001058529332),(255,126458535805143),(256,15368355880),(259,1144053407936053374),(261,68726389776469),(263,101167016222772),(265,140204713123932),(269,117108995465268),(273,119996218070699937080950789),(275,1819630178432172085),(277,311992929754936902669436469278),(281,1783483730447679532),(282,86321931657268),(283,1466420),(284,12013690932),(287,175930383654953),(291,140204713123892),(295,37480722248663321169739820),(297,959348643239854132),(298,128108608659496),(299,101167016476724),(302,828760198978109492),(304,1144030862041358423),(305,104465953898548),(307,16711622708),(310,97867541938228),(312,136903559790678),(314,10268893316),(315,138546787024920),(317,101166076821556),(318,12415565864),(319,12416393268),(320,12349374516),(321,16711450676),(322,1139537163924217958),(323,101165606936628),(324,116558702551124),(326,1121514519010517044),(336,101166815035444),(338,12416393256),(339,16711622696),(341,1040457422433624104),(344,136901614051368),(345,56627600498708),(348,9371990951566763212966),(349,828718959774998553),(351,1031422182813761588),(352,136904768659609),(353,136904768684185),(354,17114325164),(356,125906430828596),(361,968358592548855860),(365,1121513416210751540),(368,1819524075560099884),(370,119998505633616957727252489),(372,1139537709519003701),(373,136903425425432),(378,1148557009912258713),(380,1153060607123234868),(381,32039670540121858879045636),(382,136903425990740),(383,11610259496),(384,125904350126132),(389,10537345076),(392,91269733990452),(394,1139537163924963430),(395,1878068120661958733),(396,8449581680390233628820),(400,136904768675993),(401,1711437685778587740),(402,828752501926993972),(408,101165607051316),(410,262474421489161483201370275844),(412,1657463767738056745),(415,1144050659022061655),(417,828760198239723604),(422,140754200231988),(426,15053020595190753755202),(427,117110337593396),(428,8449568153646620778548),(432,101166211055668),(433,1148519071593185332),(434,9798992004),(436,136904768684084),(441,1117018609723162676),(442,50580286545942),(443,8597155632980245651604),(454,1697975271111860249),(456,8322211925),(467,8117535783463834329221),(469,572025879065509936),(473,202317388111951),(475,117658213859381),(477,210015244632123),(479,1144032512986611838),(480,5608368711287790272536),(492,124829560837025389836492903),(500,828746453001601064),(509,1535796199323115588),(511,18859155504),(516,1031425479670136872),(522,127008962560040),(524,84121028821044),(553,15436906723),(560,9371648620261259255829),(565,1771072098453726347272),(583,139654889193525),(596,23623344205),(606,1860056472005165118),(613,26391030702085),(664,193531161321721),(711,1787965337157812228),(713,1823994134176776196),(714,1842008532686258180),(717,55531042127901),(723,3318025),(726,3252501),(729,3252503),(731,1697975271111729160),(734,3514649),(735,3547417),(738,3252517),(739,1261055726500126740),(743,3252519),(751,3547433),(754,14610298737421724516418),(756,1819512527466643500),(763,2150190453584585897409895756611588),(766,702609372504858647),(773,3547457),(780,3318087),(795,2941269),(813,991324),(814,972894630654484501),(827,841837009667694601015505616902),(838,3481969),(844,684627416702812184),(855,3416445),(870,89471357796387604540751878),(892,1126026365982359730),(918,1261055727171215367),(927,16912711733),(929,4686036011203483131927),(934,118209849376915),(937,1116976830361927800),(942,1148557008368713906),(946,7382482992),(947,186922681647181),(956,12102532341912853659716),(978,1144039658134085701),(981,38484584873992),(1030,3416421),(1031,495455339417452612),(1032,3383639),(1038,196821105041475),(1040,1022615853111144877463259627542),(1041,3383679),(1045,17047216301),(1050,3416405),(1051,2793564),(1052,3514721),(1055,544964693916327958),(1059,233654610337840),(1074,21476401200),(1075,9335025395928627650708),(1079,138552692867125),(1085,50583239688212),(1087,139654889914492),(1090,3449209),(1095,3383655),(1102,1261055727171264537),(1103,486445391383175204),(1104,136901613223960),(1109,7969822186296669437973),(1113,175930383663135),(1114,138548666081304),(1118,15385071001765033975876),(1119,3449161),(1121,46733807820820),(1137,140754200207513),(1140,14228119636),(1145,7248511024),(1147,1044962119492427926),(1151,3514697),(1158,1531279404817883218),(1161,69827377799260),(1163,16912449623),(1164,1153061709319880894),(1174,222108462727197),(1178,55531511914566),(1180,1117010915222388856),(1181,9371648620261259378708),(1190,50579212763144),(1194,3394583760612538630164),(1202,117658214178902),(1204,954810955395702807),(1206,16913186940),(1209,137454121820307),(1223,66523205148692),(1224,180326148710470),(1239,140204511314031),(1241,1612345298226176038),(1244,954848893111279751),(1245,2080982),(1247,69827108929567),(1248,138553901416550),(1250,1135032458745126981),(1253,46733807820825),(1259,1153058408234655928),(1261,954832948111769648),(1270,954832948111769641),(1271,24696938537),(1277,8120721449),(1283,16644038776),(1284,207993875794555023565875363844),(1297,3014763),(1303,1148557009912266936),(1312,66522131382280),(1317,66522131382292),(1322,207993875794555024665588318212),(1324,1333088032240345093),(1330,175925082054687),(1335,977398225181523992),(1339,37385073246216),(1352,1824027675187576898),(1353,1783495278541242434),(1359,16643981399),(1364,1121515609998917656),(1370,14362337366),(1373,118761685925959),(1380,572025879401390172),(1382,28522168368),(1383,118761685926041),(1389,7382728752),(1398,140204713124060),(1402,15301640279),(1410,8120721416),(1411,1531270607113789465),(1414,991299),(1423,28522151984),(1428,23622950941),(1436,9335025395928627650713),(1444,981897982155882520),(1454,6789203551126372425748),(1465,14430150809),(1471,1783483732394082370),(1474,1603336999258464292),(1478,136345281011742),(1484,81921736646678),(1487,1783483730783207455),(1488,1657518193899421713),(1497,9224389969681868800149),(1513,963883583310864535),(1514,2515281262251981731506388558430261),(1519,17046683735),(1523,1333122117772058631),(1525,37782842978067640652152878),(1530,1333091880732491801),(1554,139648446423068),(1555,3539036),(1556,50579212779540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752305 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c4066821310dd 0xd400a83e3000e 0x1ba404480a080e3 0x15fc43d830d00f3) (w 0x22645a8015000e 0x57400a857f00f1 0x112432a8835101a 0x3c37586ed000e)) (q (w 0x22406a88b5002a 0x541e580711552 0xfec1dc4071806a 0x9340484079861a) (w 0x1cc3df84490566 0x224066894c8113 0x22e007808980e6 0x137430588651231))) (q (q (w 0x9342248adb0cbe 0x22445a40918afe 0x1c400783e30122 0xd600a8007006a) (w 0x1fb43f589130fb1 0x2044334071801e 0x3c167870b0742 0x1c40e2852c8103)) (q (w 0x9c3df80810b02 0x1c600783cb0fda 0xe84614810107b5 0xa9c08083d88103) (w 0x1f2422486531852 0x20600a80070102 0x2160eb80850e29 0x31404288e90f91)))) (q (q (q (w 0xd40388081016e 0x16a038c007002a 0x16e0038071019a 0x9c43782a713ad) (w 0x160400783cb091e 0x9e00a800700b6 0x9c02dc0670de9 0x13e1dd804e804f)) (q (w 0x9c00a80070425 0x1c655d8348804f 0x206614810103a5 0x2dc1e2830700e1) (w 0x112432b88bf0102 0x33443740718742 0x5400380710086 0x22d2021c027006a))) (q (q (w 0x11a013c043004e 0x22a021c1ff0afe 0x10c37a4047819e 0x19a021c00f00ce) (w 0x24437a4071808e 0x11c45a804700e2 0xd400a8007004e 0xd62608ac8804f)) (q (w 0x1f62023cb73004d 0xc3441a888f011e 0x112443d86550ca6 0x46417e8145016e) (w 0xac40f183e7001e 0x24ea038c11300fa 0x1f24186809f08c2 0x48400380710fc6))))) (q (q (q (q (w 0x5401382b103c6 0xf9c5674047808e 0x22ac43d40718742 0x2b417e830d0232) (w 0x28bc089807d03c6 0x11c03882b107ce 0x11e0138015000e 0x3c017c02f0e51)) (q (w 0x2a4a03ec3cb0336 0x64c21d876700ba 0x20d444788bf02a6 0x5bc34486870d16) (w 0x17403d871480bb 0xbf4167807d003a 0xf9c1e58b730336 0x9c02381210012))) (q (q (w 0xba02ec007002a 0x1dc389402f8fca 0x7416782d10da2 0xbc17e83cb0336) (w 0x7600782f500e2 0x3c01081c30585 0x7402e402f87ce 0x11c00a8027000e)) (q (w 0x5654f87d2800f 0x95424a401d800e 0x13ea013c4510372 0x11e29a854f135e) (w 0x1c07082cf1849 0xb6443f405d803a 0x1c02e805f184a 0x2084329853080bb)))) (q (q (q (w 0x17e197853f0afe 0x3c38586d50bfa 0xb3c00e800701c2 0x238c17e407180ba) (w 0x13402e857f00e2 0x1cfc00e800701c2 0x4142c78b7e809b 0x1b9a02ecb290216)) (q (w 0x3843ea40718082 0x2bb400389ba80ef 0x13600e804d0852 0x1c03dc91700ed) (w 0x81a026c01d009a 0x3c18a843700be 0x7403b83910f8e 0xe440268969000e))) (q (q (w 0x17e003801d00ee 0x1f1c02f82fd0165 0x7403b8391009a 0x1de2003c2d1000e) (w 0xdc21d861906da 0x196c21b81cf003b 0x23fc353860b161a 0x288c00385210d4a)) (q (w 0x1c29086a30d1a 0x641c080a8806f 0xe9c3f181e102e2 0x4441d780e500c2) (w 0x1fdc3ff82e90fae 0x1a7440681b90f6e 0x1a34352883911fe 0x1c5420185250d46)))))) (q (q (q (q (q (w 0x196c16782d1000e 0x146c01b87ed0b06 0x1941a74019800e 0x5b432d40378666) (w 0x1a34353860b09be 0x2074003851d0d46 0x1a34511869b111e 0x136003851d0d46)) (q (w 0x13fa02fc1990fad 0xdc42c9858f0132 0x10f409280a90176 0x16dc1d7806b0e66) (w 0x1a9c30581110742 0x1edc351868d1446 0x1ffc02f80070cb6 0xdc16782d1000e))) (q (q (w 0x147435288ff009a 0x7200cc0070032 0x760e78449086e 0x148a00cc01900b5) (w 0x21c3e4404d871a 0x36400c405f800e 0x23fc00e4061800e 0x27ec37686a70c16)) (q (w 0x1c29186a51072 0x5bc03080190dea 0x148c351868d0dea 0x6603080070032) (w 0xdb43bc81db0c35 0x4dc21e80bb0152 0x43432d82cf0e4a 0x23fc58683af000a)))) (q (q (q (w 0x1a8c3468a230d4a 0x76003802d0a3a 0x20fc096806b00b9 0x1a9c2df8b0d018a) (w 0x1c28e86a51072 0xca420a87e080bb 0x174054899102e2 0x20345868449086a)) (q (w 0x1a9441c88ff0d3a 0x1c28e86a30d1a 0x743f587d50372 0x64002802d075e) (w 0x1474351868d1446 0x1faa00ec2d1000e 0x4343834061850a 0x197422440658e26))) (q (q (w 0xb41a88307131e 0x146c00c800507de 0x1a9441c88ff00e6 0x76003801d0a46) (w 0x10d402e89910151 0x112458688ff065e 0x1c28e86a51072 0x164c04e822680bb)) (q (w 0x4dc21e80c90176 0x112402e87d50e4a 0x64002802d075e 0x20e435385bf0c16) (w 0x2c34351868d1446 0x147435288ff006e 0x165202ec007003a 0x40c1aa85e50446))))) (q (q (q (q (w 0x101c2548129087a 0xeca035c0070892 0x101c035822b0aa6 0x1a9c2df84a90892) (w 0x1a8c3468a231072 0x147435288ff006e 0x12201bc79b000e 0x2044586834f05ca)) (q (w 0x1a9441c88ff0d36 0xdc19780070a3a 0x64002856700ba 0x1474351868d1446) (w 0xf0200ec007003a 0x1b9c01683af05a2 0x6400e8007000a 0x760d982948033))) (q (q (w 0xf0201bc123069d 0x21c3eb40498016 0x176003802d0f92 0x1ae3ff80050fa9) (w 0x1f639280050e65 0x2063cd80050f6d 0x16a042cb291521 0x143e54089800a)) (q (w 0x10fc025408b8fc6 0x2460ea87ce811f 0x1c1a04cc02d040d 0x1f2204ec715000a) (w 0x2f4c47b409f805a 0x9c20a82b909e2 0x152013c2a50372 0x9540134055854a)))) (q (q (q (w 0x4ba013c05508a2 0x2ad402ac3e50742 0x5c45ea40a18032 0x1c9421e84490866) (w 0x22c090800905a2 0x20341d781b90032 0x1a9441c88ff0d3a 0x1c29286a30d1a)) (q (w 0x66c00c80a100aa 0x64155802680ab 0x434049402780aa 0x1f5a013c007004e) (w 0x1c013802d17be 0x154047803c80ab 0x1c0138111004e 0x1c0868916804f))) (q (q (w 0x7aa02ac2d1007b 0x10a40b3813f03f6 0x1b2403f83b701da 0x20e400c82a51742) (w 0x147c351868d0d4a 0xb443ea853f000e 0x15455a80550fae 0x154029826080ab)) (q (w 0x12a03fc007004e 0xb444b6807f088a 0x23c3eb407f80aa 0x1544b6807f00a6) (w 0x9e003802705a2 0x640038b730221 0x6cc1774027804e 0xea43a680b5052e))))))) (q (q (q (q (q (q (w 0xb3c04e405384d6 0x1fe5b9801880ab 0x1fc043c08711d1 0x26c035407f800e) (w 0x48400483a11672 0x1f40cd8019004e 0x1402f80070796 0x1c1e58055000e)) (q (w 0x21c02e405580fe 0x1541e5801907ca 0x146c19c4019800e 0x1494351868d0852) (w 0x6400380270faa 0x1c00c87bb00ca 0x26fc04c4055859e 0xebc0138007049a))) (q (q (w 0x12c00c87d500aa 0x643ea8055075e 0xb4401e801985a2 0xb44ed87c8807b) (w 0x1c00c800b007a 0x2c4003c027049a 0x1bcc21f80ea8033 0x245c003806b0032)) (q (w 0xf60038200804f 0x263c19780370255 0x23fc35385bf00e6 0x94a01bc5250d4a) (w 0x9f40c3840906b2 0x222025c007046e 0xe8402640558032 0x3f2026c03d00aa)))) (q (q (q (w 0x1c07c826d02fe 0x177c5f3813280ab 0x263c35380b90c16 0x1c1c126879b0a4a) (w 0x4411b806100aa 0x1343738091049a 0x9c0868019007a 0x33c3794027800e)) (q (w 0x1fec1f1800d0032 0x4c04b404d804e 0x8dc133828d00ab 0x1bc4537804280bb) (w 0x1341e580270032 0x137c0ac8ada8087 0x1c441b9824d0566 0x1c2b3858305f2))) (q (q (w 0xf1c0b085dc80bf 0x9340bf846517ea 0x2dc11b875d04da 0x1c1d087e90566) (w 0x13402f87fd0022 0x1c021804b004e 0x10c1f1805c8087 0x54021c0070096)) (q (w 0x10c03d4015804e 0x10dc03b4027802a 0x1cca025c043002a 0x9c0258439048e) (w 0x1c00a804300ee 0x8e4073825c802b 0x5a43734027800e 0x9fc02d4043800e))))) (q (q (q (q (w 0x12e0038043000a 0x98c08d811d0d31 0x12c1ac8019037a 0x1c0218015046e) (w 0x1c1d784188097 0x10bc5f5404d802a 0x2d241c084a900ae 0x20e407c8319011a)) (q (w 0x1bb400a85210d4a 0x2402686eb065e 0xfbc06b80070022 0x5402583cb009a) (w 0xd940db8b5c8097 0x8dc1ac8197004e 0x1c13e8409016e 0x1b3423e8742804f))) (q (q (w 0xa452c810f02f2 0x173c06d80010056 0x8cc05185ad0b66 0xb5411f82cb1482) (w 0x177c305819b131e 0x1c03985250d4e 0x55c00a83af0003 0x26c03e4029804e)) (q (w 0xa400a89fb0336 0x272014c04b004e 0xebc01482d70002 0x60258027002a) (w 0x16fc44e80370e51 0x44000851f0d4e 0x6003804b004e 0x1c00080b10de1)))) (q (q (q (w 0x1c0838a54804f 0x101c19681a08053 0xdd43d58a770826 0x132c16b872f0052) (w 0xebc22a824d0566 0x1cc3d787ef002a 0x9c00887e9007a 0x32000c0070002)) (q (w 0xebc554807100aa 0x99c11b83590a36 0xd92006c0070002 0xddc16283a502ea) (w 0xd6416d80f90592 0x41b48267046e 0x8dc02a4027800e 0x9c4b2800704ce))) (q (q (w 0x542a5834d0b02 0x99c11b8359007a 0x1f32013c0070002 0x3c01383e30576) (w 0x3401e800104ce 0x3e404a400d800e 0xb5c37b800704ce 0x400680150872)) (q (w 0x8dc1f180548003 0x24b2006c00704ce 0x6a00ac085047e 0xe4403b401b8b7a) (w 0xa60038256804f 0x6c2015c00704b9 0x1c1364037800e 0x136003827a8097)))))) (q (q (q (q (q (w 0x39a02ac00701bd 0x1c0774057800e 0x17600380fa80b7 0x63202fc007046d) (w 0x1c0cf4061800e 0x1ae003828080cb 0x602038c0070505 0x1c450407b800e)) (q (w 0x1fe003828680fb 0xa82041c0070105 0x1c0284085800e 0x21e00381fc80a3) (w 0x2fa044c0071411 0x1c0ba408b800e 0x23e003820e811b 0xb4a048c0070591))) (q (q (w 0x1c16d4093800e 0x28600383008137 0xc2a022c0070089 0x1c18840a3800e) (w 0x2560038094814f 0xcc2054c0070649 0x1c12340ad800e 0x2ce00383568163)) (q (w 0x5ca05ac00703b9 0x1c00840b9800e 0x2ee00383608023 0x86a036c00700d9) (w 0x1c1b440bf800e 0x31600382768183 0x9fa061c0070185 0x1c13340c9800e)))) (q (q (q (w 0x33e0038234819b 0x38a06ac00701e5 0x1c00140d9800e 0x36e00380f48007) (w 0x65206fc00701d5 0x1c1b140e3800e 0x1be003806e81cb 0x63a073c00704f9)) (q (w 0x1c0ce40e9800e 0x3b600383e881d7 0xbfa077c0070831 0x1c06940f3800e) (w 0x3d6003818681a7 0xafa07bc0070519 0x1c01840f9800e 0x1e003803e8063))) (q (q (w 0xfe4b680270299 0x1f1207dc2710fa5 0xb43eb409f813e 0xb437a40fd8fa6) (w 0x13c0a841038de2 0x13e41184df097a 0xf41268acd0d45 0x27b404f410789be)) (q (w 0x42e000803d0f8a 0xbac04a80b70565 0x43df810b019a 0x1ca2085c03d0022) (w 0x444df851f020e 0x41e503803d049a 0x2040cd801b0e65 0x4016803d0796))))) (q (q (q (q (w 0xbcc16e80070206 0x147c35386a50c16 0xf4126810b0002 0x2440374081820e) (w 0x1044613406f8192 0x36c09387110b7e 0x7c032804b016e 0x1bc4085805f0202)) (q (w 0x20408387fd00de 0x1842e28b9e80cb 0x72c0e38069041a 0xb74032829d0352) (w 0x6c30485dd05e6 0xf2c0cd805f08aa 0xf43d7824d0216 0x41c3fe806f0de2))) (q (q (w 0x6e040872f0102 0x18602f80b701f1 0x9d41f3806d07bd 0x33404a86f50142) (w 0x19621f801b0162 0x6c2c081f9037d 0x64c33b406980ca 0x195432b8835117e)) (q (w 0x2b6c479844909c2 0x1a401086eb081e 0x42c0048065018a 0x2dc008803d049a) (w 0x8600d80cd012a 0x6a409683ff0529 0x17c010813900e6 0x25405b803d049a)))) (q (q (q (w 0x162010c01b019a 0x2140e086d707ce 0x4401e80390176 0x166010801b019a) (w 0x8402c82b30e51 0x25405b803d0022 0x1c200dc01b019a 0x419f402182fe)) (q (w 0x6c21c804280b3 0x19622287ba8087 0x1a64b68099007d 0x14843f483ab007d) (w 0x1944598605110a 0x6c008800105ce 0x2c7a01fc03d049a 0x171c4aa85bb0aa6))) (q (q (w 0xc5a032c3990212 0x11041e78335008e 0x180c30388110d1a 0x11e1cc81090c02) (w 0x8cc2fb80630b1d 0x11c53282cb05aa 0x32c05e8061058a 0x1ebc3f487ef00ca)) (q (w 0x1a408480590016 0x93401f809f01fa 0x10c00d80110002 0x842354001807a) (w 0x17c078807a8023 0x40668073049a 0x4201fc043007a 0x10c039803f0202)))))))) (q (q (q (q (q (q (w 0x6000803d049a 0x46000801b0e49 0x4408580011719 0x2dc41b83b48003) (w 0x40668095081e 0x42c00883910732 0x4600c80668003 0x6e059808f06c9)) (q (w 0xf602b805d06c9 0xae02e80e30055 0x3d401580b306c9 0x4201fc05f01ce) (w 0x23a4000803f0116 0x3a40194011956a 0x154049804d057a 0x3ac019c0ed06ca))) (q (q (w 0x3d40338043800e 0x28c36b404781ce 0x20ac0d14055887e 0x25402d806b00af) (w 0x16600080c9000e 0x15402c80150da9 0x1a9c352860b1072 0x159c00480470a42)) (q (w 0x1c9c2078322802b 0x1a74357843f01be 0x66c00a80010a42 0x1fc1b240118022) (w 0x445034015815a 0x38c0264011956a 0x2cc1b2805d008f 0xc4c26188bc80ab)))) (q (q (q (w 0xa9c07a801480b3 0x18600081a680bb 0x18e21d843117d5 0x792032c2d70e01) (w 0xc3406180630d72 0x23a405280651382 0x66c153800f00c2 0x159c02e89ba80c3)) (q (w 0x27144e5871280c7 0x19600080c50f8e 0x18c15389d700c2 0x1c1c20b803480c3) (w 0x18403b80fb0f96 0x146c2b3858100c6 0x38201ac0010022 0xfe0088035007e))) (q (q (w 0xee4199802300e9 0x7bc2d38b0706a2 0x13dc12785e90612 0x208c45f868d0776) (w 0x194c32b8659106a 0x94412182490caa 0x1c242088adb0892 0x1ef43ec84df00ba)) (q (w 0x42a5800f0fb6 0x18603180108047 0xd445c280250169 0x90c027861d0cce) (w 0x2a442e482e10eca 0xc3440784c3098a 0x137c226800905d6 0x38401f80230336))))) (q (q (q (q (w 0x3c06e8011006a 0x272c37b40098022 0x8c21f8723061a 0xd401f800901c2) (w 0x10a004c0610022 0x3dc04b402381ea 0x702012c3e300be 0x2ec04a80851372)) (q (w 0x33c04a40358072 0x5443338b848073 0x5fc05d82dd0352 0x54014801f011a) (w 0x4c01286e500fe 0x1ba4375844d00be 0x44007807d0072 0x2404580010012))) (q (q (w 0x70c19040158002 0x40088009001e 0x9421f8034803f 0x54007801f0026) (w 0x22c008800900fa 0x1b9a009c0010012 0x2400980410116 0x2600080110a36)) (q (w 0x4607381b700a9 0x22009c0010155 0x1243784009886e 0x1f7c0c487e0802b) (w 0x6400a401f8002 0x407786e8802b 0xd602b8070804b 0x1d3402281b90df1)))) (q (q (q (w 0x23c1b283a90236 0x17c07380f501e6 0x14c1b240398002 0x17c046801a807f) (w 0x2e6401b401b819a 0x1bd2021c2990202 0x1600486e7000a 0xccc32a805905f5)) (q (w 0x24d4057844901a2 0xc34208859b1186 0xac0f580a6808b 0x46073805f0022) (w 0x4404f803900d1 0x4600480c5000a 0x441e5810d0131 0xda008c009018a))) (q (q (w 0x39c024c05f01aa 0x13c01180fc809f 0x8e00480e7000a 0x13e1b2808712e5) (w 0x6f414a81b70172 0x12402f80e70056 0x2c04f404981ce 0x114c00880230092)) (q (w 0x8e004800108f2 0x39c02f82ed0039 0xf601e804e803b 0xac01e81b70085) (w 0x39c02f847908a6 0xfa011c0010046 0x3d406c80e7077e 0x27406c80470012)))))) (q (q (q (q (q (w 0x3d401c87ff05ae 0x27c016800b0fae 0x8e00480e70046 0xa5416280e900d5) (w 0x17c015803d036e 0xcc003402b81ce 0x7407380f50de2 0x7600480230ffa)) (q (w 0x3a40718939002d 0x5e00487fd01ce 0x1f7a019c0d90099 0x7409080c700f2) (w 0x5c01987110836 0xe43fd80e701ea 0x1ff4015809f01fa 0x2423c84530046))) (q (q (w 0x18dc48640178002 0x2a4388841b1366 0x29c07281a901d2 0xe443ef80e70ea6) (w 0x114c015809f0732 0x400487fd08f2 0x5c07386f101da 0x3fc00b401d8046)) (q (w 0x1ff4015809f0fbe 0x24011847908a6 0x8c39781090002 0xb200bc017003a) (w 0x2422987ed0092 0x3b413a401d8002 0x6e414c8295037a 0x39c02f8011003a)))) (q (q (q (w 0x1fb4015802c8023 0x76000800908a6 0x292c07180b70099 0x40407387d7077e) (w 0x2dc02540238012 0x8c0058a4b0076 0x17c0dc82990202 0x5c008801d01ce)) (q (w 0x3a401440118012 0x6e414a8011058a 0x39c02f8017003a 0x1ff407982c48023) (w 0x17c3f481b9052a 0x39c035401d81ce 0x5c008801c8047 0x2b406940118012))) (q (q (w 0x5e00882a700e2 0xdc05b802102f9 0x76260839900be 0x86004803b0045) (w 0xac00b82890f8d 0x3c22980210162 0x9a010c0010022 0x114105871500ba)) (q (w 0x3c3fb87ed0fc6 0x400480210022 0x195400180128047 0x5c0bb80650892) (w 0x841d780230162 0x32001c011054e 0x22a006c00301ee 0x4617581c90796))))) (q (q (q (q (w 0x1f2401d80bf0de9 0x404540138012 0x27bc01840178006 0x5c29286a30d1a) (w 0x6400240218006 0x3540648036800b 0x5402f80050de2 0x1606280130162)) (q (w 0x132c0ac87af0111 0x4b4224851d020a 0x1964351872d0256 0x1cc12681ad0b76) (w 0xf2c00f80138006 0x10e406f4015802e 0x1400a800d00ee 0x1a8c4238024800b))) (q (q (w 0x36001824d0a3a 0x3437880c90685 0x35a006c00500be 0x130444f817f0136) (w 0x70c16086e90dd6 0xc002800d001e 0x4c3ef400d8002 0x82009c001002e)) (q (w 0x1cc0028013160a 0xda006c003001a 0x160400d856f1766 0x17c06680c10106) (w 0x3400784530386 0x400180050a96 0x14008809e800b 0x1600480010006)))) (q (q (q (w 0x50c028400d875e 0x20343d280c90146 0x1bd4292869d106a 0x1ff43f1800b002e) (w 0x4004800d000a 0x1c4405b88c28017 0x1bc406480a3012a 0xb43ef830d002e)) (q (w 0x3400080050016 0x34005802d153e 0x25402d80348017 0x22c37a82a9000e) (w 0x4001800b0796 0xbc00140078012 0x1ba410586ea8013 0xf2c007808b018a))) (q (q (w 0x1400180090162 0x1e003800b0002 0x1c28d8af50081 0x72004c0010016) (w 0x103c28d80410552 0x140058007004e 0xfb406040058012 0x3c0e18007000a)) (w 0x400680030016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h16 h27 h28 h30 h32 h36 h44 h47 h48 h52 h56 h58 h59 h64 h79 h91 h112 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u111 := (R u47 Z2382 47)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752305 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1073 85),(R Z2325 u111 111),Z3614⟩,⟨(R Z189 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z2616 u52 52) u59 59),Z3820⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z3947⟩,⟨Z894,Z1958,(R (R (R Z3314 u96 96) u112 112) u120 120),Z4036⟩⟩,⟨⟨Z35,(R u21 Z1130 21),Z2362,Z3654⟩,⟨Z406,(R u91 Z1423 91),Z2682,Z3861⟩,⟨Z565,(R Z1759 u100 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3968 u79 79)⟩,⟨Z930,(R u121 Z2093 121),Z3339,Z4088⟩⟩,⟨⟨Z87,(R u56 Z1189 56),(R u47 Z2395 47),Z3716⟩,⟨Z469,(R u85 Z1490 85),(R u56 Z2764 56),Z3898⟩,⟨Z613,Z1811,(R u121 Z3137 121),Z3991⟩,⟨Z985,(R Z2164 u122 122),Z3488,Z4118⟩⟩,⟨⟨Z141,(R Z1256 u27 27),(R Z2566 u58 58),Z3765⟩,⟨Z489,(R u32 Z1557 32),(R u56 Z2812 56),Z3926⟩,⟨(R Z722 u94 94),(R u101 Z1895 101),(R (R Z3207 u94 94) u122 122),Z4013⟩,⟨Z1037,(R (R Z2222 u111 111) u123 123),Z3517,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u30 (R u21 Z1078 21) 30),(R u48 Z2333 48),Z3618⟩,⟨Z287,(R u91 Z1372 91),Z2623,Z3827⟩,⟨Z519,(R u36 Z1723 36),(R u57 Z2928 57),Z3953⟩,⟨Z904,(R u101 Z1985 101),Z3318,Z4042⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1144 21),Z2374,Z3661⟩,⟨(R u65 Z437 65),(R u91 Z1430 91),(R (R Z2698 u100 100) u120 120),Z3866⟩,⟨(R (R Z589 u28 28) u44 44),Z1765,Z3096,(R Z3974 u79 79)⟩,⟨Z936,(R u121 Z2106 121),Z3359,Z4092⟩⟩,⟨⟨(R u1 Z92 1),(R u56 (R u32 Z1197 32) 56),(R (R u48 (R (R (R Z2461 u16 16) u40 40) u44 44) 48) u64 64),Z3745⟩,⟨Z473,(R u32 (R u30 Z1503 30) 32),(R u56 Z2768 56),Z3908⟩,⟨Z617,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z3155,Z3997⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2169 u122 122),Z3495,Z4123⟩⟩,⟨⟨Z155,(R u121 (R u91 Z1274 91) 121),Z2580,Z3776⟩,⟨Z496,(R Z1579 u27 27),Z2824,Z3932⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u101 (R Z1904 u69 69) 101),(R u47 Z3231 47),Z4017⟩,⟨Z1041,Z2265,Z3524,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u30 (R u21 Z1085 21) 30),(R u48 Z2342 48),Z3635⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1379 91),Z2639,Z3831⟩,⟨(R u91 Z541 91),(R u36 Z1728 36),(R u121 Z2941 121),Z3958⟩,⟨Z921,(R u101 Z1997 101),Z3323,Z4047⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1166 85),(R u48 (R u47 Z2385 47) 48),Z3668⟩,⟨(R u65 Z447 65),Z1440,(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨Z596,(R u36 Z1774 36),(R (R Z3101 u122 122) u123 123),(R Z3979 u79 79)⟩,⟨(R Z962 u27 27),Z2135,Z3424,Z4098⟩⟩,⟨⟨(R u65 Z116 65),(R u56 (R u32 Z1202 32) 56),(R u121 Z2516 121),Z3756⟩,⟨Z477,(R u32 (R u30 Z1513 30) 32),Z2796,Z3916⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R u30 Z3168 30),Z4003⟩,⟨Z1017,Z2198,Z3505,Z4128⟩⟩,⟨⟨(R u36 Z160 36),Z1296,(R Z2589 u122 122),Z3784⟩,⟨Z500,(R u32 (R u30 Z1608 30) 32),Z2851,Z3937⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),Z3246,Z4024⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2275 u100 100) u112 112),Z3564,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1109 85),Z2346,Z3649⟩,⟨Z401,(R (R u91 Z1391 91) u123 123),(R Z2645 u123 123),Z3854⟩,⟨(R u91 Z548 91),Z1755,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3962 u79 79)⟩,⟨Z925,(R u57 Z2067 57),Z3331,Z4082⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1170 85),(R u48 (R u47 Z2389 47) 48),Z3710⟩,⟨Z460,(R u30 (R u21 Z1452 21) 30),(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨Z604,Z1791,(R u57 Z3111 57),Z3983⟩,⟨(R u91 Z971 91),(R (R Z2143 u44 44) u58 58),Z3434,Z4102⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1232 u96 96) u120 120),Z2560,Z3761⟩,⟨Z481,(R u30 Z1519 30),(R Z2802 u120 120),Z3920⟩,⟨(R u30 Z690 30),(R u101 Z1890 101),Z3187,Z4007⟩,⟨Z1025,(R (R Z2217 u111 111) u123 123),Z3510,Z4141⟩⟩,⟨⟨Z175,Z1328,Z2594,Z3810⟩,⟨Z504,(R u37 (R u1 Z1672 1) 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3941⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R (R Z3260 u111 111) u123 123),Z4029⟩,⟨(R u85 Z1065 85),(R u47 (R u37 Z2290 37) 47),Z3602,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 (R Z1075 u69 69) 85),Z2329,Z3615⟩,⟨(R Z191 u100 100),(R (R Z1340 u94 94) u122 122),(R (R Z2618 u52 52) u59 59),Z3823⟩,⟨Z513,(R u101 (R u65 Z1703 65) 101),(R u57 Z2924 57),Z3948⟩,⟨Z896,(R u47 (R u37 Z1969 37) 47),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4037⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1133 21),Z2365,Z3656⟩,⟨(R u1 Z408 1),(R u91 Z1424 91),Z2688,Z3862⟩,⟨Z567,(R Z1760 u100 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3970 u79 79)⟩,⟨Z932,(R u121 Z2096 121),Z3341,Z4089⟩⟩,⟨⟨Z88,(R u56 (R u32 Z1191 32) 56),(R u47 Z2400 47),Z3718⟩,⟨Z470,(R u85 Z1493 85),(R u56 Z2765 56),Z3900⟩,⟨Z614,(R Z1813 u100 100),(R u121 Z3138 121),Z3992⟩,⟨Z989,(R Z2166 u122 122),Z3489,Z4119⟩⟩,⟨⟨Z149,(R u121 (R u91 Z1265 91) 121),(R (R Z2567 u52 52) u58 58),Z3773⟩,⟨Z491,(R u32 Z1561 32),(R u56 Z2813 56),Z3927⟩,⟨(R Z723 u94 94),(R u101 Z1896 101),(R (R Z3209 u94 94) u122 122),Z4014⟩,⟨Z1038,Z2252,Z3519,Z4147⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1080 21),Z2335,Z3619⟩,⟨Z288,(R u91 Z1373 91),Z2627,Z3828⟩,⟨Z521,(R u36 Z1724 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3954⟩,⟨Z906,(R u101 Z1987 101),Z3319,Z4043⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1156 85),Z2375,Z3663⟩,⟨(R u65 Z441 65),Z1434,(R (R Z2699 u100 100) u120 120),Z3868⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u36 Z1770 36),Z3097,(R Z3975 u79 79)⟩,⟨Z943,(R u121 Z2109 121),Z3412,Z4093⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1199 32),Z2488,Z3746⟩,⟨Z474,(R u32 (R u30 Z1504 30) 32),(R u56 Z2769 56),Z3910⟩,⟨Z650,(R (R (R u36 Z1840 36) u40 40) u44 44),Z3158,Z3998⟩,⟨(R (R Z1014 u28 28) u52 52),Z2170,Z3496,Z4125⟩⟩,⟨⟨(R u36 Z156 36),(R u121 (R u91 Z1277 91) 121),Z2583,Z3778⟩,⟨Z497,(R u91 Z1592 91),Z2832,Z3933⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1905,(R (R Z3233 u59 59) u64 64),Z4020⟩,⟨(R u21 Z1044 21),(R (R Z2270 u100 100) u112 112),Z3525,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1103 85),(R u48 Z2343 48),Z3642⟩,⟨Z391,(R u91 Z1381 91),(R Z2641 u123 123),Z3832⟩,⟨Z542,Z1729,(R u121 Z2942 121),Z3959⟩,⟨Z922,(R u101 Z2000 101),Z3325,Z4048⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1167 85),(R u48 (R u47 Z2386 47) 48),Z3670⟩,⟨(R u65 Z450 65),(R Z1446 u96 96),(R u37 (R u21 Z2719 21) 37),Z3876⟩,⟨Z598,(R u36 Z1775 36),(R (R Z3102 u122 122) u123 123),(R Z3980 u79 79)⟩,⟨(R u91 Z967 91),(R (R Z2138 u44 44) u58 58),Z3425,Z4099⟩⟩,⟨⟨(R u65 Z117 65),Z1214,Z2537,Z3758⟩,⟨Z478,(R u32 (R u30 Z1514 30) 32),Z2797,Z3917⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1873 37),(R u30 Z3178 30),Z4004⟩,⟨Z1019,Z2200,Z3506,Z4130⟩⟩,⟨⟨(R u36 Z161 36),(R u30 Z1305 30),(R Z2591 u122 122),Z3786⟩,⟨Z501,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2855 u120 120),Z3938⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),Z3252,Z4026⟩,⟨(R u85 Z1060 85),Z2276,Z3568,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1112 85),Z2348,Z3651⟩,⟨Z402,(R (R u91 Z1392 91) u123 123),(R Z2646 u123 123),Z3858⟩,⟨(R u91 Z554 91),Z1756,Z3052,(R Z3963 u79 79)⟩,⟨Z926,(R u57 Z2070 57),Z3333,Z4083⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),(R u48 (R u47 Z2390 47) 48),Z3712⟩,⟨Z462,(R u30 (R u21 Z1456 21) 30),(R u101 (R u85 Z2745 85) 101),Z3884⟩,⟨Z609,Z1808,(R u57 Z3117 57),Z3984⟩,⟨Z972,Z2147,Z3436,Z4114⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R (R Z2562 u52 52) u58 58),Z3762⟩,⟨Z484,(R u30 Z1525 30),(R Z2803 u120 120),Z3921⟩,⟨Z699,(R u101 Z1891 101),Z3198,Z4008⟩,⟨Z1031,(R (R Z2219 u111 111) u123 123),Z3512,Z4142⟩⟩,⟨⟨Z178,(R (R Z1336 u94 94) u122 122),Z2610,Z3814⟩,⟨Z505,(R u37 (R u1 Z1677 1) 37),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3942⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R (R Z3262 u111 111) u123 123),Z4031⟩,⟨(R u85 Z1066 85),(R u101 Z2310 101),Z3604,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1076,(R u48 Z2330 48),Z3616⟩,⟨Z284,(R u91 Z1368 91),(R (R Z2619 u52 52) u59 59),Z3825⟩,⟨Z516,(R u101 (R u65 Z1704 65) 101),(R u57 Z2926 57),Z3950⟩,⟨Z898,(R u37 Z1970 37),(R (R (R Z3316 u96 96) u112 112) u120 120),Z4039⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1140 21),Z2372,Z3658⟩,⟨(R u1 Z414 1),(R u91 Z1428 91),(R (R Z2694 u100 100) u120 120),Z3863⟩,⟨(R (R Z587 u16 16) u44 44),(R Z1761 u100 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3971 u79 79)⟩,⟨Z933,(R u121 Z2100 121),Z3351,Z4090⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1193 32),(R u47 Z2401 47),Z3721⟩,⟨Z471,(R Z1496 u94 94),(R u56 Z2766 56),Z3901⟩,⟨Z615,(R Z1814 u100 100),(R u121 Z3143 121),Z3995⟩,⟨Z992,(R Z2167 u122 122),Z3491,Z4121⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1268 121),Z2577,Z3774⟩,⟨Z492,(R u32 Z1562 32),(R u56 Z2814 56),Z3929⟩,⟨(R u47 Z743 47),(R u101 Z1898 101),(R (R Z3210 u94 94) u122 122),Z4015⟩,⟨Z1039,Z2253,Z3521,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u30 (R u21 Z1081 21) 30),(R u48 Z2340 48),Z3620⟩,⟨Z290,(R u91 Z1375 91),Z2630,Z3829⟩,⟨(R Z533 u27 27),(R u36 Z1726 36),(R u121 Z2939 121),Z3955⟩,⟨Z908,(R u101 Z1988 101),Z3321,Z4044⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1157 85),(R Z2379 u112 112),Z3665⟩,⟨(R u65 Z443 65),Z1435,Z2700,Z3873⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u36 Z1771 36),(R (R Z3099 u122 122) u123 123),(R Z3976 u79 79)⟩,⟨Z946,Z2112,Z3415,Z4094⟩⟩,⟨⟨(R u1 Z103 1),(R u56 (R u32 Z1200 32) 56),(R u57 Z2490 57),Z3752⟩,⟨Z475,(R u32 (R u30 Z1511 30) 32),Z2770,Z3913⟩,⟨Z651,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3166,Z4001⟩,⟨(R (R Z1015 u28 28) u52 52),(R u47 Z2188 47),Z3500,Z4126⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1280 121),Z2586,Z3780⟩,⟨Z498,(R u91 Z1597 91),Z2849,Z3934⟩,⟨Z830,(R u37 Z1910 37),Z3239,Z4021⟩,⟨(R u21 Z1052 21),(R (R Z2271 u100 100) u112 112),Z3559,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),(R u48 Z2344 48),Z3644⟩,⟨Z396,(R (R u91 Z1389 91) u123 123),(R Z2642 u123 123),Z3833⟩,⟨(R u91 Z546 91),Z1732,(R u121 Z2943 121),Z3960⟩,⟨Z923,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3327,Z4049⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1168 85),(R u48 (R u47 Z2387 47) 48),Z3707⟩,⟨Z455,Z1447,(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨Z600,Z1782,Z3105,Z3981⟩,⟨Z969,(R (R Z2140 u44 44) u58 58),Z3427,Z4100⟩⟩,⟨⟨(R u65 Z118 65),Z1220,Z2541,Z3759⟩,⟨Z479,(R u32 (R u30 Z1515 30) 32),Z2798,Z3918⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R Z1888 u5 5) 37),(R (R Z3179 u58 58) u64 64),Z4005⟩,⟨Z1020,Z2205,Z3508,Z4131⟩⟩,⟨⟨Z162,(R (R Z1312 u28 28) u58 58),(R Z2592 u122 122),Z3789⟩,⟨Z502,Z1659,(R Z2856 u120 120),Z3939⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R (R Z3258 u111 111) u123 123),Z4027⟩,⟨(R u85 Z1062 85),(R u47 (R u37 Z2278 37) 47),Z3569,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1128 u94 94),Z2354,Z3652⟩,⟨Z404,(R (R u91 Z1393 91) u123 123),Z2675,Z3859⟩,⟨(R u91 Z558 91),Z1757,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3964 u79 79)⟩,⟨Z927,(R u57 Z2074 57),Z3335,Z4084⟩⟩,⟨⟨(R u65 Z70 65),Z1182,(R u48 (R u47 Z2391 47) 48),Z3713⟩,⟨Z463,(R u85 Z1487 85),(R u101 (R u85 Z2746 85) 101),Z3895⟩,⟨Z610,Z1809,(R u57 Z3118 57),Z3989⟩,⟨(R u91 Z980 91),Z2152,Z3437,Z4116⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R (R Z2563 u52 52) u58 58),Z3763⟩,⟨Z486,Z1553,Z2806,Z3922⟩,⟨(R Z718 u94 94),(R u101 Z1892 101),(R Z3205 u122 122),Z4011⟩,⟨Z1032,(R Z2220 u123 123),Z3514,Z4143⟩⟩,⟨⟨Z181,(R (R Z1337 u94 94) u122 122),Z2613,Z3816⟩,⟨Z506,(R u37 (R u1 Z1678 1) 37),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3943⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R (R Z3263 u111 111) u123 123),Z4032⟩,⟨(R u85 Z1068 85),(R u101 Z2320 101),Z3612,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1077 21),(R u48 Z2332 48),Z3617⟩,⟨Z285,(R u91 Z1370 91),(R Z2620 u59 59),Z3826⟩,⟨Z517,Z1712,(R u57 Z2927 57),Z3951⟩,⟨Z903,(R u47 (R u37 Z1972 37) 47),Z3317,Z4040⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1142 21),Z2373,Z3660⟩,⟨(R u65 Z434 65),(R u91 Z1429 91),(R (R Z2696 u100 100) u120 120),Z3864⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1762 u100 100),Z3095,(R Z3973 u79 79)⟩,⟨Z934,(R u121 Z2102 121),Z3357,Z4091⟩⟩,⟨⟨(R u1 Z91 1),(R u56 Z1195 56),(R u47 Z2408 47),Z3724⟩,⟨Z472,(R u32 (R u30 Z1501 30) 32),(R u56 Z2767 56),Z3907⟩,⟨Z616,(R u36 Z1822 36),(R u121 Z3144 121),Z3996⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2168 u122 122),Z3493,Z4122⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1271 121),Z2579,Z3775⟩,⟨Z495,(R u32 Z1563 32),(R u56 Z2815 56),Z3930⟩,⟨Z814,(R u101 Z1901 101),Z3211,Z4016⟩,⟨Z1040,Z2259,Z3522,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1083 21),(R u48 Z2341 48),Z3632⟩,⟨(R Z296 u69 69),(R u91 Z1378 91),Z2636,Z3830⟩,⟨(R Z538 u27 27),(R u36 Z1727 36),(R u121 Z2940 121),Z3956⟩,⟨Z920,(R u101 Z1996 101),Z3322,Z4045⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1158 85),(R u48 (R u47 Z2383 47) 48),Z3666⟩,⟨(R u65 Z446 65),Z1436,(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨Z592,(R u36 Z1773 36),(R (R Z3100 u122 122) u123 123),(R Z3978 u79 79)⟩,⟨(R Z957 u27 27),Z2117,Z3417,Z4097⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1201 56),Z2511,Z3755⟩,⟨Z476,(R u32 (R u30 Z1512 30) 32),Z2778,Z3915⟩,⟨Z654,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R u30 Z3167 30),Z4002⟩,⟨Z1016,(R (R Z2194 u44 44) u59 59),Z3501,Z4127⟩⟩,⟨⟨(R u36 Z159 36),Z1288,(R Z2588 u122 122),Z3782⟩,⟨Z499,(R (R Z1603 u79 79) u96 96),Z2850,Z3935⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z3241,Z4023⟩,⟨(R u21 Z1057 21),(R (R Z2274 u100 100) u112 112),Z3560,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1108 85),(R u48 Z2345 48),Z3645⟩,⟨Z400,(R (R u91 Z1390 91) u123 123),(R Z2644 u123 123),Z3835⟩,⟨Z547,Z1737,(R u121 Z2944 121),(R Z3961 u79 79)⟩,⟨Z924,Z2064,Z3328,Z4081⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1169 85),(R u48 (R u47 Z2388 47) 48),Z3708⟩,⟨Z459,(R u30 (R u21 Z1449 21) 30),(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨Z602,Z1785,(R u57 Z3106 57),Z3982⟩,⟨(R u91 Z970 91),(R (R Z2141 u44 44) u58 58),Z3433,Z4101⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1230 u96 96) u120 120),Z2547,Z3760⟩,⟨Z480,(R u32 (R u30 Z1516 30) 32),Z2799,(R Z3919 u79 79)⟩,⟨Z671,(R u101 Z1889 101),Z3186,Z4006⟩,⟨Z1022,Z2211,Z3509,Z4132⟩⟩,⟨⟨Z172,Z1322,(R Z2593 u122 122),Z3791⟩,⟨Z503,(R u37 (R u1 Z1666 1) 37),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),(R Z3940 u79 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R Z3259 u123 123),Z4028⟩,⟨(R u85 Z1064 85),(R u47 (R u37 Z2287 37) 47),Z3570,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1129,Z2361,Z3653⟩,⟨Z405,(R u91 Z1422 91),Z2677,Z3860⟩,⟨(R Z560 u79 79),Z1758,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3967 u79 79)⟩,⟨Z929,(R u57 Z2080 57),Z3337,Z4087⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1187 32),(R u48 (R u47 Z2392 47) 48),Z3715⟩,⟨Z465,(R u85 Z1488 85),Z2753,(R Z3897 u79 79)⟩,⟨Z612,Z1810,(R u121 Z3132 121),Z3990⟩,⟨(R u91 Z982 91),Z2156,Z3439,Z4117⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R (R Z2565 u52 52) u58 58),Z3764⟩,⟨Z488,(R u32 Z1556 32),(R u56 Z2811 56),Z3923⟩,⟨(R Z721 u94 94),(R u101 Z1894 101),(R (R Z3206 u94 94) u122 122),Z4012⟩,⟨Z1036,(R (R Z2221 u111 111) u123 123),Z3515,Z4145⟩⟩,⟨⟨Z184,(R Z1338 u122 122),(R (R Z2615 u52 52) u59 59),Z3817⟩,⟨Z507,(R u101 (R u65 Z1692 65) 101),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3944⟩,⟨Z883,(R u101 Z1941 101),Z3291,Z4033⟩,⟨(R u85 Z1069 85),(R u101 Z2322 101),Z3613,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
