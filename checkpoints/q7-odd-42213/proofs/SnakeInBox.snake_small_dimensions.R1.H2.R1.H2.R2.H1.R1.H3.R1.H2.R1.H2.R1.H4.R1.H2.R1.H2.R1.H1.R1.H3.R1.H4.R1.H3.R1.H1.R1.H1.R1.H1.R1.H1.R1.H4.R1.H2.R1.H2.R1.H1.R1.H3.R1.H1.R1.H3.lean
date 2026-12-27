import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (lf 548869) (lf 12550824091) (lf 131407143297191) (lf 1753123)) (node (lf 7674638256168252850312) (lf 14430101703) (lf 17181909176) (lf 136353669906516)) (node (lf 1368227) (lf 6510223437) (lf 3293453) (lf 1368227)) (node (lf 8707709976289488437388) (lf 123709890977949) (lf 3457393) (lf 8707709976289488437388))) (node (node (lf 4630618117) (lf 139100906021045) (lf 909419) (lf 98967321215016)) (node (lf 99516339626131) (lf 13960265864) (lf 2072701) (lf 138553498501216)) (node (lf 6641602578041397330052) (lf 14430134419) (lf 3309863) (lf 6641602578041397330052)) (node (lf 3288719377) (lf 9298167940976811278492) (lf 3391869) (lf 3288719377))) (node (node (lf 1140924421) (lf 8523341883) (lf 1957999) (lf 14362771508)) (node (lf 120409073885339) (lf 5436448837) (lf 1720444884026638398) (lf 16913358972)) (node (lf 101716168335525) (lf 120960574849172) (lf 3522871) (lf 101716168335525)) (node (lf 12550824083) (lf 140202699612375) (lf 14362476560) (lf 12550824083))) (node (node (lf 9731956871) (lf 1728707) (lf 663601) (lf 15435874371)) (node (lf 12819062927) (lf 6376005711) (lf 141304157634784) (lf 12819062927)) (node (lf 1925295) (lf 14698569883) (lf 3342667) (lf 1925295)) (node (lf 846777897163456660) (lf 141302345474209) (lf 126454307012636) (lf 846777897163456660)))) (node (node (node (lf 1335429) (lf 4094124085) (lf 130857387475110) (lf 15301640227)) (node (lf 14161191059) (lf 14430036103) (lf 8523849851) (lf 15302574180)) (node (lf 55528894308389) (lf 15101206735) (lf 3424537) (lf 55528894308389)) (node (lf 7449485359) (lf 123709890928845) (lf 3391859) (lf 7449485359))) (node (node (lf 13221568645) (lf 139100905971869) (lf 1958123) (lf 14362673192)) (node (lf 117108525670533) (lf 647235) (lf 1711436585126035516) (lf 15772450916)) (node (lf 6912548903) (lf 46734814781461) (lf 3244331) (lf 6912548903)) (node (lf 401449) (lf 69825498701903) (lf 3539325) (lf 401449))) (node (node (lf 9731907719) (lf 4228358193) (lf 7449731119) (lf 12080472116)) (node (lf 10478164998020038606860) (lf 14027432133) (lf 1153061709118554334) (lf 139654620758136)) (node (lf 828759099802173604) (lf 14899929286) (lf 3408193) (lf 828759099802173604)) (node (lf 1387141674136125476) (lf 14967038159) (lf 136349106503696) (lf 1387141674136125476))) (node (node (lf 11745222791) (lf 55531042021381) (lf 679987) (lf 16643981379)) (node (lf 122058542678158) (lf 14027448519) (lf 3252619) (lf 122058542678158)) (node (lf 4094042157) (lf 68725987057755) (lf 3490133) (lf 4094042157)) (node (lf 16644513972) (lf 1153045214564843680) (lf 138548935098396) (lf 16644513972)))) (node (node (node (lf 1597575) (lf 4094074909) (lf 6913040425) (lf 1925155)) (node (lf 1220629) (lf 127008023044231) (lf 8523833403) (lf 16644751480)) (node (lf 99517413531813) (lf 15101206673) (lf 3391773) (lf 99517413531813)) (node (lf 16040468655) (lf 123709890863261) (lf 3424633) (lf 16040468655))) (node (node (lf 13221666949) (lf 1135011022429847708) (lf 8389501029) (lf 11275165736)) (node (lf 954848892909928580) (lf 1679555) (lf 1153060609606910140) (lf 15435915366)) (node (lf 127004935774343) (lf 12544200348022960848916) (lf 3375413) (lf 127004935774343)) (node (lf 97318457409704) (lf 140202833862875) (lf 3506559) (lf 97318457409704))) (node (node (lf 11342585993) (lf 21475344432) (lf 131407143362735) (lf 139650057355316)) (node (lf 121506572181645) (lf 14832738501) (lf 1148555359906676926) (lf 121506572181645)) (node (lf 385069) (lf 6376087635) (lf 3522881) (lf 385069)) (node (lf 101716973740197) (lf 1843297) (lf 92369446043676) (lf 101716973740197))) (node (node (lf 10035389090457605750792) (lf 13758931077) (lf 2056371) (lf 17046683715)) (node (lf 15100813457) (lf 14966972615) (lf 3416479) (lf 15100813457)) (node (lf 11879686285) (lf 53332555767837) (lf 3342687) (lf 11879686285)) (node (lf 8254890043) (lf 1876069) (lf 12080021539) (lf 8254890043)))) (node (node (node (lf 1089541) (lf 8389107741) (lf 827433) (lf 16912449571)) (node (lf 3556941829) (lf 13960265924) (lf 16980598971) (lf 126458870415456)) (node (lf 125905424130181) (lf 14430150867) (lf 3178789) (lf 125905424130181)) (node (lf 16040583343) (lf 139103053717661) (lf 3187075) (lf 16040583343))) (node (node (lf 13355786375) (lf 8523341883) (lf 139104127393965) (lf 139649252048936)) (node (lf 10537361555) (lf 1794255) (lf 2089087) (lf 139653412798566)) (node (lf 22542605918217) (lf 120960574963908) (lf 3522869) (lf 22542605918217)) (node (lf 3959857203) (lf 15101321431) (lf 98965710602256) (lf 3959857203))) (node (node (lf 95118293082253) (lf 680003) (lf 1076488969238724782) (lf 15033172035)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 141304224751841) (lf 8117414157133615939732)) (node (lf 1532077) (lf 14832853147) (lf 3162443) (lf 1532077)) (node (lf 101716973625493) (lf 193520556818512) (lf 116558702215196) (lf 101716973625493))) (node (node (lf 114909770817677) (lf 125908377247941) (lf 137454121795762) (lf 125358553464916)) (node (lf 303139) (lf 8781650092566125265038) (lf 3383707) (lf 303139)) (node (lf 15906218149) (lf 68725718556749) (lf 3490145) (lf 15906218149)) (node (lf 12685107355) (lf 125909249589412) (lf 1335363) (lf 12685107355))))) (node (node (node (node (lf 141841429446660) (lf 16845856923) (lf 130857387704518) (lf 1753251)) (node (lf 7674638256168252833928) (lf 15503843527) (lf 17181909176) (lf 138552693194836)) (node (lf 1466531) (lf 53331750395921) (lf 3457297) (lf 1466531)) (node (lf 1433647) (lf 139103053766869) (lf 3482023) (lf 1433647))) (node (node (lf 2483200005) (lf 139100906021021) (lf 876643) (lf 11274838056)) (node (lf 117108525670547) (lf 13960249480) (lf 1711436586065690716) (lf 139653010145376)) (node (lf 8412526037914533249156) (lf 14698569875) (lf 3424553) (lf 8412526037914533249156)) (node (lf 401455) (lf 9298167940976408625308) (lf 3416479) (lf 401455))) (node (node (lf 2751537157) (lf 17114325179) (lf 8523735143) (lf 123157382692916)) (node (lf 981886983818403986) (lf 7315529805) (lf 141304358985967) (lf 17046683755)) (node (lf 101716705222823) (lf 122060220809414) (lf 3522875) (lf 101716705222823)) (node (lf 837768498751226002) (lf 14967070935) (lf 123154966773776) (lf 837768498751226002))) (node (node (lf 113809185431687) (lf 1859779) (lf 1657385143260282928) (lf 15436636262)) (node (lf 104464343318670) (lf 7449747535) (lf 3162371) (lf 104464343318670)) (node (lf 1925307) (lf 9224371956933029675162) (lf 3375445) (lf 1925307)) (node (lf 170428463464486) (lf 1153045214564942032) (lf 10469859356) (lf 170428463464486)))) (node (node (node (lf 1597573) (lf 4094124061) (lf 1071983720075411622) (lf 15302156388)) (node (lf 12013756563) (lf 15503777927) (lf 8389615707) (lf 15436791910)) (node (lf 55528894341157) (lf 14027448465) (lf 3490073) (lf 55528894341157)) (node (lf 7449468967) (lf 139103322218709) (lf 3252619) (lf 7449468967))) (node (node (lf 10000375941) (lf 139100905906333) (lf 1925347) (lf 123156577386536)) (node (lf 117110136348821) (lf 745539) (lf 141304224768221) (lf 136354743648356)) (node (lf 6912598055) (lf 1531274456545771588) (lf 3260715) (lf 6912598055)) (node (lf 401425) (lf 1576312652513886286) (lf 3359103) (lf 401425))) (node (node (lf 11342520455) (lf 175926021685296) (lf 69826438291503) (lf 15772057652)) (node (lf 10478164998020038557708) (lf 14832771277) (lf 1153061709118554302) (lf 139654889193596)) (node (lf 792726454291169416) (lf 122060220809414) (lf 3440961) (lf 792726454291169416)) (node (lf 1387141674136125460) (lf 17114587351) (lf 139647641436176) (lf 1387141674136125460))) (node (node (lf 927837190414786694) (lf 11953940561512599404548) (lf 1666398938913718322) (lf 16644595832)) (node (lf 122058542629006) (lf 14966989007) (lf 3293443) (lf 122058542629006)) (node (lf 7315267629) (lf 68725718605909) (lf 3539285) (lf 7315267629)) (node (lf 16644513960) (lf 1153045214430625952) (lf 139648446742556) (lf 16644513960)))) (node (node (node (lf 1335443) (lf 8389107765) (lf 991335) (lf 1925283)) (node (lf 1946329093) (lf 8486466157489704943750) (lf 114248139091603012690067514) (lf 16913186940)) (node (lf 125905692598437) (lf 1008921229322190992) (lf 3440925) (lf 125905692598437)) (node (lf 12819226791) (lf 139103322218653) (lf 3449251) (lf 12819226791))) (node (node (lf 13221798021) (lf 1135011022027194524) (lf 8389500973) (lf 15771959336)) (node (lf 18790645768) (lf 1794253) (lf 1153060609606779068) (lf 15772467302)) (node (lf 127005338427527) (lf 1531274456545656852) (lf 3391797) (lf 127005338427527)) (node (lf 97318457409680) (lf 15101321435) (lf 3539327) (lf 97318457409680))) (node (node (lf 42333143965709) (lf 21475328048) (lf 140203773255855) (lf 14227767363)) (node (lf 121508719730829) (lf 15906480325) (lf 141304359002361) (lf 121508719730829)) (node (lf 10994736881380318609442) (lf 6376087579) (lf 3547567) (lf 10994736881380318609442)) (node (lf 101716973740181) (lf 53332690051153) (lf 98966515908636) (lf 101716973740181))) (node (node (lf 10035389090457605734408) (lf 15369674949) (lf 1859795) (lf 17047249022)) (node (lf 123705863938193) (lf 16040714439) (lf 3449251) (lf 123705863938193)) (node (lf 15906250925) (lf 68725987057741) (lf 3375457) (lf 15906250925)) (node (lf 4228341787) (lf 7315693605) (lf 12080930868) (lf 4228341787)))) (node (node (node (lf 872488965) (lf 68723570810909) (lf 991273) (lf 16912769148)) (node (lf 5704425477) (lf 114362498449544) (lf 17114816731) (lf 15033262176)) (node (lf 99517413499013) (lf 14698586323) (lf 3309861) (lf 99517413499013)) (node (lf 16040452239) (lf 139103053652125) (lf 3219847) (lf 16040452239))) (node (node (lf 13356032135) (lf 516143) (lf 1135037413930598604) (lf 12080144436)) (node (lf 12550643867) (lf 1794243) (lf 1720444884832075870) (lf 16643981419)) (node (lf 26940786663433) (lf 120960574963860) (lf 3359031) (lf 26940786663433)) (node (lf 483379) (lf 140202833862863) (lf 9664225296) (lf 483379))) (node (node (lf 112710479126669) (lf 811075) (lf 1144045712696787118) (lf 15033983072)) (node (lf 8117414157133615939724) (lf 15906480269) (lf 141304291885304) (lf 8117414157133615939724)) (node (lf 1925293) (lf 14967070931) (lf 3195211) (lf 1925293)) (node (lf 846777897163571364) (lf 193520556802128) (lf 14362574876) (lf 846777897163571364))) (node (node (lf 114910844690577) (lf 117111747289221) (lf 2039929) (lf 126458065109076)) (node (lf 319523) (lf 1712209) (lf 3178761) (lf 319523)) (node (lf 12684992653) (lf 68725718556701) (lf 3514795) (lf 12684992653)) (node (lf 12819325107) (lf 129757741613220) (lf 1597603) (lf 12819325107))))) (node (node (node (node (lf 1106053) (lf 9224227824150620029082) (lf 130857387704486) (lf 15033172003)) (node (lf 10403094675) (lf 13893165191) (lf 2039992) (lf 139652204838996)) (node (lf 1859747) (lf 5436448785) (lf 3375385) (lf 1859747)) (node (lf 3288719399) (lf 121510733455517) (lf 3539313) (lf 3288719399))) (node (node (lf 9463472261) (lf 103915996946589) (lf 1007723) (lf 13087604776)) (node (lf 117110136283283) (lf 630851) (lf 1711436586065690684) (lf 126459138850916)) (node (lf 8412526040113556504708) (lf 8043744303020015894674) (lf 3162411) (lf 8412526040113556504708)) (node (lf 401453) (lf 1826911) (lf 3441021) (lf 401453))) (node (node (lf 2751602697) (lf 17114325167) (lf 8523735119) (lf 125356405981236)) (node (lf 1286173) (lf 6241755205) (lf 141304358887647) (lf 17047576702)) (node (lf 101716168335497) (lf 14899929298) (lf 3277117) (lf 101716168335497)) (node (lf 1482805) (lf 17114587355) (lf 125353990062096) (lf 1482805))) (node (node (lf 11745239183) (lf 1613893) (lf 1007699) (lf 876611)) (node (lf 122056529363086) (lf 7449862223) (lf 3187075) (lf 122056529363086)) (node (lf 1053944579064430754) (lf 1810525) (lf 3391829) (lf 1053944579064430754)) (node (lf 136901614280873) (lf 1013431976714698912) (lf 15771861020) (lf 136901614280873)))) (node (node (node (lf 1204359) (lf 8389107771) (lf 843877) (lf 15435874339)) (node (lf 14161240211) (lf 127008023109831) (lf 8389615675) (lf 1753195)) (node (lf 55528894275589) (lf 15101206733) (lf 3522841) (lf 55528894275589)) (node (lf 12819243183) (lf 123709890928797) (lf 3375481) (lf 12819243183))) (node (node (lf 13221601413) (lf 851282596235411612) (lf 2056427) (lf 125355600674856)) (node (lf 117110136283269) (lf 12175328519692063703106) (lf 141304224653533) (lf 138553766936676)) (node (lf 10847144907794660253730) (lf 1531274456545771540) (lf 3309867) (lf 10847144907794660253730)) (node (lf 97318524493969) (lf 1576329145188302926) (lf 3383707) (lf 97318524493969))) (node (node (lf 9731907717) (lf 21475344444) (lf 140203773452495) (lf 136351522422836)) (node (lf 88521223397525) (lf 15906513101) (lf 1153061709118423230) (lf 88521223397525)) (node (lf 828755251310133384) (lf 1794139) (lf 3473729) (lf 828755251310133384)) (node (lf 1387137825643986964) (lf 17114587343) (lf 10469269532) (lf 1387137825643986964))) (node (node (lf 44533509398541) (lf 14295867589) (lf 2056419) (lf 16912449603)) (node (lf 10805813393) (lf 16040730831) (lf 3326211) (lf 10805813393)) (node (lf 4094009381) (lf 53332555767885) (lf 3211615) (lf 4094009381)) (node (lf 4228358203) (lf 15504023779) (lf 11274616867) (lf 4228358203)))) (node (node (node (lf 1597587) (lf 4094009373) (lf 843817) (lf 16643981347)) (node (lf 3557007381) (lf 14027382981) (lf 17114833147) (lf 17047404670)) (node (lf 99517145063557) (lf 1728595) (lf 3490077) (lf 99517145063557)) (node (lf 11745419407) (lf 139103053717709) (lf 3506553) (lf 11745419407))) (node (node (lf 7231862348606289805445) (lf 1564735) (lf 139104127590605) (lf 136350717116456)) (node (lf 1269787) (lf 1925325) (lf 1139548160517701820) (lf 136354877866086)) (node (lf 783718705347707014) (lf 121510330785989) (lf 3424565) (lf 783718705347707014)) (node (lf 1466419) (lf 123710025162959) (lf 10939924496) (lf 1466419))) (node (node (lf 9887797121270329483268) (lf 1597507) (lf 1144045712696983758) (lf 1753155)) (node (lf 6936696433977169445004) (lf 13758931085) (lf 141304359002337) (lf 6936696433977169445004)) (node (lf 1433773) (lf 14967087323) (lf 3178821) (lf 1433773)) (node (lf 99517816152213) (lf 193520556818524) (lf 10469531676) (lf 99517816152213))) (node (node (lf 114908697059469) (lf 14295801989) (lf 1859763) (lf 14363033684)) (node (lf 123156108116112) (lf 16040845519) (lf 3514795) (lf 123156108116112)) (node (lf 12684992677) (lf 53332555702301) (lf 3408225) (lf 12684992677)) (node (lf 94905178124558541550665754) (lf 129757741859012) (lf 548899) (lf 94905178124558541550665754)))) (node (node (node (lf 2483101701) (lf 95509714816837451367415836) (lf 1925227) (lf 17046683683)) (node (lf 5704687637) (lf 114362498449544) (lf 17114816699) (lf 15772418144)) (node (lf 125906229502117) (lf 14295916691) (lf 3211559) (lf 125906229502117)) (node (lf 1450033) (lf 8265136760400524181660) (lf 3277179) (lf 1450033))) (node (node (lf 891803995215036551) (lf 1040447) (lf 1067481769849749676) (lf 13087703092)) (node (lf 14698127515) (lf 1053962173398220994) (lf 1720444884832075838) (lf 16644923512)) (node (lf 26940786647049) (lf 117112082825364) (lf 3408183) (lf 26940786647049)) (node (lf 12550840499) (lf 15101321423) (lf 13087408144) (lf 12550840499))) (node (node (lf 918828891648401540) (lf 1614019) (lf 7449976881) (lf 15301640259)) (node (lf 8117414155484147122316) (lf 8707854109071898083468) (lf 141304291885280) (lf 8117414155484147122316)) (node (lf 1433763) (lf 16846151899) (lf 3244363) (lf 1433763)) (node (lf 846777897163571348) (lf 141302345490653) (lf 123155772080156) (lf 846777897163571348))) (node (node (lf 7674566190327676371080) (lf 125908377182341) (lf 3080313) (lf 14227955796)) (node (lf 417827) (lf 6510223439) (lf 3293449) (lf 417827)) (node (lf 15906349229) (lf 123709890978005) (lf 3539297) (lf 15906349229)) (node (lf 12819325083) (lf 1892455) (lf 14227767331) (lf 12819325083))))) (node (node (node (node (lf 1204357) (lf 1548349) (lf 127008761233574) (lf 15033720928)) (node (lf 12013707411) (lf 15503909063) (lf 2056315) (lf 15034138720)) (node (lf 1351717) (lf 6510223377) (lf 3408153) (lf 1351717)) (node (lf 4228259887) (lf 139103053766813) (lf 3359091) (lf 4228259887))) (node (node (lf 11074084997) (lf 139100905971885) (lf 1941739) (lf 116559507521576)) (node (lf 99516339626117) (lf 745549) (lf 1711436586065559612) (lf 15301697636)) (node (lf 1368103) (lf 1744981) (lf 3195179) (lf 1368103)) (node (lf 3288670225) (lf 69825498701915) (lf 3506557) (lf 3288670225))) (node (node (lf 1188972292932182020) (lf 139650796044462) (lf 8523735087) (lf 126455917625396)) (node (lf 10478164998020038606868) (lf 5167947789) (lf 141304358887615) (lf 138555109113976)) (node (lf 101716168319113) (lf 14430126278) (lf 3375425) (lf 101716168319113)) (node (lf 11363464594523139899412) (lf 140202699579599) (lf 126453501706256) (lf 11363464594523139899412))) (node (node (lf 13892722831) (lf 55531042086981) (lf 1007667) (lf 1925187)) (node (lf 122058542678170) (lf 6375989263) (lf 3227907) (lf 122058542678170)) (node (lf 3288703013) (lf 53332555817045) (lf 3424597) (lf 3288703013)) (node (lf 12416614568) (lf 1153045214564941984) (lf 136349911810076) (lf 12416614568)))) (node (node (node (lf 1335431) (lf 4094074925) (lf 8121016421) (lf 15436374118)) (node (lf 945853788618653843) (lf 118211393151111) (lf 8523833435) (lf 1925334)) (node (lf 88255274378863047984037892) (lf 14027432081) (lf 3244315) (lf 88255274378863047984037892)) (node (lf 11879702671) (lf 139103322218701) (lf 3408249) (lf 11879702671))) (node (node (lf 11074183301) (lf 1135011022429913244) (lf 1941613) (lf 126455112319016)) (node (lf 810733704834072708) (lf 1695949) (lf 1153060609606910172) (lf 139653278580836)) (node (lf 127005338443943) (lf 1531270608053633044) (lf 3326251) (lf 127005338443943)) (node (lf 97318390276241) (lf 123710025195735) (lf 3408255) (lf 97318390276241))) (node (node (lf 11342520453) (lf 175926021685296) (lf 140203773452463) (lf 138550545711156)) (node (lf 103914386186389) (lf 14027432077) (lf 1153061708313116862) (lf 103914386186389)) (node (lf 828759099802157192) (lf 6376104027) (lf 3506497) (lf 828759099802157192)) (node (lf 1387141674136010772) (lf 9371954918371161194702) (lf 10940022812) (lf 1387141674136010772))) (node (node (lf 44533509398537) (lf 15369609413) (lf 2056403) (lf 16913031292)) (node (lf 15100813469) (lf 14027448463) (lf 3350935) (lf 15100813469)) (node (lf 7315365933) (lf 68725987057749) (lf 3318163) (lf 7315365933)) (node (lf 4094124083) (lf 8634112179769926238370) (lf 11275624488) (lf 4094124083)))) (node (node (node (lf 873787397950718084) (lf 8389107757) (lf 991333) (lf 16644333688)) (node (lf 5704491029) (lf 13356277897) (lf 16980599003) (lf 125359358771296)) (node (lf 125906229469349) (lf 6107603027) (lf 3522845) (lf 125906229469349)) (node (lf 16040452263) (lf 121510330736797) (lf 3539321) (lf 16040452263))) (node (node (lf 11208302727) (lf 516155) (lf 139104127590573) (lf 138549740404776)) (node (lf 155037179543579) (lf 1695939) (lf 1153060608667254972) (lf 138553901154406)) (node (lf 1384489) (lf 121510330785941) (lf 3506485) (lf 1384489)) (node (lf 434227) (lf 140202833862871) (lf 92368640737296) (lf 434227))) (node (node (lf 86321394720901) (lf 565315) (lf 1144045712696983726) (lf 1753283)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 141304358969569) (lf 8117288054694580748428)) (node (lf 1417379) (lf 16846135515) (lf 3227973) (lf 1417379)) (node (lf 103916265447589) (lf 1585320401457348688) (lf 13087506460) (lf 103916265447589))) (node (node (lf 114908697043081) (lf 15369543813) (lf 1728691) (lf 123159530176596)) (node (lf 1335331) (lf 16040714383) (lf 3547567) (lf 1335331)) (node (lf 11611185293) (lf 68725987057693) (lf 3440993) (lf 11611185293)) (node (lf 12819341499) (lf 129757741858980) (lf 1597475) (lf 12819341499)))) (node (node (node (lf 4630585349) (lf 103916399665309) (lf 893035) (lf 17046986878)) (node (lf 46732801187861) (lf 13289160840) (lf 16846119099) (lf 136354475212896)) (node (lf 125906229436549) (lf 14698602707) (lf 3227943) (lf 125906229436549)) (node (lf 3288719401) (lf 9298167940976811344028) (lf 3375485) (lf 3288719401))) (node (node (lf 1122313) (lf 8523341871) (lf 1135037413930401964) (lf 116560312827956)) (node (lf 120407060603027) (lf 1679437) (lf 1720444884831944766) (lf 16912449643)) (node (lf 10920688686960707141640) (lf 990909030104334484) (lf 3506487) (lf 10920688686960707141640)) (node (lf 12148170899) (lf 17114603743) (lf 116557896908816) (lf 12148170899))) (node (node (lf 918828892453707908) (lf 1630403) (lf 7449747505) (lf 15302418532)) (node (lf 8117414157133615890572) (lf 1695823) (lf 141304291852512) (lf 8117414157133615890572)) (node (lf 1532079) (lf 14967070875) (lf 3293515) (lf 1532079)) (node (lf 846776247694688404) (lf 141302345474257) (lf 125354795368476) (lf 846776247694688404))) (node (node (lf 7674638256168252850316) (lf 8412670172895966150788) (lf 2097401) (lf 15772319828)) (node (lf 1351843) (lf 5436465169) (lf 3178765) (lf 1351843)) (node (lf 15906218125) (lf 139103322218715) (lf 3285391) (lf 15906218125)) (node (lf 16845889723) (lf 127008828350631) (lf 14228414548) (lf 16845889723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15da249c4250925 0x7822bbc5090b26 0x12fa366c0a7022a 0x5dc06a46cf8912) (w 0x1194195417582ea 0x119425f41778946 0xb5616a805c8da3 0x6dc369c09d0395)) (q (w 0x1b5e1e383428dab 0x141436cc5ad0a75 0x1b762d185a08db7 0xf5425186df8aea) (w 0x1b8e02180028dc3 0x12f2035c19b00d5 0x28c00b419b8886 0x1b9619c833b0062))) (q (q (w 0x12ba373c46f0675 0x16b42d546e9892a 0xd22376c59f0dd7 0x1bc61da86ef8502) (w 0x2b4379c2750679 0x1bde04a81ca8deb 0x1bee23486f98422 0x1212374c4d30dd1)) (q (w 0x168c28846fd83ca 0x16ac2d6858c8a23 0x164c28946ff88fa 0x71c06587018a6a) (w 0x1c0e2d18548838f 0x12ca2adc59b0ab5 0x16b42b94705892a 0x1c261ec87078b56)))) (q (q (q (w 0x161e27c858708d5 0x14d2385c4d308fd 0xf2c1a2470d8b26 0x1944388c3190e1f) (w 0x1592389c6410c7e 0x1c5e2ba87158b46 0x1c66279859108f9 0x15e238dc287080d)) (q (w 0x1c7e2a7871d8af6 0x1c0c299472187b2 0x1c9614383468e47 0x144c393c5930acd) (w 0xd12289c0cb0662 0x9b419c47298772 0x1cb624a84b08e57 0xf2c397c2890691))) (q (q (w 0x45c35481648e63 0x12fa399c0ff0222 0xedc3974735847a 0x16b62d685468e6f) (w 0x78c39cc6d90a8d 0x9b41a0473b84a2 0x1cfe0db81cc8e7b 0x165228ac4f50a29)) (q (w 0x1d062bc847d09ea 0xab4296856f0abd 0x6fc0ee474382a6 0x1d1e05280168e8b) (w 0x14ba3a4c289002d 0x163a297c15309de 0x11f43a5c5330b46 0xcea3a7c73f0e9b))))) (q (q (q (q (w 0x8a425947518632 0x1d561cc833a8ea7 0x1d5e1c283970579 0x1d6614f82c90541) (w 0x5a3adc5a30a65 0x14da335c6170cd6 0x7343aec5690af6 0xf6a3afc1b7065e)) (q (w 0xa241a347618e2e 0x16b62d685aa8ec7 0xcca3b2c72304a5 0x15ec2b447678ec2) (w 0x1dae3ae832e8ed3 0x1d223b6c1e50901 0x164c2c8474984be 0x1c542c7476f8a96))) (q (q (w 0x12fa3b8c47d065e 0x125c1b14773891e 0x1dde1c382bc8eeb 0x54a3bcc469065d) (w 0xe4c3a9452d8a5a 0xc8c05f83628ef7 0x1df61bb80ca817f 0x169239cc7390499)) (q (w 0x129c0e5870d8e1a 0x1dfe04a83770436 0x1692372c7570dc9 0x1c3425347578b26) (w 0x1d1e05687468f03 0x1e0e0d48765039d 0x10c425447858212 0x134c34983770f0f)))) (q (q (q (w 0x1694126823d0d2a 0x14d427884f30a92 0x1e260db81cb0a66 0xaf23c5c377094d) (w 0xcf41a0831b05ae 0x5040bc8121005e 0x1a2413983f507f2 0x190404a82110f12)) (q (w 0x11fc242868f0202 0xa8c01381de8f13 0xd041ca82cb0462 0xc7415e801704da) (w 0x11e2118c4770636 0xaf40df878d86ae 0xcec13a826d002e 0x57c3a38231067a))) (q (q (w 0x1e240f2813502aa 0x12143478101018a 0x9b405483408463 0xc7415e8017072e) (w 0x72a372c6e50636 0x6a412947478e46 0x8f40d4873a8f13 0xa8a3c7c4d30d2a)) (q (w 0x78a3c8c2fb007e 0x1ce40f14793847a 0x1c0c2d04739847a 0xf3a3cbc24d0f2b) (w 0x3a407182f106be 0x11e4255833a81c7 0x1e662cc85248957 0x13fa3cdc27307f1)))))) (q (q (q (q (q (w 0x13fe02a81530f32 0x72a3ccc49f08f1 0x1254264479d88d2 0x1e862c584e68f3f) (w 0x10fa3d1c0030a52 0x1e961fa83f902f2 0x1e9e110822702c9 0xab400187a10ab9)) (q (w 0x1ea6291813e8f43 0x7223d5c6df094d 0x162c2ae47ad836e 0x1cee11e873a8f5f) (w 0x1ec605e838706c5 0x9423d9c43507e9 0x10d41fb47b5847a 0x70424c84788f6f))) (q (q (w 0x1eee0db81e28f73 0x88e111822b02c9 0x91a3bbc39b0eed 0x7f607480e503fa) (w 0x23a276c4ef09d9 0x9941fa44ef837e 0x15d41ea47bd8656 0x1d1605087448f7f)) (q (w 0x128a3e0c6cd002e 0x8f43dd47c38912 0x1f1e24b84788f8b 0xcb21adc3cf06b6) (w 0x5921e7c371013e 0x125c24c82bd0872 0x1ddc11184b70966 0x1b7e36f83da8f93)))) (q (q (q (w 0x1f2e1ea871f0499 0x72a3e6c1e50c81 0x10c434447cf8426 0x129a3e8c42f07ea) (w 0x1c8c12647978f2e 0x19023eac1cb0fa7 0x1eac1ea47d7850e 0x1f660d482508f57)) (q (w 0x129224ec49d02c9 0x10cc25247db8f2a 0x1f7e22e84a48fbb 0xd12286c4f70a19) (w 0xc1c1ec47e18786 0x1f9621884a28fc7 0xf6a3f3c0970ba5 0x1c9c2d247e985f6))) (q (q (w 0x10bc13284a30666 0xcb2393c3f707f2 0x15a43f5c4a708ca 0x14dc27984f50b4a) (w 0x1fb636a85698a6a 0x2743f7c36f0426 0x1fce27380028fe3 0x159c19647f589d2)) (q (w 0x72c2d2846909e6 0x159e1098569094e 0x18a23fbc0bb01cd 0x1a523ecc23d0fb2) (w 0x2742b347f9850e 0x1fee04883328acf 0x5a2a0c4f70a81 0x1ff60ee86cd037e))))) (q (q (q (q (w 0x1cfa3ffc12f02c9 0x13dc29c473f813a 0x14e63d1815289ef 0x72a3d1c42f0945) (w 0x84c04e84670ad2 0x15a631085678ace 0xab2400c52902a5 0x87c0b248038aba)) (q (w 0x7943fe8225844a 0x20163ca84a88ffb 0x1602403c465094d 0xe9426845818b06) (w 0x1ab426986ae9013 0x203605e83629017 0x1ee2407c49b078a 0x1de40e648118642))) (q (q (w 0x204e04e81cc8ef3 0x70a3f3c09d0fcd 0x119c39a48158116 0x13e429d85ab0f26) (w 0x20660da873a902f 0x81240dc54b04a1 0x10dc1fb481d8176 0x1eec36d80b2903f)) (q (w 0x119c25f46db813a 0x141a411c7931043 0x2cc19788258e2a 0x13942718002904f) (w 0x1f060f287c089c7 0x20a627885650659 0x1a4a415c3710659 0xdc41ea482d850e)))) (q (q (q (w 0x1276216849c905f 0x129c1ea84871011 0x13c427a85a10af2 0x13d612985490a9e) (w 0x15e607c80fd1025 0x1372404c3c509a1 0x1bf4320483187a2 0x20ce143882d0fe2)) (q (w 0x1f42371c6e30165 0x168419984a304ca 0x1b8c28384f10aca 0x54c29484e909ce) (w 0x6a427a8217041a 0x180432a836f1062 0xe943df44f58d1a 0x1a542b284d109e2))) (q (q (w 0x11942438489065a 0x60c0c9836f09ea 0x40441981350c52 0x11fc1ff84010076) (w 0x4d227ac287105a 0x1ef23dfc1010ffa 0x129c344842f08ca 0x16842b287870952)) (q (w 0x85c10685388f0f 0x19541b787870f7b 0x1e223c3c68d0c02 0x1e1c27885490f7a) (w 0x1efc0c1812f0c52 0x24404d80970bb6 0x1a3c3f8864109ea 0x97c32a86010d1a))))))) (q (q (q (q (q (q (w 0x20b414383ff0076 0x13a400e87f289eb 0x54c29885290e7e 0x82410781a309f2) (w 0x1b6c39c873b0a76 0x14a611e81b70f26 0x1a52284c5930a11 0x1954300868d0a52)) (q (w 0x15222c9c4d3024e 0x117c1ed46db9052 0x13c42a4857504a2 0x119c19684bd0aca) (w 0x1a54093823d0f26 0xdc427a828709a6 0x16ae2d5853b012e 0x16ac3c3c4690f25))) (q (q (w 0xa1c2698695024e 0x4fa2d5c53b09ea 0x1b8c023413f820e 0x139427484fb09ce) (w 0xc1c15685590aba 0x7c1d483a70602 0x2cc19983d507b6 0x13e428285630ae6)) (q (w 0x19541b880970b56 0x134c34a868d0c02 0x4fa272c4f5050e 0x3342e081df008a) (w 0x148c07480eb01da 0xa0c0da84f306b6 0x1e3c0ca81930a96 0x18a409a87d90352)))) (q (q (q (w 0x13942ed82290f82 0x134c2c986410d2a 0x49c08083d104be 0xa1c27a83ff0076) (w 0x11408387a8827f 0x152c2e081df09e6 0x3ac3ec80ed019a 0x12541ad869501c6)) (q (w 0x8a43bb84b308e2 0x6a434783d104be 0x11a436d40e38c52 0x132a1adc7930fb2) (w 0xd6c34a84e5892a 0x38c2ed8371012e 0x1db409a81950326 0x38e01d81270202))) (q (q (w 0x132c36a82350fa5 0x1a542ed84950422 0x190409785290f92 0x1a3434780e303ce) (w 0x40412f86550c02 0x12041ff8401024e 0xa1c27a813f0506 0x1c0c2b240e38a76)) (q (w 0xf3e37d83ce86b7 0x1a3429487cd0fb1 0x176a273c6550c02 0xe943e483d506e2) (w 0x1a54272879f0326 0xa0c12f81010d1e 0x151c20084e70ae6 0x4fc24080e309f2))))) (q (q (q (q (w 0x38e093828709ea 0x38e07182870ce9 0x176a09fc3190689 0xbec15142318462) (w 0x1a3c37282308903 0x40412f82870506 0x38e07183ff0076 0x1e5a118c27d07f1)) (q (w 0x128a1ffc489047a 0x1292273c4f10b42 0x26405944e98426 0x13d61d2834489e7) (w 0x13e60e58467094d 0x13c627885330b42 0x13e2291c3db0aea 0xf6a294c5a70a6e))) (q (q (w 0x21407245338e3e 0x15663e981c88a77 0x156e156855b0ad9 0x564119455d875a) (w 0x122439a422f845e 0x15961dc83e48467 0x164e1fc82d307ed 0x11fc3fc84d70d0d)) (q (w 0x12a22d0c28701c6 0x12ea29ac5350eae 0xdec19645ab8886 0x1b8e1f684068db7) (w 0x1b9618f83af0685 0x116a37dc321068d 0xe041f3470385e6 0x10c4252476d875e)))) (q (q (q (w 0x1d763ae83308eef 0x19ea2c8c7570b21 0xe420347578886 0x1ea623a81da8f1f) (w 0xd22276c4ed0005 0x18404047bd876e 0x1f062d684c08f7f 0xd123e4c28b0541)) (q (w 0x154c2a847cd876e 0x1f4624484a68aa3 0x2c23e9c06705f1 0xfda3ecc00d000a) (w 0x2014127417382e6 0x122425e424f8862 0x11f43b782508fe7 0xab43d785568ff3))) (q (q (w 0x90c26647af84d6 0x1aa3fec49d02ca 0xb416a406b85ee 0x70e08181c2805b) (w 0xa4a16ac42908a9 0x10a422c429384be 0x115e214845688ab 0xc921f7c26307dd)) (q (w 0x97413f432584c2 0x4d6080813484ff 0x10ea22cc42908b5 0x109c21e443b884e) (w 0x10fe213843e887b 0x48a090c0ff0241 0x3fc092412381fe 0x116e1008814824b)))))) (q (q (q (q (q (w 0x4b2381c4290e05 0x95c135412d81f6 0x3e607c810e84d7 0x54a001c4eb0005) (w 0x149c0a9410f8a4a 0x54e295815289d7 0xab20fac54303e9 0x158415645258abe)) (q (w 0x11ae2c4846a855b 0x11aa249c59d0925 0x160c281446b8b46 0x142e2bd850a8a07) (w 0x7d228bc5530a2d 0x166408741f58aa6 0x13ae2cd84ea821f 0x155a28fc58b0a3d))) (q (q (w 0x15fc0a945278b16 0x13f62b784fc82a7 0xa280c56f0a01 0x15bc29240038ade) (w 0xade15b80168a4b 0x5a130c261002d 0x17dc00b425d84ba 0x95612a80168a57)) (q (w 0x5a12fc25f002d 0xac400b426384c6 0xaee15d80168563 0x5a2a1c625002d) (w 0x19bc00b45538cbe 0x157e33980168aaf 0x5a2b0c657002d 0x196c00b456f8cc6)))) (q (q (q (w 0x15fe31e80168af7 0x5a2c1c5bd002d 0x5415e40178bae 0x16262fd82bc802b) (w 0xaf2005c00b0579 0x184c2c440118022 0xfbe08283ee857b 0x14aa22dc10308b5)) (q (w 0x17e412a40f781ee 0x98e082826284ab 0x154a295c5ef0a85 0x186c2ab45438c16) (w 0x155e30f855e8aa7 0x15ba2afc6030ac1 0x181c2bd45618c1e 0x15ee2f9857e8adf))) (q (q (w 0x5a2bfc5b50b05 0x84c2f440178b9e 0x6e429c45838422 0x4400a866a8b13) (w 0x15222c5c6bd0016 0xdec129859989e2 0x12ca2cdc09f0422 0x72a2cec43d02fa)) (q (w 0x110c32345a38e96 0x16f620b86448b6b 0x19e22e7c4170d59 0x8642e945d7882e) (w 0x167425745d38426 0x17de3b7847c8b3b 0x1cd22fdc7650391 0xbc0ed46138922))))) (q (q (q (q (w 0x189618b87a08c3f 0x18f61b880970ecd 0x195e05988250665 0x14e232dc371012e) (w 0x1254266465f8476 0x19be143834a8cc7 0x1dca339c5d70d01 0xc04156476f874e)) (q (w 0x11bc1a3477385fa 0x24e04980b28f43 0x207240ac13703d5 0xc7c3d84825837a) (w 0x23a3d8c4970786 0x2e4416c1bf0642 0x26c27648338142 0x10c27648358166))) (q (q (w 0xea41564835906a 0x1dcc1ed83d906da 0x1c1c1ea4837906a 0xd9c1d3876f0e0f) (w 0x20e6048832e8edf 0x1064355483b8e2a 0xf5241fc41b107b 0x10f2420c367074e)) (q (w 0x1b44196484385ae 0x15d42b987150dd6 0xf2c26846d187aa 0x211e24c84b2908b) (w 0x87610e81530a89 0xd0a2a2c0ab0675 0x2b412a48498796 0xb5c259484b814a)))) (q (q (q (w 0x1b5e14086d6909b 0x162a427c3950e55 0xf6a428c3c90786 0x119c0f1485385fa) (w 0x2c008855690ab 0x13404148578d8a 0x1243df485980ae 0x216e18083da8f7f)) (q (w 0x1dda42ec36f07b5 0xd4c3b9485f8912 0x25c06383d507b6 0x1094251435386e2) (w 0x6ee0dd846a90c3 0x129a431c3c90691 0x1efc3354865891a 0xc642a2486790b2))) (q (q (w 0x61c0c484bc8a8b 0x96412b832a8313 0x61442a818890d3 0x107c4304855830e) (w 0x21ae0b484a890c3 0x2ca432c20d10c9 0x1892436c0430136 0x21a4196833304ce)) (q (w 0x21c6286859690df 0x12ca439c3cb0d95 0x100a43ac1df08e2 0xc6419f4877850e) (w 0xf6417184ba867f 0x8e412642e38752 0x5400885428977 0x5ac43548798016)))))))) (q (q (q (q (q (q (q (w 0x21ee24884bc90d7 0xe8243ec13f0ca5 0x97a43fc33d05a2 0xb0c0bb4881802a) (w 0x2c2a141778582 0x12ee10684ba9107 0x5400580110abd 0x3b443348858d1e)) (q (w 0x15c62b883ac90cf 0x1302443c3170655 0x1f0412848898dd6 0x222e42883488f83) (w 0xa82337c3190cdd 0x1c1c367488d850e 0x223e11485e48e0f 0x1e5e1bb82190f2d))) (q (q (w 0x14923edc7db0499 0x200a448c3a9074e 0x1b42449c3a9074e 0x215a44ac371012e) (w 0x220a42bc6c5002a 0x15ca441c6a90022 0xf2c34248899112 0x1b643758822912f)) (q (w 0x22662d984c09047 0xf5244dc4410981 0xf2c338471f8e3e 0x1cb6269872c913b) (w 0xf6a44fc36f07a9 0xf52450c36d0606 0x11cc20348a386ee 0x2b400b48a58696)))) (q (q (q (w 0xa2444048a78156 0x8f43cb48818502 0x131420448a98912 0x97a455c2870cde) (w 0xc6437a48ad814a 0xc3c13882a2915f 0x22ce24584a29163 0xcac1ed82650901)) (q (w 0x10cc40282528903 0x8dc32f4433842e 0x197e32e86090d4e 0x153c38a871d0901) (w 0xc5432f82510a92 0x640268433068a 0x17141b788330a86 0x106433c880b0bbe))) (q (q (w 0x1cc41e584b90352 0x120641f83cb027e 0x142438e883506a5 0x15242a5854f0a22) (w 0x19e4405821904a6 0x106435386090cba 0xf2c09f84810352 0xd0a1a9c83f0972)) (q (w 0x2202240c2810792 0x4fc1a3835f04da 0x6fc052808f067a 0xa8232fc8af0632) (w 0xc2c15048058092 0x1d6413f829e9017 0x22d618c8346906b 0xaf2453c0a5114d))))) (q (q (q (q (w 0x5e00b825f070a 0x4c41985e50cbd 0x1d441368016916f 0x22bc45a88a7067a) (w 0x5e45b83190902 0x229e2ab88a90aa5 0x4fc1af82b50741 0x294047865f0ea2)) (q (w 0xf444538013037e 0x1d8c00b80c5115e 0x1f1c15e40178632 0x40e131825f0206) (w 0x29432f842b0955 0x213c0818013037e 0x12043b18347002e 0x4d200bc319115e))) (q (q (w 0xad62038403032e 0x150a255c5091035 0x223c005465f8832 0xd1c23b831f03be) (w 0xa7c18580330062 0x206e02682a10eb2 0x206c447c4190b89 0x229e02688b09037)) (q (w 0x10642ef87b11105 0x206c140888f114e 0x10642ef481b8cbe 0x206e418881b1066) (w 0xa2441a8049111d 0x1bec32f4831800a 0x22c620c8678906b 0xa7c17d82650c7a)))) (q (q (q (w 0x18f641a804d0542 0xc3c00a84190d51 0xccc01f82650546 0x15d428687150166) (w 0xdc404b83d50afa 0xd141d283c31162 0x1aba32fc65f0642 0x206423c48358832)) (q (w 0x6a418f84970252 0x1aa444186a507de 0x20d414082870832 0xa0432f8007114e) (w 0x206c26e888f0c7a 0xf441a980171062 0xa843ac831286a7 0x197e17582a08c7b))) (q (q (w 0xa621f7c42b07dd 0xa6240cc2a10052 0x1c4400b481b84fe 0x20c620a86a4802f) (w 0xd2414388358832 0x1c7441b48838796 0x1dbc2a5854f0a12 0x19e4357823d04a2)) (q (w 0x106435386090cba 0xd4c00b8883034e 0x69e052833c802f 0xd4e1ea87170659) (w 0x115230fc61f03b9 0x198c3cf88378332 0x2136426872c9107 0x223e41f801708fd)))))) (q (q (q (q (q (w 0x1fa458c32104c1 0x106434448b780ca 0x11fa45dc88f1173 0xbb422c48bd89ba) (w 0x1b6e04b86da917f 0xf6a460c74107a9 0x21a432948c38e82 0x231e144834a918b)) (q (w 0x232611d812b03c5 0x96040802500fd 0x11f2465c3c10685 0x233e38a88cd8b1e) (w 0x2346134809b0665 0x100c469c5a10809 0xacc1cf48d58972 0xc241f4439f8746))) (q (q (w 0x235e23585ae8747 0xac16c80d100bd 0xae03e808102e2 0xfea02fc38b0681) (w 0xdc3c74171885e 0x1e3e20b862c85b3 0x1cba46cc4430981 0x155413548db874a)) (q (w 0x1b7c254455589c6 0x237621b84b48dbf 0x237e20180e30809 0x14aa470c3ed07e9) (w 0x29429548e38142 0xfb446f48e5815a 0x23a6157839c91cf 0xce2475c2870531)))) (q (q (q (w 0x2d406348ed8632 0x23c6139833891df 0x94a471c0a711c5 0x12f2435c21710d6) (w 0x42479c4890dfe 0x23d61be83890de2 0xd3e1a783510659 0x1dc21a8c4170cb9)) (q (w 0x23de12b8259013a 0x72a47cc3ed08f1 0xc419d48fb836e 0xdec1ff48fd8672) (w 0xd7c1a248ff8432 0x1c54195490186c2 0x241638b88689207 0xcca483c36f10d1))) (q (q (w 0x12f2484c09706e2 0x16bc2cf824b0fbe 0x84c23585870a92 0x122412d8259036e) (w 0xdec434459f847a 0x21a648086548fbf 0xd02467c8cf120d 0x1752480c0a904ea)) (q (w 0x2a40db81cb0422 0x21442582550c76 0x54c249490b8122 0x8ec11e823702ce) (w 0x84412681c904a6 0x154415586650bea 0xcea0a9c1b709ee 0x11f42cb84f71216))))) (q (q (q (q (w 0x242e18883e48927 0x21ac129806d09fd 0xddc10c83db0192 0xa9400086650bea) (w 0x32608f81de80db 0xa9622682830805 0x96c12c81f10375 0x7c604887708377)) (q (w 0x13fe1f2830d0015 0x1dc61da830907c9 0x243600a800b04a9 0x163a3aec75d0395) (w 0xcf2481c47d1206 0x27c0e5490f84e6 0x244e0bc81209223 0x95248ac0b90ba9))) (q (q (w 0x7840ee811f037e 0x2466143829e922f 0x206a48dc3990969 0x2a412a481b9032) (w 0x1f3432c491d810a 0x194c338806d0632 0x1f7c11d823d046e 0x1c5436e871d049a)) (q (w 0x163c2ca85510a2e 0x175410c847d0b2e 0xcf2036c655016a 0x247e18c87df84fa) (w 0xee4077877109fd 0x231446783650cb2 0x1c5412a891f0ca6 0x199c23e858f0172)))) (q (q (q (w 0x95227fc06d0caa 0x1b427f8085014e 0x2e43ef825489ff 0x23dc3298319123a) (w 0x195403684ff0c76 0x1b6336886906a2 0x77c0f5811706a1 0x11ec126820703ba)) (q (w 0x8f444e834489ff 0x19542cb855109fe 0xfb43cd44ff88fa 0x23404284fe8ee3) (w 0x54c48a44ff8116 0x11f42cb858f08d6 0x18ec0db825b04b2 0x54e03684a109fe))) (q (q (w 0x23f4235c3190ca9 0x7aa27fc2550716 0x1f7e0ee81df022a 0xcbc04b85d50452) (w 0x11f431d858f0e2a 0x11ec12b825911ee 0x20ec2c7491588ee 0x95c12c847d122a)) (q (w 0x1ca432a483b8ca6 0x95403684ff1076 0x11d41fc44ff82a6 0x197408f827703be) (w 0x9641978091082e 0x1c5448485d50452 0x18ec12b847d0b1e 0x5a410e483b91ee))))))) (q (q (q (q (q (q (w 0x6ee12688550376 0x168a3efc84b0fbd 0x6dc23e8211012a 0x8040fc87df0c76) (w 0x11ec43480c50186 0x13fc32c883b0ca6 0x168e036815304aa 0x17541cc846b0925)) (q (w 0x196441d86530b46 0x1b40a9825509fe 0x21341e6800a80db 0x5640af81f90ffa) (w 0x134c33385f90186 0x12040054153892a 0xc6447e839502b3 0x124e12a86670caa))) (q (q (w 0x2c16584350969 0x13fe151829f05d2 0x844198835b0499 0x168e12b8259013e) (w 0x22ec01f827709fd 0x187c0f286230cb6 0x19c411e85a30c76 0x54c1b881f90406)) (q (w 0x95c33385d50186 0x188c08f88ba82a7 0x187c05381e503be 0x1bc02344ff8452) (w 0x27439f86570272 0x83c42a852d09fa 0x9443dd849107b6 0x1bac2c38575049a)))) (q (q (q (w 0x1c542a8854109ee 0x964195856b0ac6 0x95c00086650bea 0x60db823d04b6) (w 0x1be0a984ff0c76 0x213408f811b0879 0x8a405381df0e5a 0x13aa2d1c49509a6)) (q (w 0x8d42b682510346 0x198c1078209075a 0x15d444e86d507aa 0x1c5432a855109ee) (w 0x168c31d832b0ad6 0xaa4037867109a6 0x95c33285f504b2 0x161a037c1530556))) (q (q (w 0xaa612d8259090e 0x4e40ce814b0c45 0x8f43e28251024e 0xaa425984d30ce2) (w 0x2cc36a803f040e 0x15442a0850d09ee 0x1d7c2b58563020e 0x95c12c809d065e)) (q (w 0x13fc31d8139836e 0x9540a9806f06ca 0x1b433484930ca6 0xb34005406f90d2) (w 0x1b520a9c3eb077a 0x95c12c809d0ed6 0x7e406182290c76 0x54c1f342a9840e))))) (q (q (q (q (w 0x199c1c984b701de 0x19520a9c2a909b2 0xe3c00582ab8de2 0x54c06182030966) (w 0x1bc32c84d90552 0x21a433384930ca6 0x1be12a806d0cd2 0x19520a9c4d90ef5)) (q (w 0x80e1cd800b0902 0x188a154c6670ea6 0x29c48b86cd002e 0x199c10143ad8caa) (w 0x10d40ac420388ee 0xeb40f286231176 0x54c32c86670caa 0x80c25a84770552))) (q (q (w 0x80406184710452 0x19a4434806f08b6 0x1202037c25500da 0x54e3338015011a) (w 0x12d421a872507dd 0x566046808b08f2 0x17541ea87171211 0xe541cd86590ca6)) (q (w 0x80612b8365071e 0x2340a9815909ea 0x72c38080c682a7 0x54e0a9865482b3) (w 0x7740f281a90c45 0x93412882110c76 0xe9425f85b30aa2 0xaa60f286228407)))) (q (q (q (w 0x8f432a82030689 0x23404280b90baa 0x1d42045c6710116 0x12540454203872a) (w 0x198a045c153090e 0x27c3ae415389a6 0x24221d6c25704b2 0x8f412685490e2a)) (q (w 0x1ca444e86590927 0x194c05c82570baa 0xd1c17880150406 0x2340428667068a) (w 0x1bc0458655040e 0x1be036866910d2 0x6dc10d809502b1 0x566168833c8117))) (q (q (w 0x80e18c887f0ea1 0xcea0acc1590675 0x80c32a42d190fe 0xddc045863b1096) (w 0x2d433685d50cb2 0x95448e86f28117 0x11ac434806f0116 0x1bc434808b0172)) (q (w 0x2d61e386ee8117 0x175445d80a70191 0x187c0f282190c46 0x129c31d82070193) (w 0x1da42c385a7036e 0x19c424489070ac6 0x11dc1908261016a 0x96c12c85f90902)))))) (q (q (q (q (q (w 0x19641b7806d0cd2 0x1bc336808b0ca6 0x32433640b58caa 0x8642ea40c9840e) (w 0x18ec06482550172 0x161c25381b5036e 0x19b412d82590912 0x3263b485a70ac6)) (q (w 0x16ea101c08d0689 0xdbc1ed8307114e 0x19b448387150aea 0x95400586530cb2) (w 0x80e32a86670406 0x241c10180c91139 0x19b4329865906de 0xa1c3ac40c98caa))) (q (q (w 0x21a405a80c88407 0x1bc045806d0cd2 0x2d62cf863a8117 0x19c4064c4d708fd) (w 0x122446b823288d7 0xe941df8671097f 0x13fe0db825b04b2 0x19522b6c23d0979)) (q (w 0x161e1f682b5050e 0x19722d1c3b90ca9 0x105420c86610b0e 0x1b433481e50c46) (w 0x2d40368669090a 0x22c235806f0cda 0xfa2036c06d0cd2 0xc643b1406f81e2)))) (q (q (q (w 0x2d614783488117 0x196409c83650001 0x227a000c47f09b2 0x196411e88230ae6) (w 0x4a41d2889d0772 0x4e404586528273 0x6dc25f889c8273 0x96e1d2825b04b2)) (q (w 0x96c147c6fd0c75 0x4e639781390c46 0xa24139804b053d 0x1034000865d0ca6) (w 0x121426981e70ce2 0x188a12dc63b08fe 0xfa624281e5082a 0x1b409c866d04b6))) (q (q (w 0xbac18f80108273 0xa843ac83470692 0x11cc1a3425b806e 0x96c203446b8522) (w 0x1984148846b097f 0x4e603686670272 0xa82235c4190cb9 0x100c0998587917e)) (q (w 0x11ac1f686e305b2 0xa2c24281e50c46 0x187e07783e68bf3 0x95c12c809d065d) (w 0x196e1b288c48caf 0x1b3626488370999 0x1952377c27307e9 0xc6442741398272))))) (q (q (q (q (w 0x77c08b81ea8e03 0x19741a5847703ba 0x1b432a84170512 0x8a412c832f0122) (w 0x163c38a89090baa 0x23dc31d825708fa 0x4e433488cf0cda 0x137a38bc65510fa)) (q (w 0xf4409c87170796 0x11bc25947178caa 0x233c43e86548e53 0xe94119889c8e5b) (w 0x19542c686eb0e5a 0x4e4334866d08fa 0x1d7623788c68e5b 0x1c74128846107b1))) (q (q (w 0x1cd42d985b10aa2 0x19c411e875d074a 0x194a243c487092a 0xd941cc83d5120a) (w 0xcfc16980108b63 0x33c47b86530792 0x1d4c25984af0c76 0xd7c1d286670b62)) (q (w 0x4410084b2867f 0xcfc06183c903f2 0x3433383a506be 0xb5c05a80108403) (w 0x199c25984b106b2 0x30c1b088c6816b 0x80400680b503f2 0x19a438b872d090e)))) (q (q (q (w 0x196a05ac06d0272 0x18ec2c787530e2a 0x7e632988f708fa 0xe6425980cf0675) (w 0x121c05a81f90632 0x4e4334871700da 0x101a05ac6550e5a 0x33e14583ed0262)) (q (w 0x94209cc43506a1 0x8f433285f50376 0x15442a086eb0377 0x11f42cb858f0b1a) (w 0x1354338887d11ee 0x31432a84a10cb2 0x806237834483f3 0x195419fc3b90e5d))) (q (q (w 0x1b603680b50cb2 0x209a05ac30d07c9 0x17542dd8097008a 0x95c12c80ef01e2) (w 0x16c61398340890f 0xcbc04b80ef0ba9 0x95c12c858f0e2a 0x196e18e833a8beb)) (q (w 0x94a332c0111219 0x199c33245f78bee 0x1c5e0bf843e8ccb 0xc74487472d87f6) (w 0x1954036882c8e6b 0x1d7e1f683f88ebb 0xb3c08f82770e59 0xee419f83e504aa))))))))) (q (q (q (q (q (q (q (q (w 0x175406c822901ae 0x23141978365012e 0x11f42c785f50e2a 0x95c12c86550eba) (w 0x9640f8832700da 0x23d419c41f184ae 0x199c42586550632 0xe2423987a4859f)) (q (w 0xb3c1a0890f00be 0x199c0f8865304e6 0x7c61de83e480bf 0x92a02fc05f06a1) (w 0x23dc31d42cf847a 0xf9a2fac05f0ca6 0xf4432a83b903f2 0xb20fcc5f5071a))) (q (q (w 0xd0406c80d702f6 0x72c1f280910622 0x7e4336821309fe 0x1b423e859709ee) (w 0xe3402f863b036e 0x1992016c0ef0bea 0x5ee1de80d78766 0x17540fcc1b70df1)) (q (w 0x11f42cb84f7005a 0xeb2016c05f0c76 0xe4433685d50436 0x19b202fc365071e) (w 0x135c26c86710b3e 0xe3c2d183e2875b 0x17d60168669075a 0x17e1c4805f0ca5)))) (q (q (q (w 0x19b402f84ff07c5 0x19a40db83ad0bea 0x85c3ee405f805a 0xe4407783e4842f) (w 0x19541bd887c89ff 0x13fc2ea821907fe 0x135c26c86710cda 0x13fe01686690b46)) (q (w 0x188c2fac2190f11 0x15ac2a8848303ca 0x19b42ea80970662 0xe241c783910ca6) (w 0x168c27f83e306ca 0x95c12c805f0c76 0x19a202fc02d0cd2 0x1ba241c02d08fe))) (q (q (w 0x5f421f406f877e 0x11e41ab83e489ff 0x9540df8323090e 0x17e413982770ca6) (w 0xfb43d282ab0cca 0x794311846b0cce 0xfa4330817b090a 0x17c26b83ad0c76)) (q (w 0xb4334848309b2 0x5ee18f834480bf 0x1e942fc82950569 0x79c20a846b0cc2) (w 0x199c23f848509ae 0x4dc02f802d0cd2 0xc2433242558942 0xd8c1ef847e8557))))) (q (q (q (q (w 0x1b412a846d08e6 0xb4334805f0556 0xaae26c847e84ab 0xb433482550cda) (w 0x95417580d684ab 0xeb414740d780be 0x188c01686690906 0xb602f830d01ae)) (q (w 0x17e01687f10cb1 0x118a06bc2130951 0x7140f342558b02 0x2441b28522851f) (w 0xc64139890f0672 0x1964109805f0ca6 0x19921abc655005a 0xfec1a282d70782))) (q (q (w 0x1b5c487833903b2 0x241a1d6c31904e6 0xeb4329836f0ec2 0xeb41ab863a875b) (w 0x195424284dd0cb2 0xd5e23f802d0942 0x19941d6c3c102f5 0x1b7c1b2833904da)) (q (w 0x17c32983190dae 0x10c425084dd0426 0x196423f83570cba 0xaa2235c655005a) (w 0xd5c235863b002e 0x11fc0168659090a 0xf0443e40178caa 0xa8c36b826d0cca)))) (q (q (q (w 0x79c32980510632 0xc1c2dd82fb00be 0x5c32a848509ba 0x11fc01684a10cb2) (w 0x17e33083e90c76 0x79c15a83ed111d 0xa8402880490c46 0x16ec242805f050e)) (q (w 0x196400b82fb060e 0xad200bc655005a 0x223c1f686e304b6 0x196433381e50c46) (w 0x17e32a8287005a 0x1c9212dc5411131 0x432982a98632 0x134c338805f0c76))) (q (q (w 0x19b432a848508fe 0x12fc15a405f802e 0x22d43294357850e 0x12140f2863b0002) (w 0x17c33084150c46 0x19b423f84d30ce2 0x19721f4c655002e 0xe0c19c8273081a)) (q (w 0xc641f482810cca 0x18ec00086530e02 0x1054311848503ca 0x19c432a805f0cc2) (w 0x11fc00b866d09a6 0x5e38484c08003 0xf6a02fc3ed06ad 0x2441b280b30f22)))))) (q (q (q (q (q (w 0x1c7448783e98672 0x165413983190a1a 0x11f432986550b2e 0x19a40168659119e) (w 0x3b402e446b8002 0x125425a8139086e 0x36441d81bb0ce2 0x2442ea822901ba)) (q (w 0xcbc48483650c76 0x96432988c511ee 0x11ac336806d04ae 0x1c542cb85410aa2) (w 0x11f42c686eb0b1e 0x4334802d0cb2 0xc641f4833c80bb 0x143438e805d04e6))) (q (q (w 0x11f432a85970b2a 0x4334802d0cb2 0x6000866906a2 0xa82016c2730531) (w 0xa2c201405d8506 0x37613988ec80db 0xfd209cc31f0fc1 0x244c1fa41bb88e6)) (q (w 0x9321a8c47307f2 0x90c41243e98426 0xd1414888b088d7 0x64422c44838692) (w 0x12fe0198120890f 0x13ba291c30b0fa5 0x42277c31d014a 0x5922d1c309061a)))) (q (q (q (w 0x12cc257817d03ee 0x21c0e981c2895f 0x16262c481ca83a7 0x1e2a2ddc31f1195) (w 0x1caa2fcc4890436 0x196623986538712 0x19760f284190bd9 0x199623e88710165)) (q (w 0x3da022c0450165 0x3de0058011002a 0x1e6a338c319121d 0x3ec3c946df88e6) (w 0xfb443b46f981fa 0x197402f86088e13 0x17b232ec1e50c22 0x197430681e5082a))) (q (q (w 0x18522f6c601090a 0xd2232ec5ed0826 0x1834396c3cb050e 0x1be430e86010cba) (w 0x185423e85970a82 0xe1407b45ed8bda 0xa8a07bc611072e 0xb341fa4611859a)) (q (w 0x18543a685788cbb 0xb6c0bf843c8c2b 0x1be61b6885a887b 0x15e62f685790be1) (w 0x18023a6c74d0391 0x1c4430e475d868e 0x3dc2e682110e72 0x3ec06e875d0502))))) (q (q (q (q (w 0xc642f685f101fa 0xc643ae40f78c02 0x103430682870c02 0x3de30080f70c12) (w 0x181207ec36f0fd9 0x134c26b86190fde 0x11fc3e2809d0c3a 0x17f42f685f101f6)) (q (w 0x3ee29886d901ee 0x3ec07b85790bf9 0x15e61cc875081f7 0x17b42f880fb0c29) (w 0x3ec07b85fc81f7 0x3ee16d871681ef 0x10ca16dc4951099 0x134c16d4433834a))) (q (q (w 0x5de1bc817685b7 0x173631a80510b91 0x17b631a804b0cd5 0x17c61b3836d0559) (w 0x73221ec43d01bd 0x3dc2aa45fd821a 0x180626a879e8aab 0x78e0f681ef03c5)) (q (w 0x22b20f6c6a910f1 0x130c23c41ef815a 0x1826269879e8c0b 0x4c00383b90905) (w 0x185614386e48c1b 0x138a30cc1b90da5 0x3dc31244e381ee 0x13b607b84ec8c3b)))) (q (q (q (w 0xa312c0f70fe9 0x3dc296400381ee 0x14be07b852e8a5b 0x43a369c0f71001) (w 0x3dc275410f81ee 0x1c5e07b886e89d7 0x8723a1c0f70e85 0x3dc29c421d81ee)) (q (w 0x3de07b85888a73 0x148600185210259 0x162634487710d15 0x13ea3aec09d0fa9) (w 0x42427dc04709c6 0x146a3b0c1cd0bfa 0x1dae07c851b8006 0x204c3b0813d003a))) (q (q (w 0x442b7413d813a 0x1d8634e80150016 0x7323bdc4ed0559 0x2542ec41098212) (w 0x4043ff478b813a 0x2341b080c28f23 0x72c011876a8187 0x57c116476b8392)) (q (w 0xa4420347d382aa 0x27c27c47dd8262 0x13e636e875b06f6 0x1b23efc2111221) (w 0x1eea036c42b0852 0x12240cd41298252 0x10ac21386ee8fc3 0x1fb604a85e48ddf))))))) (q (q (q (q (q (q (w 0x1796360891b0bc9 0x56c1fb84bf07e9 0x97a0adc42b084e 0x1dea018c031010a) (w 0x1ccc1fb44bf85c2 0x109c0b181610d52 0x84c2f247338856 0x109c21682070422)) (q (w 0x8f442286c48bcb 0x1fbe214842d046a 0x1fd6104820f0a5d 0x6c23ffc7230495) (w 0xdac2514801826e 0x6743fc44a38916 0x209601d83469047 0xfda413c3b90685))) (q (q (w 0x4d2416c42b084e 0x584214840500da 0x20b445d406d8856 0x1a740f281d10c66) (w 0x1a3c18c847909b2 0x11fc242842b085a 0x1d543f687d482c3 0x6d40b181d3047a)) (q (w 0x1a3c18c84790bca 0x1b14242842b085a 0x11fc0b0864b09a6 0x79420a863282c3) (w 0x1a7446f86b302c7 0x1214215842909b2 0x6ac09e41d188fe 0x143427b82510166)))) (q (q (q (w 0xc54196856b0aa2 0xd9436883a5068a 0x1f54103820f096a 0x744325809d036e) (w 0x199c213842d047a 0x58433f84d30d8a 0x1a3c23f84d90d3a 0x6dc094876a82c3)) (q (w 0x122410982170eee 0x1b742d984f70a82 0x74611e87e10b5e 0x10a420281270f89) (w 0x22ec319442d8856 0x135c34e848503ca 0x14e22f2c47f07e2 0x42c36c876b9192))) (q (q (w 0x15642468547021a 0x1a3c3f787db049a 0x17943258213036e 0x1b04333841d0862) (w 0x10a446a86b302c2 0x58c242410d8856 0x10ac21488d50d66 0x1fc4377867e82c7)) (q (w 0x43435481630c96 0x58436084d70d3a 0x1034359410d88fe 0x58e24281e500da) (w 0x10b420ec1d10d65 0x84c3bb85a90a82 0x122433381630c96 0x584360810d0d8a))))) (q (q (q (q (w 0x18cc20a86b282c7 0x12140f2806d80da 0x504202841c885b 0x20b4216864b02b6) (w 0x43436281630d52 0x10a40b086c1090a 0x94a086c6670856 0x26429c415b8e3e)) (q (w 0x58e1b5888682c3 0x1ed220ec23910f5 0x14bc3b944298352 0x156624485aa885b) (w 0x1d3a2d5c77307b1 0x192c33f8107013a 0x1aa439986ef07ee 0x4f405945e5882e))) (q (q (w 0x13ae275851c827b 0x4b228ec44311e5 0x8e429644eb89d6 0x109c2f24239847e) (w 0x43435e806d0856 0x13dc38a83ce80db 0xf3e092814a821b 0x1552213c48d0949)) (q (w 0xb142aa442b84ae 0x107c21284e8891b 0x129644d8408883f 0x9aa213c20d084d) (w 0x123419745558a4e 0x113c300448d865a 0x59603681648bcb 0x892111c06d0445)))) (q (q (q (w 0x1b43d2422580da 0x192e03687a68c67 0x2a333c06d0ff9 0x1b4008400b80da) (w 0x5603680148023 0x12ba33fc06d1101 0x1b41ab44af80da 0x17e036805e86af)) (q (w 0x1e422d1c06d0b45 0x218435f406d80da 0x1a76005857a8d1f 0x154a354c23b0a59) (w 0x168c0058553802a 0x215a359c30d0612 0x158235ec30d0612 0x1b0600580150022))) (q (q (w 0x1a7600a80110d39 0x1b1600580150a55 0x722377c24502c9 0x442a9471f88ce) (w 0x83c29645538016 0x27432747338412 0x1e4610c85d08eef 0x133a3d2c09d0c85)) (q (w 0x9a419747a7848a 0x132617984c88fb7 0x72214ec2cd0539 0x1b12085c20f0216) (w 0xdc42f541c98022 0x8ec0d187f88d8b 0x1fb604d84ec8fc3 0x3e20c4c1890495)))))) (q (q (q (q (q (w 0x7340e580f982da 0x1fbe3818404839b 0x17723fec0970bcd 0x3ec01a482d812e) (w 0x134c382483787f6 0x20ee089881e8e0b 0x11aa422c3810b15 0x162a235c165093a)) (q (w 0x10dc0b2449d878a 0x93e0d5824e9097 0x1612112c22508d5 0xe4400a446b8aa2) (w 0x1fb43b9484d8702 0x21a60d1825090b7 0x187a229c45309a1 0x1134300486f8726))) (q (q (w 0x21161c8884490e3 0x62224ec3cd0939 0x7140f44189847e 0xa8c174829283d3) (w 0x11742744293853e 0x15242d484bd0496 0x14c43ad84f70dd6 0xfea43bc1cb08bb)) (q (w 0x52a43cc11904ee 0x162a0b9c11302e6 0x1c3406b487b861a 0x1d0a43ec37b0fbe) (w 0xdac3a1487f888a 0xc1c1ed488186f2 0x1fde12187f6911f 0x52244cc3bf0c3d)))) (q (q (q (w 0x9420a4c0ff0202 0x19c040489b8356 0xc1c390889a913b 0x1aa611b86a88e43) (w 0x7f2414c8290a79 0xbde22882f505ee 0x125426582f50cc5 0x227e27b81ce8997)) (q (w 0xfe2456c06902c9 0x1e3a458c277023e 0x105c34b478f8836 0x23162278404916b) (w 0x18ba465c41b0c41 0x4643af48cf8836 0x1fbc20348f584ee 0x123632b848c8fdf))) (q (q (w 0x3e639f80f90da9 0x231232bc4130d49 0x1eca462c16500da 0x16b441047b384de) (w 0x208600281208b5b 0x23de24b83870969 0x352121c2430ddd 0xc2c03e40d582fe)) (q (w 0x115622a84e482ff 0x6c21ecc2fd07b1 0x63e041807d031e 0x212a0d8c44710fd) (w 0x88c25984b70932 0x115626584548ddf 0x1cca0fbc1f70459 0x16c16e422d8346))))) (q (q (q (q (w 0x10d4137839b061e 0x132e2d687d485bb 0x23604683610649 0x6dc11e87ff0395) (w 0x96612c861c864b 0xbda12bc2570f5d 0x8a43a242f7889a 0x13e610d84f886c3)) (q (w 0x16b633185e5095d 0x2a2f2c46d0969 0x93230ec30d0612 0x4cc37144cb8996) (w 0x9dc14f41338516 0x89424e87a68cc7 0x14cc44d449d8c2e 0x9142294533860e))) (q (q (w 0x19c0bf4617879a 0x17423d3c05902ff 0x96c46447af812e 0x12f212dc23d0896) (w 0x1094210842311ae 0x112e04b85e08847 0x1ffe0d281a30a5d 0x5920f8c30903e1)) (q (w 0x98a423c64b108e 0x212e00880150016 0x12ca32bc4170cad 0x105c2ef487f88da) (w 0x2416209864691af 0x241e1c183950391 0x1d56051831d0ea9 0xd02280c5010a59)))) (q (q (q (w 0x8b4128490d805e 0x244611c822d849a 0x162a092c1790249 0xf3a489c383072a) (w 0xf3e243815582aa 0x8c211cc1a50471 0x14b248ac3ed0232 0x94a48bc20b042a)) (q (w 0x16b211cc24d0472 0xefe24a84d5077e 0x244411c81510e65 0x8e60d0825082a3) (w 0x94a2d6c3110545 0x73e10781cf02ce 0xc9610781a50649 0x972488c1ab0bed))) (q (q (w 0x9e415e8011002a 0x79c242427984fa 0x207421c816484fb 0x1f6030807c9237) (w 0x247616482ed0021 0xe0c48fc31b0671 0x248e18483e29243 0x982492c30d07c5)) (q (w 0x213c2ce4927857a 0xeee1dd88708b3b 0x9421bac37507b5 0x1aa20cfc23b033e) (w 0x21c6129824d034a 0x14aa1bac30106e9 0x1efe07688590f7e 0x722021c0430125)))))))) (q (q (q (q (q (q (q (w 0x21a2049c30f0616 0x149443889170476 0x176185805c90d3 0xfd244ec30b1139) (w 0x1782164c2cd0592 0x2c13049298826 0x3fc082879a9257 0x24be18d880e925b)) (q (w 0x18e2485c0f31215 0x1c642d24931847a 0x1c663ce832c8b4b 0x1e7624481b710ed) (w 0x1014201803b0269 0x21de26a88828077 0x118a499c17b0d21 0x11fc499446b88d6))) (q (q (w 0x5ec48885c09267 0xf9c10380f11266 0xf9e24b837f0966 0x91a02ac50100a9) (w 0xa041a142478332 0x24461da89228a03 0xe8a280c3b50a01 0x11cc1a143a3876a)) (q (w 0xebc1f3493387f2 0xea422284c0926b 0x2cc00f83328983 0x1c542be850d0136) (w 0xe1449749378aea 0x11341468402925f 0x21ac43286d29273 0x1c5e46887169277)))) (q (q (q (w 0x12dc25a849509bd 0xfe4014814a91a3 0xfb420140298232 0xcb400f8258927b) (w 0x215249fc0b30666 0x9841a146ff8dfe 0x84c3a6494184be 0x40408284068e9b)) (q (w 0x1a724a1c603050e 0xeaa4a2c3c70782 0xedc30043ab8ab6 0x4c14081028ab7) (w 0xaf2081c00f0012 0x3fc3db46018792 0xc7c15e4947820a 0x40e4a382810206))) (q (q (w 0xd1c1a4831f0c01 0x2d2081c9470206 0x10d421e40b58722 0x164a15ec39b096a) (w 0xfdc21f810501fe 0x10f608280ff02ae 0x104c21fc9430c1d 0x3c00980090cd6)) (q (w 0x18061b488b28b27 0x6ca21ec43d0c15 0x55c0a6814900a2 0x3fe0ae810101fe) (w 0x40611d82370a71 0x150c0a4c40d087d 0x4c004800f125a 0x1034081860a829b))))) (q (q (q (q (w 0x157c4a1861b0ac2 0x15ec0a685ff0fe2 0x2400980ff03ca 0x10fa07fc593001e) (w 0x4c07f852b082a 0x1b3207fc00f0012 0x52421e41038936 0x3fe07f86070556)) (q (w 0x3c07f84130cd5 0x2621f80090026 0x94a007c3b90c3d 0xc442b240138356) (w 0x49c205856081ff 0x5361b584a68293 0x21220abc051053d 0x576004826104be))) (q (q (w 0x205c46c84410291 0x2412f82630f82 0x8f412885470dd6 0x6ce1d289408293) (w 0x155c00481a90292 0x240d9440b82ba 0x6ac0ab857e8367 0x102c29581b30292)) (q (w 0x155c004825f04ba 0x26c001414982ba 0x100c0cb845882af 0x524442415d880e) (w 0xac415b82bb0367 0x135c44c42bb8012 0x10f626a83e68817 0xaea21fc65d0c65)))) (q (q (q (w 0x168c00a85618016 0x12403e457f861a 0x12a43ca878880fb 0x206a2ffc2190b27) (w 0xdbc36546078506 0x187e1e4813e8c1f 0xce447e82730245 0xce019890c8cbb)) (q (w 0x19741a8c27306a1 0x243a019c0330246 0x16a406b412386a2 0xd54178827886a3) (w 0x197618c8483068e 0x205e20182f50685 0x226617982f50691 0x22ce1cb83850015))) (q (q (w 0x5be0b7816b0bed 0x1d320d3c31d034d 0xe342d8474d836e 0x24b61d7817a921b) (w 0xcea4a0c3c304f1 0x11cc1fc4943870a 0xcea4a3c273121e 0x15d24a4c31d014a)) (q (w 0x10aa086c57d021a 0x10c0658333058e 0x25c28585150ed2 0xfb4469893c8087) (w 0x6dc04a87d491a7 0x253610c823d1297 0x5de1b781771185 0x253e15782b90741)))))) (q (q (q (q (q (w 0x19fe33f82810015 0x1c6c2bd881100d9 0xfb447a87dd1076 0x20462de88cb120a) (w 0x239c1f6889902b9 0xbb43034951850e 0x181e201815d055e 0x181c4a9c4730e49)) (q (w 0x1934143895112ab 0x5c23087c092a3 0x255e1a2864088c3 0x9dc08c867f1265) (w 0xc7c19082610f66 0xe944ab872f08e6 0x1884322823d08c2 0x191c2da8415081a))) (q (q (w 0x1364328864312a2 0x2044326847f0e16 0x1a72408c5f30c82 0x25461aa82eb0596) (w 0x1022440c4451101 0x20443274957889a 0xc840a44811864e 0xf0c33f834692b3)) (q (w 0x17cc18c8701027e 0x1904408863f0c9e 0x256e00280ae9023 0x17fa4aec31509e9) (w 0x140434e495f86f6 0x209a4b0c3190ca6 0xfc4303882788e6 0x258e30a8961050e)))) (q (q (q (w 0x1c2409781450b0d 0x258c32284850dc6 0x191a4b1c27d050e 0x191a310c621082a) (w 0xd4a323c287081a 0x15721a9c6e108ca 0x1572180c2fd0602 0xd7423c46e185fa)) (q (w 0xcf21aec087068a 0xc641ae833b0cba 0x254414c465d87da 0x374482866f050e) (w 0x24124a8c5bd04e6 0x185434e4965850e 0xc641a149678612 0x9cc239863292d3))) (q (q (w 0x1284408496b921e 0x110438485b492db 0x9cc33f829892df 0x23d415d49718e02) (w 0x25d622d847892e7 0xa1c1f68197080d 0x1ba16ac2d508b2 0xedc43b406f8622)) (q (w 0x25de44c852290ef 0xcaa4bcc3ed0fb9 0x1d0a12cc09b04b2 0xa441a3497b883a) (w 0x4fc1d789608523 0x204425084b909ba 0x2544326496188fe 0xe14406496192c2))))) (q (q (q (q (w 0x256e006895a901b 0xc619c803106c5 0x1a761d783b50d39 0x1e7a03fc06100fd) (w 0x125426684af0332 0x1e7e1f6883a895f 0x51c20382970ebd 0x1d3a14bc3ed028a)) (q (w 0x2662798099003a 0x176a41dc30f00f9 0xb14215497d812a 0x1e32162c32f065a) (w 0xc8c3cc497f8646 0xfdc0be81de8f33 0x8c412e4981823a 0x47c15d423187f2))) (q (q (w 0xc7c3e342318462 0x28405382ba8f8f 0x261614582ba9307 0xcf419c838512b5) (w 0xb5c31949878636 0x61c16187429313 0x2194129824d0952 0x6fc15d42c390d6)) (q (w 0x262e0f0811f03ba 0x15ea12cc2590665 0x1e543e8457b8642 0x92e11e82190496) (w 0x10f23cac413119d 0xe24492443d8762 0x3fe07880fe919f 0x742406c31b1019)))) (q (q (q (w 0xa3440b41d18b3e 0x205e18689668b3f 0x24ea15ec4950579 0x2184161493b90c2) (w 0x33e06789728587 0x2ca430c4130d6d 0x12243f249678fda 0x1bde10d86f68fcb)) (q (w 0x1c6a4b9c27707f1 0x26241a0498d87da 0x16c41d498987da 0x196e051865a9077) (w 0x3a4c7c3090d81 0x1a2a007c4d90726 0x263c1f249918772 0x1a2c1c980ef0f62))) (q (q (w 0xed41d786c0931f 0x2d21d7c68b131e 0xebe1d7899101de 0x154a1dac1450541) (w 0x1b0607780b50272 0x206a2c1c5830772 0xabc140830912d2 0x252c36085e89037)) (q (w 0xee411e881b0b06 0x19643ae86828d83 0x9bc151814707f2 0xc8402582b68cb3) (w 0x19fc28088190542 0x5ec35986590aa6 0x7140f381b70c36 0xc8439782b68aa7))))))) (q (q (q (q (q (q (w 0xa0428083091032 0x121436085530b06 0xade1dc823d0c36 0x193c15b80c90d95) (w 0xade31b848503ca 0x1a4a2a9c1ab0f69 0xa1c41342b7856e 0x1a4c15b813706ae)) (q (w 0xade15b84150d6e 0x2402037c4d700dd 0x2d433f4583871a 0x2f41c083628c37) (w 0xc6c1be88f08cb3 0x9bc14e83f48d67 0x1b0615485d8853b 0x201240dc2850541))) (q (q (w 0x18043b948058516 0x9ec1a046018862 0x92e1bd824a84f7 0x1a74413c3210689) (w 0x191413b826f0292 0xa8415186470512 0x154c2dc831100a2 0x18842b685b30aa2)) (q (w 0x194424489630b6a 0x2044320847f09ae 0x9dc02782a28b6b 0x17cc0bd867e8b73) (w 0x128423f84dd128a 0x25141a485b51022 0x2044250847f09ba 0xb341fd417b8b6a)))) (q (q (q (w 0x9bc3ac8299028e 0x21e416685b88be7 0x524190870e8c43 0x5ec2f982890c42) (w 0x1284242847f09ba 0x22f20a4c5b51022 0x128432383490796 0x52432285b51022)) (q (w 0xcc36f414984fa 0x52432040338672 0x5ee04689748293 0x1382087c23f021d) (w 0xdbc408423f892a 0xb0c1ed45b587aa 0x1902161c3770432 0x25bc322462192c2))) (q (q (w 0x1b744b6864f0fca 0x11f411e858f11e6 0x188431f836f0c82 0x524326896d0c9e) (w 0x1c742da46218c86 0x524326847d0b2a 0x16d44a8863e8b6b 0x19040a4864d0c86)) (q (w 0x18fe31087128b6b 0x1f8421885551275 0x163c36e85970aa2 0x26c251888708fa) (w 0x2174170893f0aba 0x18ec324836f02ee 0x165c28685b50c42 0x1c742c786dd0e2a))))) (q (q (q (q (w 0x190c31f847d0b2a 0x128e40881490c9a 0x1932081c2b90205 0xd24320814912ca) (w 0x128c3288641076e 0x16e42bd85008aab 0x19043ee881702ba 0x193446585bd07da)) (q (w 0x155425c84a30292 0x524482864c8947 0x193448287d70946 0xba444241498292) (w 0x1a222aac2cd0947 0xe3c442457b882e 0xdc434145b586fe 0xf241e181ec8b73))) (q (q (w 0xbe2310c6890b7b 0x188203bc03900ee 0x34c40e462180b6 0x150c24f80bf0382) (w 0x19403081ed02ca 0x16c02c860b00ce 0x3b4074862100ae 0xba401e40bf8c42)) (q (w 0x64c0c680770102 0x182c1218165048e 0xf40af81fc807b 0x39201ec60b0486) (w 0x3b401e81ed017a 0x16405f862100b6 0x150c05c80e4807b 0x188402b80ed007a)))) (q (q (q (w 0x23c0688362807b 0x150c19181ff03f6 0x18407081ed02ca 0x2fc01e806700ca) (w 0x16402d80570c42 0x3b441d403d8c16 0x1de1e0810280c3 0x3f2047c0a90de5)) (q (w 0x189444940bf813a 0x34e19f82ba81a3 0x1e02070c3b30cb1 0x1cf207ec21b06f6) (w 0xb0425f415f8712 0xf6c0598317003e 0x25c4158909105e 0x1c542cb850d06e2))) (q (q (w 0x11f42ca871d0b1e 0x7b64298716831b 0x7f61b783770bb1 0xd0a0ffc09d0cf5) (w 0xa1c16a83210cbe 0x1f7424282bb052e 0x5f406a424787da 0x153a06ac17507ee)) (q (w 0x2382021c7890086 0x1dc413981d91312 0x11ac1294175890a 0xba6104861882fb) (w 0x23e2235c7990029 0x12fe24d849f8646 0x1a1a2a1c4d91269 0xadc350460b89b2)))))) (q (q (q (q (q (w 0x188644881508c33 0x18ee480865b0575 0x18fe14f82750575 0x522303c2870c0d) (w 0x2543c246419176 0xdc2c346438422 0xfb437182b5032e 0x191e0db87ce8c8b)) (q (w 0x181e19389530c0d 0x254c1ab46498d2a 0xa5c097858686af 0x234c242805f131a) (w 0x161e34a82870c92 0x1a542c382a90d09 0xd0405681e68b0f 0x2c459827a815b))) (q (q (w 0x102448e82a084f7 0xa2c0258131053e 0x2a415d46498c76 0xa44054c5790eaa) (w 0x193e11e879c8c9b 0x23e20d8c20f0361 0x2632328c4990382 0x1e7c190865100da)) (q (w 0x1f1409388a48ca3 0xec38186448cb3 0x540d9403b87da 0xe3c0d9c00b0022) (w 0x1a7618d89428cbf 0xd4236fc2d90f91 0x13721a8c4f706ee 0x134c25746f39092)))) (q (q (q (w 0x1c3e1cc85da8e07 0x127a389c6fd06ad 0x221415d8497037e 0xec3d9813308a2) (w 0x1bf41f688e71162 0x136438986870e16 0x18a434388bb08fe 0x11fc37e84d90e26)) (q (w 0x229c41d82b08267 0x127e00885608563 0x5943af81d70409 0x224442898104de) (w 0x130c26384bf011a 0xfb43018605089e 0xad417984dd037e 0x2361f688b10abe))) (q (q (w 0x9443b381570d51 0x6a4219857d0aa2 0xa7c17d826510ba 0x23414582d90dbe) (w 0x22ec1b783ed11ce 0xf4433a86290d1a 0x121423f86fd0002 0x2360a481330d26)) (q (w 0x22e40abc6451279 0x2e407541d78c52 0x110420281950326 0x1bac36784bd074a) (w 0x22c412f84290a8e 0x106434483ed0076 0x92c2ed81d70516 0x161c0d48489047a))))) (q (q (q (q (w 0x1a1c33a86290192 0x4cc34986fd0c06 0x4ce30e88188077 0xd5c0a4808d0075) (w 0x19ba01dc1490dfa 0x22e4314408d8772 0xaac37e808d02ea 0x24aa046c1490076)) (q (w 0x64e18683090b46 0x131c262806b01d1 0x229c26e80f511aa 0xa0c13d800b072a) (w 0x11fc37e8261056a 0xcdc18e831b08e6 0xb6414f406b8012 0x2c49341958516))) (q (q (w 0x177410c83fe83af 0x654035427b8c32 0x7ba035c473066a 0x97a16cc33d0012) (w 0x10c42ff425f8012 0xd64277430d8bba 0xb64136825f002a 0x1ac37a82830516)) (q (w 0xe14186861885b3 0x1a5a186c3650706 0x1bf431582730832 0xd5c3434335834e) (w 0x22ec1ab8628866f 0x69c13986fd06af 0x10163c8863686b3 0x22aa19ac3590669)))) (q (q (q (w 0x5d445d8629104a 0x11fc37e84d30576 0x55c1ab43598dea 0xb6403586fd06b2) (w 0x52401d808d066a 0xbac337868682af 0xbda1acc2cb0022 0x113426e839901ea)) (q (w 0x9b401b80110812 0xd6414c88050542 0xc340ba8696806f 0x18ac2b780370706) (w 0x1bd416c833502ae 0x52423f86fd00d6 0xcda01bc08d0076 0x9d4056406b8dfa))) (q (q (w 0xc6c48e8402815b 0x55e19d834108e6 0x1dc445d808b0c51 0x121437e815703b2) (w 0x55c016835682af 0xad2016c06b0dfa 0x2b44a4802d04c6 0x2b44c286fd090a)) (q (w 0xec04680371292 0xb60a486fd090a 0x127a01bc2190bb5 0xee1c8884d0702) (w 0x1dea035c445002d 0xeaa046c86d0df2 0x440eb40ad85ca 0x55e24487968023)))))))))) (q (q (q (w 0x5d634988a90bb5 0x10aa0cfc19f0a59 0x117c4bd41d78136 0x1ed426081a50346) (w 0x8f442086f907b6 0x16bc2ba85490002 0xb6644483d484c7 0xb6c2ed83870365)) (q (w 0x8d43ae82070422 0xb40db8153095e 0x6ca0a9c4d30012 0x134c16d84b306aa) (w 0x4341ea42db892a 0xb6c11185db06e2 0x113c2268153074a 0xb6a086c009005a))) (q (q (w 0x8d43ae8207079a 0x6dc08684e50c12 0x7b2086c4d3005a 0x684369415386e2) (w 0x824059862509f6 0x4242fe816d0f6a 0x142c2a386d51026 0x14f429f86d90eb6)) (q (w 0x1a2404e81b70002 0x17c40f641a1805a 0x153c1d487150e3a 0x62c3da87c10a92) (w 0x1e4c29084ed030a 0xff408485fd047a 0x1a2404e81b70002 0x109805a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,27179630596),(4,163),(5,119860593524869),(7,1139547610023649437),(8,981900731069595794),(9,21475328017),(10,119860593524883),(11,4685968444013859700798),(18,7674638256168252850309),(20,8449626696043126374533),(21,66800826099900788803485832),(22,16711999540),(24,41542878107970445532528149560772698246),(25,8449599694788139319464),(27,117658214178877),(29,123709890871453),(30,1026907036435193956),(33,3689763192640899457053),(34,153934379515921),(42,262466260059102798556430442500),(46,127007485730952),(47,127008962699432),(48,112710479126663),(53,4685909895568496910398),(54,1040433780048076967),(55,140204444491921),(59,1153061707776221399),(62,936836693155217543),(63,7674638256168252833927),(69,14430150791),(70,7140101458947501095692049687527465),(71,117112082505861),(73,981899629007347752),(76,153939748495365),(84,1139528917520195718),(86,33551602636447383093346370),(90,1013431975707672733),(95,563003285440004149),(97,116010960257179),(100,17114800353),(103,127008962322578),(104,38387305919409498479935492),(105,123709487726724),(106,69219341880469543971930260),(107,1711436585126035509),(110,125908847091925),(112,1126023616599310493),(113,1121523314164293729),(123,6247244621162532862840330510303236),(124,93098061459272188368846852),(125,16913375373),(126,11400650854581838192669),(127,123709823836305),(128,477417848613208068),(129,1153061707776245979),(132,51513832435387378232394358831778111573),(133,1387164214124494893),(134,77078356174457222090989653),(135,14352138904777051815980),(144,810742502202318980),(145,8449568151446926557316),(146,1067478468093321348),(148,1396172513494868009),(150,1324114368627277863),(153,123709689479301),(154,95668787273862),(156,1794263),(158,51180957122878039484633643900955951120),(159,14899929301),(164,1474612),(166,14020088513048997437500),(168,1819630179841818677),(169,871612550262739617529641279508),(170,564555066070058200467288162436),(171,572025878662856733),(172,117112082899092),(173,436900847075950640),(174,1144041314113405126),(175,123709353992340),(176,32038969451243321323520021),(177,1531292598890307652),(178,102266259734690),(183,8121065517),(184,125907236061293),(185,8449626694393858932872),(186,1135024764311560289),(187,114860497212376374477234253),(189,9224389968032534266011),(190,495455338007855152),(191,932333093527847048),(196,14094753694022032130095),(198,4464589500730231504925),(199,62870489056614781230874760),(201,8302016733900568805522),(202,127008761217159),(205,1720444884832018494),(207,14906410421716085211177),(208,770073968591200242078501912661),(211,117111143178387),(216,2576140874392338474293129025896501),(217,14631420108),(221,129757741736132),(225,102266662445202),(227,227799103071384261606796066828),(228,981897982156013608),(230,762659319474213650280250245124),(231,1441321209106374676),(232,69827377815605),(233,102266997989525),(235,450406697082069013),(241,170428396429350),(244,16644513845),(247,7859209291242790887558),(248,123709823770784),(250,130870721258093759498174490),(251,860291444757594268),(252,20669964317),(254,954848891298914397),(255,1035944469373296661),(256,16846143703),(257,127008023093384),(267,208915598884909),(270,307041168527758110209454997532),(273,1139514621251829917),(274,9408654724793481052317),(278,1819630178432172085),(279,138551150149788),(280,69219342060625074274320518),(281,210015244755038),(284,175926021578769),(287,1157565308813115616),(289,140200551743650),(291,628948804407828314970479992964),(293,572025877857435677),(295,4612140932571448442897),(298,1914090322020401200),(299,32040223973969267557703684),(300,102762605791365006472347716),(301,572013783833526319),(302,887298196832829572),(303,109411205955716),(304,950348591616016516),(305,15348263084759649583189),(309,1459221259950268420),(316,1031444175731146949),(317,76171514123162432324763740),(318,16711581864),(319,1026937276964839556),(327,12416516149),(328,127008023134343),(329,1035945575193837702),(331,1040457420420489353),(334,1031448573240721544),(338,140203236540623),(340,15503909077),(341,16980582625),(342,15053020595190753755202),(344,7563894741332017692817),(346,1040455772025454726),(347,138555177050236),(349,9798992004),(350,77078355976275195363303572),(353,7708187255893969360900892949757981),(354,12544236376819979419652),(356,125909249695949),(359,175930383761456),(360,76170591758968490734878868),(362,1144045712361316558),(364,4685968444013859799102),(366,1139536613564719249),(369,14094897809210108289103),(372,169330495414325),(384,38085074464505842125905986),(402,69822545502228),(415,15101255815),(423,1531276106215890964),(424,11400650846886062104605),(425,37782916796577930048872468),(429,2793793),(430,8338914727846705537171),(432,1139511872942481555),(442,193520556679197),(463,1135030266232471708),(465,1153045214095073440),(469,32040076422541273222185026),(470,17114554583),(471,1139537164662710374),(474,936857586560737447),(477,1148557008704381135),(479,9408979015306290364578),(487,42207836926629275949386845703558463620),(492,193520556818511),(499,1153060607929073883),(500,175930249560117),(503,15436906723),(511,69827377725500),(514,1134999475543580712),(517,1148554809278431389),(526,210015244632123),(527,208915598762037),(529,572015982051573810),(531,208915598770235),(534,262472608100405034161413668908),(537,8389361709),(541,138554371768524),(542,140204712927451),(543,1135033015347060932),(549,1035913683047981077),(553,9408965499558397722799),(554,9445881522747927412910),(555,139654017630382),(556,139654017433774),(557,12081062043),(558,93394205601241853764010037),(560,572017632325910590),(565,8338856175002692501651),(576,14430126287),(577,1040453574143000708),(579,139654017433777),(582,102762384398909273620512772),(585,4685909890619889123357),(590,5192928282917045557590630790832248),(593,981902380538364103),(594,115460939060763134205345854),(597,18858098736),(605,175930384293947),(607,9408879935014573588627),(608,1720444883154100286),(612,9445881521098123239623),(613,4685896367176086364180),(625,26105888772),(627,1878069772278399068),(628,1711436586065690677),(629,32040297616812779986288679),(632,15385147558008749203476),(633,153935184723973),(634,14430126175),(635,3547445),(636,1878069769794920477),(637,297259566712823812),(638,3318025),(639,138554371571901),(640,123709488251087),(641,3481873),(644,3449113),(645,3514649),(646,3547417),(648,3416349),(649,227806659927749087301724176396),(650,3514653),(651,3547421),(653,19663437828),(654,572025880273805374),(655,3252519),(657,1071978770998018193),(658,14942340130748496445506),(659,3252549),(660,15790975927630359339028),(661,756685010740740136),(663,1842030525603495980),(665,53332488470545),(666,1391681011582730300),(668,3911007013090755969028),(669,999887088206897294),(672,3547447),(673,1139547610023682263),(674,990910129817165981),(680,3547457),(681,21475876881),(682,1067472972817244359),(683,1143994578694602878),(684,1720444885033345118),(685,1148557009174143191),(686,38085074455495893286748226),(690,1013430876867526816),(691,68725651447861),(692,6641584539998488272936),(694,210015244730478),(695,1008886589873487968),(696,1837537923575791694),(699,2892057),(700,1139528917520195732),(701,15302574201),(703,123709689569486),(704,3481969),(705,123709353599109),(707,139654688727166),(708,963887429252333668),(709,1117012568181407864),(712,3121529),(713,563009333223718953),(716,11843372695856515293204),(717,562996686222655517),(718,77380587633862830148198610),(719,1040455773166649551),(720,1121523314164293758),(721,123709689569415),(722,3121273),(725,123323420585954960468557890),(726,123708212650120),(728,125908847075476),(730,1139534415615672526),(732,9298113844446847803421),(733,140202431144134),(734,1026943325017047140),(742,1116968032187777040),(743,138553766936697),(745,98966516506685),(747,125358553636948),(754,1139540463332327612),(758,9150242661430939549736),(760,123314344747336099095494722),(761,1031437027898761385),(762,175930249388061),(763,8120664112),(764,14020097521897922011165),(765,270245118056202276),(766,11363649242107861958661),(767,563009333223563293),(768,1010273924621897149609019056194),(770,9482775003198496850098),(771,1144041314247696469),(773,1157564209166991456),(774,127008694263955),(775,9372080965826292457557),(776,130305886814344),(777,210015244501051),(778,127008694296791),(779,140204511453359),(780,138555176222816),(781,557140121105158535093331165341),(783,14430150863),(784,792320012448562785433919438901),(786,26642759684),(793,1135033015347019972),(797,120960574529670),(798,1008919579517386888),(799,959375582080073862),(800,125350835552297),(801,55528894308381),(803,169333179719700),(804,8523386673832897355933),(805,1139514621721690274),(806,9335092951022751596701),(807,572025876179755028),(808,9335092958719466872979),(809,123709354033357),(811,15436906617),(812,93700274415813142917406773),(813,120960574529683),(814,571997517233660919837176782980),(815,1139534415615705294),(817,125907370049669),(818,8120336392),(819,9445881505701738938530),(821,1116972980930379896),(824,125908511531156),(825,136354744402004),(831,981902929958592674),(839,208924121587804),(846,120410818715796),(852,222108462866476),(857,125909182669013),(862,1144038015041675390),(864,1040449721892241436),(866,9371648620262064889941),(870,9445881521098660233422),(871,1720444885033271358),(872,38386973864503724162400276),(873,1783483730447679532),(874,169330495422517),(875,140202162667727),(876,3383607),(877,1531292598487629853),(878,3416445),(879,127008761315463),(880,311992930013231858695421919298),(881,127008962560166),(882,123709756727494),(883,138003474981012),(884,1148557009912430812),(885,3383679),(886,3137917),(887,77380587539282836839481501),(888,15101255887),(889,9482761484152539332806),(891,1387177408264028189),(892,193520556744781),(893,14430027923),(894,16711590057),(895,1396185711593791535),(896,139102651064525),(897,9408979025201693687970),(898,1148557009912299708),(899,4686035998008270356542),(900,130857387729111),(901,17114833145),(902,3121461),(903,1139532216122646556),(904,17114521813),(906,3416405),(908,102770058275970783923052564),(909,127008761372838),(910,3514721),(911,1387176309222187044),(912,53332622688273),(913,2629941),(914,15503909074),(915,567044848352607465658708041748),(916,1153060607593439420),(917,120960574963917),(918,17114652887),(919,14899929223),(920,17114521735),(921,1819512527668027438),(922,125908376780947),(923,140202833797255),(924,69823015305254),(925,69822344200230),(927,169330495365156),(928,2891897),(929,262470492037476332793191841836),(930,846777897163399315),(931,1445688469291941908),(932,968383332164452484),(933,3088693),(934,68727597342756),(935,66524010545172),(936,120960709206164),(937,9445872513898734067869),(938,139102516387987),(939,1035944471051493460),(941,3416373),(942,382840057213919282),(944,1008926177124515936),(945,14430126215),(946,20737130544),(947,3579082728199984545812),(948,3514709),(949,767554864691482106759353827332),(950,9445746396066401747101),(951,572010485097603134),(952,127008962683044),(953,15053020599039849799746),(954,9335052421375286984858),(955,1135006070466060309),(956,102770058244436240212721684),(958,85838345315539249942134796),(959,4612235510911798231069),(960,1391681012522254396),(961,270245117452124180),(963,170432825810982),(964,21475328041),(965,116558701961237),(966,1017935026519163058),(967,15302197369),(969,170432825540646),(970,15436415097),(973,125909249728676),(974,4686035978764534849556),(975,1139537714687090857),(976,16846086342),(977,1711498158918287452),(978,1008905279020638229),(979,7637731257222756966536),(980,1022420481855627428),(981,4612235510914550038588),(982,169328817643556),(983,756690505009790997),(984,139102919516317),(985,139103590695117),(986,21475876912),(987,1139536614974398628),(988,1139534964633067667),(989,170428463489062),(990,140202833797318),(991,62870636630565721706995752),(992,572017632124321840),(993,1711437685778645084),(994,170432825565222),(995,1139534965237276850),(997,436900847075967036),(998,140202833797330),(1000,1711437685778513980),(1001,103915929854108),(1002,279256165802983444),(1004,116558702747783),(1005,12544240880419606790149),(1007,1387155418031472669),(1008,991279),(1009,193520556818449),(1010,1711437685778587740),(1011,98966516178965),(1012,193528073035868),(1013,114860497212360430753120276),(1014,224855832674325),(1015,1144041314113142950),(1016,68725986992181),(1017,1720444885033402430),(1018,1842030525804879918),(1019,1148539963320828061),(1020,8120680496),(1021,1531305793096949828),(1022,1116978477548609557),(1023,224857241894961),(1024,97318457409577),(1025,14610298737421724516418),(1027,1711436584052219964),(1028,1148555359906652350),(1029,113812742217864),(1030,1126021967331893405),(1031,1148538865957093533),(1033,1387155418031472676),(1034,16644513833),(1036,13960265861),(1037,114363101937799),(1039,1139536614974136484),(1040,810742502202318983),(1041,11879260222),(1043,14899929235),(1044,1400670067352027156),(1046,1008892084881104917),(1047,1585320401457291293),(1048,126459138834473),(1049,118209647976595),(1050,15436906537),(1051,76170776127303093832450181),(1052,1531305792627163204),(1054,136354743648297),(1055,16644866089),(1056,1585336894333083733),(1057,130307430523052),(1058,9150598491985956544632),(1059,77380587498728999716487330),(1061,124809201172684),(1063,139102516822221),(1064,1117015317564457080),(1066,1720545490481061935),(1067,1144034165945630846),(1068,7674638256169058181253),(1069,32040113293508673926610965),(1070,1585335794821406800),(1071,1711437685778587708),(1072,138553901154425),(1073,14430101702),(1074,208915598639163),(1075,74961075454361527884324984),(1076,96717976684280812919078941),(1077,1711543788650594349),(1078,153937332477957),(1079,1153060607929073821),(1080,222122824515644),(1081,1135029716073300092),(1082,77380587498732848476881044),(1083,9408979014756534509774),(1085,9150598490336890830968),(1086,4612172453919945277469),(1087,1153060608063275196),(1088,21104030009140724628202379155176013868),(1089,9445881522747927675086),(1090,119861130412236),(1091,1531274456948449348),(1093,1117010918779699320),(1094,127008023117960),(1095,193520556802065),(1096,122408425186410819356295234),(1097,119688342092277903713206338),(1098,4685909895568832315421),(1099,1004420928631717972),(1100,16040779983),(1101,21475344401),(1102,932341890627543176),(1103,1950091627557322772),(1104,1585320400853245969),(1105,1585335794821480477),(1107,13758505093),(1110,837764099563708551),(1111,118211795656837),(1112,125909249466501),(1114,125359358943328),(1115,7674638264415596716172),(1118,139654890201312),(1119,139654017458350),(1120,66526963810396),(1121,66526963794000),(1122,77077544414110445611589794),(1123,122060220809351),(1124,170431214927919),(1126,3407993),(1127,1153045214564884685),(1128,9335169523762027266236),(1130,1148554810150936802),(1131,125354795540508),(1132,1720444883556876350),(1133,14429511775),(1134,9335178527112722612397),(1135,1121527164602957921),(1136,129757876101316),(1137,6678478045741919027240),(1138,7859128219301800099880),(1139,1121527164602982497),(1140,8265136760400524206236),(1141,127008023118020),(1142,120960709206212),(1143,10478448742390829391892),(1144,125908847075538),(1145,572025880273862718),(1146,127008962322565),(1147,1139540462795194525),(1149,169328817643540),(1150,120960574963845),(1151,69827377668125),(1152,120960574529669),(1153,544986138151632964),(1155,9335047913926496157736),(1156,1531277205324726301),(1157,1013431976714281105),(1158,1031448024021442708),(1159,125908377288852),(1160,1153045214430683343),(1161,9335169515514951745656),(1162,1040457422299537541),(1163,1819512527667970077),(1164,127008023019656),(1165,42041906555944420478323907749364383901),(1167,120960977641668),(1168,139102919499972),(1169,1153045214564942031),(1170,1153045214564942029),(1172,126454307168284),(1174,15101288663),(1175,140202431127709),(1176,139649251532840),(1177,8449608703087040037028),(1179,194069977014277),(1180,1148544913740849359),(1181,14611532850166615474222),(1183,841883855432555732500256227348),(1184,8449613206687674122437),(1187,125908376912020),(1189,34088887427101),(1190,69827377405981),(1191,1135030266232430748),(1193,15504007383),(1194,9371986446317130514630),(1195,1148544912465641638),(1196,118211661054084),(1197,98966516703367),(1198,14429184083),(1199,563009332753801245),(1203,1842126184927215624),(1204,122060220833990),(1205,1135033014474604692),(1208,76473007681313984837451938),(1209,125909249327237),(1211,999917328669393041),(1212,1040457422433755271),(1214,117658213589013),(1215,1017935026518900883),(1217,99516339626118),(1219,986405429537308807),(1221,8449455563656137965702),(1222,127008962699430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c42a813b09d5 0x93410487b50166 0xff40db823d0f26 0x142c29886eb013a) (w 0x4243ad85490a6e 0x8444a541098342 0xeec2da83be8277 0x5044108134830b)) (q (w 0x71417984510dc6 0xe6c0d94135805a 0x1c2c4aa418b870e 0x68633a83f1050e) (w 0x23b447e829104b9 0x23da0f6c0090632 0x1924098814b024a 0xe64480863b00a2))) (q (q (w 0x6a40d586290b82 0x1cec103819d03da 0x6dc26985870e72 0x1d541f8802d038a) (w 0x1f52092c47f0732 0x6440aa41ed8412 0xa2c1508409117e 0x24040f382bb0096)) (q (w 0x7140928127090a 0x134c1cc8755005a 0x4960d083f108fe 0x5561c183950365) (w 0x176c0d0c23d0275 0x8f409d86c08523 0x11fc26985870522 0x9e2092c02d024a)))) (q (q (q (w 0x2454476856f0cba 0x167c0f3815512f2 0x1a5c18c83ed090a 0x71423f84d90c16) (w 0xb213cc009005a 0x177a148c23d0276 0x1a2418c82910c9a 0xa4623f84d30b0e)) (q (w 0x4d449089191109 0x1dc413987b3052e 0x79c3cf848507da 0x9e4148848511ce) (w 0x19d209ac02d038a 0x19dc473870b05aa 0x49409a86790556 0xbb41da86e284f3))) (q (q (w 0x79c4738279051a 0x19e424282ab0cee 0x71409281350cea 0x194415d4125805a) (w 0x57407184870052 0xfb438588e71132 0xb40e281e712f2 0x60c3f74029890a)) (q (w 0x38e1fe812709d6 0x6ac3ad850b0279 0x1eec39d853d0a7e 0xc943ae820901c6) (w 0x4dc014868d047a 0x1214385858703ce 0x7140db800107da 0xa6092802d013a))))) (q (q (q (q (w 0xa434681090249 0x4940868587005a 0x38c014860681c7 0xa6092847f09a6) (w 0x494305870b0c0d 0x1c22071c02908fe 0x79c07188f5048e 0x11fc242870b0c16)) (q (w 0xa601681c50052 0xbb445f85bb0365 0x17cc14b812f0542 0xa1c02f8709131a) (w 0x3b431e405f890a 0xe7c0b980d50b42 0x21c0e08363118a 0x9cc25f832302f6))) (q (q (w 0x17c01486330366 0x131426182a50972 0xa5c06783ed11aa 0xb40e2847f03ce) (w 0x2382067c009090a 0xa5c067826f0c22 0x121401681c503ce 0x33e23f802909ba)) (q (w 0x9ea06ac1c108d5 0x25342ee40e382ea 0x1e403a80e48213 0x21c34e822f0302) (w 0x1814150863d08b6 0x5040a2814300da 0x101c0ae82b5098a 0xa401681c50806)))) (q (q (q (w 0xc8c006847f090a 0x10c429a86f680db 0x1a4c34485db0ba6 0x1e61b28075838a) (w 0x116c04383630d3a 0x23542618605098a 0xb40db81c509ba 0x1a72072c3230052)) (q (w 0xa1c072410d8146 0xa413f843b00da 0x354003847f019e 0x74c4bf4007802a) (w 0xc8c2428339067a 0x3963f8867480db 0x49601680290d26 0x4d638d81451231))) (q (q (w 0x4d4092c1250d0d 0x4d601681c503ce 0x5406a800700da 0x1e3447e4007890a) (w 0xa1c2dd406d8636 0x9fc00584dd024a 0x11fc0678029026a 0x1ec07340d5890a)) (q (w 0x1ee20083130296 0x235446f827b0b0d 0xd941aa802f00f6 0x116c0e181fb011e) (w 0xa8c18d8339067a 0x13c005827500da 0x1c014828b04be 0x121401681c503ce)))))) (q (q (q (q (q (w 0x51431f400b81aa 0x35400584070262 0xb40e2800703ce 0xa9426e4007890a) (w 0x1e014847f000e 0x1d82005c0e50d0d 0x1c94092402f8786 0x1ee003847300db)) (q (w 0x1024150814503cd 0xb40e282f505d6 0x3561438343090a 0x39625c802909b9) (w 0x13140f381310811 0xb40e280e50b0e 0x396145848508fe 0x203405780790675))) (q (q (w 0x714006800501ca 0x11b4014802d036e 0x33c03d895308e6 0x1d203cc0071096) (w 0x1d6014802d036e 0x23f41b1808504b9 0xd9419c833b01cb 0x161c1e2892f00ea)) (q (w 0x3960728338826b 0xa41b2838501c5 0x4340ba810881c7 0x38c19c88fd04ba) (w 0x1e409a8029005a 0x11cc082846d1096 0x33c003807b12a6 0x1704109824e80f3)))) (q (q (q (w 0x134411a802d0d12 0x514150805d05d6 0x79c26e844d0812 0xb40e2863b06ca) (w 0x11fc242846d0052 0x1e414180cf12a6 0x255a071c00700f6 0x38c0f384dd0262)) (q (w 0x11fc014802d038a 0x38e03c8283090a 0xbac17780f50a75 0x10240a282a100ba) (w 0x12140f384dd089a 0xb44057828308fe 0x38c4a788fd0572 0x1c23980790052))) (q (q (w 0x1a4c01681c500f6 0x1e014800712a6 0x80c0a289530e35 0xa400384850d26) (w 0x17601681c504fa 0x9b447682cb11d5 0x1c6c0a2820280f3 0x5d4302858680f7)) (q (w 0xc740ac80a3010e 0x514027840704be 0x65446f847f0052 0x121403d812504da) (w 0x10c40be4087800e 0xc3c2e082130356 0x9b404382a305f6 0x237c220807b024a))))) (q (q (q (q (w 0x121402e8007005a 0xd941cb807480bb 0x9b403c80758672 0x11cc0368007019e) (w 0x1ec02e868880db 0x1c067848500da 0x1ec242405d8d0e 0x1bca02ec00700ba)) (q (w 0x11fc2398029050e 0x9b403a406d80ba 0x174239806d024a 0x9f2003c007019e) (w 0x1e003802d038a 0x17611e80c90b0d 0x174037879d0b0d 0x1d6c2a480130b82))) (q (q (w 0x84c33a809d0daa 0xa400382b7005a 0x10241e784588053 0x4c402582b90d66) (w 0x160c31d86490516 0x4ec0e285db071a 0x1c0648587047a 0xa424281e7005a)) (q (w 0x6ca014c02d038a 0x185403c831901aa 0x3244aa402d800e 0xa1c003805f005a) (w 0x15dc44740078052 0x84c3274029808a 0x84c22e86d4805b 0x23ea022c23d0912)))) (q (q (q (w 0x1324366405d8e1a 0x21dc44c855a80bf 0x1be0f2814880db 0x156403ac6ed10bd) (w 0x174c4a585e080f3 0x52400381d1047a 0x4a03dc6fd056e 0x1442e586f70e46)) (q (w 0xecc0d940878432 0xa8413680cf85e2 0xecc35e40d58546 0x21f4342808701aa) (w 0x10c437e8149036e 0x6ac2cd868481ab 0xc4435e85cb0d66 0xa8413780ce81c7))) (q (q (w 0x6dc04380e30546 0x35435786fd0292 0xadc064807b0bd6 0x21e37e814880f7) (w 0x1ae203ac0750465 0x35600380cf881a 0x84c0038075019d 0x3241dc869480eb)) (q (w 0x274486867a819f 0x8f43ce86a50122 0x84c03a80cf03a2 0xe940648007010e) (w 0x1d6155807b056e 0x1b5203dc37d123d 0x52415b82130eca 0x1a1434a86fd0a86))))))) (q (q (q (q (q (q (w 0x1af42e581ab00f6 0x1ee06482a30622 0x33e35e82950dc9 0x215c13780d50d5d) (w 0x33c1508281125a 0x1ee03d80c90d2a 0x1a52067c4d907cd 0x12c2ab8075104e)) (q (w 0x1ee064807b009e 0x1ea06ac38d0cb5 0x21c15582b7008a 0x3d626c886e81c7) (w 0x52415581d1056d 0x1c071867b0dfa 0x8f43ea40e380f6 0xc740c94105836e))) (q (q (w 0x9cc35988f10546 0x5240e8868a8213 0x4fc03d80070dfa 0x6ca03dc07501c6) (w 0xe2c06788cf1246 0x38c03d861909b2 0x206a03ac07507a2 0x5a03dc1b30b46)) (q (w 0x8f4221825b085a 0x19fc1e48976819f 0xe6448040e38366 0xe0c018833a821b) (w 0xec40814031892e 0x6440124125800e 0x19c190826108ae 0x19fc1e484810a46)))) (q (q (q (w 0x9604985ef0392 0x125c1e1872f01c9 0xc6438087510392 0x17bc31b89070c52) (w 0x2ac0a440e58c4e 0x128420282130157 0x24c41987be826b 0x9342db819d080a)) (q (w 0x14e2049c89b04a2 0x1b7443280930476 0x15f42ba89370aa2 0xacc318862307b6) (w 0x189c1b784330ad2 0x46c0c740938c6e 0x14ac138804d006a 0x20cc47180ed00b6))) (q (q (w 0x2cc00d84fa806b 0x46e28685170efa 0x16a409ec8070db5 0x10143d7811b0ad6) (w 0x18dc1b786230ba2 0x46c39880348237 0x24c17d83070b6e 0x18dc1b785690c72)) (q (w 0x12e445e40358c4e 0x1dfa01ac3d1006a 0x68c3a1848b036e 0x10cc1f4825303e6) (w 0x4fc1d283d705fa 0x1c7406384f10a92 0xe5c29485d10a2a 0x188c13688ed06ca))))) (q (q (q (q (w 0x4d404882bf0c62 0x2392049c31902b2 0x56404981490116 0x18a431b80350632) (w 0x3ac06680e8806b 0x72433f88628127 0xd42f78139019b 0x46e1e481c8806b)) (q (w 0x1eaa09ac1bf0291 0x18a209cc48b06d2 0xef40e44141806a 0x51604a81ce8287) (w 0x94c27481670e3d 0xa0acc20f02de 0x21c405980cb0036 0x5762a8850d0a2e))) (q (q (w 0x5be2b585a90fd5 0x5220aec21902b9 0x76c0a441118222 0x5d60ee814882e7) (w 0x5220bdc1df0291 0x714057417d83c2 0x29e0538148815f 0x522050c0a10291)) (q (w 0x7640a440a5814a 0x45608a81488307 0x5220c7c1d50291 0x87c0a44193837a) (w 0x6f61108148832b 0x52208bc1170291 0x47c0a4411d823a 0x4860e28120823f)))) (q (q (q (w 0x5220dfc2290291 0x1d4c0a441c1844e 0x74e0e2845a8387 0x5220eac64b0291) (w 0x20cc0a441d98f52 0x77643a814883b7 0x5220efc5450291 0x7bc0a441e1915e)) (q (w 0x79e0e287d283cb 0x1f9a0f7c1c50f49 0x8940a441fb838a 0x87e3a281488407) (w 0x522110c3610291 0x22c40a44225893a 0x8a64238148844f 0x5220fbc1c503ed))) (q (q (w 0x7143bb41a7834e 0x8c61188148845f 0x522119c1c5130d 0x7144ad42479306) (w 0x5264c58148849f 0x48a019c1c50065 0x743bc4123838a 0x1c33d41c5803e)) (q (w 0xfb44b9425b8d02 0x12f405686ce84bb 0xe5c0d940ad8912 0x68c39d425f870a) (w 0x24dc37c412b8256 0x33c1d488910be2 0x1ccc10487f50006 0x1dbc04e875d064a)))))) (q (q (q (q (q (w 0x134411f84ce819f 0x9d62cc8788847f 0x5ea13cc3090afd 0x34a0c9c193032a) (w 0x21ec1f540d383b6 0x6561d188450eda 0x7941188473121d 0x69c14c82a30072)) (q (w 0x17e41e586c88073 0x6dc37b84f70b52 0x22c33541a78d22 0x1b1c0d380a503c2) (w 0x1a4442886910e02 0xd54165858a834f 0xa7c14083190672 0x8c618c86d683cb))) (q (q (w 0x5213dc3190ca5 0x5613d86f1125a 0xcfc18c88fd0575 0x195c35a4015802a) (w 0xdf437881b284f7 0x19fa00ac0150712 0x23ca13ec37f071e 0x8f42eb87090882)) (q (w 0x9fe209867b0cea 0x1c62141c2d50e11 0x1a4a145c75b0e2a 0xa3610982110e1e) (w 0xa4631481070f05 0xfec25682750d25 0x19d4146836504e6 0x11fc31480910522)))) (q (q (q (w 0x19d41398033051a 0x1401382928523 0x1c1488123128e 0x25aa091c67504e6) (w 0x11fc1fa84ad05ae 0x9cc487834108e6 0xdc2c942918cea 0xce41b284ad0d26)) (q (w 0xfec239847f085e 0x2ac24281830f36 0xde33a82730522 0x1a4c146805d01ad) (w 0x10bc19c8365095a 0x1e6c1fd847308fe 0x128a146c67504e6 0xa8c14f82330596))) (q (q (w 0x121400381470526 0x19d413981238246 0xfd2119c091051a 0x11cc151829f0aaa) (w 0xcc48f8339028e 0x1214048828d0466 0xd02019c67504e6 0x9cc01989470246)) (q (w 0xdc31440338cea 0xce242803300de 0xe8201bc2e30e85 0xc6c00841238596) (w 0x28c39a4011863a 0x8ce10982748147 0xd941cc82758d8e 0x23c19c80910bda))))) (q (q (q (q (w 0x9cc23980a3121e 0xe5c1cc8632811f 0x1a42047c08f04e6 0x23e047828d81ba) (w 0x23c05586710d21 0xc640d38344811f 0x19c404785e70d22 0x54348408f8d22)) (q (w 0x23e047869f0523 0x19c40f080a50575 0x179c0d3872e852b 0x1a4433882950156) (w 0xa8a0d3c2910d3e 0x9cc34f86b304f2 0x16ec0914291811e 0x138408142978536))) (q (q (w 0xa1c15181e50246 0xa441e8808f04e6 0x23c1398691052e 0x316062829107a2) (w 0x179c12f82310d21 0x214409f40c5818a 0x17e2081c3970d22 0x179c04a821b00ba)) (q (w 0x69c06286c90206 0x17614686c70522 0xa0414d82eb0691 0x23c13980dd1226) (w 0xc2c0d9408f80ba 0x23e0478690818b 0x18a2081c27907c9 0x4fc3144123802a)))) (q (q (q (w 0xe9409c85aa83cb 0x56411b852f03ca 0x1c741f48253030e 0x11f42cb85950aa2) (w 0x18c410988cd0eb6 0x4e6091862b0c46 0xda40b584bb006d 0x13a40c485f706e6)) (q (w 0x154424482130fa2 0x1c742c686eb0b2e 0x46a01bc47d0b2a 0xe5c0ef411b8786) (w 0x18a42f780cd0c52 0xe140ef40cd8272 0x33609c8629019a 0x1c7416182e11145))) (q (q (w 0x230c2cb85950aa2 0xddc253848b08fa 0x188c06685d1080a 0x169425081230c56) (w 0x18dc30f8906819b 0x14aa091c629019a 0x39439782810df6 0x213c09188fd0236)) (q (w 0x18a418c80cd0c6e 0xc41a140cd864e 0x12043b1811b0366 0x39618c85ef109e) (w 0x39401a80150c55 0xf8a01ac0cd0c6a 0xd431440cd84f2 0x16dc07f8628806b)))))))) (q (q (q (q (q (q (q (w 0x18ac2d985510026 0x16bc36e87d106de 0x39601a86270ab2 0x12448583b300f5) (w 0x17bc2a985b70562 0x91c25081410c56 0xd7c0a1407b8142 0x154c2db890b00b6)) (q (w 0x3bc03d80df01b2 0x18ac10384050426 0x104c31a814101ca 0x15642d985510942) (w 0x12e4498846080f7 0x18d4155862b0886 0x1ee03d86370826 0x722050c3fd0f29))) (q (q (w 0x1ba41e383c1086a 0x18d40a087030c52 0x1ec31c85ef0142 0x3661db89248143) (w 0x36403b89110391 0x1e5431a40d987fa 0x18e41fe80d909ae 0x18a4050862b00f6)) (q (w 0x126c18f80e080f7 0x1c46086348143 0x36601a862706de 0x1dd206fc1670f59) (w 0x7240b2831f0182 0x234415284c5086e 0xfb43d9800709be 0x65c2f782230dde)))) (q (q (q (w 0x18bc314898d0e12 0x18ac41785d100f6 0xad2060c0350c4e 0xfb430a82790dbe) (w 0x1d0406040e5850e 0x1c31a80d90c6e 0x18bc31480e50c56 0x41c3bc407b80f6)) (q (w 0x2741fa83f704ca 0x36623983448183 0x1ea08dc07b074a 0x9c499412389ea) (w 0x184209cc2770cc6 0x4e41fc867f004e 0x236c130827707ea 0x46c0918321063e))) (q (q (w 0x9e03d83a50bde 0x157449f81d7110d 0xd431386230c62 0x9e013862880f7) (w 0x41208dc15d02dd 0x9940dd41238422 0x1c541d28909068a 0x12b4221826305b2)) (q (w 0x18d4003862f08fe 0x188c3188931031a 0x189c2e884b906ca 0xf44013839f0c52) (w 0x26c12b4139806a 0x50e195832d0582 0x56619982c1127d 0x1efc12c83030b6d))))) (q (q (q (q (w 0xca40ed87b5033a 0xea40a18159013a 0x21041ea862905f6 0x143438a871d07b6) (w 0x165c2c785950aa2 0xd941f8863108fa 0x4e401a8627004e 0x236c07680248287)) (q (w 0xd9429982d90b6e 0x4e41cd83870972 0x5043148443004e 0x50c31a80070c5e) (w 0x15c2012c4b91262 0x188c03d82a70fda 0x1c542cb850d07e2 0x9c1b283d50b1e))) (q (q (w 0xd431385950e3a 0x18c41ea82e102b2 0x1434012802706ca 0x1c742c787150b2e) (w 0xd4313847d0b2a 0x1c74013836507b6 0x5ea03dc47d0b2a 0x1c2c0a041398ff6)) (q (w 0x9431c807b0c6a 0x18a40728794804b 0x98203dc0250c56 0x4cc15083210092) (w 0xe0401d861b0a02 0x154c3e885b7080a 0x16cc2d785510dba 0xf741ef83e10ada)))) (q (q (q (w 0x110c03d863508fe 0xd942f784a10912 0x18a4072862f004e 0x72201dc0250c56) (w 0x18dc1c7837f0de2 0x18a4013803b00f7 0x7aa01dc0250c56 0x18ac01d86390192)) (q (w 0x101409e403b804a 0x128401a86270ba2 0xe441c081c8806b 0x396012862b004e) (w 0x9c1b2803500f5 0x11f42c786dd0e2a 0x9e012862b0c52 0x18d401386f101c9))) (q (q (w 0x18ac314803b090a 0xf2c3814025804a 0xd6206862e804f 0xd201dc0250f1d) (w 0x18b401d8635000e 0x9e42b24025804a 0x220c4748702806b 0xee00384d300ee)) (q (w 0x11a423280fd0fbd 0x1de29487690662 0xedc26a843d0199 0x3961bf865e80f7) (w 0x125422a81e70965 0x12c442184b281fb 0x50e245814c8283 0x17a207cc51b01f1)))))) (q (q (q (q (q (w 0x3e20a6c1fd0b72 0x3e623e859709ee 0x11f423284e70b1d 0x1054345415d9206) (w 0xae41ce416b800e 0x9a40684189855e 0x5ac01240d184ce 0x33a043c08702d7)) (q (w 0x33e0db812b047a 0xcc0ddc40d0d11 0x1a1c32a868d019e 0x21c003868b00ea) (w 0xce0b5870b0d2a 0x202426883cd1109 0x1de04f807680eb 0x92043c14f0049))) (q (q (w 0x23c355409f822e 0x86c1bb84a8822f 0x5ae053817a829f 0x19fa017c3c9005d) (w 0xa2418c87010062 0x5140c380f68063 0x165c2a884f7049a 0x254108847d0bee)) (q (w 0x516003868a81ef 0x61e1e083c70365 0xba092c4d70249 0x2241ae402f8772) (w 0x72600489708113 0x8fa084c0090211 0x84c3ce41d7800e 0x71604d81c483bf)))) (q (q (q (w 0x9203bc21b00ed 0x44401241af835e 0x6b60d680248223 0x92028c0510049) (w 0x454012404b8096 0x4be0978024822b 0x92098c1310049 0x46401241138226)) (q (w 0x13e02780248233 0x920a3c1470049 0x52c012406f80de 0x48609b8120804b) (w 0x54a09bc137051d 0x27c1fc4097812e 0xfe40bc81208297 0x164401b412187ea))) (q (q (w 0x11a4246403788fa 0x165c00e889e82a7 0x84423e80f70cca 0x86408d40f7812a) (w 0x91422781d68237 0x8ec255896682f3 0x71c234851283af 0x6e00e801f0036)) (q (w 0x7635d80070d61 0x20da0e3c74710e1 0x19d20f2c11904ee 0x6b445b41e78772) (w 0x1b7c40c82ba83d7 0x1c241f682d505da 0x19c433b41fd850e 0x1212118c091013a))))) (q (q (q (q (w 0x41c012423f80de 0x4a4409819d024e 0x150427b87b50f8a 0x4a60db823d0aa2) (w 0xaea090c4730241 0x3a405c80bb115a 0x48419c40b981ce 0x9f43de40bb84e6)) (q (w 0x602073c00900f6 0x4860898059035e 0x44e21b811307ed 0x58a0c0c7ff0559) (w 0x14e204dc09b04d6 0x11dc0bd4163839e 0x16c03181b2848b 0x1aa202dc07f0102))) (q (q (w 0x67420787f90d62 0x14640018087039a 0x19942718107007e 0x27404c873f039e) (w 0x11ec0f48001036e 0x165c27b850d0aa2 0x104c33d406388fa 0x1a2a031c06300ff)) (q (w 0x10dc09040878826 0x80c30b81b28243 0x6fc16e81210f62 0x231c12341e9892a) (w 0x5f60b9817d08ee 0x91a12cc43511a1 0x5fc0d982bd00c2 0x171401e805101da)))) (q (q (q (w 0x11dc1a2403d837e 0x1b343d3824284c3 0x8040768009099a 0x1b4c02086248403) (w 0x1441e5820084c7 0xd2c18a82c48403 0xe0430d42678082 0x14448580f30542)) (q (w 0x792134c0090622 0x34c12381e5809e 0x11d409c426b867e 0x4e61fd83f704ca) (w 0x1d24133427d885e 0x171c04880a70166 0x240df81e902f6 0xf2c13081db013e))) (q (q (w 0x80444785c683d3 0x7a443084e106de 0x165428687150e3a 0x11ec23e85970b1e) (w 0x104c34c8657082e 0x7a40c6892883d3 0x104c34c86b10cc2 0x6342f441e980c6)) (q (w 0x80600086a10d7e 0x24a41bd82190279 0x163c38a86dd04d6 0x18c32b886108fa) (w 0x18e04381e900da 0xa243ec82450695 0x18e031807e80db 0x972043c20704f9))))))) (q (q (q (q (q (q (w 0xc7c3dc82bb0232 0x1ecc08981b302ca 0x2634097813107da 0x12d4263891a827b) (w 0x101c204847510fe 0x3e20f4c223092a 0x13dc38a81c5082e 0x11f42cb858f0cca)) (q (w 0x4f207cc001013a 0x57209ec3ed054a 0xfdc1fc842f04ca 0xf20aec3ed013e) (w 0x1a9c0c685df0f62 0x13c15d403d8002 0x10e410142458096 0x5e446882df0366))) (q (q (w 0xd9c1d2855d0f62 0x235c37c820706ca 0x634009888f0fc6 0x11ec20b86a7007a) (w 0x4f407c80010972 0x165c2a8800900c6 0xf623e85950e3a 0x3b402c81af0105)) (q (w 0x4f401e88b48107 0xaea01ec0630012 0x9764c6825d0262 0x76c33381110b9e) (w 0x1384100887302f2 0x2425c847b007a 0x26a01ec0f900c6 0x5643a185270c02)))) (q (q (q (w 0x21ac17e893b0a5e 0x442e87e102ee 0x1c542cb850d0aa2 0x1a3c43285950e3a) (w 0xdbc23e858f0dba 0x5de01e809b8942 0x9741bd81db0bb9 0x199c08888b502ba)) (q (w 0x13840bb83cb02f2 0x2423d803d0942 0x1d201ec0f900c6 0x1ecc1218203089e) (w 0x15ec24a83ed0226 0x1954346818d0bb6 0x3e403180090d26 0xf4343809b007a))) (q (q (w 0x1d63968062807b 0xf403180090309 0x44615281b28137 0x176c07780db017a) (w 0x13fc0ae836506f6 0xfdc1fc80fb05a6 0x3e403183ed013e 0x15ec01e809b0d26)) (q (w 0x1d433a403d80ea 0x10bc468403d807a 0x1d61f687b280c7 0x26e00487490695) (w 0xf205ec2470291 0x11dc04d403d8836 0x3e6000800281b7 0x3ee0db88c902c5))))) (q (q (q (q (w 0x1c040c380310685 0xf20aec0090632 0x3ea0b1c3cb027e 0x3ee04c88fb0412) (w 0x15b20bbc6c50d09 0xfea0c2c4250842 0x6e40f642018232 0x1ae1d4806a8373)) (q (w 0x5c3e082fd0301 0x5e0dc84cb0362 0x13dc07c81cf0d51 0x3e411641b18aa2) (w 0x2401341cf8aa2 0x16412180b8804f 0x71202bc00900ae 0x1524312875b0e2a))) (q (q (w 0x6043a1822d03ae 0xd9c2f885251006 0x83c04e81b906da 0x71a05cc1b70eba) (w 0x5a0ebc5250fea 0xdb41b380b90752 0x41200bc23d013a 0x9642c541ed813a)) (q (w 0x2e43ae82df040e 0xd9420686ab0f62 0x6dc33486bb07a2 0xd2c00c8958845b) (w 0x162c0f481310c4a 0x1b4c1e587b102f2 0x1d740dc82df041e 0x1ad4143809d0172)))) (q (q (q (w 0xf441b281b7045a 0x4c600486690d76 0xdb41b381d70be1 0x41c2fd41d7836e) (w 0xfec0d581e9840e 0x10d413785c911a2 0x1f6a12cc6ab05ba 0x1da41a58003062a)) (q (w 0x6dc36a81c70a6e 0x17f43124267813a 0x9ae04e81b709ee 0x9ac2c2806308c5) (w 0x99c10782490da6 0x1ad414381790446 0xbf42c58259081a 0x27422081d705be))) (q (q (w 0x8dc1e587b109a2 0x1aec1e88365036e 0x2411a84950cd2 0x112423140638262) (w 0x1cfc05c83f305fa 0x4f43ad85810d56 0x94435a85490a9a 0x19a435d823b045a)) (q (w 0x18e00480630346 0x1fd43a1877300d5 0x83c11e836d06ce 0xf4c12a41318412) (w 0x111c12887c10a9a 0x12dc21781310346 0xd9411e81ed040e 0x1b2426f86690d76)))))) (q (q (q (q (q (w 0x1eca031c3d100c6 0x81c0d984350bca 0xd9405c87d505be 0x12d205cc09d036e) (w 0x11b41fd81ab03d2 0x10d43d9826f0b96 0x75c16f81b305ba 0x1abc3d880b90476)) (q (w 0x1b0c0db809d081a 0x2e600083650d72 0x33c230895d0845 0x4c611e81b70886) (w 0x4c409ec6b1002d 0x438580b9000e 0x1b22031c063000e 0x2e6031868102ba))) (q (q (w 0x196c2ce87490f41 0x2418c808f021a 0x2e425c810d89be 0x18c1e883650d02) (w 0x19fc40581b28173 0x22c05441318012 0x6ac16e85be8153 0xe941e487c10366)) (q (w 0x3643d941798f62 0xaec027866283af 0x75c33f83430642 0x1ec40bc81d78e5e) (w 0x1c2c342823d0eae 0x1c12d840d0cf2 0x2e405481798012 0xc4445406380c6)))) (q (q (q (w 0x1a04004870110a2 0x2e603185e706e2 0x61c07e843903ed 0x1ba4381870509a6) (w 0x5a07ec009000e 0x5dc1b885d50bc6 0x48a00bc36501fa 0x5dc00b85d90f16)) (q (w 0x2e4031836501fa 0x6cc1f78088802f 0x120438080dd0113 0x1d4447e8319015e) (w 0x1c00b81778632 0x5e1b280630172 0xaa436480790d69 0x1aac09f83a50796))) (q (q (w 0xdbc109868100ba 0x1372031c0170d8e 0x1e623f826d030e 0xf441b2813f11da) (w 0x69401185388173 0x23243d68647046e 0x150427b83e904a6 0x6960db82130aa2)) (q (w 0xa8c164840d0cf1 0xd24239867f04e2 0x7a600483ad068a 0x7b640786d70365) (w 0x209c15d804f03d1 0xdbc34288970e62 0xdbc12d81d10172 0x7a600b80630172))))) (q (q (q (q (w 0x2740db8003038d 0xb3423981ec838f 0x46415183fb07f2 0x13c20686ad04ee) (w 0x21cc39888270576 0x2e4365814d06ca 0x1adc06780070d6e 0x7a4341866d0d7e)) (q (w 0x18c00380170172 0x1a0402e883c802f 0xf0c0d9404f8942 0x18e09b848480bb) (w 0x13e00b836f009e 0x1ad205cc3c91281 0x104435541198552 0x53600b8119011e))) (q (q (w 0xc7c3ba81d30f8d 0xfb403a89390366 0x65c37784df098a 0xf4441f8709131a) (w 0x1a0435a83710bce 0x5c02786c7029a 0x5a0a6c00906ca 0x5360a68197882a)) (q (w 0x1c06e84190d49 0x1c330813c83a7 0x74c12d80270d72 0x13c35b801706ca) (w 0x38a00bc14d000e 0x13e00487b105ba 0x5da00bc197002d 0xebc34c40e3800e)))) (q (q (q (w 0x53600a8696827b 0x4fc47680b9081a 0x19da05cc007027a 0x5c1b280b90556) (w 0x23b41dc80788173 0xedc0664079827e 0x1a14092c4d7024a 0x1e412d867703a2)) (q (w 0x5c1b280b90c32 0x1c20a813c80f3 0x5de20686968173 0x1b5406082070bc9) (w 0x16cc2d784f70e2a 0xe9401788d9086a 0xd9411e87b103ae 0x2e434b8007027a))) (q (q (w 0x8ac09040b98012 0x4f420680b88183 0x9c35140b9800e 0x5c03c83650172) (w 0x74430c400f801e 0x4c2013c0070d32 0xaec45381ed063e 0x170c3988051104e)) (q (w 0x191c3ad85490026 0x84c01386a30796 0xd94031861903de 0x9e00b8079001e) (w 0x152400983110b95 0x3bc1f286d50eb6 0x114109840b0772 0x1e40078619004e))))))))) (q (q (q (q (q (q (q (q (w 0x332007c01706ca 0x38c2a184d903ce 0x9e30c80e30cee 0x120406e826d0111) (w 0x23b43a888fd015e 0x1a12022c0070632 0x19dc2ec8125129a 0x1a8a013c045004e)) (q (w 0x84430c80fd020a 0x7ec1b285dd06f6 0x13641dc80cc808b 0x1141b286190a86) (w 0x17840e885ea80f3 0x114092807906f6 0x1c00b8365004e 0x54340400f801e))) (q (q (w 0x3bc3d88102804f 0x5c34f80458772 0x66a03cc00f06ca 0x3bc0ca408988ca) (w 0x12e400b869f09b6 0xd203cc00f00f2 0x1b241b280a101de 0x5c007869f00f2)) (q (w 0x1e613b8200806b 0x9e363837b004d 0xd4050c1a10bcd 0x1ec01340af801e) (w 0x1a7c1b280af0d92 0x3c01a85e7002e 0x1adc1b7867a801f 0x9e3078684802f)))) (q (q (q (w 0x45a01ac4471101 0x13dc2d4814f0862 0x1ee10d809511f6 0x1b22057c78111f5) (w 0x2e604a815d0246 0x71c283801b09e5 0x6e04a82110516 0x1a0403d80b90d8d)) (q (w 0x19a435d800f0036 0xe640ae810c80f7 0x16a40d281188173 0x2e4363843101ae) (w 0x1aec007808f0d56 0xc5441440b98cd2 0xe94143834b0cb2 0x8f406786d10d6a))) (q (q (w 0x27433486bb001e 0x15f449b81b0819b 0x38e04e8533111e 0xbec04181eb02c9) (w 0x24dc1ed80570fee 0x15e00480ed0796 0x15741a781cf0ad5 0x1be41ea83db05fa)) (q (w 0x73c2be40fd813a 0x83c29c40fd81fa 0x3f40e382370476 0x1724364866900ae) (w 0x173400786bb01c6 0x2e434080cd01c6 0x1aec007807b0bce 0x22441ea40578d3e))))) (q (q (q (q (w 0x153c2be81510df2 0x1b8203dc50b0a1a 0x1be41ea83db062e 0x143438a857d065a) (w 0x23c41e40b98a0e 0x190c021408f80ae 0x66440040438422 0x5fc074808100b2)) (q (w 0x19fc033830b05f2 0x24076858b10a2 0x33616e883e8103 0xfc06687b10101) (w 0x1b2403d80818166 0x1fc436386690d76 0x179c04e80290b92 0x336007869f0086))) (q (q (w 0x19a435d80b90101 0x179c04e80290b92 0x33425c800f0086 0x1a043f886c700ae) (w 0x592021c69f011e 0x240ea40578012 0x23e004867e8103 0x8a2066c0090405)) (q (w 0x2424140e98012 0x40e004824281fb 0x1d2201cc0090071 0x2401d41058012) (w 0x2600480308077 0x1c5437580890659 0x6ca018c5070a0a 0x39c364408981c2)))) (q (q (q (w 0x152050c0430142 0x32c0f98021058e 0x152428a824d018e 0x13e429481ab0346) (w 0x1aec219859b00ee 0x179c05086c70422 0x54340809d001e 0xe4c02240218086)) (q (w 0x1560108043008b 0x65426d83b704d1 0x152400985c901e6 0x154363821309e2) (w 0x54340809d001e 0x9d202ac0210086 0x54340809d001e 0x10c02280550086))) (q (q (w 0x159c35040218042 0xbac4b440438cee 0x24840aa81c9011e 0xc64427827301ba) (w 0x209c00c810480ab 0x2cc1d284fb0692 0x27403d85330da2 0x4ec2f080a90cf6)) (q (w 0x1c35886b9047a 0x1de000800f0042 0x1541a385bd0011 0x2618c840d109e) (w 0x8f409d81790bb1 0x16ca004c0210012 0x33c01f81850252 0x404e80310166)))))) (q (q (q (q (q (w 0xb74098403f847a 0xfc004407b80a2 0x13c2f54009801e 0x1a14071801b0b96) (w 0xfe361800100aa 0x2401f840d0d5d 0x532004c00f00ee 0x177201fc40d00aa)) (q (w 0x6e34d80010036 0x4ac05981b904c5 0x1a6c00081b70b86 0x13e0f78325047a) (w 0x1ec4027807b02ed 0x19dc0f780310036 0x1a64351823d007e 0x3c01080070012))) (q (q (w 0x77a004c021117a 0x6e11e81d103fe 0x172c13280510b59 0x152423280130662) (w 0x14dc3ad80af0ed2 0x6c34286d5013a 0x5415586190426 0x1c007800907a2)) (q (w 0xd4437b40098042 0xaec00c84fa8027 0x2e439888270166 0x1a0c11780e310e6) (w 0x6600084b90d7e 0x10bc21880790cf1 0x1cc441380d70576 0x19f40d288970b52)))) (q (q (q (w 0x1c00c87f10cf6 0x1c44000870b0972 0x1c4438580c90086 0x260108009001e) (w 0x22007c0071069 0x1a44004c02100c6 0xa4c127890e8033 0xfec1fa814708e6)) (q (w 0x1a242428273026e 0x4c33a842f0862 0x86c00381b7017e 0x6400480330d26) (w 0x4c00485da8027 0xca009c0090d0e 0xf4430c80190012 0x1a5200dc0190026))) (q (q (w 0x324004897d005a 0x4e00d80190026 0x10fa00dc0330d25 0x9cc151833908e6) (w 0xb648080ba8043 0xc6004801b0031 0xa7c149828504bd 0x9cc05182450042)) (q (w 0x6ec3454021800e 0x8400c80070012 0x128400980190012 0x24411940218062) (w 0xb41b2839712d6 0x4c00484190d12 0x4e01080310942 0x2a010c27702e1))))) (q (q (q (q (w 0x2e01880130012 0x6400480c90d29 0x2434581d10016 0x260188019000e) (w 0x14e2005c06500ad 0x215427540138002 0x15443e281850f6a 0x163437585970a82)) (q (w 0x143a00cc00908fa 0x7d41d380b70c4a 0x424886130482 0x72c04a87ad0046) (w 0x1b0a011c1b709ee 0xb621284210ada 0x1a2a018c0f70011 0x1a8a019c6b902c6))) (q (q (w 0x1daa01fc68702c6 0x58c3614043836e 0x37c167404f8d1a 0x4f42f04055841e) (w 0x15e434240638d6e 0x1a2203bc6950bd6 0x91203cc6af02c6 0x185413c888d0c1a)) (q (w 0xe0c3f481c880f7 0xf62050c0dd06ca 0x210437c85250c42 0x54432b80a10cf6) (w 0x165438e85970aa2 0xc4031800908fa 0x8a031c0010d6e 0x1bac2cb80190412)))) (q (q (q (w 0x66004847d0b1a 0x196409383a50949 0x165c2a0823d0f8a 0x942011c58d0dd6) (w 0x7340d58519021e 0x13f40e2804702a6 0x14342a881510166 0xba404e858f0e2a)) (q (w 0x2423e859709ee 0x11f41438022808f 0x1bac01680630012 0x240b1847d0b1a) (w 0x8ec11c84fa805b 0x27417480130166 0x143427b86850132 0x11f42cb82a90aa2))) (q (q (w 0x58c02780330002 0x15ea009c02d0012 0xe4c06a82450212 0x1a341f88046805b) (w 0x176c01686750af6 0x2434680010062 0x4c34980190d0e 0xfb403a81108033)) (q (w 0x176c497841700f2 0x1a5401e868d0062 0x1a2c34980190012 0x23ea009c0010026) (w 0x66004874f02da 0x25433d85790bc1 0x62016c091013a 0x24018c47d0e96))))))) (q (q (q (q (q (q (w 0x1adc01680308067 0x8c03b402d8012 0x64048809d012a 0x58c23e859709ee) (w 0x4c01682870012 0x27415486828047 0x4c01680230066 0x1eb408385888047)) (q (w 0x27433a820f0216 0x11f42cb84f70032 0x240db80230026 0x6618780c48027) (w 0x4e009841b0011 0x15412682090085 0x8e0008185047a 0x3ec048809d00ed))) (q (q (w 0x2640008023009e 0x14342a0855103f2 0x1634375859709ee 0x4c004816308fa) (w 0x83c10481608047 0xb60db88c90002 0x1eb40b3823702c1 0x3ec01685f7049a)) (q (w 0x427b850d0aa2 0x165c2a081b71192 0x1a34016c00908fa 0xce01e86948063) (w 0x8e00980230061 0xb2018c2310d2d 0x4e01180130d7e 0x216415d804900b5)))) (q (q (q (w 0xb61e4805c8047 0x1b7420f8001006d 0x24009847d0b1e 0x17ac0b185da806f) (w 0xfa404c81008087 0x165c0b385510a1a 0x243a6847d0bee 0x402780130426)) (q (w 0x1a1201bc009006e 0x4cc07e4047807a 0x13e30681fc8093 0x1a6434382a90ced) (w 0xa1c0f3804880ab 0x222024c0150c2a 0x57c0f886e70022 0x19d4008c0ef071a))) (q (q (w 0x126048804912fa 0x1242f080110cf5 0x12604a809d0122 0x24400a801112f9) (w 0x4c04e800904fe 0x16c420780788023 0x440218047071a 0x27404880090092)) (q (w 0x103c02a4011812a 0x27400886870062 0x191a008c0370012 0x2423e859709ee) (w 0x8a004c0110026 0x23c43140118032 0x4e3a8838302aa 0xf0c12f872b0365))))) (q (q (q (q (w 0x8e18c813f0792 0x3fa009c7010025 0xdac056403181ca 0x12c14f403786f2) (w 0x2413982950512 0xfc42098588808f 0x106c0048047013e 0x126004823e808f)) (q (w 0x12e004808b0529 0x11e0048047034d 0x15a00dc04b0036 0x8f428e40558326) (w 0x176024804680b7 0x176c1fd842f0bfd 0xce4055818306ca 0xe421f8473121e))) (q (q (w 0x6c2508273090a 0x12c02e8009008e 0xe627f83f68037 0x243e880870f85) (w 0x12e36e8142808f 0x29c0d983c90135 0x234439481dd086a 0x240ed87b1037e)) (q (w 0x207c09780e880bb 0x104c33d83ed131a 0x9fc34183d109be 0x27c00d803d0d0a) (w 0x64402a40638012 0x148c033889d0056 0x304076808f0032 0x27c3d8818b0736)))) (q (q (q (w 0x1fa00cc00900a2 0xe9400c81890506 0xd9429988c10b7e 0x1a0c11e83d100c6) (w 0x6c01e868504fe 0xae00d86750836 0x224c28f84430259 0x874309841d03c6)) (q (w 0x240b4836f06da 0xea442d815880ab 0x1bfc02a88c107b6 0x1ed4420824d031a) (w 0x15042a8823d030a 0x163c38a85970a1a 0x165438e858d0dd6 0x174013405588fa))) (q (q (w 0xf4426f801b06ca 0x15c0d68010804f 0x20c076834d0326 0x172c2ae8091048a) (w 0x223c17d82fd02b2 0x76c01383d507b6 0x1b0c0c686f90086 0xf404f80550d2a)) (q (w 0x163c38a85970a1a 0xac23e85950e3a 0x420d80090036 0x1b743d18138804f) (w 0x5d2015c0090e2a 0x67a021c0690126 0x1b7407c886510d6 0x15f42ba89370aa2)))))) (q (q (q (q (q (w 0xdbc02e86c680c7 0xf4425c84df06ca 0x19e00d86810d22 0x17416e88510031) (w 0x26a03ac009013e 0x76c23a847302d6 0x1be40c040778012 0x15242ba87b500ff)) (q (w 0x81c10683a90056 0x1b1c24483ff0e0e 0x19c29985c900ea 0x12e426f809f0d76) (w 0x8f43b7869107a2 0xae004801b0d02 0x1be4484835b10d1 0x2cc27d8937003e))) (q (q (w 0x1be4434406786e2 0x142c286854f0afa 0xbf4035406780ce 0x1ff41b8853300ce) (w 0x8f43b7802b0bce 0xae35d801b0d02 0x40c06684530365 0x1ae00484950f62)) (q (w 0x12d446e8435030e 0x1b1c3488495037e 0x6c340836506de 0x1d6004802b0d92) (w 0x1dc3db811300d5 0x1b1c34881bf0796 0xd4a035c009013e 0x10bc24587670602)))) (q (q (q (w 0xfe41fb872704ca 0x11cc02f834a80ef 0x76c12e807708da 0x1a44004809f0796) (w 0xf4403584a109c2 0x1b2435d801b0d02 0x5ea02fc0750056 0x11dc239829d0072)) (q (w 0x76c04d8245020a 0x240f2809f0796 0x24403584a10d22 0x401586c900be) (w 0x256423c4039804e 0x36402fc009044e 0xf2c363849504c2 0x1a4075406b8d22))) (q (q (w 0x2040de80c30206 0x14036809b0382 0x1a441e5806b001a 0x2400d809f0d8e) (w 0x179c3fe83710236 0x401586c90072 0x9c35d801b0d02 0x1c74260808c8057)) (q (w 0x152c2a786eb0a12 0x8f43da876f0a8e 0x1a0400080398352 0xac01386bb0036) (w 0x9bc428809a80d3 0x1ae00483f9044e 0x11dc08180430199 0xf2c0be809b023a))))) (q (q (q (q (w 0x205411080bd000a 0xac3638691037e 0x2401380690d92 0x3340c88224800b) (w 0x3b4030807d00b2 0x87c17d85c910ce 0x138442e888f017a 0x1aec1e88063102a)) (q (w 0x128403486c90056 0x6c340800506de 0x1572021c009004e 0x56c2a482fd0096) (w 0x18c3c4885d0df2 0xdbc02182070352 0x1a040008069000a 0x9c01586bb0036))) (q (q (w 0x21b41ba8256800b 0x142438e84c11212 0x152c2a786eb0e2a 0x1ed43b785470a92) (w 0x1aa021c1a9047a 0x7640b98477026a 0x36a025c0090d22 0x240a48175001a)) (q (w 0x81400580ea801b 0x340c780b1010a 0x12c08e811f0206 0x1a441e586c7092a) (w 0x23ba005c0090036 0x1942a480eb0a22 0x70404087890206 0x1b241e5800b040e)))) (q (q (q (w 0x1aec1f888150086 0x179c1b880290b92 0x1b1c01580050ffa 0x9c00d86810d22) (w 0xdc408d400b8012 0x435d800b001b 0x1a0400285e70ffa 0x20da002c0270036)) (q (w 0x91c08f8277009a 0x76c26e87310576 0x96a005c00908fe 0x1bc23d801b082a) (w 0x1ba013c009090a 0xa60048485082a 0x2c2f0844b0019 0x5c031888f0b8e))) (q (q (w 0xe435c84d30d6e 0x1bc0138029003a 0xf4400d847f090a 0x2e004847b000e) (w 0x12006c01b0ce9 0x1a2c20a8009047e 0x1400380010016 0x2e004817a800b)) (q (w 0x47a00bc0090149 0x240df401d8012 0xa600481c2804f 0x76a015c0090101) (w 0x2432040398012 0x12e00481e08087 0x91a026c009044d 0x2405340598012)))))))) (q (q (q (q (q (q (w 0x18e00480d280c3 0x27a032c0090295 0x2408a40698012 0x108401b80468013) (w 0x23cc38a86dd0dd6 0x9fc23e858f0b1a 0x8f400280010036 0x11e47f85e6806f)) (q (w 0xfec23a84ff0015 0x16400e8277009a 0x3bc02cc063016a 0x62031c3b9067e) (w 0x1402e82dd005e 0x1e1c197401980d2 0x13ec012801f024e 0x20b43da80b3033a))) (q (q (w 0x154c2e180510032 0x15442a0850d0e2a 0x11f426f85970b1e 0x19dc25c800108f6) (w 0x6600280690036 0x6400fc0490d3d 0xbe20d8019800a 0x1a7c00384150d31)) (q (w 0x64002802f00bb 0x1a401b80050d42 0x106c00cc005003e 0x1a1c002801900ba) (w 0xc42e34019800a 0x1adc3fc81ab0de2 0x6400fc23d0826 0xc60348037005f)))) (q (q (q (w 0x3fc078889d01c9 0x1ed42e685c9033a 0xb9c038405d8aa6 0xc14039406b85fe) (w 0x14e03583ab00a6 0x6ac02980410589 0x1bc407280ff0b92 0x66c46c8465091e)) (q (w 0x153437587150a06 0x179c3fe85470a92 0x1b1c11e804500ba 0x154c2e440418d76) (w 0x16cc0ca855101e6 0x8f40cd84db008e 0x10424484a10972 0xfc401886810d6a))) (q (q (w 0x12400280010036 0x6425c804f0032 0x1ad415586b68063 0xbc00c8031082a) (w 0xbe00c84b9009e 0x1782020c41b0061 0x96c12584a100c6 0xbc20a801b0082)) (q (w 0x13c00c80310352 0x9200cc0190972 0x14411e80691046 0x165c2a885530b82) (w 0x20e4005402588fa 0x4bc032802b04ca 0x11a40cd868b07da 0x49c3c981b508ce))))) (q (q (q (q (w 0x150438a86eb004a 0x165c2c7858d0d26 0x3411e847d006e 0x1a42006c0690032) (w 0x36024800d0032 0x51434840258836 0x64012800d082a 0x6601f869e801b)) (q (w 0xf402784130d71 0x17a012c00d0036 0x1f34130846f08e6 0x3436483b70e6e) (w 0x340028019004a 0x6401986908033 0x12400cc00d0036 0xaec06c804c804b))) (q (q (w 0x3435183cb0e62 0x5ba015c0050072 0x17d410c837b0aa2 0x1774416803b0d42) (w 0x6c33b80190056 0x1400686a30796 0xcfc02c402b804a 0x6407783b901ea)) (q (w 0x74010402f8056 0xcfc30c82bb12be 0x6c34280050556 0x9400c83b9104e) (w 0x3401785eb0056 0x64064802a8037 0x14343401b8036 0x3434a40058036)))) (q (q (q (w 0x6400280c90036 0x15cc0ac83da800b 0x2a006c5050ac6 0x1cbc15d400b80c2) (w 0x1c0400b802d0096 0x55c36340138026 0x8f401180130bce 0x1415486568027)) (q (w 0x4e00286730026 0x4c00bc57b0d21 0x22d434f4013800a 0x15a009c0050026) (w 0x6bc0d681410932 0xe40088019800a 0x6e3d8802701da 0x400ec04300a9))) (q (q (w 0x1ec40084021800a 0x22d2008c03901da 0x8600280130042 0x1724008c0190021) (w 0x66013823d0e42 0xe404d80090015 0xa42388019074a 0xdbc36380270e52)) (q (w 0x44363400986ca 0x2e3e58707040e 0x154438e807f04a1 0xffc2d485a7041a) (w 0x1b1a008c23d0fca 0x2c1d480110036 0x137c00485330b92 0x1dbc35586bb0002)))))) (q (q (q (q (w 0x1411e84b90d3e 0xc49b88a08013 0xdc410589170e86 0x225406884928007) (w 0x854001400b847a 0x1c5438e80968007 0x19a008c5490a9e 0x4412888550006)) (q (w 0x3436c86eb0016 0x1ff41b888950752 0x10c3b780090bce 0x1aec355869f047a) (w 0x1400080130042 0x1a1c32a801c8007 0x1400186910026 0x10c004c0490007))) (q (q (w 0x1044004400b800a 0x1c00586990d2e 0x7a001c0050006 0x1441f800300f6) (w 0x103403d86b48013 0x1400486ab0006 0x24002883e8013 0xc03d827a8013)) (q (w 0x106c004800500b6 0x11c07981948017 0x136c00180150d02 0x154c2e484b90942) (w 0x1f942138034801b 0x1bac36e87f3042e 0x10c424485470a92 0x8f400a8681001a)))) (w 0x2400586ab0d76 0x600280030002 0x38092 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644759679),(1,14429446184),(2,229),(3,2040039),(7,16711974953),(11,16644866262),(36,2039848),(60,125352782274660),(918,17114652887),(1048,126459138834473),(1055,16644866089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0xc20c80051061 0x5c000c001000e 0x10343454003800a 0x43448003000e) (w 0x1e43554001800a 0xe2068001000a 0x14000841700f1 0x1ad439686c8800f)) (q (w 0x400386910006 0x3c41f40018092 0x50002 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h120 h122 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1490 85),Z2639,(R Z3997 u43 43)⟩,⟨Z404,(R u100 Z1796 100),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4121⟩,⟨(R u85 (R u65 Z868 65) 85),(R u56 Z2025 56),Z3378,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1128,Z2359,Z3829,Z1128⟩⟩,⟨⟨(R u1 Z42 1),Z1533,(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨Z491,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3158,Z4139⟩,⟨Z930,(R u121 Z2106 121),Z3505,Z930⟩,⟨(R u32 Z1190 32),Z2379,Z3874,(R u32 Z1190 32)⟩⟩,⟨⟨(R u12 Z152 12),(R u27 Z1566 27),Z2806,(R Z4040 u43 43)⟩,⟨Z654,(R u37 Z1906 37),(R (R Z3236 u59 59) u64 64),Z4159⟩,⟨Z1017,(R (R Z2169 u108 108) u122 122),Z3579,Z1017⟩,⟨(R u121 Z1280 121),Z2420,(R Z3908 u43 43),(R u121 Z1280 121)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 (R u65 Z1703 65) 101),(R u56 (R u52 Z2878 52) 56),Z4089⟩,⟨(R u79 Z764 79),(R u37 Z1960 37),(R (R Z3316 u96 96) u120 120),(R u79 Z764 79)⟩,⟨(R u85 Z1068 85),(R u101 Z2320 101),Z3670,(R u85 Z1068 85)⟩,⟨(R Z1340 u122 122),Z2477,Z3954,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1501 32),(R (R Z2645 u116 116) u123 123),Z4001⟩,⟨(R u65 Z441 65),(R u100 Z1800 100),(R u57 Z3106 57),(R Z4125 u43 43)⟩,⟨Z898,(R u100 Z2042 100),Z3434,Z898⟩,⟨(R u21 Z1133 21),Z2366,Z3835,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1545,(R u101 (R u85 Z2742 85) 101),(R Z4024 u43 43)⟩,⟨Z503,(R u37 Z1878 37),(R (R Z3184 u58 58) u64 64),Z4143⟩,⟨(R u27 Z945 27),Z2126,Z3521,(R u27 Z945 27)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2390,Z3879,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1608 32),(R u56 Z2816 56),Z4044⟩,⟨(R Z695 u16 16),(R u101 Z1932 101),(R Z3258 u123 123),Z4166⟩,⟨(R Z1037 u116 116),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3615,(R Z1037 u116 116)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u79 Z2426 79),Z3915,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u79 Z343 79),Z1732,(R u57 Z2928 57),Z4097⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 Z1985 101),Z3322,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u21 Z1078 21),Z2332,Z3713,(R u21 Z1078 21)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z2486 u108 108),Z3959,(R (R (R Z1443 u76 76) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1512 32),(R u52 Z2651 52),Z4006⟩,⟨Z459,Z1811,(R u57 Z3118 57),(R Z4130 u43 43)⟩,⟨Z920,(R u100 Z2055 100),Z3452,Z920⟩,⟨(R u85 Z1159 85),Z2370,Z3860,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1550 u96 96),(R u56 Z2764 56),Z4028⟩,⟨(R Z507 u76 76),(R u101 Z1890 101),(R Z3206 u122 122),Z4148⟩,⟨Z972,(R Z2142 u58 58),Z3563,Z972⟩,⟨(R (R Z1230 u96 96) u120 120),Z2411,Z3885,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u100 Z186 100),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2851,Z4049⟩,⟨Z715,(R u101 Z1936 101),(R Z3263 u123 123),Z715⟩,⟨(R u21 Z1044 21),(R u37 Z2287 37),Z3619,(R u21 Z1044 21)⟩,⟨Z1316,Z2435,Z3943,Z1316⟩⟩,⟨⟨(R Z378 u16 16),(R u100 Z1751 100),(R u121 Z2941 121),Z4101⟩,⟨(R u79 Z812 79),(R u101 Z1995 101),Z3331,(R u79 Z812 79)⟩,⟨(R u85 Z1105 85),Z2342,Z3757,(R u85 Z1105 85)⟩,⟨(R u21 Z1456 21),Z2541,Z3983,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1516 32),(R u56 (R u52 Z2660 52) 56),Z4013⟩,⟨(R u12 Z473 12),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z3138 121),Z4134⟩,⟨Z925,(R u121 Z2093 121),Z3488,Z925⟩,⟨(R u85 Z1170 85),Z2374,Z3866,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1557 32),Z2799,Z4033⟩,⟨(R u79 Z645 79),(R u101 Z1895 101),Z3211,Z4153⟩,⟨Z992,(R (R Z2164 u108 108) u122 122),Z3570,Z992⟩,⟨(R u57 Z1242 57),(R u79 Z2415 79),Z3901,(R u57 Z1242 57)⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1677 1) 37),(R Z2855 u120 120),Z4085⟩,⟨Z720,(R u101 Z1940 101),Z3302,Z720⟩,⟨(R u85 Z1062 85),(R u101 Z2311 101),Z3661,(R u85 Z1062 85)⟩,⟨Z1328,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3950,Z1328⟩⟩,⟨⟨Z394,Z1755,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4116⟩,⟨(R u21 (R u1 Z836 1) 21),Z2009,Z3341,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),Z2346,Z3762,(R u85 Z1109 85)⟩,⟨(R u85 Z1481 85),(R (R Z2591 u116 116) u122 122),Z3991,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u85 Z1493 85),(R (R Z2641 u116 116) u123 123),(R Z3998 u43 43)⟩,⟨Z405,(R u100 Z1797 100),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4122⟩,⟨(R u85 (R u65 Z873 65) 85),Z2026,Z3395,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1129,Z2361,Z3830,Z1129⟩⟩,⟨⟨(R u1 Z43 1),Z1536,(R u37 (R u21 Z2719 21) 37),Z4020⟩,⟨Z492,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z3179 u58 58) u64 64),Z4140⟩,⟨Z933,(R u121 Z2109 121),Z3510,Z933⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2381,Z3875,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u12 Z155 12),(R u79 Z1595 79),(R u56 Z2811 56),Z4041⟩,⟨(R Z669 u69 69),(R u37 Z1908 37),Z3239,Z4160⟩,⟨Z1020,(R (R Z2217 u108 108) u123 123),Z3596,Z1020⟩,⟨(R Z1282 u91 91),(R u79 Z2421 79),Z3909,(R Z1282 u91 91)⟩⟩,⟨⟨Z333,(R u101 (R u65 Z1704 65) 101),(R (R u56 Z2883 56) u64 64),Z4090⟩,⟨(R u79 (R Z771 u75 75) 79),(R u37 Z1961 37),Z3317,(R u79 (R Z771 u75 75) 79)⟩,⟨(R u85 Z1073 85),Z2325,Z3707,(R u85 Z1073 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2482 u108 108),Z3955,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1503 32),(R Z2646 u123 123),Z4002⟩,⟨(R u65 Z449 65),(R u100 Z1801 100),(R u57 Z3111 57),(R Z4126 u43 43)⟩,⟨Z901,(R u100 Z2044 100),Z3437,Z901⟩,⟨(R u21 Z1142 21),Z2367,Z3854,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1546,(R u101 (R u85 Z2745 85) 101),Z4025⟩,⟨Z504,(R u37 Z1882 37),Z3187,Z4145⟩,⟨(R u27 Z954 27),(R (R Z2138 u44 44) u58 58),Z3522,(R u27 Z954 27)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2404 u15 15) u43 43),Z3880,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u100 Z177 100),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2824,Z4045⟩,⟨(R Z697 u16 16),(R u101 Z1933 101),(R Z3259 u123 123),Z4167⟩,⟨(R Z1038 u116 116),(R (R Z2222 u75 75) u123 123),Z3616,(R Z1038 u116 116)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u79 Z2427 79),Z3917,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1735 u36 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4098⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 Z1986 101),Z3325,(R u79 (R Z776 u75 75) 79)⟩,⟨(R u21 Z1080 21),Z2335,Z3715,(R u21 Z1080 21)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),(R Z2487 u108 108),Z3960,(R (R (R Z1445 u76 76) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1513 32),(R u56 (R u52 Z2652 52) 56),Z4008⟩,⟨(R u12 Z470 12),Z1817,Z3129,(R Z4131 u43 43)⟩,⟨Z922,(R Z2061 u120 120),Z3454,Z922⟩,⟨(R u85 Z1166 85),Z2371,Z3861,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1552 u96 96),(R u56 Z2768 56),Z4029⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 Z1891 101),(R Z3207 u122 122),Z4149⟩,⟨Z981,(R (R Z2143 u44 44) u58 58),Z3564,Z981⟩,⟨(R (R Z1232 u96 96) u120 120),(R u79 Z2412 79),Z3886,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z262,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2852,Z4081⟩,⟨Z717,(R u101 Z1937 101),Z3291,Z717⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2291 37),Z3620,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1317,Z2437,Z3944,Z1317⟩⟩,⟨⟨(R Z379 u16 16),(R u100 Z1752 100),(R u121 Z2942 121),Z4102⟩,⟨Z818,(R u101 Z1996 101),Z3333,Z818⟩,⟨(R u85 Z1106 85),Z2343,Z3758,(R u85 Z1106 85)⟩,⟨(R u21 Z1461 21),(R u52 Z2554 52),Z3984,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1519,(R u56 (R u52 Z2665 52) 56),Z4014⟩,⟨(R u12 Z474 12),(R (R u100 Z1866 100) u108 108),(R u121 Z3143 121),Z4135⟩,⟨Z926,(R u121 Z2096 121),Z3495,Z926⟩,⟨(R u85 Z1171 85),Z2375,Z3868,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u27 Z1558 27) 32),(R Z2800 u120 120),Z4036⟩,⟨(R u79 Z647 79),(R u101 Z1898 101),(R (R Z3232 u59 59) u64 64),Z4156⟩,⟨Z995,(R (R Z2166 u108 108) u122 122),Z3572,Z995⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2416,Z3904,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z288,(R u37 (R u1 Z1678 1) 37),(R Z2856 u120 120),Z4086⟩,⟨Z721,(R u101 Z1941 101),(R (R Z3312 u96 96) u120 120),Z721⟩,⟨(R u85 Z1064 85),(R u101 Z2313 101),Z3663,(R u85 Z1064 85)⟩,⟨(R Z1336 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z3951 u43 43),(R Z1336 u122 122)⟩⟩,⟨⟨Z399,Z1756,Z3052,Z4117⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,Z3351,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1110 85),Z2348,Z3763,(R u85 Z1110 85)⟩,⟨(R u85 Z1484 85),(R (R Z2593 u116 116) u122 122),Z3992,(R u85 Z1484 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1496,(R (R Z2642 u116 116) u123 123),Z3999⟩,⟨(R u65 Z437 65),(R u100 Z1798 100),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4123⟩,⟨(R u85 (R u65 Z875 65) 85),(R u56 Z2027 56),Z3432,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1130 21),Z2362,Z3832,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1543,(R u37 (R u21 Z2720 21) 37),Z4021⟩,⟨Z495,(R u37 Z1874 37),(R (R Z3180 u58 58) u64 64),Z4141⟩,⟨Z934,Z2112,Z3517,Z934⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2382,Z3876,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u12 Z158 12),(R u79 Z1599 79),(R u56 Z2814 56),Z4042⟩,⟨Z671,(R u37 Z1910 37),Z3245,Z4161⟩,⟨Z1023,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3602,Z1023⟩,⟨Z1288,(R u79 Z2424 79),Z3910,Z1288⟩⟩,⟨⟨(R u79 Z334 79),Z1712,(R u57 Z2924 57),Z4091⟩,⟨(R u79 (R Z772 u75 75) 79),(R u37 Z1972 37),Z3318,(R u79 (R Z772 u75 75) 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2329,Z3708,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1435,(R Z2483 u108 108),Z3956,Z1435⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1504 32),(R u56 (R u52 Z2648 52) 56),Z4003⟩,⟨(R u65 Z450 65),Z1808,(R u57 Z3112 57),(R Z4127 u43 43)⟩,⟨Z903,(R u100 Z2048 100),Z3439,Z903⟩,⟨(R u85 Z1157 85),Z2368,Z3858,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1547 u96 96),(R u101 (R u85 Z2746 85) 101),Z4026⟩,⟨Z505,(R u37 (R Z1888 u5 5) 37),Z3198,Z4146⟩,⟨(R Z959 u3 3),(R (R Z2140 u44 44) u58 58),Z3524,(R Z959 u3 3)⟩,⟨Z1214,(R (R Z2408 u15 15) u43 43),Z3881,Z1214⟩⟩,⟨⟨(R u100 Z180 100),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2849,Z4047⟩,⟨Z698,(R u101 Z1934 101),(R Z3260 u123 123),Z698⟩,⟨(R Z1039 u116 116),Z2276,Z3617,(R Z1039 u116 116)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u79 Z2428 79),Z3941,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z369,(R u100 Z1749 100),(R u121 Z2939 121),Z4099⟩,⟨(R u79 Z805 79),(R u101 Z1987 101),Z3327,(R u79 Z805 79)⟩,⟨(R u21 Z1081 21),Z2340,Z3752,(R u21 Z1081 21)⟩,⟨(R u21 Z1449 21),(R u121 Z2516 121),Z3981,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1514 32),(R u56 (R u52 Z2654 52) 56),Z4011⟩,⟨(R u12 Z471 12),(R u100 Z1845 100),(R u121 Z3132 121),(R Z4132 u43 43)⟩,⟨Z923,Z2064,Z3456,Z923⟩,⟨(R u85 Z1167 85),Z2372,Z3863,(R u85 Z1167 85)⟩⟩,⟨⟨Z87,Z1553,Z2796,Z4031⟩,⟨Z618,(R u101 Z1892 101),(R Z3209 u122 122),Z4151⟩,⟨(R Z983 u91 91),Z2148,Z3566,(R Z983 u91 91)⟩,⟨Z1235,Z2413,Z3899,Z1235⟩⟩,⟨⟨(R Z270 u5 5),Z1659,(R Z2853 u120 120),(R Z4083 u43 43)⟩,⟨Z718,(R u101 Z1938 101),Z3293,Z718⟩,⟨(R u85 Z1060 85),(R u101 Z2304 101),Z3632,(R u85 Z1060 85)⟩,⟨Z1322,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3947,Z1322⟩⟩,⟨⟨Z383,(R u100 Z1753 100),(R u121 Z2943 121),(R Z4114 u43 43)⟩,⟨(R (R Z829 u76 76) u96 96),(R u101 Z1998 101),Z3337,(R (R Z829 u76 76) u96 96)⟩,⟨(R u85 Z1107 85),Z2344,Z3759,(R u85 Z1107 85)⟩,⟨Z1470,(R (R Z2588 u116 116) u122 122),Z3989,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1525,Z2700,Z4015⟩,⟨(R u12 Z475 12),(R (R u100 Z1867 100) u116 116),(R u121 Z3144 121),Z4136⟩,⟨Z927,(R u121 Z2100 121),Z3500,Z927⟩,⟨Z1182,Z2377,Z3870,Z1182⟩⟩,⟨⟨(R Z139 u75 75),(R u32 (R u27 Z1560 27) 32),(R Z2802 u120 120),Z4037⟩,⟨(R u79 Z648 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3233 u59 59) u64 64),Z4157⟩,⟨Z1001,(R (R Z2167 u108 108) u122 122),Z3574,Z1001⟩,⟨(R u121 Z1268 121),(R u79 Z2417 79),Z3905,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1692 65) 101),(R u56 Z2863 56),Z4087⟩,⟨Z722,Z1957,(R (R Z3314 u96 96) u120 120),Z722⟩,⟨(R u85 Z1065 85),(R u101 Z2316 101),Z3665,(R u85 Z1065 85)⟩,⟨(R Z1337 u122 122),Z2464,Z3952,(R Z1337 u122 122)⟩⟩,⟨⟨Z401,Z1758,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4118⟩,⟨(R u21 (R u1 Z847 1) 21),(R u56 Z2019 56),Z3357,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1111 85),Z2356,Z3764,(R u85 Z1111 85)⟩,⟨(R u85 Z1487 85),Z2594,Z3995,(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1500,(R (R Z2644 u116 116) u123 123),Z4000⟩,⟨(R u65 Z440 65),(R u100 Z1799 100),Z3105,(R Z4124 u43 43)⟩,⟨Z883,(R u56 Z2031 56),Z3433,Z883⟩,⟨(R u21 Z1131 21),Z2365,Z3833,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1544,(R u101 (R u85 Z2736 85) 101),Z4023⟩,⟨Z502,(R u37 Z1875 37),(R (R Z3181 u58 58) u64 64),Z4142⟩,⟨Z936,Z2117,Z3519,Z936⟩,⟨(R u32 Z1199 32),Z2385,Z3878,(R u32 Z1199 32)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z1601 u91 91) u96 96),(R u56 Z2815 56),Z4043⟩,⟨(R Z694 u16 16),(R u37 Z1912 37),Z3246,Z4165⟩,⟨Z1029,(R (R (R Z2220 u75 75) u108 108) u123 123),Z3614,Z1029⟩,⟨(R Z1309 u28 28),Z2425,Z3911,(R Z1309 u28 28)⟩⟩,⟨⟨(R u79 Z335 79),Z1729,(R u57 Z2925 57),Z4092⟩,⟨(R u79 (R Z773 u75 75) 79),(R u37 Z1973 37),Z3321,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u21 Z1077 21),Z2330,Z3710,(R u21 Z1077 21)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z2484 u108 108),Z3958,(R (R (R Z1441 u76 76) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1511 32),(R u52 Z2649 52),Z4004⟩,⟨(R Z455 u75 75),Z1809,(R u57 Z3117 57),(R Z4128 u43 43)⟩,⟨Z906,(R u100 Z2050 100),Z3445,Z906⟩,⟨(R u85 Z1158 85),Z2369,Z3859,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1549 u96 96),Z2753,Z4027⟩,⟨(R Z506 u76 76),(R u101 Z1889 101),(R Z3205 u122 122),Z4147⟩,⟨Z969,(R (R Z2141 u44 44) u58 58),Z3525,Z969⟩,⟨Z1220,Z2409,Z3882,Z1220⟩⟩,⟨⟨(R u100 Z183 100),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2850,Z4048⟩,⟨Z703,(R u101 Z1935 101),(R Z3262 u123 123),Z703⟩,⟨(R Z1041 u116 116),(R u37 Z2278 37),Z3618,(R Z1041 u116 116)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2429,Z3942,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z372,(R u100 Z1750 100),(R u121 Z2940 121),Z4100⟩,⟨(R u79 Z807 79),(R u101 Z1988 101),Z3328,(R u79 Z807 79)⟩,⟨(R u21 Z1085 21),Z2341,Z3756,(R u21 Z1085 21)⟩,⟨(R u21 Z1452 21),Z2537,Z3982,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1515 32),(R u56 (R u52 Z2658 52) 56),Z4012⟩,⟨(R u12 Z472 12),(R u100 Z1848 100),(R u121 Z3137 121),Z4133⟩,⟨Z924,(R u57 Z2070 57),Z3458,Z924⟩,⟨(R u85 Z1168 85),Z2373,Z3864,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u27 Z1554 27) 32),Z2797,Z4032⟩,⟨(R (R (R Z640 u5 5) u9 9) u15 15),(R u101 Z1894 101),(R Z3210 u122 122),Z4152⟩,⟨Z989,Z2150,Z3569,Z989⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2414,Z3900,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1666 1) 37),(R Z2854 u120 120),(R Z4084 u43 43)⟩,⟨Z719,(R u101 Z1939 101),Z3296,Z719⟩,⟨(R u85 Z1061 85),(R u101 Z2310 101),Z3635,(R u85 Z1061 85)⟩,⟨Z1325,(R (R Z2459 u16 16) u64 64),Z3948,Z1325⟩⟩,⟨⟨Z392,(R u100 Z1754 100),(R u121 Z2944 121),Z4115⟩,⟨Z830,(R u101 Z2000 101),Z3339,Z830⟩,⟨(R u85 Z1108 85),Z2345,Z3760,(R u85 Z1108 85)⟩,⟨(R u85 Z1475 85),(R (R Z2589 u116 116) u122 122),Z3990,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1532,(R u37 (R u21 Z2710 21) 37),Z4016⟩,⟨Z478,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z3150 121),Z4138⟩,⟨Z929,(R u121 Z2102 121),Z3501,Z929⟩,⟨(R u32 Z1187 32),Z2378,Z3873,(R u32 Z1187 32)⟩⟩,⟨⟨Z141,(R u32 Z1562 32),(R Z2803 u120 120),Z4039⟩,⟨Z651,Z1905,(R (R Z3234 u59 59) u64 64),Z4158⟩,⟨(R Z1010 u28 28),(R Z2168 u122 122),Z3578,(R Z1010 u28 28)⟩,⟨(R u121 Z1271 121),(R u79 Z2418 79),Z3907,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1698 65) 101),(R u56 Z2869 56),Z4088⟩,⟨Z723,Z1958,(R (R Z3315 u96 96) u120 120),Z723⟩,⟨(R u85 Z1066 85),(R u101 Z2317 101),Z3668,(R u85 Z1066 85)⟩,⟨(R Z1339 u122 122),Z2475,Z3953,(R Z1339 u122 122)⟩⟩,⟨⟨Z403,Z1763,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4119⟩,⟨(R u85 (R u65 Z862 65) 85),(R u56 Z2021 56),Z3372,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),Z2358,Z3823,(R u85 Z1112 85)⟩,⟨(R u85 Z1488 85),Z2636,Z3996,(R u85 Z1488 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
