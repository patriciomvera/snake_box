import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2722851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771861020) (lf 57349) (lf 57349)) (lf 95119098552453) (lf 6912925767) (lf 1957999)) (node (node (lf 24740957921293) (lf 15772155968) (lf 24740957921293) (lf 24740957921293)) (lf 15906250925) (lf 16040714383) (lf 3195139)) (node (lf 117110136316053) (lf 33538661720085) (lf 136904298930391) (lf 3244349)) (node (lf 119859250946194) (lf 7084401006900703232156) (lf 1053968771944571074) (lf 3482023))) (node (node (node (lf 2483101701) (lf 16643981347) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 180325276237892) (lf 62129856946257)) (node (node (lf 6493974569610265067656) (lf 1925315) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91277957943850287122137102) (lf 132506252353681) (lf 3358995)) (node (lf 3691175955) (lf 1396149973036613654) (lf 1843419) (lf 3457353)) (node (lf 6375858199) (lf 864796144299327662) (lf 1612349146651181126) (lf 3416479))) (node (node (node (lf 1006706695) (lf 105565196386356) (lf 1006706695) (lf 1006706695)) (lf 128104447402121) (lf 1794243) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 14362173526) (lf 14161240211) (lf 14161240211)) (lf 11215908654132681342992) (lf 1744981) (lf 3522847)) (node (lf 963870386017198226) (lf 12685107379) (lf 6510338139) (lf 3424599)) (node (lf 18143888220177) (lf 106115624304800) (lf 136905372803303) (lf 131951059927056))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 5436465223) (lf 2040040)) (node (node (lf 46731190509573) (lf 15772467302) (lf 46731190509573) (lf 46731190509573)) (lf 8855301943827497320616) (lf 1540282755446259734) (lf 3440943)) (node (lf 119307280490633) (lf 106115557187765) (lf 193520556818512) (lf 3539301)) (node (lf 123705863905425) (lf 6778691653) (lf 1958123) (lf 15771828248)))) (node (node (node (node (lf 548871) (lf 12080021539) (lf 548871) (lf 548871)) (lf 125905424130181) (lf 56630687883271) (lf 13503516619794991923246)) (node (node (lf 95117487743109) (lf 14228676692) (lf 95117487743109) (lf 95117487743109)) (lf 12684992653) (lf 62128917192783) (lf 3293443)) (node (lf 7822122132367603810436) (lf 11363464594523139899412) (lf 123709622493337) (lf 3408193)) (node (lf 10478020867438799962132) (lf 35738356211759) (lf 1603340847750594596) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1376323) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 180325276221448) (lf 1657386792662171696)) (node (node (lf 7674638256168252850312) (lf 16644595832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 5839167571) (lf 3326229)) (node (lf 5838659591) (lf 104465887019174) (lf 15101239501) (lf 3244363)) (node (lf 10551960982613844475918) (lf 35738356162593) (lf 13208364209366475784230) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 117659824472116) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 5436448837) (lf 1666398938913718322)) (node (node (lf 29138736029715) (lf 125359358771296) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 186922681532436) (lf 3309861)) (node (lf 18143619768329) (lf 12550824091) (lf 6376087639) (lf 3318163)) (node (lf 53328528777233) (lf 1597507) (lf 132506789388457) (lf 11275534360))) (node (node (node (lf 1677795333) (lf 12214689846) (lf 1677795333) (lf 1677795333)) (lf 1925295) (lf 7449731143) (lf 8255135803)) (node (node (lf 83418980732527781374738436) (lf 16108052592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 122610110881943) (lf 3375413)) (node (lf 972865490711134356) (lf 12685107381) (lf 1585320401457250336) (lf 3457383)) (node (lf 1008911880453062808) (lf 55531042021381) (lf 62129722662957) (lf 11275567132)))) (node (node (node (node (lf 1204357) (lf 1597475) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 127007486173319) (lf 16175194287)) (node (node (lf 918828892453707908) (lf 15033983072) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 6510223377) (lf 3449251)) (node (lf 30238247673875) (lf 103366241173652) (lf 1008925627905638552) (lf 3522881)) (node (lf 10805813397) (lf 4228309039) (lf 130307766132901) (lf 3449251))) (node (node (node (lf 13221568645) (lf 15033761888) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 745539) (lf 132507192107185)) (node (node (lf 82814444134824463330082835) (lf 126458065109076) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226767) (lf 5839151123) (lf 3473689)) (node (lf 118207768879251) (lf 855784546461073558) (lf 15101173917) (lf 3375445)) (node (lf 4362346525) (lf 11806208975238779502624) (lf 1071984270166999238) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 12080472116) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957384) (lf 1712333) (lf 15168323762)) (node (node (lf 46732801122323) (lf 131956428636256) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 14295802005) (lf 3227943)) (node (lf 1261021641035644936) (lf 35738222026781) (lf 123710025162959) (lf 3473761)) (node (lf 53330676293657) (lf 811075) (lf 1080992019110461608) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 12885450816) (lf 92918464454791) (lf 92918464454791)) (lf 3288703013) (lf 14966989007) (lf 16040845503)) (node (lf 117108257235091) (lf 92484965266054652776169490) (lf 999917878962176198) (lf 3506485)) (node (lf 1269787) (lf 12953559221) (lf 123710025179345) (lf 3244397)) (node (lf 417827) (lf 125908377182341) (lf 132507057823949) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 1035945575395639430) (lf 131407143362735)) (node (node (lf 113261375774854) (lf 15436636262) (lf 113261375774854) (lf 113261375774854)) (lf 3154436111) (lf 123709085573265) (lf 3178761)) (node (lf 5838675991) (lf 1499191) (lf 1827035) (lf 3342663)) (node (lf 4228128791) (lf 12953575607) (lf 1062975421309026468) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1925288) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 1925325) (lf 1085498367919587504)) (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 14698602707) (lf 3391773)) (node (lf 118209782145171) (lf 8254890043) (lf 1679517) (lf 3490133)) (node (lf 6509830169) (lf 106115691323553) (lf 1071983720075411622) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 876591) (lf 1941709) (lf 3080313)) (node (node (lf 29138736029701) (lf 15772450916) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 52232641372183) (lf 3244331)) (node (lf 84122774184073) (lf 35738221912093) (lf 14967038159) (lf 3375461)) (node (lf 123705863938201) (lf 1859779) (lf 909419) (lf 123155503644696))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 16040714439) (lf 15973728446)) (node (lf 99516339658901) (lf 12550856883) (lf 999917328870719638) (lf 3424567)) (node (lf 102814874558611) (lf 103915996946589) (lf 1013431976446263456) (lf 3244399)) (node (lf 55528894275589) (lf 1630279) (lf 132507057627309) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 131951865233436) (lf 286725) (lf 286725)) (lf 125905692598437) (lf 5839052807) (lf 62129856897103)) (node (node (lf 42333143965709) (lf 131954281152576) (lf 42333143965709) (lf 42333143965709)) (lf 12684992677) (lf 1712209) (lf 3227907)) (node (lf 99516339626117) (lf 1387141674136125476) (lf 123709622509721) (lf 3277117)) (node (lf 1286173) (lf 1564735) (lf 1876069) (lf 3539313))) (node (node (node (lf 4630585349) (lf 12080971828) (lf 4630585349) (lf 4630585349)) (lf 96218610196615) (lf 1477224662940811272) (lf 62129856946225)) (node (node (lf 7674566190327676371080) (lf 16107044931) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702695) (lf 1080987069898670284) (lf 3178773)) (node (lf 5838659603) (lf 11437260579116744491030) (lf 15101288605) (lf 3490121)) (node (lf 10551816850932691550222) (lf 1581121) (lf 1612349146651181094) (lf 3383707))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 1925339) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 15772336214) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11216124826914795126800) (lf 186922681647172) (lf 3178789)) (node (lf 963870386017198214) (lf 12685107355) (lf 53332690001999) (lf 3473751)) (node (lf 35736342732825) (lf 869299194305052832) (lf 132506789404841) (lf 136349106503696))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 6376005711) (lf 2040024)) (node (node (lf 46732801187861) (lf 131956831289446) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 122610110882003) (lf 3211569)) (node (lf 119307817394313) (lf 106115557187741) (lf 1585320401457250336) (lf 3359079)) (node (lf 123708011454617) (lf 5704818693) (lf 1925347) (lf 131951596797976)))) (node (node (node (node (lf 286739) (lf 12214255651) (lf 286739) (lf 286739)) (lf 99517413499013) (lf 98531217821735768159698950) (lf 16175194343)) (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 6510223437) (lf 3326211)) (node (lf 7822230220957683957892) (lf 1387141674136010772) (lf 136903762026649) (lf 3440961)) (node (lf 10478020867438799912972) (lf 4362592311) (lf 1603336999258325028) (lf 3375481))) (node (node (node (lf 9463472261) (lf 1597608) (lf 9463472261) (lf 9463472261)) (lf 127004935774343) (lf 647245) (lf 1657386792661942320)) (node (node (lf 7674638256168252833928) (lf 117661971955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 6107603027) (lf 3375385)) (node (lf 5838921751) (lf 104465887019158) (lf 1843413) (lf 3293515)) (node (lf 1318945) (lf 11806208975238779502624) (lf 131407277777095) (lf 11275468816))) (node (node (node (lf 4764917767) (lf 123157382692916) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957412) (lf 7315529805) (lf 1859795)) (node (node (lf 46730922074131) (lf 126458870415456) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783057) (lf 14564368595) (lf 3326245)) (node (lf 18143619751945) (lf 855787295844221082) (lf 6376054863) (lf 3375457)) (node (lf 53330676293661) (lf 565315) (lf 136904835899561) (lf 98966247473176))) (node (node (node (lf 1677860873) (lf 15772074038) (lf 1677860873) (lf 1677860873)) (lf 1925307) (lf 7449862223) (lf 1702428286225432634)) (node (node (lf 83418980840616371454885892) (lf 16643981419) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557187603) (lf 122609976631495) (lf 3391797)) (node (lf 972861642219094152) (lf 12685107357) (lf 193520556703776) (lf 3506535)) (node (lf 1008911880453062800) (lf 97926681115943859833552900) (lf 13429734148749316948012) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 127008023044231) (lf 132507191861423)) (node (node (lf 1171471) (lf 15301640259) (lf 1171471) (lf 1171471)) (lf 4228259887) (lf 7583965201) (lf 3514795)) (node (lf 47830433718291) (lf 99517749035156) (lf 1117015867454570648) (lf 3547567)) (node (lf 6936696433977169445004) (lf 106115691405495) (lf 1062977070778040516) (lf 3473785))) (node (node (node (lf 10000375941) (lf 15302197348) (lf 10000375941) (lf 10000375941)) (lf 819750800968704134) (lf 12175328519692063703106) (lf 132507057856721)) (node (node (lf 10134659219) (lf 14227955796) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 14430150867) (lf 3490073)) (node (lf 100615582834823) (lf 4228358203) (lf 1843357) (lf 3391829)) (node (lf 6509830173) (lf 1441187619047604256) (lf 1071984270166999206) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 15772057652) (lf 13355786375) (lf 13355786375)) (lf 1044931881915941000) (lf 15906513101) (lf 2039929)) (node (node (lf 15944596496389) (lf 136354475212896) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833321) (lf 972894631594852500) (lf 3309863)) (node (lf 1261025489527685128) (lf 33539064504349) (lf 15101321431) (lf 3490145)) (node (lf 53330676293649) (lf 1614019) (lf 1117020816129425576) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 13087801408) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 16040730831) (lf 1949918)) (node (lf 99516339626131) (lf 12282405043) (lf 999917878962176150) (lf 3522869)) (node (lf 3959660571) (lf 106115557073053) (lf 123710025179297) (lf 3309933)) (node (lf 811043) (lf 954875284410613892) (lf 132507057823917) (lf 13087506460)))) (node (node (node (node (lf 106662426886276) (lf 15435874339) (lf 106662426886276) (lf 106662426886276)) (lf 56628540137479) (lf 5436399685) (lf 16040714415)) (node (node (lf 44531361882121) (lf 876611) (lf 44531361882121) (lf 44531361882121)) (lf 7449468967) (lf 132505178595473) (lf 3211529)) (node (lf 30238247673863) (lf 1396149973036711974) (lf 1794203) (lf 3375433)) (node (lf 6375612439) (lf 12953575599) (lf 1062977070777794724) (lf 3219847))) (node (node (node (lf 13221798021) (lf 16107503728) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 1695939) (lf 8892402629997261095088)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (lf 62126769446959) (lf 14430134419) (lf 3440925)) (node (lf 118209782145159) (lf 4228341787) (lf 1008926177527169180) (lf 3539285)) (node (lf 4362346513) (lf 106115557105825) (lf 132506789404901) (lf 125353990062096))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 483363) (lf 1679501) (lf 3080313)) (node (node (lf 46730922074117) (lf 131956697071716) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607913) (lf 1540282755446358086) (lf 3260715)) (node (lf 119307817394327) (lf 33538661785629) (lf 1008928926708973774) (lf 3391845)) (node (lf 106113677893777) (lf 1613893) (lf 876643) (lf 125354526933016))) (node (node (node (lf 92919001391241) (lf 125357211287616) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 13893165199) (lf 15973728446)) (node (lf 117108525703317) (lf 12282388627) (lf 123709622509781) (lf 3506487)) (node (lf 119857237680274) (lf 12685058221) (lf 1859683) (lf 3285391)) (node (lf 10773132750418740527108) (lf 5839118407) (lf 15906676941) (lf 125354795368476))))) (node (node (node (node (node (lf 548869) (lf 136349911810076) (lf 548869) (lf 548869)) (lf 99517145063557) (lf 6912794631) (lf 62129856897071)) (node (node (lf 9887797121270329483268) (lf 136352327729216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 6510223439) (lf 3252619)) (node (lf 117110136348821) (lf 1387141674136125460) (lf 136903762043033) (lf 3350935)) (node (lf 33537319477269) (lf 35738356244535) (lf 59930162520101) (lf 3359091))) (node (node (node (lf 2483200005) (lf 12215189558) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 180324605132808) (lf 62129722499121)) (node (node (lf 7674638247921714299016) (lf 16107724912) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819243183) (lf 1008921229322190992) (lf 3227925)) (node (lf 47832446984211) (lf 100617327796375) (lf 1794261) (lf 3162443)) (node (lf 10551960982613844508694) (lf 35738356260913) (lf 1612345298024710182) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 128104447385737) (lf 1053962173398220994) (lf 811059)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 186922681647124) (lf 3195173)) (node (lf 963870385950048390) (lf 12819325107) (lf 6510338135) (lf 3490135)) (node (lf 53328528777241) (lf 106115624206496) (lf 136904835915945) (lf 85772107743256))) (node (node (node (lf 1140924423) (lf 125356540198966) (lf 1140924423) (lf 1140924423)) (lf 1925293) (lf 7449747535) (lf 16712007896)) (node (node (lf 46732801122309) (lf 136354877866086) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 119311441748119) (lf 3244337)) (node (lf 720660063086346376) (lf 12953559227) (lf 193520556818464) (lf 3408231)) (node (lf 123708011454609) (lf 6778560517) (lf 1941613) (lf 136349643374616)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885426211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 127008023109831) (lf 132507192058063)) (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 62128917192781) (lf 3350935)) (node (lf 1237015) (lf 103915996881045) (lf 136904298930329) (lf 3473729)) (node (lf 10805813403) (lf 4362592303) (lf 1603340847750348836) (lf 3408249))) (node (node (node (lf 10000343173) (lf 14228455508) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 630851) (lf 1657386792527724592)) (node (node (lf 1543675923) (lf 123159530176596) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 5704933395) (lf 3408153)) (node (lf 47832446984199) (lf 100617260679318) (lf 15101239453) (lf 3342667)) (node (lf 2214830105) (lf 1441187619047702576) (lf 131407277777063) (lf 98965710602256))) (node (node (node (lf 4765048839) (lf 125356405981236) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 7315497029) (lf 1859763)) (node (node (lf 29139004465171) (lf 15033262176) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607919) (lf 117112149942421) (lf 3162407)) (node (lf 10330320810210796666888) (lf 1548349) (lf 123710025195735) (lf 3408225)) (node (lf 35736342700049) (lf 581699) (lf 136905372803241) (lf 100065759117336))) (node (node (node (lf 9739988966106397196292) (lf 131953610063926) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128655344124076) (lf 100949364644900102929432590) (lf 1941693)) (node (node (lf 86321931657363) (lf 16644923512) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 118211661586583) (lf 3424565)) (node (lf 972865490711134344) (lf 106115557138605) (lf 15101321433) (lf 3539303)) (node (lf 303139) (lf 125908377247941) (lf 13429720636300764741676) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 1026919682631049348) (lf 963883583311200390) (lf 16040911055)) (node (node (lf 113809185431687) (lf 15302418532) (lf 113809185431687) (lf 113809185431687)) (lf 7449485359) (lf 62128917192721) (lf 3547567)) (node (lf 1677910023) (lf 846776247694688404) (lf 1117015867454554264) (lf 3293509)) (node (lf 2214813719) (lf 12953575611) (lf 1062977070778040484) (lf 3506553))) (node (node (node (lf 11074117765) (lf 15436415078) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 1695949) (lf 132507057856689)) (node (node (lf 10403094675) (lf 15772319828) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 14698586323) (lf 3522841)) (node (lf 118207768879239) (lf 4094124083) (lf 1745101) (lf 3424597)) (node (lf 2214797329) (lf 1441187618913386528) (lf 1044962122311188646) (lf 116557896908816))) (node (node (node (lf 10134610055) (lf 131953475846196) (lf 10134610055) (lf 10134610055)) (lf 368675) (lf 1679557) (lf 3080313)) (node (node (lf 29139004497941) (lf 126459138850916) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 1761367) (lf 3162411)) (node (lf 1261025489527668744) (lf 35738221977645) (lf 15101321423) (lf 3514795)) (node (lf 88521223381137) (lf 1630403) (lf 1117024664621449384) (lf 116558433779736))) (node (node (node (lf 84122371432581) (lf 116561118134336) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 14027448463) (lf 1949886)) (node (lf 117110136283283) (lf 12550840499) (lf 972895731106496662) (lf 3359031)) (node (lf 6107144219) (lf 12953559213) (lf 15101272273) (lf 3342701)) (node (lf 1351717) (lf 1026932878448541828) (lf 16175177933) (lf 116558702215196)))) (node (node (node (node (lf 1089541) (lf 1925155) (lf 1089541) (lf 1089541)) (lf 10846928735012479320070) (lf 4765294601) (lf 8855513644349823500462)) (node (node (lf 44533509398537) (lf 1925187) (lf 44533509398537) (lf 44533509398537)) (lf 4228243471) (lf 132506252353741) (lf 3326217)) (node (lf 47830433718279) (lf 1396149973036711958) (lf 14967070875) (lf 3408201)) (node (lf 6375858209) (lf 12819325111) (lf 1892455) (lf 3277179))) (node (node (node (lf 7231862348606289805445) (lf 16644374648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402149) (lf 1794255) (lf 1085498367919390896)) (node (node (lf 14161207443) (lf 125358687682646) (lf 14161207443) (lf 14161207443)) (lf 62126769446957) (lf 14698569875) (lf 3522845)) (node (lf 819738705199775878) (lf 94905178124558541550665754) (lf 1826911) (lf 3359063)) (node (lf 6509830161) (lf 869299194305052832) (lf 136904835916005) (lf 126453501706256))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (lf 876603) (lf 15906480269) (lf 3080313)) (node (node (lf 46732801155093) (lf 136354743648356) (lf 46732801155093) (lf 46732801155093)) (lf 132503030800529) (lf 1540282755446358038) (lf 3309867)) (node (lf 88520954912905) (lf 11658630518499585654812) (lf 1843297) (lf 3457381)) (node (lf 123708011454621) (lf 5704884293) (lf 1007723) (lf 126454038577176))) (node (node (node (lf 684626317392527492) (lf 126456722931776) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686309) (lf 16040845519) (lf 3162371)) (node (lf 99516071190661) (lf 837769598330101906) (lf 136903762043093) (lf 3522871)) (node (lf 119859250954395) (lf 12685058205) (lf 6913040483) (lf 3309935)) (node (lf 10773348923200854310916) (lf 6912860231) (lf 15906676909) (lf 126454307012636))))) (node (node (node (node (node (lf 155655) (lf 1376291) (lf 155655) (lf 155655)) (lf 125906229469349) (lf 56630687948871) (lf 13503521126143666798638)) (node (node (lf 86321394720901) (lf 14227767363) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 7583965263) (lf 3260675)) (node (lf 117110136283269) (lf 1387137825643986964) (lf 136904298930389) (lf 3375425)) (node (lf 10477894764999764770828) (lf 4362592315) (lf 1603340847750594628) (lf 3391859))) (node (node (node (lf 4630683653) (lf 12886278208) (lf 4630683653) (lf 4630683653)) (lf 100616656707719) (lf 180325276237832) (lf 1657386792662171728)) (node (node (lf 7674638256168252850316) (lf 16643981379) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702671) (lf 1728595) (lf 3277077)) (node (lf 3691175943) (lf 105015642742935) (lf 1794205) (lf 3195211)) (node (lf 10551960982613844508686) (lf 35738356260897) (lf 1612349146650951718) (lf 85771570872336))) (node (node (node (lf 4764803079) (lf 116560312827956) (lf 4764803079) (lf 4764803079)) (lf 128104984289417) (lf 1679437) (lf 679987)) (node (node (lf 15944596496403) (lf 136353804124246) (lf 15944596496403) (lf 15944596496403)) (lf 97318524493969) (lf 1531270608053633044) (lf 3227941)) (node (lf 1253401) (lf 12819325083) (lf 6510338127) (lf 3539287)) (node (lf 35736342732817) (lf 106115489988768) (lf 136905372803301) (lf 10200834072))) (node (node (node (lf 1677795335) (lf 126456051843126) (lf 1677795335) (lf 1677795335)) (lf 1532079) (lf 6375989319) (lf 16712007896)) (node (node (lf 83417800140907063963435012) (lf 16107044971) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691421747) (lf 122610110881991) (lf 3309875)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 1585320401457250336) (lf 3424615)) (node (lf 1008894837687255184) (lf 55531042086981) (lf 62129722662989) (lf 10469269532)))) (node (node (node (node (lf 1106053) (lf 548899) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 118211393151111) (lf 16175194319)) (node (node (lf 112711552868493) (lf 15033172035) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 7584096337) (lf 3416479)) (node (lf 1677910035) (lf 103366241173668) (lf 1117015867454570708) (lf 3506497)) (node (lf 12684861595) (lf 4228341815) (lf 130307766132963) (lf 3424633))) (node (node (node (lf 11074084997) (lf 14362673238) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 745551) (lf 132507192107241)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 6107619411) (lf 3424537)) (node (lf 100615582834835) (lf 104465886920854) (lf 1843405) (lf 3359055)) (node (lf 2214830097) (lf 1441187619047702560) (lf 128108608413863) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 1044928033423917192) (lf 7315496973) (lf 1728691)) (node (node (lf 46731190509587) (lf 15772418144) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766697) (lf 14564368533) (lf 3211559)) (node (lf 1261025489527685140) (lf 35738222026805) (lf 15101321435) (lf 3440993)) (node (lf 53328528744465) (lf 680003) (lf 1117024664621465828) (lf 105563317338136))) (node (node (node (lf 84122371432583) (lf 136351656640566) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 14027448519) (lf 1933500)) (node (node (lf 99516071190675) (lf 136355548954736) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 122609976533143) (lf 3473717)) (node (lf 972865490711117960) (lf 106115557138589) (lf 15101321377) (lf 3178861)) (node (lf 319523) (lf 125907840311429) (lf 16175177957) (lf 105563585773596)))) (node (node (node (node (lf 1597575) (lf 15033172003) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 1035941177349128326) (lf 16040911023)) (node (node (lf 113261375783055) (lf 15435874371) (lf 113261375783055) (lf 113261375783055)) (lf 4228243495) (lf 132506252353743) (lf 3383707)) (node (lf 3691192343) (lf 103366241058964) (lf 1794139) (lf 3211591)) (node (lf 4228128795) (lf 106115691372719) (lf 1044961022799544484) (lf 3539321))) (node (node (node (lf 11074183301) (lf 1376363) (lf 11074183301) (lf 11074183301)) (lf 1035927981531652230) (lf 1679555) (lf 1085498367919587536)) (node (node (lf 14161191059) (lf 131955623329876) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 14295916691) (lf 3293467)) (node (lf 118209782161559) (lf 4094124059) (lf 1745053) (lf 3473749)) (node (lf 4362346521) (lf 106115691421873) (lf 1071984270166769830) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 136351522422836) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 15906480325) (lf 3080313)) (node (node (lf 46731190542357) (lf 15301697636) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 52232641470487) (lf 3195179)) (node (lf 88520954929301) (lf 35738221977629) (lf 14967070935) (lf 3539297)) (node (lf 106113677893785) (lf 1728707) (lf 893035) (lf 117657945423896))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 4094009381) (lf 14966972615) (lf 1818814)) (node (lf 86321931657349) (lf 12148170899) (lf 999917878962077846) (lf 3408183)) (node (lf 10404369013426366930962) (lf 12953559197) (lf 15101272225) (lf 3211631)) (node (lf 55528894341157) (lf 1026937276495052932) (lf 16175177901) (lf 117658213859356)))) (node (node (node (node (lf 1409359877) (lf 16107044899) (lf 1409359877) (lf 1409359877)) (lf 10847144907794593103878) (lf 5436399625) (lf 1974385)) (node (node (lf 97317584773257) (lf 1597547) (lf 97317584773257) (lf 97317584773257)) (lf 7449600047) (lf 132505178579089) (lf 3244301)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 15101288661) (lf 3424585)) (node (lf 6375563287) (lf 12819292335) (lf 56631493189671) (lf 3309947))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 128104984289447) (lf 1925327) (lf 1085498367650955440)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 8043744303020015894674) (lf 3490079)) (node (lf 963853893275631750) (lf 12819341499) (lf 53332690034775) (lf 3408215)) (node (lf 6510092321) (lf 106115624304816) (lf 128108608659625) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 116560447045686) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 1695823) (lf 16712007896)) (node (node (lf 29139004465157) (lf 15435915366) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607889) (lf 1540278906820018198) (lf 3326251)) (node (lf 119307817394325) (lf 11658617006051033448476) (lf 53332689952801) (lf 3506533)) (node (lf 106113677861009) (lf 6778626117) (lf 1941739) (lf 10201423896))) (node (node (node (lf 756683911430455428) (lf 12885778496) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 14966972559) (lf 3187075)) (node (lf 117108257235077) (lf 1482805) (lf 119311441764505) (lf 3359035)) (node (lf 981886983818403986) (lf 12684992669) (lf 15504023779) (lf 3457393)) (node (lf 99517413531813) (lf 5302181895) (lf 8855504637150434525356) (lf 10469859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeba335c5dd0cd5 0x136a478c1b10716 0x150c26d48f38802 0x1e443a748f5880e) (w 0xbcc19548f78d5e 0x40c102831691f3 0x23f625484dc91f7 0x23fe1ca839b04d9)) (q (w 0x1382480c7a10eb5 0x240e35586970e7a 0x1514270490582a6 0x242606e8304920f) (w 0x1564278490b85ce 0x243e3d1873c921b 0x191418f49118e36 0x1e8c37a49138b4a))) (q (q (w 0xc7448bc6ab122b 0x246e173814f1233 0x1b0c0fe491d81ba 0x247e006867d0cfe) (w 0x53a490c64d0b65 0x7fc2ff4923823e 0x133422b8315040e 0x243c35549258c9e)) (q (w 0x1372494c4dd124f 0xb9c18e492b8c8e 0x137a497c12b125b 0x24ce25489318256) (w 0x191c1ab80d50609 0x241e08c8906926b 0x24de45b85ef115d 0x1ae249cc57d0b41)))) (q (q (q (w 0x1e8c39846b98f42 0x1e4435d493b8e7a 0x1e1432446ed8dda 0x1e8438447858d2e) (w 0x20b42848830927b 0x25063d1874a927f 0x159a4a1c93b098d 0x15a24a2c68f0e9a)) (q (w 0x1a4e38786930ea6 0x1e043a149478756 0x245437449498ed2 0x190c2c5494b8636) (w 0x253e3d08732929b 0x172c43d49518e9a 0x164a4a9c827110a 0x1e3c32c49558bde))) (q (q (w 0x255e3a786918d22 0x158c4acc9410e79 0x25763a6856a92b7 0x136a4afc7330d1e) (w 0x136a4b0c6970e7a 0x1d543a9496392b2 0x1baa4b2c70f0ea7 0x259e1d5893d927a)) (q (w 0xc1a4a2c9450e65 0x1e4439a494b9296 0x251426446bb8d76 0x25a63c686588e6b) (w 0x25b6399896b8d1e 0x25c6254896f898e 0x7fc10388d904d9 0x1a46348870a92e7))))) (q (q (q (q (w 0x245438349758766 0x25e6167826c92ef 0x1baa4bdc8b511fd 0x25f6183896b92d6) (w 0xa6418d497f85ce 0xb9c1834299853a 0x26061c183b2853b 0x260e42b81011171)) (q (w 0x1caa4c2c10102d5 0x97c21986dd0e92 0x2626113832c930f 0x3d44c5c2f70621) (w 0x263e16d83be931b 0x18e24c8c1ff062d 0xcaa4c9c5ef0c22 0x1a3436f49958706))) (q (q (w 0xb9c4a546df84be 0x1bac3d0878c9297 0x26661cc832a932f 0xefa4cdc227065d) (w 0xdc40ff899d91fe 0x268617d832a933f 0xc424d1c6450b15 0x9f413649a585e6)) (q (w 0x26a63d086ea934f 0x1bc2454c8a90035 0x26b639c89ab8eaa 0x26be3ae87810e6d) (w 0xc424d8c58b098e 0x88419749b386fa 0x26de1ce826c936b 0x1ce24dcc95f0991)))) (q (q (q (w 0x78c42047398eaa 0x78c43b49bb9096 0x75c43c49bd9176 0x1e443c749bf83b2) (w 0x1e324e0c70b0f1f 0xa0413649c3929e 0x1d8e3d18762938b 0x193c19649c78eb2)) (q (w 0x272e32384c69393 0x94a36ec6dd04bd 0x26ca4e6c2cf03fe 0xddc1e349cf85e6) (w 0x1bd418f49d183ae 0x1c1c1d749d38d2e 0xaac15183bc93ab 0x2766062816a93af))) (q (q (w 0xc124edc0f702dd 0x151426d49dd8c8e 0x1d063c8874093bf 0x1d3c38fc7910e3d) (w 0x278e2b4842713c3 0x1a0a37cc7910df1 0x3436c89e58f12 0xda41bd826c93cf)) (q (w 0x344f2872893d3 0x250437a49e58866 0xe2c2a283230ad2 0xb9c18146f5837e) (w 0x27ae17983129283 0x1c724f6c5af0cc1 0x9b24f7c7330f42 0x17ec2ca49f185ea)))))) (q (q (q (q (q (w 0x27d61a6831093e7 0xc6a4fbc6450635 0xdfc13649f985ce 0xab404c49fb86d6) (w 0x1a2e346868a855b 0x1d6c26186430b0d 0x1942346c68f0e66 0x1cf44ef468f85f2)) (q (w 0x1d543a2475b8d2e 0x262a4efc6fb0e8b 0xbe4136498b81e6 0x27fe07184c493fb) (w 0xeba500c48f0ad1 0x28162b28a0392ca 0x21ea4b1c9630ac9 0x25442b24a0787c2))) (q (q (w 0x282e25484da9413 0x24f6182893d075d 0x1592506c48f0ad5 0x28464838a0f92b2) (w 0x1382509c4fd0cbd 0x277c18f4a1593be 0x1c8e3aa8722942f 0x15a235ac6950d69)) (q (w 0xf842614a19892a 0x287606b87ea9437 0x1a0e34286830019 0x1a1615582a3077d) (w 0x287e18386470989 0x2132510c4b90ca1 0xf844324a2387c2 0x8b44fe832a944b)))) (q (q (q (w 0x28a606284c8944f 0x1bf2515c2f3061d 0x89413646fd8d2a 0x28be06e829c945b) (w 0x97a34ac6950de5 0x27842b546f393ce 0x28c6247842093cf 0x19ea36cc6d904bd)) (q (w 0x1ca42194a338706 0x28d61b0826c8e53 0xd9e1bc836704d9 0x1dfa51bc8810fde) (w 0x28e63a8877f8f02 0x108251dc56b0c5a 0xf844f0c56b13c2 0xf842104a3d891e))) (q (q (w 0x290613183a0947f 0x1ab2521c48f1371 0x1c72375c6eb0f42 0x1c8c2104a459202) (w 0x292601b8310948f 0xc1a525c2830621 0x1e043904a4d81ba 0x2872527c6b10e43)) (q (w 0x23dc2b54a1d81ba 0x1652529c15514a3 0x45c1904a558bfa 0x7440e287ee94af) (w 0x296e48b815294b3 0x3252ec94f0d59 0xc4233ec67f0cfa 0x249c26f467f818a))))) (q (q (q (q (w 0x297e254811f1246 0x19d250bca1709bd 0x29740a74a618732 0x29742624a63898a) (w 0x7b40f88a4c94cb 0x29a608b831e94cf 0x1cc434b873d09bd 0x1e443574a6b898a)) (q (w 0x29b61c583208d5f 0x241a537c06902a9 0x1d2c34bc6970e7a 0x29ce173831e94e3) (w 0x29d626f8647063d 0x137a53bc3f10b2d 0x14f42794a798c8e 0x10561ea841494f7))) (q (q (w 0x15a253ec08b014d 0x26ac1824a7f8a8a 0x13824d5c14f0d66 0xbec3284a8192b6) (w 0x142c3324a83896e 0x2a404684a2950b 0x15aa543c1d50142 0x123c5404a8992ca)) (q (w 0x2a3628286649517 0x2a203ac0750145 0xe2c4fc4a8f80f6 0x12a44af89fe9523) (w 0x2a5603184269527 0x13ca54bc0e30991 0x25642b04a998966 0x1d604380749537)))) (q (q (q (w 0xec254ec10d09bd 0x6fc2b24a9f857e 0x2a8e0958a809543 0x2a3a51ac36d1469) (w 0x2f425f4a8f85ba 0x2a960d58a3c897f 0x1d62553c4b309a5 0x114c31c4aa98f46)) (q (w 0x296c52b44538c7e 0x228425f865094af 0x168225fc4430bc6 0x2ab626f8aab8c86) (w 0xf141e082cb1469 0x2ac606b87ec955f 0x23fa559c5070cc5 0xdc433783c10bfa))) (q (q (w 0xf1c16a88fe956b 0x14043314ab78782 0x2aee140866e9573 0x2af60b98175130d) (w 0x198255fca5d0299 0x185c1364ac18b82 0xaa413f82e29587 0x10a2562c3c50782)) (q (w 0x2afc26349ef93de 0x28aa55fc1ad01ae 0x13d2524c2f31492 0x22a2563c1390976) (w 0x9f418b4ac98272 0x154c33b427d878e 0x1312566c3991597 0x9b2567c8fd1276))))))) (q (q (q (q (q (q (w 0x532568c36306e6 0x84c1874a6594ca 0x532569c26305ea 0x2b562138a4f949e) (w 0xcb256bc7a10ec9 0x169256cc05d00be 0x24442124adb8c86 0x2b7e2bf85b295bb)) (q (w 0x29ae254840114d5 0x161a570c2cd0789 0x17943374ae3935e 0x1da63c0876895cb) (w 0x131a399cad70e65 0x15e256bc4a91446 0x16e2573c4970aa2 0xca2574c60107f2))) (q (q (w 0x2bae1cc86750b5a 0x2bb627a85af0659 0x5a23aec7810eb9 0xc5a3c0c16d005a) (w 0x1742dc4aef81f2 0x2bce15183c495e3 0x163257ac10d0655 0x2bde18b81f515ca)) (q (w 0x15dc2ff8281078d 0x137a57cc66f08b2 0x243c3c54afb95b6 0x100432a84e115fb) (w 0x195457e84dc95ff 0x9b2581c4a91603 0xe641944b058726 0x2c2627d8a98960f)))) (q (q (q (w 0x2c2e016802f062d 0x270e32a89c30989 0x5b2586c5ef0cdd 0x10044624b0f8a06) (w 0x162c554873c9623 0x15f420083e109be 0x2c4e06283169553 0x16d24d3c2a5134d)) (q (w 0xbd44d34b1580a6 0x2c5e1e38311062e 0x134a58ccafd0ca9 0x19341874b1b8202) (w 0x2c7e2498428963b 0x2c6a590c64d0625 0xaa433a4b238966 0x2c9e22e8090964b))) (q (q (w 0x2af2345c68b0019 0x6bc0c4818b0102 0x2af62a984f68103 0x2bce1cb8af30651) (w 0x26da594c2310659 0x84418949b7873e 0x1e8c39884c29657 0x12a41f084dd0e7a)) (q (w 0x2cb615783288e7b 0xcb2597c39f0cea 0x2cc617988f90556 0xc4a599c57d0b45) (w 0x154c2794a4b9496 0xe0c300867a966b 0x1c463898710966f 0x23e259cc2a3065d))))) (q (q (q (q (w 0x15f42d24b3b936e 0x23e259fc401167b 0x2cbc4f44b418732 0x15c0504b4385e6) (w 0x540a04b4580a2 0x16c19441418286 0x1d9e3c887668287 0x1e461ba836504d9)) (q (w 0x2ce41e24b47964a 0x12a45674b39872e 0x2d2601884d2959f 0x19da360c7130d81) (w 0xb5c1e34b4b8706 0x177c3374b4d86da 0xdc41e08b17169f 0x2d460958866962f))) (q (q (w 0x2d4e17982f70289 0xd601a82850425 0x187202bc0570559 0xf5420b42ad8bc2) (w 0x16061ec8580882f 0xfd21f9c3d307e5 0xf4c1fb43f587a6 0x10661ea841887ef)) (q (w 0x2c8a2ffc5df0bfd 0x175c2f6461d89fe 0x17ae2eb85ea8bdb 0x87a10ec1ef0439) (w 0x7c4178421f83de 0xfae1e583ea85e3 0x7ea205c3cd0815 0x176430341fb83da)))) (q (q (q (w 0x18262ec86088c0f 0x1d20fec1ed03f9 0x4ac536407583aa 0x2aee1bd8aba9647) (w 0x247a492c5df1249 0x1a24006491f83da 0x1a06340800c8d13 0x2c2006c6870019)) (q (w 0x1b5412f40b18d42 0x1a8636b825e8d0f 0xa8212fc6db04bd 0x1b9c17842a18dc2) (w 0xcf637f833c85e3 0x10ca36ac7250865 0x1cac21946d78e4e 0x10ce39684328db7))) (q (q (w 0x1922236c72f08d9 0x1e7433546498f0e 0x19ae3cf866a8dc3 0xcf2058c7a30161) (w 0x1e8c236433d8f46 0x19263d0864888db 0x1afa359c7550d65 0x1c4c35e46bf8eaa)) (q (w 0x1b363cc86cc8d7b 0x1b52343c7990d0d 0x1e6c36246d58f32 0x1a063cd86808d8b) (w 0x1b5a350c79b0d41 0x1e2435246d78f36 0x1b1e3c486c68d4b 0x32368c7890da1)))))) (q (q (q (q (q (w 0x1dec12f400d8ef6 0x1ade3a486b684bf 0x1a22373c7490e29 0x1d2436d46898e92) (w 0x1b2e38286ca8db7 0x1aa234ec7050d39 0x228400d46a98e0a 0x10ee21d801a8dff)) (q (w 0x6a1ebc3d70035 0x204400d43d387a6 0x1c4e44f801a8e0b 0x6a1e4c3c90035) (w 0xf6400d43d587aa 0x10de21b801a87b3 0x6a220c4410035 0x225400d47159056))) (q (q (w 0x1c9e444801a8e4b 0x6a395c8730035 0x223400d472d914a 0x1d2642e801a8e5f) (w 0x6a3aac8990035 0x224400d477b8fa6 0x1e26422801a8f0f 0x6a3ccc7b30035)) (q (w 0x64222401b8fe6 0x4e00984448033 0xcba00bc0170889 0xedc5a34445944e) (w 0x1bd609586f48f37 0x1e76099812f0e55 0xeaa3cfc6910769 0x1e861c5892f12ee)))) (q (q (q (w 0x1bce17582e90de5 0x4c00b80191151 0x4bc45447a391da 0x4ac18e47b38266) (w 0x8a42da47d38716 0x20464cb83048fe7 0x2116173882b8cae 0xcaa42ec2f70625)) (q (w 0x27041d74873936e 0x22361ab879e9113 0x195a448c0e312dd 0x11344c348959112) (w 0x16242c585d704ea 0x227e200884e9133 0x22862e1860b0c71 0x19cc33b82b30741))) (q (q (w 0x12c42018682914b 0x1f4a4cbc4dd09c2 0xafc4ba49c185ce 0x2d1e34888f0944f) (w 0x2d5617982050625 0x2d5e4e4822707ad 0x93c194839d134d 0x182c2e1892104a2)) (q (w 0x170c4904b598452 0xd5c3d04b5b8c16 0x4cc09787888f43 0x2d7e305867496bb) (w 0xf125b0c2290b65 0x1e6e3c8879b0736 0xf0416582d51609 0xe5c1e24b05878e))))) (q (q (q (q (w 0x2c143c882cb16c7 0x1e6e3cd83c08597 0x28325b2c2e50639 0xdc1874b6783a2) (w 0x2b4e56982f516d3 0xf0455d82a504da 0x27925b5cb17078e 0x13224f2c4ad0956)) (q (w 0x123c2144b6d81ae 0x2dc606b89b896df 0x55452eca5d0991 0x279e4f3842896e7) (w 0x190c18b81f50b15 0x2dd626484c3018a 0x2dd25bbc2870bfd 0x2dda5bcc94f1202))) (q (q (w 0x272c1824b7b88b2 0x198a5bec9a9129e 0xdc45b54b7f89fa 0x2d9608b8b6496d7) (w 0x2b4e17a8ad30621 0x10ca5c0c1110d05 0x15925c1c489091a 0x14f43394b858a82)) (q (w 0x18a25c4c601170f 0x17b25c5c5d70bb2 0xc725c6c6db0ee6 0x2e460888b8f85de) (w 0x2e4e4a780c5098d 0xf444498ae50b0d 0x43c0a74b958796 0x155c3d14b978196)))) (q (q (q (w 0x19d433b847d1733 0x2e76323831c9737 0x1aac4a78915098a 0x2e7e08b814f0d5a) (w 0xd7e1af825f0e05 0xf22006c00d0d4d 0x1e8a353c0f5020e 0x2e8633784590a4a)) (q (w 0x1caa5d1c0c70d11 0x2e9600980170032 0x189a5d3c10d09e5 0x2eae3378ba98bca) (w 0x54a5d6c48d0ad5 0x17643134baf822a 0x162440c4bb18bae 0x2e025d9c1ed03e6))) (q (q (w 0x45c18e4b818236 0x2ede36081a4976b 0x2b225dcc6250ad5 0xf2c2614ac98276) (w 0x1dbc2f54bbb879e 0x9d422586d58daa 0x175c36a476f8bae 0x2ef613a85ea8dab)) (q (w 0x16225dfc11710bd 0xabc4f44bc18bb6 0xe6433b4bc38bc2 0xa4c1488320978b) (w 0x3600680ea978f 0x2cca075c04b0b49 0x1e4a5e4c2950522 0x196c2c48bcb8eba)))))))) (q (q (q (q (q (q (q (w 0x11ac2d04bcd8afa 0xdc44d2446b88ce 0x3ae02480ea979f 0x54c5e8c6b50f2d) (w 0x112c5de4bd38cb6 0x2f5e305863e97ab 0x19ba5ecc57d0b0d 0xdc45154bdb86e2)) (q (w 0x2ef436f877497bb 0x2f4432e4bbd8bae 0x2f862be80ea97bf 0x2f025f1c34d075d) (w 0xec1e94bc18bae 0x2f9e248842897cb 0x4c00c80170e49 0x2fae391879497d3))) (q (q (w 0xeca5d2c8811749 0x176c2c34bed871a 0x183c3394bef8bae 0x2fce3b4879297e3) (w 0xdec5fac5f70cdd 0x19ec19384f897ef 0x4c00b872e97f3 0x19da5fdc8c30032)) (q (w 0x2ffe5fb8bfd936e 0x3006357870b075d 0x300e29c85270f45 0x10a2602c8ff0ced) (w 0x19d2358c6b10e42 0xc72603c2d711fe 0x11541fa4c0985da 0x4407a83f589a6)))) (q (q (q (w 0x28ac52482129817 0x9b44f48bf4981b 0x304625d84f8981f 0x304e278805d0279) (w 0x1db260ac60b0ce5 0x12ac2614c178dfa 0x19bc2f2868c9833 0x307623c867a9837)) (q (w 0x9b260fc0d7173d 0x19ca610c2d7059a 0x2fdc47f4c238bc2 0x309e0c88108984b) (w 0xc5a614cc21077d 0x5c3964c2b86de 0xc72616c8e90032 0x159a617c707122a))) (q (q (w 0x8ca2b3c62d1472 0x8ce2da85b1055e 0x1602618c9510991 0x254426245818bc6) (w 0x2da65b4831092a3 0x19dc33982b30559 0x304e60984f29867 0x19d261ac4bb07ad)) (q (w 0x2d0c6064c378c22 0x19bc1438a2a981b 0x30a2606cb43181a 0x1c642054c2995a6) (w 0x2f9e0358be69873 0x121421084670ad1 0x30f603381529877 0x159215cc2b917d9))))) (q (q (q (q (w 0x255c2b54bed92ae 0x31065e483b2987f 0xc72621cbbb110d 0x311e08b8c458716) (w 0xc6a235c46b0ad1 0xc7a624c3890432 0x1a245c08c4b8436 0x1682626c6dd0db2)) (q (w 0x11ac232c46508c2 0x313e3bb860688d7 0x1082628c1f50625 0x29a629c3cd0796) (w 0x18ea62ac0a90056 0x15a262bc5c30c16 0x8841944c598a8e 0x31762ab84f098b7))) (q (q (w 0x2eea62fc27903f5 0x45c5364c6192da 0xfa406d84c894db 0x16c44f685b298c7) (w 0x319623c841693db 0x13bc20a45ab8b56 0x198a277c05d08ee 0x1d4c3ca4c678a0a)) (q (w 0x31ae248856898d3 0x29c054802b0121 0x31b60e585648057 0x85c637c10d065d) (w 0x31ce07c831098e3 0x9f263ac4a91385 0x136a13ec8ff06da 0x198a63bc90f0a7a)))) (q (q (q (w 0x5403f4c798a1a 0x1e040b4816d0216 0x1e6e1cc879a98f7 0x25a263ec13702d1) (w 0x11bc20a4c7f9202 0x301e3058c069903 0x2c52641c3e10849 0x38c3f44b1580a2)) (q (w 0x1d2c48784dc990b 0xfec5404c878aca 0x322e2488a809913 0x13ca4abc9570ad1) (w 0x18c43374c8d826e 0x19d43088791077e 0x323e24789568c63 0x13d2648c90f11f9))) (q (q (w 0x325609b8c939392 0x325e15f84951475 0x123c2a284011501 0x326e23b84169933) (w 0x327630183fd0b41 0x327e3158a390ad5 0x32865a688ff0781 0x328e0b4804f02dd)) (q (w 0x10044798b890b41 0x329e04580aa994b 0x23ca654c3770fd1 0x4ac5674adb95b6) (w 0x2a4e0e58a929957 0x195253fc1bf14fd 0x171c3304cad8f16 0x16f42bf8592995f)))))) (q (q (q (q (q (w 0x2cb61598b2c9963 0x23e2659c4b309e9 0x18c20a1c2f30286 0xf845b64cb5984a) (w 0x32e620084e0996f 0x8d265dc6170ce9 0x15fc4f64cbd80b6 0x16f43304cbf8b7a)) (q (w 0x330e13c86d49983 0x265c089811d0d15 0xefa662c7290866 0x25242d04cc78502) (w 0x1b1c3944cc989c2 0x33364a485a49997 0xac41098b0b0149 0x333e21a853a8563))) (q (q (w 0x2c7a668c3e11361 0x1d8c5564b1f80d6 0x32443554aad921e 0x2b8e57184c69923) (w 0x7941654cd387c2 0x335609d8cb28597 0x322266bc3e10991 0x12bc6434c898a86)) (q (w 0x7bc0f8831a99b3 0x337608f84de99b7 0x25ba66fc96d0985 0x33861e583cf01ba) (w 0x19643c6894f1885 0x339648a878a99c7 0xb9c1824ce78cb2 0x297652e814e99d3)))) (q (q (q (w 0x53a675c07913b5 0x14443314ced8d6a 0x2f92678c4c119df 0x33ce18b831105ee) (w 0x53a67ac0d5029d 0x131c4434cf783a2 0x33ee1c583b299f3 0x20a267ec0b50791)) (q (w 0x108424788a30b9a 0x33fe39083cb079a 0xf3466e4d018cc2 0x3fc67e4d03879e) (w 0x28660de8a1899fb 0x1514682c1b3190d 0x32b2684c12b1a0f 0x6b45cf4d0b8f0a))) (q (q (w 0xf2c1e68a309a1b 0x19643ca87231463 0x9c412f86e09a1f 0xc0c1da8389070a) (w 0x203c1ab81cb075e 0x1a5438884311136 0xf34498443185ce 0x1e2c48786e1879e)) (q (w 0x3446445880f8cb2 0x43458ccb1909bd 0x34561e783cd1a27 0xc4417a82f702fd) (w 0x14dc3f883571086 0x1e5c38883af069a 0x81c18b4d1799fa 0x4ac5db87469a33))))) (q (q (q (q (w 0x346e0df86e10a8a 0x223c0df838b1a2d 0x1e344a78c4310e2 0x345e28d885b0cb2) (w 0x108c68ecbeb0cb1 0xf3c1e684de8847 0x348603c88289a3f 0x2fae32c8beb0849)) (q (w 0xf22691c5550cf1 0x345a692c0190026 0x8144144d178a56 0x345e68b8ce29a4f) (w 0x3184694c52b110d 0x34b607183049a57 0x77c0b2807b1051 0x34be62984910f62))) (q (q (w 0x2f2e32d8bcb0b15 0x222a698c7950cb1 0x142427f888f1a12 0x12442114d33879e) (w 0x223c3d883cb079a 0x5ac0f181df00c6 0x2e43f88d3302d2 0x5a427f8d108847)) (q (w 0x108e05c842303ae 0x5ba407c80f10b5 0x75c0bd4d119a42 0x34ce24889e69a43) (w 0x203c44584ff1a21 0x33f421183c91a42 0x216c28d8d1719c6 0x33f62d088968847)))) (q (q (q (w 0xf22688c371062d 0x2fc1884d179a4e 0x345e68883711a2e 0x5f2693c2071051) (w 0x25bc4434d358686 0xf3c68b80c50d4e 0xd34337496f8796 0x179406a88451a2f)) (q (w 0x195c3c689010b0e 0x34de44983cb07a2 0x34dc69cc5370fe1 0x108c3e88ce1110e) (w 0x34de4b7884310b6 0x34ee2fe83750cdd 0x1a7c363c6c703f9 0x15ac1ad809b010a))) (q (q (w 0x1d4c0aa8305030e 0x1e5435a86950d7a 0x71432c897f0f2e 0x10b4002852b111e) (w 0x1fc406a858302e2 0x2161738ce1110e 0x21204dcd0f111d 0x34dc67088870a6e)) (q (w 0x108c3e8896f1086 0x354415408590b6 0x1bf4623418785ce 0x2d44d9469f8f2e) (w 0xd0c188496f817e 0x25bc05f80b502fa 0x1a7c32c496f8a36 0x25bc42182e70d3f))))))) (q (q (q (q (q (q (w 0x21c442d84230fa2 0x253c5dd496f810a 0x1a9e35383109367 0x19641ab80d51021) (w 0xd0c353884305ce 0x146c0c1817f0692 0x318444387d110e2 0x216c211808512de)) (q (w 0x21663088871a72 0x1cda1a1c53702f5 0xf2c1e784c31a02 0x108e08b8a5c8693) (w 0x229c1a18349110d 0x29721a4c51b010a 0x204608f81c301ae 0x1404286888b0fa2))) (q (q (w 0x14cc0bd496f8796 0xd2628d8349111e 0x17fa680c4990af1 0xefc33382db0b96) (w 0x34e634a87609a6f 0x1fa493c927029d 0xf040b58d37013e 0x241a04fc50b077e)) (q (w 0x210c44580d5124e 0x6cc1e6831116fe 0x11dc27a4927822e 0x249c3e84d3789e6) (w 0x1164295888f013e 0x6b41e58a5c813f 0xf02493c0d7022e 0x14ec49387d103c6)))) (q (q (q (w 0x5e43f8809f110e 0x2d40088263068e 0x27e22c80bf0172 0x5e628681e302d1) (w 0xf041e382a51389 0x6340be4927913a 0x13f4279418d924e 0x19bc04f818c924f)) (q (w 0x6360e88422813f 0x1404443888f01ba 0xf2c2ac84f3124e 0x227400c80b90182) (w 0x2fc05a83111086 0x141469b492790e2 0x227400c89270fa2 0x19ba493c0b90182))) (q (q (w 0x249e49389c588b2 0x19cc2c786150b01 0x14f433786510cbe 0x6fc1e783cd12c6) (w 0x622060c0bf0182 0xd5c07183050dda 0x6c4188884305ce 0x14cc29587f1110e)) (q (w 0x2fc0b880c1111e 0x346c44740b5816a 0x1fc205fc38b02e2 0x141c443853312de) (w 0x271400c80b5017e 0x27c43889271116 0xb9c5da409f913a 0x2fe03d8164816b))))) (q (q (q (q (w 0xd2404f818f1a69 0x214453851b10b6 0x27e22a84d2810b 0xeba060c40d1219) (w 0xd1c33b4171985e 0xd1e2868666831f 0x20a21a4c5c51051 0x174279458f8b96)) (q (w 0x14741a146ed89e2 0x5425984fd0dda 0x103c27b4343810a 0x249e0df83b28a3b) (w 0x1cdc5dd496f8716 0x28c42a9888e985f 0x17344518c2f0e42 0x1d944808b94985f))) (q (q (w 0x9b40bf85a106fe 0x19cc159843d0c02 0xf3433b818f1866 0x30bc44b83d1113a) (w 0xd2441485cb0b9a 0x21400a8343110e 0x69435f86fa82ff 0x63e08b8c470716)) (q (w 0x197a0bfc17f0cc1 0x17bc2ca43438a02 0x27cc1f98596972b 0x340c4d9873e9a37) (w 0x26ce447850d0fa2 0xf2c1e780dd098d 0xd261a486609a07 0x141c4d9c9b3110d)))) (q (q (q (w 0x54a69ac663111e 0x34d44454d3d80d6 0x18fa69ac85b02fe 0x18043d888a305ba) (w 0x16842418491091e 0xf441e583cd0842 0x1d0c390876919fe 0x5fc44588290dc2)) (q (w 0x34d41a4889710b6 0xd26039825082ff 0x342a370c3570609 0x33fe1e883cf05ce) (w 0x1592685cd0f1145 0x34fe3ca8d358ea6 0x5ea6a0c2e50ca1 0x21604280150a36))) (q (q (w 0x229c042853719c5 0xd5c422408582fe 0x350e0e183ae82ff 0x222c32c8afd1a3d) (w 0x310a68fc10d026a 0x6dc1d74d458a5a 0xc4a6a4c38b1a8f 0x1bf43e94d4b840e)) (q (w 0x33b26a6c6590f2e 0x196c3cb8ced822e 0x35462e488289a9f 0x3bc17b84bb0185) (w 0x1dd42f540c38262 0x5c6924d538d96 0xa9431e4d25913a 0x147609a851c9aab)))))) (q (q (q (q (q (w 0x165a693cd270625 0xf345f54d578afe 0x15446924beb8796 0x11cc33c454d8a9a) (w 0x198c4534d5988e2 0x124c3154d5b9a56 0x12e43764d5d857e 0x358607883c89abf)) (q (w 0x222a6b1c72318a5 0x356c28085071366 0x216c2ae8d2b114e 0x26cc518888e9367) (w 0x2dfc4434d2b8e42 0x16843008673185e 0xf34629871b0ec6 0x26cc447848f07a2))) (q (q (w 0x30be41485c5112e 0x314c38d87631949 0x171444b8c2f1116 0x34ac3a1848f1052) (w 0x26cc44783d1079e 0x24446294c2f8cc2 0x24461e7848f11e6 0x1982652c0ff1ac1)) (q (w 0x228c4148d2b8b9a 0x2340554c2f985e 0x2c326adc49f011b 0x31844534d6186fa) (w 0x183c33a4d65985e 0x14942fb8d2511fe 0x221c44e866f0a6a 0x11cc31c4d679aca)))) (q (q (q (w 0x61c3f84d698c82 0xd341b883771086 0x30bc453885b1ace 0x1a94380418790e2) (w 0x19641a688888e03 0x311c17286a71113 0x229c42d89150716 0x223c0c381d1185e)) (q (w 0x32b46b288871366 0x224a353cc2f114e 0xf441e582070b16 0x1e34480882903ea) (w 0x9e46a981fa9acb 0x1444985870b16 0x187c21683d10796 0x354e3c6890105fe))) (q (q (w 0x85c11585a5112d 0x18c3d882dd049a 0x354c6a88beb17ce 0x229c1e883cb079a) (w 0x1a9c4d9888f185e 0x35943ca87230ec6 0x30bc45386591052 0x93661788a7195a)) (q (w 0x210c173869f030d 0x216c61788a7049a 0x93629e8568830f 0x26cc44781871a15) (w 0x26a0c3cc2f114e 0x26e61788a71366 0x25fc6a881f50b35 0x18742698843018a))))) (q (q (q (q (w 0x13fc61788a710b6 0x1a9e25981870fa2 0xb345f3c6130c71 0x10c44388b0d0f22) (w 0x26cc447889d19fe 0x19643cb88a30bde 0x10c642d8c2f114e 0x34bc29e8c6d10e1)) (q (w 0x30c21d8d1f09ee 0x1c8c3a984311086 0x223c04286590f2a 0x1f4461788a71366) (w 0x11bc31b4085830e 0x13446a8808508f2 0x1fc42f786a707e2 0x61c3e884ff0a6e))) (q (q (w 0x1494692809b1146 0x1a7403640858a6a 0x9e424885eb0eea 0x161c5f5858b18a6) (w 0xf441e58009000a 0x61c4d9888f085a 0x1e54391878d1202 0x224c61788a70cb2)) (q (w 0xeba002c09b010a 0x203c45340098396 0x16002888b185e 0x21603980790791) (w 0x6cc04dc5450ac9 0x10b620b84f0830f 0xf3c0028cdf110d 0x1661788a70796)))) (q (q (q (w 0xeba218c22b049d 0x434622469d837e 0x203e25c84f28d4f 0x20a242dc10119f1) (w 0x103c2cb83c90412 0x13cc27b864b0976 0x228a4d9c005026e 0x192c2c98d0f0bde)) (q (w 0x153423b888f09ea 0x199445381371366 0x1464279454d800a 0x1534692864b8972) (w 0x131a2a6c005026e 0x1e344d9c94f13b2 0x221c1e583cf0caa 0x229c09b854d0a6a))) (q (q (w 0x20a22a6c0050cca 0xbc1e449d9810a 0x193417d80510b2e 0x30be002832b065e) (w 0x2faa622c2fb0659 0x229c2a68c6d80c6 0x1d6c3c5454d8cca 0x33e61e783cd0cb2)) (q (w 0x223c2a68cff9116 0x347e07889d89a17 0x4044218357075d 0x1c444a784c7110e) (w 0x68432c87970f1a 0x32b448784df09b6 0x76406288710fe2 0x5b40b581ab03c6))))))))) (q (q (q (q (q (q (q (q (w 0xf2c1e783cd1a2a 0x34be685854d1116 0xebc1ab8d450fe1 0x30be61783830336) (w 0x3142638d1f110d 0x30bc6854d1f82d2 0x1e344a787970e22 0x1e2c48784db09be)) (q (w 0xf3c2a6888b079a 0x31442d454d9a5e 0x349c42dc3cb079e 0x142a6884305e6) (w 0x347a2a6c78d129e 0x253c2a6887103c6 0x342c1e583cf0f1a 0x27622a6c6591a5e))) (q (q (w 0x14697854d025e 0x2766114824e8a9b 0x15362a68665114d 0x18c4d94c2f8b1e) (w 0xf3c32a8beb0f1a 0x16fc41449b38796 0x1409b89b29a17 0x146423b8d249a3f)) (q (w 0x12cc29a84f509e6 0x228a693c005026e 0x347c4434d2f9aa2 0x347e61788a71a4e) (w 0x5ac25b807916ad 0x1ec25abc00509a6 0x1c8c0f08c530926 0x19546878795111e)))) (q (q (q (w 0x2d5c078808502da 0x229c41489b3110e 0x344c617854d1a5e 0xf3c1e68d1f1116) (w 0x222a042cc2f114e 0xf3408681371632 0x153600280f1879e 0x228a4d9c3830759)) (q (w 0x14344478caf1462 0x1d0c390854d114e 0x4341e783cd09be 0x1409b888b010a) (w 0x22744db84449463 0x80c2cb4445800a 0x20a42bf8a31088a 0xa6c30344459a16))) (q (q (w 0x13fc67f888e9463 0x21463088870a12 0x228c2a289109633 0x1414447888b195e) (w 0x225c58c88a70a1a 0x286a042c085088a 0x225e38e8445929e 0x310c58cc50b0cc5)) (q (w 0xf3c1e6875b0e62 0x2d5e67c88a70eb7 0x2d5c44584ff154d 0x5b40d58bec985f) (w 0x14f46178ca500a6 0x13fc25984f309ea 0x2d5c4458005026e 0x310e1cc832e985f))))) (q (q (q (q (w 0x229a617cc2f19c5 0x2d5c4458c2f18ce 0x2d5c63c888e96af 0x1e5404e8d62985f) (w 0x1fc432a888d17d6 0x7840ec88710f62 0x2d5c44781ab03c6 0x59204ecc2f114e)) (q (w 0x1534031878d1726 0x221c5f58655013a 0x2761e583cf0a12 0xf3c29988910fe1) (w 0x229c5ab888f0796 0x15362598887185e 0x223c2a681371669 0x229a2a6c00516ae))) (q (q (w 0x34a23d8cc2f18da 0x1ec40b580c512e2 0x229c5ab888f0796 0x34542a6888b185e) (w 0x30bc453854d1116 0x229c5ab888f013a 0x31442c5409d985e 0xf2c4a7890110b6)) (q (w 0xbcc042889307a2 0x216002809d1086 0x25a204ec2290659 0x21661788a7010a) (w 0x5aa2a6c1010625 0x32523d8c0310072 0xc1242dc05100a6 0x185467e489185ca)))) (q (q (q (w 0x14f41c1867b0c02 0x72c1ab8565075e 0x149429b8d250fe2 0x1c441e883cd0a6a) (w 0x1d4c3c587630f2e 0x1974295888f0f2a 0x4045258b3a87a3 0x22741e8884305e6)) (q (w 0x331c33743d1800a 0xabc3c8826d0fe3 0x19d4195832f05f2 0x22741e888710732) (w 0x2c6445343d1800a 0x1407883d11127 0x1d6c44740f19126 0x19921e8c6630a1a))) (q (q (w 0x14143d883f70b1e 0x2141e8888b026e 0x338a042c00501e2 0x21604288a701e2) (w 0x3c610380ef0625 0x2fc21e8c5530ce5 0x46426f43f78aaa 0xf3c32c878b121e)) (q (w 0x163e04287d1079a 0x27aa3adc2790bd5 0x24ac18f47b1840e 0x4c00c87269127) (w 0x1c9a4b4c8b5002e 0x30d24b8c0ef01fa 0x2d5e27b84f30826 0x2e4e07680f70e4d)))))) (q (q (q (q (q (w 0x2fae10382f5061d 0x28224bcc2c512f1 0x16da504c9ff0366 0xdf43f74c2f8c16) (w 0x169414d821c986b 0x15fc3f94c518b42 0x109c0a4856898a7 0x344072868a8293)) (q (w 0x5c00c877a98db 0x29a64ac7e10026 0x26dc33a4ca5851a 0x47c495831c998f) (w 0xf1a671c90f122a 0x30b267cc3170322 0x33d2616c8e90026 0xb41244cfd835a))) (q (q (w 0x1bcc1824cff806e 0x317625c8c5c8de7 0x342e24881bd0ad1 0x343e25481191601) (w 0x344e09b850309ed 0x1b62629c5bf18a5 0x12041564d158d8e 0x1d1447e4d1f856a)) (q (w 0x24bc0958d258df6 0x34a62a28bec9a4f 0x2aa2697cbdf029d 0x25242704aa98952) (w 0x1c126a2c401167e 0x27a452483110166 0x23e40a183290442 0x206a6a8c2f3103a)))) (q (q (q (w 0x354e0f785c51a8a 0x30326b1c0fd1655 0x27a418789b703fe 0x3596179881d073e) (w 0xc3c6b28207100d 0xbcc40e839f13d2 0x35946a888069acb 0x359624180a49aa3)) (q (w 0x316a600cc01029d 0x10042d24d67872e 0x2c6a6b5c1f303de 0x4dc27a4b1b8a16) (w 0x35be09d89889adb 0x162a689c5531a25 0x7cc0f68d7187c2 0x19543c689011ae7))) (q (q (w 0x35de6b988189aeb 0x331a6bcc65d1041 0x3f45aa4d7b8c02 0x4cc09787049afb) (w 0x2ece2f28bb29aff 0x36063c587631ad5 0x360e07780fd0e09 0x5526c2c5810ca1)) (q (w 0x19526c3c65917a2 0xe5c4da4d819b02 0x89c05c813e9b13 0xeba6c5c3290696) (w 0x14f45804d8d8362 0x8b456f4b018cf6 0x12840f080a895bf 0x36462b781689b1f))))) (q (q (q (q (w 0xb8a6c9c85b02d9 0x1cc0378ad3161a 0xa9409a816d04da 0xf1c1e08d831576) (w 0x20741b881e3162e 0x5c2fa866e9b2b 0x11e41338369055a 0x22943398b571abe)) (q (w 0x354440e8553157a 0x36566ca8135001e 0xc5c188828713e1 0x19dc15989e90cde) (w 0x360c40e85530ce6 0x339418f49f19b2a 0x7c40f78d838cb6 0x7bc0958d829b2b))) (q (q (w 0x27c440a8d8383e2 0x198c4108d511016 0x365e2ff866e93e3 0x4c00b80190e09) (w 0x35446c1880a9b33 0x140c40a850d1042 0x45c6ca49f193e2 0x27c43e38d511016)) (q (w 0x36561c18b9e9b07 0x366e6c186611041 0x33742548ab31025 0x2cfc200876b0e8a) (w 0x2ae440c881b102a 0x366c40385cb0b8a 0x27c43e38d831042 0x27c66a8880b03de)))) (q (q (q (w 0x19dc37e83830645 0x206c29e8b3f0eda 0x7bc33085c51aa6 0x172c3304d5383e2) (w 0x47c6a988191b07 0xc8a6cdcd511016 0x180433a8383022e 0x1d6437e87630b46)) (q (w 0x206440d8d730ec2 0x198440985cb0b8a 0x7bc6cd881516fe 0x354440581f303e2) (w 0x18c28589848647 0x1c8c51f84271026 0x1004247810d0ed6 0x206c40f8d53167e))) (q (q (w 0x172c2e285cd1032 0x20544f8881703de 0x202c19187c718ce 0xc8e40386611aa2) (w 0x336a3b0c5bf100d 0xe2c405498599ce 0xb6c6144d539aa2 0x20741b883bf161a)) (q (w 0x30a46a9880c9853 0xc8c41089850706 0x35e24c2cd511016 0x2ee43cf4c298646) (w 0xdf440687e70396 0x1794337834d06e2 0x207c0f981ed0b12 0x24044f88817130a))))))) (q (q (q (q (q (q (w 0x30a43ca87530f1a 0x336a191c3231042 0x1bf46a8880b0716 0x25e24c2cc290f2e) (w 0x20341b883bf17d6 0x201c1918819130a 0x1e5c37e8cdb0706 0x3544405881d1852)) (q (w 0x12540e9856a8647 0x115e22b83f2930b 0x2faa4f8c4910ad5 0x23fc5704bb986c2) (w 0x28d66508b4d146a 0x2b862d984790829 0x2d36099807302c9 0xcb403c82fb0e09))) (q (q (w 0x30a61148b4d02ca 0x1ea40de85451915 0x30a40868d7f00ea 0x106420a847b08de) (w 0x1d65a684d507f2 0x26a20ccae10fe5 0x8041294c298372 0x25e4382826d00f2)) (q (w 0xbec17c82270442 0xe6440e832b065e 0x32860dc85689917 0xca24e3c9c71ae5) (w 0xfe46294d5185f2 0x35ce4b58a669aa7 0x1f9a6bfc3231012 0x202429984c501c6)))) (q (q (q (w 0xa342ff4d9b8646 0x12a46cd445d88ba 0x206c62988189b37 0x1d66c08d7500ea) (w 0x4346c0c50f02d1 0x1d4405831f1b3b 0x130426a81f103de 0x245440388171042)) (q (w 0x27fc3f38d7f0f8e 0xc8c40488211b36 0x6ac69440758952 0x7b40f8897c9a53) (w 0x3144bec3231012 0x366c40b8d2900ea 0x25b44108cad1042 0x15142b040759042))) (q (q (w 0x20644e38d6a9a53 0x19842e285cb1036 0x199203ac075100e 0x14cc3f346658a22) (w 0x7b40f8830701c6 0x1f9a4e3c3231012 0x35fe1ab8d6b8a6e 0x35ae18380d51ad5)) (q (w 0x206c59f876d0d2a 0x7bc2e585c51032 0xc8c40481ed03e2 0x1db633080751026) (w 0x204c3b68b190f8d 0x77c1e2476d80ea 0x1db63b688069b37 0x35fe1918d7f1011))))) (q (q (q (q (w 0x35e26cfc6110f21 0x35fc4094da18eda 0x1c040744d7f80ea 0x954005800306ba) (w 0x61404d400384b6 0xc1c03a8d7f0006 0x1e5434a87530606 0x7b40f88da10f2e)) (q (w 0x205a001c3231012 0x1d440980030a56 0x1db44b588208007 0x7b40f880031ad6) (w 0xc8c40480751026 0x2e14085fe8007 0x1d60018b7f1029 0x1f1c0018c671029))) (q (q (w 0x204c2e58d768137 0x1d74403866100ea 0x299c40440e98dde 0x3a403a88130646) (w 0x1e40b740758136 0x3a640e8d988137 0x202a0c2c0751af1 0x7bc0868137063e)) (q (w 0x956001881503e2 0x204a12dc7970309 0x2a52377c52b138e 0x6ac27b816707f2) (w 0x1d4c2b0856b0a7a 0x123c0c287950e46 0xc1c06286ef102e 0x96c37e869504aa)))) (q (q (q (w 0xc40a81ed03e2 0x207c0c2c3231012 0x1db664588068e03 0x34ca4b5c38316bd) (w 0x134c3d4881707b6 0x1ec0d581e30966 0x5ac0b4881300c6 0xc8c40480c501c6)) (q (w 0x27443f38003102a 0x18c24e3c70105b6 0x7bc4e3894b0706 0xc8c40481ed103a) (w 0x201c3b6880b0e02 0x252e67389f88edb 0x202403a882103de 0x3140b449c78646))) (q (q (w 0x299e03a882112fa 0x1c1468584bb14f5 0x201c0b5885b00f2 0x1f9c53381d50f52) (w 0xc0c3778357102e 0x1e5c3ca86950ea6 0x7c44be8659018a 0x202403a882103da)) (q (w 0x20544e3880b0646 0x1bbe3b6880d0006 0xd341818d350de1 0x3a40df85f50cde) (w 0x154c2ac8557102e 0xc40a81ed03e2 0x1c0429e83231012 0xe0c33b876d101a)))))) (q (q (q (q (q (w 0x339c12a46ef8dde 0x95603a88210dde 0x17942fe8d7b0c4d 0xfca377c81d0cde) (w 0x1bbc40c403b8076 0x140c40b848f1aea 0xc0c1a687930efe 0x208432a87970d2a)) (q (w 0x204c0f681f100ea 0xc40a825509fe 0xf0a377c3231012 0xadc1d2880d03ae) (w 0x18b21d2c383069a 0x202c66d83a515ca 0x38c1a687e70dde 0x7b40f883070606))) (q (q (w 0x205c24784ff1026 0x1e5c34a86fd0a06 0x205432a87930efe 0x1d441082550006) (w 0xe9640f83231012 0x1a54181834d1619 0x20641d286590f2e 0x95427f88131aea)) (q (w 0xc40a81ed03e2 0xc8c40480751042 0x14dc6b9881284ab 0xc8c40480751042) (w 0x25f21d2c2550f8e 0x1f1c1d287e701aa 0x202403a882104aa 0x1a5412d42558646)))) (q (q (q (w 0x20240f681f1060e 0x1d8440c425b8646 0x61427f88131aea 0x1d44108003102a) (w 0x204a0c2c255103e 0x35406e87e70a6e 0x202412d81850f8e 0x156407441858646)) (q (w 0x19bc33984590aae 0xc0c2d1834d0c02 0x1e5c3c586950ec6 0x7cc0f681f103de) (w 0xc40a83231012 0x206c03a88210cae 0x2ecc3374003830a 0x2404181834d161a))) (q (q (w 0x7c43cb878d0d2a 0xc191880903da 0xe03a88210cae 0x1f4203ac53d191d) (w 0x18945ea4085810a 0x616681808481d3 0x2120f6c10112e1 0x6c43d041ef99c2)) (q (w 0x7ce312876e83e3 0x2e3212ac1bb0571 0x6dc0c7425b8bae 0xae61b78cf8831f) (w 0x3c2191c1c516e1 0x12dc60540f185ee 0xf0e1cf8cba874b 0x309a25bc1ff17b9))))) (q (q (q (q (w 0x2e8a312c00f002a 0x1e32377c00301a6 0xc1a380c65b16fa 0x14cc3f7470583f2) (w 0x1db62e688268ec3 0x224a399c733167d 0xea3b7c915121e 0x1db433047a188aa)) (q (w 0x12c408984de8edb 0x162a3e3c4010f53 0x53a3e8c3071a72 0x47c53547e79922) (w 0xa4c4fb85a2900f 0x10042d04809852a 0x542406c57d1017 0x23645f44813823e))) (q (q (w 0x205e022821c902b 0x20660398227049d 0x206e32d8ce50639 0x161a40ec40109bd) (w 0x190c1ef881f8bce 0x216e25c84f89043 0x224e09282ef063d 0x39a4b8c29b0c11)) (q (w 0x1a8e001867d0d46 0x25f628481e302dd 0x271e08082051a21 0x1f024fbc491187d) (w 0x30fc533c48f0922 0x1ec3cc81bd14f7 0x142c1a482511152 0xb14080831105ee)))) (q (q (q (w 0x77c53d88a88693 0x142c4eb82230356 0x275e080831105ee 0x2a5629e86170cf5) (w 0x10cc2c583e50d15 0x190c25784b11042 0x123c01f84dd1912 0x237443788c70256)) (q (w 0x2fb447588ef1152 0x1d344808147010a 0xc2b2874b121e 0x2dc447f8a9496e3) (w 0xacc5784a9584d2 0x2bc60b283bd028a 0x173c57881ab1529 0xb144eb8349048a))) (q (q (w 0x346428584ff138e 0xc4417b864d134a 0xdc418b81ff03ea 0x1d4c69443498202) (w 0x23a424786550f2a 0xd2413688ed1186 0xc5c0ff831105ea 0x13fc285810106e2)) (q (w 0x275e1b88b4e8693 0x26724acc95909c1 0x7fc1a482db13ae 0xd260808371062e) (w 0x25e41df88cf11fd 0xc4418b82f503fe 0xd261a488cf0202 0xe5c110815b065d)))))))) (q (q (q (q (q (q (q (w 0xd261b88348933b 0xc441fac64f07e9 0x271c1b881011a32 0x178456143498692) (w 0x1d6c2c349c78b72 0x1a8a3adc6430b16 0x2a5608f8125025a 0x18aa561c55309f1)) (q (w 0x2c1a578c2910536 0x9d412d4b718452 0x13da12dc6270c56 0x261a5c6c04f00a6) (w 0x162c2c4844d0bd2 0x152426e4ba38006 0x291c3ca4bb38232 0xba44844a478cb2))) (q (q (w 0x2f560db81529213 0x1a343c64be98232 0x20600180809817 0x19f244cc0031131) (w 0xc340467d8006 0x279600189e48d03 0x1a0a345c0030d15 0xc34446838006)) (q (w 0x1b7600186dc8d13 0x1b6236fc0030dbd 0xc34346d98006 0x1a8600186a08d0f) (w 0x265a12fc00304bd 0xc4c349978006 0xd7e001835e930f 0x2ef2006c0030019)))) (q (q (q (w 0xc5c04bbd8006 0x309e0018c4c9703 0x1bca626c0031989 0xc63646f38006) (w 0xe0018d1498db 0x322615b84830c81 0x322e3f284ff118d 0x322c27e850b0fad)) (q (w 0x1cc11382509917 0x17142e588d49923 0x22ac28287d4998b 0x3b407b88a899b7) (w 0x1a24369821e99c3 0x340e34486dc99f3 0x3ac34486d30439 0x322c66d4d11815a))) (q (q (w 0x24841964cdb8ca6 0x34a610b82489a2b 0x34ce2e4848f11dd 0x18aa69ac67d0d31) (w 0x1cc0b64d39891e 0x35ae67587b31152 0x1e1a668c57d19a1 0x233c00c8013002e)) (q (w 0x35d634584329ae7 0xc3c58582f70ef5 0x35e64c787c89aef 0x35ee28c847d1929) (w 0xdc43f08c251af1 0x19d46bd86769af3 0x35ee1b8866f08b2 0x2fb26bfc48f187d))))) (q (q (q (q (w 0x14dc3e28d998366 0x1f126d0cb030faa 0x15146d04da38a6e 0x35ec1cc87cd0256) (w 0x19cc2aa8c949b43 0x11646d087d90a42 0x32526d2c3710cde 0x369e33985190ab2)) (q (w 0x15cc6d4c4cf0a75 0x14641e382b9062e 0x36943f286730cc6 0xa0422c8da70fae) (w 0x1f846bd88ff050e 0x36a26d2c3710cde 0x198c15c831715f2 0x3145354da786e2))) (q (q (w 0x14ac3ea8371062e 0x369c3f28da10fb2 0x116464a86150fba 0x19bc14382811af2) (w 0x1f8447f8d3b06e2 0xe643e6812b1b4a 0x2c4c5674da19af6 0x14943ec87d50a8a)) (q (w 0x1f340958da10a42 0xdc433782870732 0x2c4e3f08d7b11fe 0x189409e85ab10b5) (w 0xf1c187831705ee 0x11643308da716fe 0x30fa2d5c3710cde 0x10f404c8d771aca)))) (q (q (q (w 0x1f640f3853b0c4a 0xbdc6098af9099e 0xae418b81ab0c9e 0xe6c22c83c7061e) (w 0x1f5c2d587e5051a 0xa1c6d286711626 0xe641b8866f0502 0x35ec47f8d3b1af2)) (q (w 0x24bc3e642b98fc2 0x13ca2d5c3830732 0x190257cc4bb0272 0x367c33a4b138bde) (w 0x944017824a9827 0x359606a87f4805f 0x28b42db4d7781ba 0x4d45c681669af3))) (q (q (w 0x2a6609b8a98971b 0x2d5e5ab841709ed 0xc0c1828025123d 0x83e107859a923f) (w 0x35ee2a1853f0e51 0xcbc195822113f9 0x367e4db867a93fb 0xe2c18e897711e1)) (q (w 0x36861ab8d2c92ef 0x20e26d2c3dd1ae9 0x47c18e4da78b8a 0xe644354da985ce) (w 0xe0c39d86fd1b52 0x36b611485b89b57 0x1e3434a894f143d 0xec2ca4a1f8f2e)))))) (q (q (q (q (q (w 0xedc5a7403b8b26 0x177c21c803a876f 0x14c20a403b8bc6 0x36c637e892e9b5f) (w 0x16ca6d9c59b11b1 0x17c2d84db58b76 0x4ac5814db78b66 0x36ee09b832c9b73)) (q (w 0x110c21f855b1845 0x21ac173881a9b7b 0x4bc09986fe9037 0x37060628d2e9b7f) (w 0x21aa6e1c0dd02a1 0x178433a4dc58652 0xca465e832a9b8f 0x37263598cfc997b))) (q (q (w 0x372e41580d51001 0xede2f083b70ce9 0x10826e6c55b0cf5 0x12cc3284dcf8802) (w 0x1dbe08f876e9ba3 0x33726e9c5371001 0x5926eac31f0c8e 0x36fc4d04dd781ee)) (q (w 0x3f437f4dbf8dfe 0xf8446c4dd981de 0x178c25386509bb7 0x377e09b816c9bbb) (w 0x177c1ed83e11b65 0x37861a68b4e9b67 0x22026f1c4631ae9 0x23b26f2c3b7037e)))) (q (q (q (w 0x17845b04de78cba 0x6fc4ba4b618bc6 0x37ae5ce8cdc9bd3 0x243c3cb86fd023e) (w 0x14cc4004ded8f16 0x27242794def86ae 0x37be6f783ac9be3 0xe0c6f9cde10759)) (q (w 0xedc44082b7065e 0x37d43e9886a9beb 0x1bf448784db0c8e 0x19543cb878b0e22) (w 0xedc44085c511da 0x13bc1fc853d1072 0x104c461805f1846 0x178c2f0805f0b66))) (q (q (w 0x233c0df8c8e9beb 0x170c47688e90aa6 0x20e41db88810b8a 0x37a26fbcc230a7a) (w 0xadc2a988cf0716 0x37a61db88811846 0x37dc6f489ed11d9 0x233a6fbc5e30bc2)) (q (w 0x20043f0853303a2 0xeb40d5835702da 0x19543cb87110766 0xcbc179838310a6) (w 0x171412388ed15da 0x37dc435822916c2 0x37d420a84e709d6 0x220415b843f09de))))) (q (q (q (q (w 0x91e6118839076e 0x13ae2f185e11b59 0x178c1358265138d 0x2bb411f85b095db) (w 0x91c41c85e30bc2 0x2bb625484c4848f 0xc440628101116a 0x19fc0a74b61869a)) (q (w 0xe9c5b087e1023e 0xe9e1db8881069a 0x371233fc3571ba5 0x7d418182e505ce) (w 0x177c1d683830b2a 0xedc44082b70bc6 0x36b433f803a9b5b 0x19643cb86950e22))) (q (q (w 0x35c201dc3b71102 0x15f43c6890103ea 0x22d412388e111b2 0x36b61db88810cfe) (w 0x220433f8db31169 0xc042644db3876e 0x36b46d9858b1b8b 0x19643c68901129e)) (q (w 0x91c47088d90afa 0xedc440867f116a 0x154c33d403b8076 0xe0c0df88cf0bc2) (w 0xadc01d83ad076a 0x220432c87970e22 0xe0c33a403b876e 0xadc6f7867f8bc2)))) (q (q (q (w 0x220432c87970e22 0xadc4934dad876e 0x220432c87970e22 0x36ce6d688cf076e) (w 0x36b46d983831b99 0x110c21f85e10076 0x36b610286fe8077 0x220415b89b31b8d)) (q (w 0x19543cb8711076e 0x3774086881c9367 0x91c47082f3065a 0x2e1c6714db39186) (w 0x17845b083a70fc2 0x253c3cb86b50f16 0x1f4a1d3c6550f1a 0x36cc43583a705ca))) (q (q (w 0xedc44088c31366 0x1e2c48787970dfa 0xe9e01d88530caa 0xbcc6b78dad049d) (w 0x21ac179832d0272 0xe9c01d88531bd2 0x4dc5ea87e09367 0x2d86179832d021a)) (q (w 0x1f8403881cd0f7d 0x2e1e07980f90dfe 0x70c3df807b0fc1 0xc5c5c38801038e) (w 0xeb44ba834d1616 0x90c5b0886b0716 0x1ad41d389b300c6 0x214c32a87970e22))))))) (q (q (q (q (q (q (w 0xedc44082b70076 0xe9e09b832e8077 0x23b24d9c5e107a1 0xee01d8b618cc2) (w 0x2e1e1a783550dbd 0x36b61c1810d0661 0x220415b8383124d 0x100456d4927876e)) (q (w 0x10240968afa95b7 0xee01d883895f7 0x249a6d9c1d10765 0x19d432b87970e22) (w 0x345c4a349278bc2 0xe0c29e848f1bca 0x173433a867311d2 0x178441c892711da))) (q (q (w 0xedc44082b70bbe 0xadc6f949278076 0x1c441db88810cfe 0x20321dbc65b0f2e) (w 0x161c6e6ca3f0c42 0x1d0c48087210ed2 0xf8425484db0e7e 0x23a445a857d0802)) (q (w 0x172c2e68ab311b2 0x14f441c824711c2 0x230c1db88ed0ce6 0x178449388cf1366) (w 0xe0c637403b8076 0x243c3b18ada848f 0x2b6e02f8416924f 0x31be28184011185)))) (q (q (q (w 0x261a6e9c1f50605 0xedc5b04ddd8c0a 0xee41c803b047e 0x123c200814909c1) (w 0xede08083108293 0x31445b0c6890da5 0x22d458c87e09bcb 0x14ea6f4c0e301aa)) (q (w 0x110c21c8b190a1a 0x369e6d386609bdf 0x19c034811f1bc9 0x1acc3e38155029e) (w 0x1ba4378890f0ec6 0x194420082e5060a 0x14ec5bf84cb1186 0x110c21c855d038a))) (q (q (w 0x20046f4889d0bc6 0x15f43318def0fc2 0x32da221cda711c2 0x22d446183c51b56) (w 0x233c28385010aee 0x20041a6803b0886 0x37bc3f0837110a6 0x110e5a783770cc6)) (q (w 0x110c46c85cb1071 0xdbc40044438cc2 0x23cc321880a8dd3 0x230c2008a3e913b) (w 0x238458c8c67116a 0x19842e588d90b8a 0x1f840e88a049b4f 0x15843a7871f1b4e))))) (q (q (q (q (w 0xe0c2b688cf091e 0x30cc33a86630a7a 0x110c440843f0bc2 0x19842e688e90b8a) (w 0x1082221cb4f069a 0x2d9a502c587148a 0x110c41c4a458e9a 0x369e55686aa8887)) (q (w 0x105a6d5c7531419 0xddc6e54de980b2 0x372e22188ed069a 0x21ac0a7839915e9) (w 0xb9417381c501aa 0x2d3c1bb8dcb1002 0x196c3cb86b5119e 0x110c47689d710a6))) (q (q (w 0x2d3e1f084c695eb 0x22d42548dcb81ba 0x2bd44d9852b1186 0x214c32d878d129e) (w 0x236422188ed13ae 0x177c2f086390b92 0x17845304af58076 0x220457a88389bdf)) (q (w 0x14ac45a4af591d2 0x2bd43f04df387c2 0x37d6088814e95eb 0x317e2c58c5f0b0d) (w 0x37de06e83e116f9 0x73446784a10f7d 0x122c2b54df983a2 0x1ac6f984289bf7)))) (q (q (q (w 0x128624184a10f7e 0x1d4c250856b119d 0x236432d87950e46 0x18f42e484831bf2) (w 0x23a457a88390c72 0x23b401d85df0bc2 0x1c02250c7e10886 0x474345470181ba)) (q (w 0x343c45a4af58226 0x110c47687e10a56 0x26ce4d988c29be7 0xeb26f9c8cf1be6) (w 0x7445004df9857a 0x1f8432e87950ea6 0x110c4768df30942 0x12846f788808943))) (q (q (w 0x37cc0e885648943 0x28063ca87530fc2 0x21ac4eb80b510a5 0x1bf450088810942) (w 0x110c476865d0f2e 0x308a250c67f0fc2 0x1286250867f8a7a 0x37521efc3df0841)) (q (w 0x1f8608f8047008a 0x1a2a500c4eb11c1 0x1a843674dd5809a 0x374e6e982489be7) (w 0x119e23184670841 0x23626f9cdf3043d 0x89c59e8dd90f62 0x37626fec4a1042e)))))) (q (q (q (q (q (w 0x12840b4816d00e6 0xfe46378a009bff 0x37f44704a018942 0xcb441c8a01013a) (w 0xc9c4e34a0185e6 0x2074580841511c2 0x994500810d0266 0x178c21f826b0bc2)) (q (w 0x1d8c48784a909aa 0x142445a865b0f16 0x10fe22188ed0942 0x9ac13483a11b8d) (w 0x12fc6c8443f887e 0x14ac25082f31846 0x13146e380c50742 0x12a432d878d129e))) (q (q (w 0x9ac134852b116a 0x10fc22188ed09aa 0x24ba21fc9d7119e 0x100447044bf8706) (w 0x136c1fc883909d6 0x12a432d878b121e 0x308c295853d116a 0x3532275c44311da)) (q (w 0x13ac43588e185ce 0x10fc42988cf1102 0x12fa275c44311da 0x21ac1e289d799ce) (w 0x214c27581e31bde 0x110c476803b087e 0x233c4d988cf0942 0x157426a8dbc887f)))) (q (q (q (w 0x1e46eb44eb887e 0x4ac49587d2919f 0x170c11b49b38a8a 0x26ca500c2530492) (w 0x2c0637e89b3921e 0x2bea611c7970f16 0xa7c2d14afb8436 0x6fc21f4c6f852e)) (q (w 0x23e41c18ce7912a 0x128409b844311da 0x15926a6c4eb1186 0x36f60b28d918356) (w 0xc1437f80c500f2 0xcbc17282fb044e 0x1a543a988390656 0x10fc32e87970f2a))) (q (q (w 0x13ac46184a1026e 0x110c4768d4d10a6 0x23b26a6c8810706 0x22046a6844319ce) (w 0x23b41c58ce69a9b 0x22046a6886b0886 0x72437483bc9103 0x1ba621f803b0356)) (q (w 0x120c24a863d11d1 0x177c2f086e90ad2 0xef2374c43f0076 0x1ba43df81df06e2) (w 0xec32a87950ea6 0x12841c1844311da 0x3146de43bd9102 0x1e5434a8753060a))))) (q (q (q (q (w 0x36fc03c86570f2e 0xcbc195822705ca 0x230c1c1843f026e 0x214c250883909d6) (w 0x1ba622188ed077a 0x23a603d8d0b0f7d 0x10fc25081ab02ca 0x77c05f4ce7818a)) (q (w 0x15a424880bf8f7e 0x314250843f19ce 0x85c03c824899cf 0x4d4098831f0dfe) (w 0x339c250803b021a 0x1a543a9830303ea 0x195c3cb87950dfa 0x1ba443582e7108a))) (q (q (w 0x220441c84eb1186 0x110c47683bd10a6 0x92466b8972877b 0x9ac13480c502c2) (w 0x10fa0b0c4a10076 0x376c21442699b22 0x1efc37f849101e2 0x18c03c807b00e6)) (q (w 0x1efa135c43f0942 0x2442b28b450392 0x3e46ec81611002 0x37fc135816501fa) (w 0x9a401d843904ca 0x10fc2ae8349116a 0x13a433940918942 0x376437f807902de)))) (q (q (q (w 0x9a404881350262 0x1e544a787230ea6 0x178441c86550f1a 0x230c250844311da) (w 0x2662048c88109d6 0x342c05f416185ca 0x22d466b88d8817f 0x36fc01c80ff0b32)) (q (w 0x178c2ef832f044e 0xe643c6894f0942 0x339c18481f5017e 0x1e5c34a84a1087e) (w 0x2fe0b087950ea6 0x85c0fa88e90491 0x21ac17389f90606 0x1bf434a8753017e))) (q (q (w 0x10fc01d87970f2a 0x20e40488853077a 0x379a01dc8810942 0x206a01dc03b0886) (w 0x128401d810d026e 0x214c1de84eb1186 0xee22188ed0122 0xea048c27b0c59)) (q (w 0xf845bc403b9bc2 0x5861f0894c817f 0x9966d0864713fd 0x99201dc67f0075) (w 0x1a0a134c695129e 0x464697426b81ca 0x1ff221cc1b7077b 0x110e465843f8a66)))))))))) (q (q (q (q (w 0x422250c3711869 0x13ae5e78bdd006e 0x23222efc62711cd 0x5422f0c7fb0a66) (w 0x12a426384df083a 0x1e5c35a81190bc7 0x1e2c487878d129e 0x84438a467f8cb6)) (q (w 0x1fa429988308dd3 0x151433f80d70dff 0x1e2c487811911fa 0x97c381467f8cb6) (w 0x643c4425f86ba 0xbc634482f086bb 0xd76009801706b9 0xc2a381c1d1187d))) (q (q (w 0x1f123dfc35503ee 0x2cea400c7d90a66 0x3e44e7481b8076 0xf8c1fd8d749073) (w 0x21ae1b883c690a7 0x1f2a19cc3390f09 0x8c42da42b98572 0xe4c1cb826c9103)) (q (w 0x1fb245ac03b0656 0x236643188c38a66 0x1e162ee85db0f09 0x23a623084690c4d) (w 0x1662476c1e310d5 0x6cc2b2494d8bfa 0x26de01d89b692e7 0x21e259dc5330ff5)))) (q (q (q (w 0xe3436c47618ec2 0x65419e4b45870e 0x19b42cc433d8332 0x233429987fe96f3) (w 0xf742018852986b 0x137c0948c6c90a7 0x12a41ee88530866 0x339e2a5854901a2)) (q (w 0x2e0c219844d0c59 0x21945e2887a9a9b 0x364609484de9aeb 0x36d26dec12509bd) (w 0x212a6dac57f0c16 0x36fe431887917ba 0x36426e3c1330f0d 0xfdc1ae4d918806))) (w 0x212c42a85210a5e 0x2f14420435d8076 0x36d44734dd7907e 0x376e30b86729bb3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32040223829836485148057604),(2,1491011),(4,11806353092076257116189),(5,1080994217999302833),(6,207993875794555023565875363844),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,515044718053547161499015979150),(23,1044931881915957381),(26,125355601207437),(29,235),(43,13825794191),(58,1004369244941197344),(64,47189743978924118719482548885188149265),(66,548888),(70,62871706577752443885592712),(72,13577312588992682000429),(77,7969754636150751002757),(78,1040432131183288470),(79,972894631594926228),(88,124824616366432827151122451),(90,1396149973036736537),(95,1878104410854039637),(96,1040450275608510671),(97,968373436022988947),(116,200118431785009),(117,1612345298024325127),(120,1031423831812808851),(160,117659959230615),(161,104465887043719),(164,7140255030608345825821808380272665),(176,1603336998386032676),(184,19647332235249081641074710),(188,9187491964736656031892),(191,4464404830053617344532),(194,186922681524277),(195,193520556761117),(198,29319587378427800590688276),(199,3468280650073100206105),(246,815235655193903188),(247,66526158282805),(248,3210026233041367990301),(249,4021795576570601553969),(253,1315079681447600132),(254,1315106069726666756),(263,8707908163811694452869),(270,1324087980348203014),(271,1324114368627269638),(281,70126220951332925597876358),(291,100616454529047),(294,1585389670891126816),(298,175926222905361),(301,7464206541841843005539712053641282),(303,32038895677780574146494492),(306,12545173125541331902493),(308,15976758415610691887133),(309,119989023840511190087385094),(318,8633945526239661129876),(332,1396146124410445839),(334,1387138925356941332),(336,126941269622481847775969294),(342,1080995317645164718),(344,2542568099300901199494519804879232591740412044),(348,106113073053720),(357,1053966020816330897),(376,163425616602537183589726994436),(401,3579051200253008257049),(412,15237452002731642806322),(414,124826092151012864009969687),(417,136904768757975),(419,136904768757913),(420,8265100717857529208985),(430,98963563479092),(431,32038784983802034472189980),(435,1053946228801650845),(466,1026939476591943827),(467,968378385771577497),(475,959370086871089305),(478,544983385815326740),(481,15503646895),(484,80273342496835),(488,15973753047),(489,108311694327940),(490,109411205955716),(491,116008275722372),(492,124804368744580),(495,1477236208484065350),(501,11953940565911115702276),(505,116561924366468),(506,8412688192241069621380),(507,16175079631),(517,12027736550504854511622),(522,117661570228358),(523,126457663250566),(524,574474002033391384641664237702),(529,3136252767544002420756),(534,69521425955105635693084806),(536,8560329674634894049415),(537,15053020595190753755202),(539,112709740839044),(540,544983388029919252),(541,113809252466820),(543,126458937524252),(544,120406322233476),(545,126450683084828),(546,229254953082962),(553,1085498367650930864),(555,130306356584580),(558,131957302001805),(562,1612345298024800335),(563,180326282944580),(565,108211847827261846859669536),(566,124825649582289029129879566),(592,103915996053532),(603,869295345544569001),(607,1396220893684228149),(629,64080189707046046227693714),(631,14966907031),(654,8191327264457945718919),(678,959366238378950809),(691,34156139337734041719144480),(704,15436906723),(711,8120885315),(725,93698872323617310477033496),(751,13577884562641187070032),(752,125351037239324),(753,846853755896435892686703214612),(757,1639371844329504812),(758,1639370194458083372),(767,1080994217999302828),(771,1648379043718479918),(772,1648378493358686254),(782,968391031027835033),(786,954851641890349191),(792,132506856202430),(804,1878068121400131634),(805,120411020517526),(818,9187523506980572004504),(821,222109603938362),(830,1751936540138848260),(831,756671263690891289),(832,1769950938648330244),(833,1787965337157812228),(834,106115489980583),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,1878060425020088388),(839,124258908332215),(840,2629753),(841,1445708813008764960),(842,3547445),(843,1860039978257006617),(846,1441205211435089980),(847,544971292731129881),(848,1769972931565568044),(849,163423802254450952530827460612),(850,3252501),(851,1396198901975277618),(852,3350805),(855,3449113),(856,154486752968712),(857,3514649),(858,3547417),(859,3318043),(860,3416349),(861,2793757),(862,3547421),(863,3514655),(864,3547423),(866,3219749),(867,1787984030600568836),(869,3350821),(870,3186983),(872,3252519),(874,33853944744784538091667500),(875,14499618272979467206722),(876,1783483730447679532),(877,14942340130748496445506),(878,1819512527466643500),(879,1842030525603495980),(880,11363487112521276694548),(883,3318085),(884,8449424029661579591814),(885,2531609),(886,999917878962176135),(887,14942159953224739758086),(889,51177427936563469212387987540404125700),(890,29319661219447290957545510),(892,3449143),(894,3547447),(895,11275075612),(896,4464494909193460293657),(897,544988886595018777),(898,11363649242107861958661),(904,3547457),(905,80273342496875),(906,92368775725188),(911,3449161),(912,3481929),(913,3514697),(914,1026900988382969956),(915,954843394345042004),(916,14610298737421724516418),(917,864771401797632064),(918,1080944183911415920),(919,963850593599782998),(921,1535784104560877606),(922,29319919496390568237596692),(924,3514709),(926,454915245250093078),(928,3449175),(930,3514711),(932,819735405523927094),(937,3514721),(938,1035908187637710950),(941,110025384171170425272369220),(942,3481957),(944,105559559241756),(945,3383655),(947,3449191),(948,3481959),(950,136905372467264),(951,15237433991081509568537),(957,684627416702812184),(959,3481969),(960,972865490711134341),(962,227056332455986),(963,1008886589873487968),(964,810728206269186100),(967,3449209),(968,128655814009006),(972,657604719426961424),(973,128655813959840),(974,7084373967159050666048),(975,544971293066657824),(976,14228693157),(977,1117012568181407864),(980,1540278906014343187),(984,1031424932129874068),(985,9150409303414520447096),(991,11363649248705133256724),(995,1540287703248216083),(1000,30528992813381748808515604),(1001,1396163717603188786),(1008,103374594950219900188172295),(1011,28412966877236173258014740),(1016,106115624304813),(1017,8560329705973257527465),(1024,83569326391320),(1027,3800421139084684238868),(1028,108210298300736012535848998),(1029,1612349146651181143),(1030,1612349146651205719),(1031,999919528296767638),(1032,26297272829391227653955609),(1033,10330568524683177787400),(1034,1026940575633997924),(1035,1324087980348203017),(1036,8560113501852780404871),(1037,100617462055062),(1038,1540287703248683030),(1039,13134590742771008118852),(1040,1603343596529541197),(1045,544968543817842708),(1052,100617461932185),(1058,544968543952085012),(1065,262470492369558261266127536146),(1069,999919528229519510),(1070,99516809379987),(1077,106115020226720),(1081,1053942930065424534),(1088,8560329705973257527431),(1092,851246854389088288),(1094,4464404828953770197021),(1096,1387207095547764756),(1097,1396163716931960851),(1098,544971293200973856),(1099,180876441460818),(1100,59152694578462176571797440854736879652),(1102,13209409048328652177495),(1103,1035926876180766772),(1104,1085497268071956649),(1106,122058677108918),(1108,1116972980930379896),(1114,869295345343234198),(1121,123707272380444),(1127,6235720159176139391109),(1132,100062001020956),(1136,544983388030165045),(1140,1657386792527716423),(1142,1013416031178588313),(1144,1441187618913443869),(1145,1540287703718486098),(1146,12618036870511105556559),(1147,2892057),(1148,104465887043734),(1149,846776247090651269),(1150,1540282755446382614),(1151,128655814025388),(1152,3416421),(1153,1265563178176659478),(1154,28412966809682178847457288),(1155,1540284404713701401),(1156,11363577188362718978073),(1157,11363577188362450542617),(1158,972895731106570438),(1159,3383639),(1160,4169428084752600719427),(1161,108210298300744259275636758),(1162,3383607),(1163,2547993),(1164,1265545583842967574),(1165,18740379584583234373206036),(1166,25691961310803128658108438),(1167,6247229765882061438279230744051718),(1168,1071984270166614182),(1169,10330568524683647590420),(1170,594282855571058041966338416809),(1171,1860043277261791270),(1172,1265563178176757782),(1173,1540282755446104086),(1174,1396149973036736534),(1175,1396163717401862197),(1176,1540278906820018231),(1177,1540278907021344823),(1178,11363568183911840456729),(1179,1067469667436363860),(1180,1612349146651205702),(1181,2810197),(1182,19647332235247982129446932),(1183,977373488384573524),(1184,1387141674270367780),(1185,1544781406935744532),(1186,1535780805556174880),(1187,240188780329896536974230421536),(1188,2941271),(1189,544969643463712806),(1190,1031448572636536996),(1191,3416405),(1192,194069507227668),(1193,1049444274347475008),(1194,1085495068914892996),(1195,544988887534665760),(1196,1589822351347335190),(1197,1544788004810915872),(1198,228704928792608),(1199,187473242751008),(1200,1860038328989663302),(1201,3579091736498885148704),(1202,2892097),(1203,11400380605617169367072),(1204,981901280825409620),(1205,16175128639),(1206,2793593),(1207,1441205211435032624),(1208,1648378493358686247),(1209,193520556818461),(1210,544971293200875552),(1211,2398346975799809384470),(1212,1053948428160475305),(1213,954869236693827668),(1214,8301994206003069091976),(1215,544965795038658580),(1216,1441256888481480736),(1217,9150274193224595308596),(1218,1585329197751476241),(1219,262470492037476332793191841836),(1220,824256599686299783),(1221,103366241001619),(1222,117110606307475),(1223,1085473625820594345),(1224,846776247359185044),(1225,1085495068914483375),(1226,100617260548159),(1227,119998505593084561080893444),(1228,106115154460822),(1229,855784545856962695),(1230,65591346981561035033682073),(1231,8633945520741767520421),(1232,104465886789779),(1233,1603336997244919844),(1234,103366375415956),(1235,1053947328648847525),(1236,3416373),(1237,18135842874288826065534996),(1238,2793781),(1239,2924885),(1240,30528992889958886600376340),(1241,15238406774100727439415),(1242,855784546259771542),(1243,12819292332),(1244,3579051200253008281620),(1245,6641553030194527731764),(1246,7895931627206777421888),(1247,725165861937872960),(1248,1396163717603188789),(1249,66526158405652),(1250,1679548),(1251,8523413684433733386406),(1252,116010759012502),(1253,1531270607113969684),(1254,8560158544446727987336),(1255,100617461932180),(1256,106114684526745),(1257,1860016886029533206),(1258,1855518784765788192),(1259,860254055120166965),(1260,8560329682331811217544),(1261,7969714102104837128325),(1262,1387154318989631508),(1263,2810167),(1264,436893149018226720),(1265,3579091732649788833800),(1266,262468981064678267941168398340),(1267,436893148883714056),(1268,128655545508014),(1269,100617461989524),(1270,1121527164670107874),(1271,187472101801992),(1272,193520556310545),(1273,1044961022799618212),(1274,99517748903997),(1275,66526963302417),(1276,1396149973036736550),(1277,128655545450653),(1278,8633932011042128601238),(1279,1531270608053510173),(1280,596742111554383391329491157126),(1281,1589806406750928928),(1282,3984951637365066612804),(1283,1026926273861558336),(1284,3579091735399373381661),(1285,1540282755446382662),(1286,193521630584864),(1287,188572754493472),(1288,3579091736498079531033),(1289,136904768676053),(1290,1400671166997774358),(1291,26297162157928486757777430),(1292,1585329197751713809),(1293,186923755413586),(1294,810733700538114069),(1295,1697903792319922196),(1296,124259512541362),(1297,1026919676791791668),(1298,1026920776303419446),(1299,4464621008333893271569),(1300,186926976639044),(1301,103366375415972),(1302,8634116660276118233255),(1303,11363577185613537116185),(1304,1648379043718479911),(1305,15973728319),(1306,1085496166010232992),(1307,7084401004151520624668),(1308,3023201),(1309,4169450602749797728288),(1310,4169419077552741859360),(1311,1477236208819634246),(1312,864796144030826669),(1313,4169401056556021448724),(1314,1873559573903187993),(1315,66525822763076),(1316,103366375415941),(1317,99517749108884),(1318,11363577184513824161817),(1319,12138101729434332725256),(1320,154487893917728),(1321,3579028655863706583048),(1322,1044961022799356068),(1323,18740379517029239962648584),(1324,864776896871931929),(1325,1400637077976170504),(1326,3136252754899148914708),(1327,26297272838392927807021076),(1328,15973490871),(1329,3136315805293932101652),(1330,25692699076967891776733192),(1331,131951059804241),(1332,1396146124410372121),(1333,463918596079403028),(1334,1396151622304055321),(1335,1261025489527668741),(1336,1589824000614776857),(1337,1396146124611698710),(1338,103374594950228148538884118),(1339,8560320698775009263749),(1340,1540278906014556182),(1341,1080943083527086112),(1342,62870636653085369849487502),(1343,1585320400987488321),(1344,29319919505397767626555414),(1345,124259109626003),(1346,136904768659609),(1347,4868332964280174423327107244474504),(1348,176478126473248),(1349,34155733495849772264980502),(1350,136904768675993),(1351,72845455238512379174199438),(1352,1396151622304178214),(1353,29319661241973536102719517),(1354,215421516141055859897210675204),(1355,1531270607113986077),(1356,8191327264458348617881),(1357,188572754493520),(1358,1540314091527749702),(1359,96718234826099057001496593),(1360,193520556818497),(1361,29319919505397767626743840),(1362,5940360554024215945286),(1363,972895731307806868),(1364,3800484190580992409622),(1365,1612349146651058246),(1366,15237506057473788264470),(1367,8633945525689905315985),(1368,6715317451105014849557),(1369,16711950549),(1370,1053968219839570080),(1371,1053948428294553745),(1372,16711950551),(1373,12148154541),(1374,1013428677844189334),(1375,25692699239099677586669576),(1376,16712081639),(1377,1013428127752831126),(1378,72544367589844176610787472),(1379,972895730301067411),(1380,9150553435095270719608),(1381,15101255870),(1382,123709488111799),(1383,423386199433068564),(1384,1053948428361777309),(1385,1026924081684324520),(1386,24181099080591836279111688),(1387,102767107193236858792738836),(1388,109413689344135),(1389,126457663250599),(1390,188570942341128),(1391,8781695141208258961583),(1392,70126220951341722831732870),(1393,32644723813297375276466196),(1394,1540205),(1395,8892344072205848141984),(1396,1040455769877504071),(1397,1049465719723843762),(1398,186922815889428),(1399,846776246755106969),(1400,1657386790648406055),(1401,869295345343258784),(1402,15089828501747556081668),(1403,13134928556726881656900),(1404,999917878961954963),(1405,13209409044479287418887),(1406,3088727),(1407,544992186069606422),(1408,15976740407810728665143),(1409,544987237797502998),(1410,8633945524590527905937),(1411,106115154460838),(1412,1013431976379195542),(1413,103366240837765),(1414,16175112380),(1415,8302003195060381991048),(1416,1080981565830127687),(1417,1085495068914745520),(1418,1044962122310688903),(1419,106115020095636),(1420,16711852185),(1421,9187437930889862357145),(1422,124807187701924),(1423,1477242804748099601),(1424,124806717800596),(1425,1396163717603188774),(1426,12752134319),(1427,1067447680156934276),(1428,1040432131183132807),(1429,1031423832416747653),(1430,131403921899695),(1431,12282380463),(1432,100617462079638),(1433,1612349146651205670),(1434,1013428677844287638),(1435,14899077183),(1436,869295345141809302),(1437,125359425880092),(1438,1612345298226036774),(1439,1612345298226176038),(1440,106115154485398),(1441,128655545524405),(1442,1783483730917580844),(1443,544971293066715165),(1444,7969952822021810364549),(1445,1818687),(1446,6752269527285920596103),(1447,1531279404348096532),(1448,1035927976699158551),(1449,963869838073323654),(1450,824258248953725061),(1451,67103352950438941372235908),(1452,8892384612846683889800),(1453,1085494515803168934),(1454,6752319063033396625460),(1455,16175128766),(1456,1328598175166021636),(1457,869295345209041056),(1458,1396214294936739865),(1459,1585329197751476249),(1460,103366241173637),(1461,8634103153326130790560),(1462,1531270607113789465),(1463,1477242806694608904),(1464,1040437629077045417),(1465,3136252754899148898312),(1466,107606942578448361570607172),(1467,1080994217999302821),(1468,1031448572636668068),(1469,131957302001829),(1470,15384967400829514850324),(1471,16711868629),(1472,14647012062339038109700),(1473,123314603042287727034376258),(1474,193520556793888),(1475,15089914069593136472110),(1476,909407),(1477,202317723689008),(1478,67103352950413652806238343),(1479,1396149973036482579),(1480,1396149973036507155),(1481,7822126636516986896468),(1482,1085495068914892964),(1483,1261054627055607827),(1484,9150589481488167305336),(1485,1117010918779633784),(1486,1396161518378606614),(1487,3136225745946238197780),(1488,1117009819402207352),(1489,484580867991042345405566264820243863289892),(1490,981897982156210240),(1491,999917878962176023),(1492,1657454962584436816),(1493,1657428024549556304),(1494,1585329197751574560),(1495,1261025489527570439),(1496,202317723689040),(1497,1540281106178916377),(1498,1396149973036711961),(1499,15975303740284452683798),(1500,1031430430090764457),(1501,22817710147),(1502,33853944681723146380099628),(1503,954863182198022167),(1504,195720251220004),(1505,131404324577447),(1506,14899749047),(1507,1396146124343336982),(1508,1612345298225864751),(1509,544991086826258468),(1510,544994935452770340),(1511,106115154485396),(1512,3088665),(1513,544953148775776264),(1514,1261043631469543432),(1515,1085495069048963248),(1516,1603340847884836932),(1517,15839273141),(1518,106115154485412),(1519,2302073),(1520,1612345298225651719),(1521,1441255788969967648),(1522,108312969494662),(1523,8892393620597305114799),(1524,1261055728781828104),(1525,1031427681311695017),(1526,66526963810336),(1527,195720251220036),(1528,16175055055),(1529,3088743),(1530,16174776493),(1531,16174719149),(1532,71939277589828544830562471),(1533,981902380337037398),(1534,128657760116908),(1535,1085496167956406453),(1536,19647332235236435579551764),(1537,136353267556472),(1538,128657760198828),(1539,1085496168560468145),(1540,1396149973305188374),(1541,1697916439925268548),(1542,1053967669412667560),(1543,1085496165540470958),(1544,999917328065020051),(1545,1085496166010306749),(1546,16175128798),(1547,2941239),(1548,186923084324932),(1549,1878104405485199428),(1550,122059683848382),(1551,3136225745946238230553),(1552,1085496166010273969),(1553,1697910391671627831),(1554,1085496166010314933),(1555,3456759802610970293228846808983953707041439748),(1556,193520556761113),(1557,869294244891959444),(1558,1080983771162443888),(1559,1085495069048881318),(1560,194069507112980),(1561,131956832190670),(1562,7181434908),(1563,16174792879),(1564,15053002578593220976646),(1565,12987985061900917964832),(1566,1261025489527685127),(1567,66526963695648),(1568,886461785994385625646570528800),(1569,106115154362518),(1570,100616455241875),(1571,1396151622304153625),(1572,11437445232199360462895),(1573,11437445226701466550279),(1574,56826646987983072070380302455355416580),(1575,1765472634030112814),(1576,108209708004949294739537926),(1577,1040457421293019305),(1578,7674638256168252850309),(1579,8892393620047616409769),(1580,1585320400517718048),(1581,855784546461147305),(1582,120411020517574),(1583,107605171299158485925003268),(1584,8120868931),(1585,1531279404347629573),(1586,131407076188294),(1587,16711868569),(1588,3088737),(1589,1585320401456857105),(1590,15089819494550180372486),(1591,1612345298024652847),(1592,104465885880343),(1593,846776247694631065),(1594,66526292647956),(1595,1860109247489654854),(1596,16711950489),(1597,4381525415373278522137955332702352),(1598,7969961814378463568020),(1599,2924665),(1600,117661771554950),(1601,1477236208819552264),(1602,756690505009897493),(1603,3579091736498884837398),(1604,1085497268138287153),(1605,977398225181523992),(1606,8191327264458147291289),(1607,544997683829129248),(1608,8560113505701406646407),(1609,7969961822626344386710),(1610,981897982155882520),(1611,4169450602748790964241),(1612,4169428084752130506774),(1613,126458804101254),(1614,1612350795918622799),(1615,4169459609949052469280),(1616,1585320401457250329),(1617,972865490711117959),(1618,71636529450430094686429326),(1619,62870636653085369849487496),(1620,106115557031964),(1621,423386199433338900),(1622,3375225),(1623,16712081637),(1624,1121526065091354820),(1625,972895731307823254),(1626,132506856202421),(1627,1531279404347662361),(1628,1540287703718486038),(1629,15503704239),(1630,8486358058452854882472),(1631,136905171460325),(1632,16711999717),(1633,33853944744784538091667493),(1634,1121524411662123108),(1635,130857588678828),(1636,33249260510085932839911446),(1637,10810269458237556883522),(1638,1544791303614152742),(1639,1008926177527193756),(1640,3800484189481279455252),(1641,3984951637365402255380),(1642,7969961830873688367239),(1643,186923755413524),(1644,3579091738698243637270),(1645,1121515609998917656),(1646,12617964804669589348377),(1647,66526158405700),(1648,9150292209824074612856),(1649,15237433991081979469849),(1650,3088695),(1651,6936846556452398117768412822675477),(1652,1387141674270367764),(1653,7969754636151019479173),(1654,1950088877368877076),(1655,1121519466880598168),(1656,1121519466880106581),(1657,887312492832915590),(1658,10330415389651731947542),(1659,10330613566177009647636),(1660,30830043577577798159613956),(1661,1441187618577842208),(1662,1261037034668236822),(1663,792726454291046533),(1664,8302034751047723122833),(1665,262463237744553761983627837444),(1666,3579091736498884812822),(1667,436896998113910806),(1668,436896998114123805),(1669,193520556818449),(1670,3136225745946036871188),(1671,544987237797503001),(1672,59485042142220358402912754761549914116),(1673,1013428126947401881),(1674,8781695141205171814550),(1675,1933373),(1676,1031427680908943508),(1677,8560320698774942154884),(1678,2695289),(1679,131957436235919),(1680,8043649699386536173714),(1681,130856984895678),(1682,1400671166997897238),(1683,3468379745758382317621),(1684,792726454156722215),(1685,16712081577),(1686,11363577188362316300317),(1687,544953148775776276),(1688,3506297),(1689,74961998030262588937085009),(1690,1193490186344906756),(1691,972895731106570390),(1692,1657386792662081584),(1693,15369511085),(1694,1261025489527685137),(1695,207264452165664),(1696,15168323635),(1697,11806208975238779346969),(1698,3800484194429417340950),(1699,1441187619047702553),(1700,1441187618913443865),(1701,1031423832416919700),(1702,67798091991571342324599619614803509296),(1703,544965793629282324),(1704,104466155495590),(1705,1040457420286271559),(1706,8892402629995650343087),(1707,1044962122512498852),(1708,14027448510),(1709,72845344589573134576918664),(1710,1657386792661819409),(1711,999919528296767623),(1712,132506520559773),(1713,1031423832416788613),(1714,7822122094977765023765),(1715,869295345343258793),(1716,1085497268139319472),(1717,5030572427117177516946135622762616),(1718,7969961829224420925593),(1719,968374537145360519),(1720,1603336999258464292),(1721,1008926177124515936),(1722,1026942767542566966),(1723,954848886466486293),(1724,589330189420618157237992784041),(1725,119687567288493311217205314),(1726,824258248953766021),(1727,66528037576736),(1728,614085967227608350223638904980),(1729,16711983273),(1730,126459139735730),(1731,544953148775759880),(1732,869295345141883030),(1733,4340906129222799343656911712223383),(1734,1441187619047702557),(1735,72846082459332233862955144),(1736,188022327492615),(1737,65289927183388373549236359),(1738,7047039072364092661780),(1739,1080989268586234028),(1740,66526963810333),(1741,869299193499558033),(1742,614085967227608350223638888471),(1743,1071985369074294956),(1744,11363577191111095369757),(1745,117108189134872),(1746,2150158272886700103058918511525892),(1747,10367565622014466637846),(1748,11437373172956055117849),(1749,235852828254240),(1750,824256599484260375),(1751,117661570228361),(1752,1950106471568433205),(1753,11806353092076257017881),(1754,132506655170726),(1755,1071984270166999175),(1756,544987237797503031),(1757,968374537145335961),(1758,12617964804669589348371),(1759,8264879988141621428276),(1760,671102867079372822),(1761,10330559516384411435016),(1762,12544168813478311010341),(1763,67706598095883977393995872),(1764,1932073379146440726),(1765,12544240880419607060505),(1766,7261914760929245479481085449117766),(1767,1477237308465479748),(1768,124259244089522),(1769,762624263171604462244337197106),(1770,15089756444154457636868),(1771,999898077618159668),(1772,1040457419144953963),(1773,15503966383),(1774,18777597050402363529304283675741339692),(1775,7969961814378463568008),(1777,2150170653798360943369593620054020),(1778,7261357683376656222105742725922820),(1780,126457663250575),(1781,846844681832268996679970267158),(1782,13909236883231651323929),(1784,8191327264456335212694),(1785,32040297616812779986280454),(1786,10330424396850718212115),(1787,15385039467769401614361),(1788,11806425149670295044141),(1789,193520556679200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722851,get4 s2722851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3a6f0c5bb0b25 0x376446f4b8f824a 0x9f41e04dd991ae 0x30b213ec03b03c6) (w 0x30b6339860b0c2a 0x23fa6f0c57f1bc1 0xec13648ff8076 0x267e01d899e84db)) (q (w 0xd9a4fdc03b13f5 0xec56843678076 0x2ad601d8ab495a3 0x1e424d3c03b134d) (w 0xec4f447918076 0x2d0e01d8b4293d3 0x21ca557c03b155d 0xec5ac48738076))) (q (q (w 0x4e01d801296b3 0x2c125b5c03b16d5 0xec55b4b058076 0x5e01d8016956f) (w 0x2ffa00cc03b0031 0xec6074bff8076 0x301601d8c04981f 0x18c265ac03b1969)) (q (w 0xec61046318076 0x303601d8c0c9843 0x309251ac03b1469 0xec6034c258076) (w 0x1e6e01d879a980f 0xb2a5fec03b17f9 0xec66342cb8076 0x25e601d8978998f)))) (q (q (q (w 0x367a4fec03b13f9 0xec6bc4d9f8076 0x28b601d8a2c9af3 0xce201dc03b1825) (w 0x4bc6e3433985da 0x9f61b8827c9827 0x1aa440e80ad01cd 0x1aa601380850866)) (q (w 0x379e0eb81e30ff1 0x1b726f7c0130f11 0x643a44dfd8712 0x19fc3e44dff8026) (w 0x196c222878c8cff 0x170c6174e018952 0x3744e14e038452 0x381e42087cf1c0b))) (q (q (w 0x23fa704c0c518e9 0x23fc1e0436d86da 0x21ac16783711c17 0x383649d881c90d7) (w 0x37ba54ec3f91539 0x23fa6f7c019002e 0x383e1e083c7059e 0x38464dd80e31bcd)) (q (w 0x384e42585331439 0x385640080e30571 0x1782709c0dd1c25 0x35c70983711a32) (w 0x15144e180c51c2a 0x384e700867f0952 0xc444cf82f512f1 0x263a4cfc371062e))))) (q (q (q (q (w 0x6438a4c25984a 0x25e41e24e158026 0xdd41b28e1791fe 0xdc46124e199c1e) (w 0xab42d68248984b 0x98416781ff139a 0x10f461285ff0ce6 0x11640f1815d0a76)) (q (w 0x267c33780f91c1e 0x78c70c415d86e2 0x273629987e88b5b 0x31413e882301c6) (w 0x196c3c6894f098a 0xefa13ec4a91062 0x2ee469d897911fe 0x38620aec37102ba))) (q (q (w 0x9f40ae89c31c22 0x14f425484c10a8a 0xe4c4bc427d9c26 0x2d8a708c3c70782) (w 0x38441b2879112f2 0x384e5a189a496c7 0x229270dc2f51149 0x14f470d831106d2)) (q (w 0x386c1884e1d9c26 0x31470e4e1f9c26 0x210407187609c3b 0x9f42a28c751c3a) (w 0x20fc06e87cc84fb 0x9b417c8d8a9c3b 0x3ac6284d8b93fa 0x167c33586489c43)))) (q (q (q (w 0x224c1c48385043e 0x39c00382ef171e 0x35ec36d86a50da2 0x72c013853f0a86) (w 0xbbe043803c81cf 0x54c345804709bd 0x12a40e880cb15ea 0x167c22484328b3f)) (q (w 0x243c3cb86b50e06 0x130c0138bbb0f16 0x12a432a878d129e 0x375426f459f98ea) (w 0xe2c0958b23171e 0x19ae2a585490866 0x1b72352c5bf1aad 0x212a381c34f06aa))) (q (q (w 0x213a57ac7d901ba 0x2b435484df1aa6 0x1ca46c88683019e 0x1aa642680270952) (w 0x19cc30a852f1929 0x354e30889e89777 0x167e2a1853f0b3d 0x18b26abc1cd0f4d)) (q (w 0xb94226831d0752 0xdf426f831501ce 0x72c2af87c5152a 0x81c00282ff1afe) (w 0x1bf433f8e010fb6 0x1dfc3c5890f0f2e 0x131401380c50f26 0x196c3c6894f0986)))))) (q (q (q (q (q (w 0x39e13e84a90f9a 0x17241d4c5ef0b35 0x253c42984c2889b 0x157e254865b0f1a) (w 0x145c5dd881d0fb9 0x243c29e84d90abe 0x1f64254865b0f16 0x1e2c48780051262)) (q (w 0x1f8c0738801019e 0x81c26183db089a 0x131433f8e010fb6 0x1f3432d878d129e) (w 0x15242af40e78952 0x167c00288d919ba 0x32c06b878b121e 0x196c3c6894f098a))) (q (q (w 0x39e07384a904fa 0x314226ca4b17f9 0x1e344a784c50a2f 0x12a407382f30cb6) (w 0x100c26f40e78a7a 0x1bf4487866a89bf 0x289432d87970f16 0x51c042827d0952)) (q (w 0x39c2c183e707d2 0x167e2be858a8abf 0x157e254855f19bd 0x214e1038e1b0625) (w 0xe8c41288651c12 0x18ac15e85ec9263 0x1dc433986010c4e 0x24cc20d84030d06)))) (q (q (q (w 0x243c0a380851076 0x196c3c9877f0f16 0xd345a345ed87ba 0x33c2f68b0d152b) (w 0x20c441985330fd2 0x1fea2f6c0270a7a 0x23242998e1f152a 0x14f42f683a310a6)) (q (w 0x253c26284c3018a 0x157c498865b0f1a 0x9f429e84a90a8a 0x145c63a40e781ce) (w 0x384a28bc2f30a7a 0x145c073455f9c12 0x1f8c06e885481cf 0x1f1407187ca8a2f))) (q (q (w 0x3743ed45ed943a 0x339c41f4931909a 0x130c3c5890f000a 0x196c3c6894f098a) (w 0x19aa50ec4a901ce 0x1e5c37e800507ba 0x130c013878b121e 0x196c3c6894f098a)) (q (w 0x9f650e84a904fa 0x2bd2096c12d09bd 0x137e63a85ed0a66 0x183c29c85271ae5) (w 0x1aa2335c8d10ff2 0x1524511858307ba 0x51c04288230a96 0x39c13e854509be))))) (q (q (q (q (w 0x130c3c5890f18ea 0x12a432a878d129e 0x51c0428ce684fb 0x152632a878b121e) (w 0x7640f08a270f4d 0x152413e46a98356 0x31d43c6894f0986 0x12a42a284df0caa)) (q (w 0xbcc22640e781ce 0x11360d68d2e84fb 0x10e226fc2070d49 0x304c40d4549818a) (w 0x316a352c1ff040a 0xde451b8a1d936e 0x28741b34a3785e6 0x26425ddc9a506f2))) (q (q (w 0x26461cf89b706ce 0x383c1b183731c2d 0xdce2a2884a86c7 0x1e1a4cdc1331335) (w 0x9b2609c0ed01ee 0x33f262dc2c905a6 0x7741b14cdf8232 0x364608c844c99cf)) (q (w 0x20943f6836310b1 0xd8e2ae87ed137e 0x37560f181d90fdd 0x38064128bc5104d) (w 0x3142709c2071455 0xddc7084c518afa 0x2b3a711c1dd1c2f 0xae43e74e25821a)))) (q (q (q (w 0x2a82687cd0f1c4f 0x38a632a87950ea6 0x362a687c0e71a1e 0xe641df82c5059e) (w 0x17b471289fc9b17 0xe646c5837706ea 0x381c70284d50f9a 0x343c17f867f0952)) (q (w 0x36e40738e2901ce 0x6ac6c0467f81ce 0x1e5406287530aca 0x1354260865518ea) (w 0x156a63ac55d0ca6 0x343e33b867508fa 0x2e924fec9b713f9 0x43463a4e058a4e))) (q (q (w 0x19fe073867f1606 0x206c1bd81ff1455 0x6400b801a98eb 0x1ec44644e078026) (w 0x2ac43e64e259096 0x38a60868b029563 0x38ae58181190fb1 0x1f1407981030ef5)) (q (w 0x38be17989889c5b 0xc3a4c0c2b71301 0xbcc40d86a506f6 0x38ce09588629c63) (w 0x165a2afc55f1049 0x81c4338b210b7e 0x38d61ed8a250802 0x38de1798a4b1035))))))) (q (q (q (q (q (q (w 0x243c26184db1c6a 0x19543c6878b129e 0x157c704810d0952 0x39c581812b1606) (w 0x1e2c44f89608abf 0x17f42cc86550afe 0x130c1ed8a230406 0x27f44b688230952)) (q (w 0x20fc581810d1046 0x157e073855f1b72 0x35f418980b31b8d 0x1a9617986a51c62) (w 0x23224b0c2b70491 0x10041f088cb18a6 0x19fc0738e2a9afb 0xb3c1ba83be9b8f))) (q (q (w 0x20c443c839913fa 0x38265818e331c52 0x23445868a1b1191 0x7541bf87b9144e) (w 0x1fe43418b450356 0x2b407180e51b02 0x12a426a84c1018a 0x1e344a7888f0ca6)) (q (w 0x4344fe826f0cb6 0x131a056c83110c6 0x20c443180ad1afa 0x12c1fc878d129e) (w 0x196c3c5890f09b6 0x39c7048b030952 0x2b633f855f1b8e 0x35f61aa81f70605)))) (q (q (q (w 0x2b26e3c6011ab9 0x2b60738b030256 0x17b2704c04f0491 0x2b4714c2ff0a66) (w 0x253c25484c50abe 0x272715c65b0f1a 0x1e6c3b04e3185f6 0x38c6dc8dd506c6)) (q (w 0x2b42af867f01ce 0x78c3cd43639c56 0x12a41b189c28cff 0x1ff4701880286c7) (w 0x9bc5a284010d52 0xfe40ec87ed13fa 0x375607188c29b73 0x100417d809d0ff9))) (q (q (w 0x59403c85330036 0x27346dc8dd5169a 0x1a0c07180c5021a 0x214068804b01ca) (w 0xe244fc404b828e 0x18e2304c60912e2 0x25c62e1860b05a6 0x243c26d812b0095)) (q (w 0x2c0c254865b0f16 0x2b4715836301ce 0x5c70a404b8abe 0x39e00b8dfe815b) (w 0x1e344a7804b0989 0x9b2025c4a90cb6 0x2ce43c843638726 0xaec4ba455f9c22))))) (q (q (q (q (w 0x19343f94b038712 0xa5c10f4b39813a 0x224e4498b8f1b73 0x9226eac2290651) (w 0xe5c1b14dff80c6 0xe5e4f48a2a86c7 0x1a2a6d2c3e31b49 0x93a701c0cb01b6)) (q (w 0x218a708c22b0b7e 0x2b7426d4e159c4a 0x170c59c4e258802 0x17b471187ce9673) (w 0x92a715c2ff01ba 0x7f2719c02f042a 0x168c46f4e3584ee 0x176c2ec82170452))) (q (q (w 0x235c1f085869c73 0x175c40588df18a6 0x12c41b85db0bb2 0xf8426f88d69c77) (w 0x176c2ec880b11be 0x38f61ed804b106e 0x131c46b80c51a95 0x19241728e3d17de)) (q (w 0x253c48085db0bba 0x1d8c25488370f1a 0x12c42886550f16 0x38ec54e832c9a97) (w 0x38e4172890f1202 0x1e3432482e710d2 0x352c2ed84a90bba 0x20dc32a878b0ec6)))) (q (q (q (w 0x8c5b0404b8096 0x352e0eb8e16953b 0x38ee40e8949167d 0x2b862e28ae10b69) (w 0x38f640280d70fc9 0x38fe42b8c790bd9 0x20725ddc2f31775 0x213c44f89391292)) (q (w 0x390656c85b49293 0x390e0ec850d02d1 0xdca722ca390c55 0x26da5ddc5331776) (w 0x391e194824904fe 0x9f629e80c504f9 0x9f41b9804b1c7d 0x1f6213ec0c51776))) (q (q (w 0x29fa1b9c7f901ae 0x2f41eb4bbb891e 0x38fe11485810ca2 0x206c4db81430652) (w 0x1ec44f58a4b040a 0x205a724c0c505e6 0xa6c0338e4b96c2 0x213c4a48e3b1c4a)) (q (w 0x32c06d81191086 0x198428685c50f96 0x360c4268a230cc6 0x12c42b83190952) (w 0x393e0df8c869c9b 0x172c44f8a3d1099 0x34ac42a86610b8a 0x212c0258857037e)))))) (q (q (q (q (q (w 0x13546784e4d9c9a 0x9f47248e4c99e3 0x34160868d0484fb 0x14340f1809b16b9) (w 0xdbc51b409b82f2 0x1e743e741798306 0xdc43f7881b01ae 0xc44525820502f2)) (q (w 0x5e606282f313d6 0x388c70b81d719e1 0x34144cc479d9082 0xf14552884c946f) (w 0x17142e58855113e 0xbe43308d2b12f2 0x26c4258545146e 0xe643ce87eb0bda))) (q (q (w 0x9f40bc88571082 0x26e02584a9018a 0x4fa0bcc9e9061d 0x88419482a51c12) (w 0x3cc18682f306ce 0x50e4db814284fb 0x9f451581ff027e 0x206a13ec0f309aa)) (q (w 0x2cc41b38a2b03fe 0x9f641c89cf04fa 0x292c3cec9b70651 0xbcc3d88e3f05e6) (w 0x292c0a189eb040a 0x564723414385e6 0x2cc09f830d05e6 0x5660ff89b6827f)))) (q (q (q (w 0xbcc194813f1456 0x4fc11089e8827f 0x194209fc4d50286 0x292441cc3d907ae) (w 0x50c05982f3027e 0x3c0998108827f 0x13040a1813f0166 0x2d3a09fcc7504fa)) (q (w 0x50e47e873f129e 0x253c2638d831445 0x273e6d7825084fb 0x213433986011291) (w 0x12a4567853d1b06 0x258a51bc04b10ae 0x31e44258545037e 0x28dc08c87cb113e))) (q (q (w 0x28de02588570952 0x2b5a524c5c50cc1 0x1cfa399c84d0e66 0x9f6254881d04fa) (w 0x28da525cc6f0761 0x215c524809b027e 0x1cca51bc04b027e 0x172c427827d18e2)) (q (w 0x21041cc86610b8a 0x26c09f8857146e 0x80c52a409b8096 0x9f603587c2827f) (w 0x3372399c1d313e1 0x15147274a37999a 0x18fa56bc12b154b 0x184c31e4c719902))))) (q (q (q (q (w 0x184e4f4866d0592 0x31d650d848f12bd 0x257e50d849112bd 0x314640ca6b11c9) (w 0x1cf429e8e1f185a 0x14bc3d184970c26 0x187c1d1804b0a42 0xdf471e8c00985b)) (q (w 0x30b2600c7e5069a 0x383450d4c2d8256 0x376c4728ccd8952 0x148429787a30aaa) (w 0x21bc469812b13d2 0x98c4524d058096 0x14bc3d185ff0aaa 0xe8c2c1866f0a42))) (q (q (w 0x30b4682804b11a6 0x2a94025886f11a6 0x12c43784a90256 0x1f0c0358a64954b) (w 0x79471e812b0fca 0x21ac0d581dd03c6 0x299644284a911a6 0x1cc02a80a90f85)) (q (w 0x2d4c241849512f2 0xc446c0856105ea 0x243c06281ab0e96 0x130447e8acf190e) (w 0x1562ae84a909aa 0x130402a853d02b9 0x15661288ef06e2 0x1f9425481b9190d)))) (q (q (q (w 0x221402a815d8a8a 0x21bc552812b14ca 0x178a02ac09b0096 0x1bec4a786b30e8a) (w 0x17242ca45e38dee 0x14bc3d147458bde 0x214c2aa854f11fb 0x1cc7088c8090a7)) (q (w 0x214c06280fd1152 0x237407882070746 0x25e447648538096 0x237442988851772) (w 0xb9418748538096 0x178c1c58c01063a 0x38f43f288050386 0x33fc155826c8bc7))) (q (q (w 0xbdc33781090bfa 0x25e418b830f077e 0x178c44283711772 0x21bc260853310a6) (w 0x178e02588dd040e 0x2012429c37d15dd 0x81c25488531a0e 0x23742f188d302ba)) (q (w 0x2954136415d8096 0x154095815c8bc7 0x15604d804b10de 0x27a45f58b1d0bc5) (w 0x57612782530546 0x199a2f1c1251b49 0xd9c18b4a558b9a 0x72c63a4a6581f2)))))))) (q (q (q (q (q (q (q (w 0x238c3fe887d154b 0x2164552886c95df 0x33325a9c7ed10c6 0x30064658beb8256) (w 0x14fc310848b1985 0x2034210858b0b0e 0x1c843ae8a0b11ea 0x1cc439b890f0ec6)) (q (w 0x2bbc2be84011436 0x2292616c4a907c2 0x320618b836906e2 0x17145a98c2d1801) (w 0x214c00284a90b9a 0x2d4e63c831706e2 0x894127807315c1 0x2d4e5a9866095c3))) (q (q (w 0x57c17a8979078d 0x30061b88663061e 0x282a577caef1195 0x1004505c80d1712) (w 0x1cc4487876315de 0x31425483e1098e 0x214c6958c011492 0x178a5a9cb5318f2)) (q (w 0x23d440e84210a7e 0x12a4096840111e6 0x331457088d48bc7 0x1d3c487871f0bc6) (w 0x72c247856b0e96 0x31e469588c911b6 0x2c841b889e910f6 0x214c3fd84d5062e)))) (q (q (q (w 0x1e0e388878291eb 0x10c6662843111a9 0x1d3c487871f0bc5 0x123c0e5856b0e96) (w 0x34ac60088db10f6 0x214c3fd8c791192 0x3f439280730862 0x2d4c43288f501de)) (q (w 0x26bc2614431800a 0x23d61be85e395ee 0x2b861f084a915de 0x162c3af87391435) (w 0x162e1f084a90afa 0x162c57083710bc5 0x2b860fa84a907c2 0x2b82577c9c51b2d))) (q (q (w 0x1542188d2b18f2 0x2b8602a8a490136 0x2b841868d2b15dd 0x26c02a843103fe) (w 0x7fc1be8aee95c3 0x12a46844af79a56 0x2d4c57b87fa96a7 0x2b844328c791192)) (q (w 0x10c602a809b0862 0x346a0aec20702b9 0x57403c807307b2 0x10c42e5820701e2) (w 0x1ef20aec0550982 0x6ac0f2814d00d6 0x10c63ee886b023e 0x2b8606288f51561))))) (q (q (q (q (w 0x1cdc3b187211b99 0x2b8457184c70e62 0x15f42008d2b10da 0xf842548a4910ce) (w 0x178c1be87fc95c3 0x21f22f1c0c501ae 0x1ad422184311022 0x1f742f184c70e76)) (q (w 0x29242ae83e10952 0x198c2b68c808863 0x1dcc2f54443818a 0x8422586210d12) (w 0x20342128421024a 0x1d8c390812d103a 0x1cc439b8279121e 0x7d422184c715c6))) (q (q (w 0x15f41f084a90b16 0x1540ae84310802 0x2b84677809b000a 0x15404d84d50982) (w 0x35c59d412582ba 0x292440388d4825b 0x21943ed8cef025a 0x26c26a84c1024a)) (q (w 0x115a092c15d00aa 0x4b62cb85950072 0x15602a8d830249 0xc5c17a81ff04d9) (w 0x8642d141258622 0x2b7440e415d8c0a 0x62218c84f113e 0xeca221c5230a62)))) (q (q (q (w 0x173442a444b8f06 0x85c0318621049e 0x10c4210858703ea 0x15f455489491c76) (w 0x215c254884d1446 0x360c44f884f0096 0x1cfc3a189010e42 0x31e43e5811f19ba)) (q (w 0x20fc2548a49113e 0x12c02a88570136 0x123c44b8a3e8137 0x34ac5248855113e) (w 0x212c02588570952 0x26e02a884d0136 0x2ea212dc60104b5 0x10c665f8cb10c02))) (q (q (w 0x12c42b8d830135 0xddc420405580aa 0x2bc467c409b8fd6 0x162e15d83b288af) (w 0x54a2f1c04519f1 0x31e446846b18d62 0x185433947839a56 0x153c2aa87a2900f)) (q (w 0x1d162bf8744912f 0x14ea47ac0f911e9 0x1ac55f49498a32 0x267c0af8e0e9553) (w 0x14bc6f74abf86e2 0x316c4e74add8a42 0x2ce417c892108f2 0x53a4e7c229013a)))))) (q (q (q (q (q (w 0x19c0a84ae1836e 0x328c097872495ef 0x14340ec8ceb1c86 0x31407189310ff6) (w 0x1b240fe493185fe 0x8a459f88e49673 0x15145504b3b842e 0x2d4e0e98c969543)) (q (w 0x23ca56ccad907a9 0x250c479493b9276 0x8da4a1c4a907c2 0x249c3a542a38546) (w 0x349a493c54514fe 0x9225d4c5450716 0x16fc4ec4c018412 0x30b617d88a893b3))) (q (q (w 0x2a6e2478a9b11e5 0x321e0e784950ad5 0x2d12363c6c71689 0x6746d84c978d06) (w 0x13145678a630e76 0x328e08c80dd0952 0x24ce49989df0fa5 0x24760db838b1239)) (q (w 0x2b4470749df823e 0x17342e288e29963 0x75c56883c699d7 0x32c60eb8cb099ff) (w 0xf12682c6d11af5 0x32c6658839b058a 0x341e5248e230ff9 0x199a684cd4b0ff5)))) (q (q (q (w 0x34244324d1b8b96 0x32c60eb8cb09a13 0x2764678c2d0139 0x1f4a467ca091009) (w 0xeca616c5451a4a 0x30b2692c1d3057e 0xd540fe4c2d8256 0x9b2693c305060e)) (q (w 0x1a6a163c2d1058e 0xaf41da46c58d8a 0x36be29988049af7 0x234c02a8db181c6) (w 0x1e45ac4dcd8096 0x23942e189cf0f66 0x131c398890f103a 0x273e25484d507c2))) (q (q (w 0x36be02581b11b5d 0xc264d886450611 0x94c12482290b9d 0x2ac2ba816c9363) (w 0x26c410082850f66 0xafc3e181e100f6 0x1cec38883b1056e 0x14cc4028357098a)) (q (w 0x36bc33b8383136e 0x15425489cf11de 0x234c29e85830fca 0xc722bacdcd0096) (w 0x131c39d86fd1696 0x21bc17384a907c2 0x14f402a8dcd0aea 0x148447e45758096))))) (q (q (q (q (w 0x1f942d6888491fb 0x273e095886e9363 0xec26d7c04b1b61 0x7d412482b70336) (w 0x14cc40283570612 0x109419780630706 0x1a543b187211676 0x1cec39887370e22)) (q (w 0x12c25483e1098e 0x26c46d784d9021a 0x15d44e7804b11a6 0x12c02a88d31362) (w 0x389447244d98a8a 0x50a04ec063013a 0x50e26c8dcd0952 0x273c5a6809d02c9))) (q (q (w 0x76406284d90952 0x4341f080e3100a 0x1543f288d30286 0xaec314409d8096) (w 0x19cc47785e70c02 0x15541fb86dd0866 0x1e8c0ba817308be 0x1a2c290852f0312)) (q (w 0x1dfc18481f90d12 0x1cec39b86950d7a 0x229c25483e1098e 0x4a44fe826f013a) (w 0x6c402a83570246 0x50c0868533100a 0x12c4e7804b11a6 0x157c4e7409d8286)))) (q (q (q (w 0x43404e888503c6 0x12c3f288d30286 0x50e2878d6a813b 0xc264a784a91435) (w 0x37f22afc4d90e79 0x3146ce4575870a 0x273e26084d50aba 0x6ac0ea895f0f85)) (q (w 0x12a40718805139e 0x23924afc04b00aa 0x17dc16988a11286 0x201407681429287) (w 0x13044378d811412 0x12c02a84a909aa 0x50e086812b0aba 0x12c437894313f9))) (q (q (w 0x250e4af810d0256 0x1f0c24a89510ad1 0x23bc504880503aa 0x257c4a181430356) (w 0x157c02a804b0952 0x12c3f284d9013a 0x50e2008932813b 0x29ac3d1861511c9)) (q (w 0x14f433985210a5e 0x12c4698dcd0096 0x62435d84c489b3 0x20141ab81b1033e) (w 0x12c2548db10a66 0x12c469805509b2 0x185447988e4833f 0x1cc42aa890f0ce6))))))) (q (q (q (q (q (q (w 0x148429784c50f46 0x12a4299880501c6 0x1540cf804b11a6 0x67e02588d31362) (w 0x1e460044d98a8a 0x331c11087b30552 0x157e1bf89fb13fa 0x17f429389b71a1d)) (q (w 0x21bc467855f0cde 0x1f9402a84a909aa 0x1574025809d11ba 0x2f9a26cc4d9033e) (w 0x2c341b589fb18b6 0x13622afc5c90bde 0x13660cf80551752 0x125447782db1625))) (q (q (w 0x1d342b184831a66 0x27fc3e1894f0a8a 0x2d8c40281ab03be 0x32aa35dc4a91a96) (w 0x2014467c0e30a8a 0x221435d886f1962 0x27446e819f09b2 0x27602580550fca)) (q (w 0x12a408c81b714c5 0x15404e819f81ba 0x1aee010830a89b3 0x1f9c499c53d1789) (w 0x3745b181ab0232 0x13644428055013a 0x9dc12f47e78096 0x1f9c651886e84bf)))) (q (q (q (w 0x2760258055013a 0x1f9e2a28119159d 0x29fa4a1c06d0851 0x23cc48789518e96) (w 0x34ac3c187e292bf 0x292463c88ca8f07 0x26c452487dc9363 0x34ac6c188da939f)) (q (w 0x24e43028d109413 0x33342228765167e 0x39420084a90afa 0x360c49888c8959f) (w 0x387463c88629263 0x273c0428acf1262 0x24e2589c78305fe 0x1c743b28a3f0c42))) (q (q (w 0xf842be8ae3088a 0x232463c87da8c43 0x1e0c58986211b06 0x2b8e25489cf0802) (w 0x1a243b286d31c41 0x7e42228113023a 0x12a4668857d199a 0x2b8a589c40101ba)) (q (w 0x67e02a809d033e 0x31d2570c11915c1 0x292446a8ceb037e 0x2b8e2548d830cc2) (w 0x111439f854511e5 0x15144af4b3b8952 0x12a459d8a09091e 0x67e04e819f15c6))))) (q (q (q (q (w 0x111439f87651415 0x23224afc4010952 0x273a504cc791b06 0x27461682e70286) (w 0x277c02a819f05ce 0xd1a0cfc055033e 0x24c443288630b96 0x18845044347959e)) (q (w 0x1e0c04284a9068e 0x1f6a1a3c9cf0802 0x1f646c18e2b0c42 0x273c20083470f9a) (w 0x21ea1a3c4a90f06 0x122c68247839a12 0x1d9421088f31c42 0x1116222871d0e7e))) (q (q (w 0x12a42be8ccd07c2 0x14f449d47658802 0x1d943c18d7513fe 0xab23b2c0550952) (w 0x19d40ad847d136a 0xe64331879b178a 0x17343b2886710fa 0x130467786610b96)) (q (w 0x1574524808509aa 0x38121a3c055068e 0x32c443d47658a72 0x1e0c46787fa8f07) (w 0xd1c02a8d8317d6 0x1ef450c88e28f07 0x1ff44e882d905b6 0x243c4a7874b13fe)))) (q (q (q (w 0x2d442a284dd0e7e 0x154254878310fa 0x33bc1a383191492 0x1cfe2ae84d50982) (w 0x1f746c1895f0fb5 0x2fac50447839492 0xd1c39f87831362 0x1cfe0a38cf0868f)) (q (w 0x1e0e02a8ca3068d 0x2aa2467cb1312a5 0x33143de811907c2 0x219c68386610596) (w 0x33bc52484a910fa 0x24c626084d5028e 0x21943cd85731ae9 0x15ce33085cb0cc6))) (q (q (w 0x15cc58986211145 0x33bc06e84a90802 0x24c426084d5028e 0x233a2b9c6610b9a) (w 0x24c4330857310e2 0x1541a386530f06 0x1f2463c8830868f 0x1ff466087fa8ae7)) (q (w 0x1e0e69d88fe8c43 0xd1c3e448cf8cee 0x24ee0eb8e0a9263 0x1e444a9c8ff1975) (w 0xdd41bb87fd1363 0x27441408aee939f 0x19bc41a87e91582 0x160c49d862093bf)))))) (q (q (q (q (q (w 0x273c33789df0bfa 0x1fec31a89d08c43 0x146433b49cf8ba2 0x34ec49d853b11fe) (w 0x198433789c5139e 0x257c654893b98f2 0x38c26086210b3a 0x18bc61949cf868e)) (q (w 0x14ec21e85190ce6 0x38024efc66f138a 0x1cec1c186fd125e 0x14ec28c84c50cee) (w 0x24be25484c1138a 0x24bc1ba89b11069 0x188663c86210306 0x24ec31a85830ba1))) (q (q (w 0x19bc4ef818313a2 0x1cc231acc790cc2 0x23fc4ff867718ee 0x18d41ba83770fd2) (w 0x1304310859d0802 0x24c41a389cf0952 0x19d423e8676925f 0xd1c49788269263)) (q (w 0xc5c2c8866e925f 0x1514095873c9277 0xc5c6eb884b109a 0xf1c29d815f0a32) (w 0x2bbc140828713a2 0x271431a85bd1582 0x1984331850d0cde 0x6ac4ad46358982)))) (q (q (q (w 0x213c1e2848f11e6 0x18c430b82a910aa 0x1e4447f85450cea 0x18d41ba83711096) (w 0x12a471386630a1a 0xd1c413892f068e 0x1cfe2ae873f0e7b 0xa497c0b30659)) (q (w 0xf2c6d2400384ee 0xca43428cbc92b7 0x26c6157832e8d0b 0x53c356894f15d9) (w 0x14cc3f480d7035a 0xd1c39f88310232 0x1a5418543478e7a 0xf0414088fe8e7b))) (q (q (w 0xddc0eb89d10cde 0x237c52486208e7f 0x1cfc3ff80e314d6 0x18d24e7c34710fe) (w 0x18d64288371157e 0xd1c43f8663139e 0x157426a84c119de 0x360c4058620939f)) (q (w 0x1cc43b18cd311ae 0x1cfc3ff80e313fe 0x176c2ec85d70952 0xab2310c34710fe) (w 0x188431a480b855e 0x273c08c87df0cc6 0x20da310c34710fe 0x18d666988d71b06))))) (q (q (q (q (w 0x12a431a80d71869 0x31e43ef85db0bae 0xd1e1a38621119a 0x26da310c5f711fd) (w 0x273e5af86358bee 0x19ba4efc3750429 0x282e5af8a098c42 0x165250cc5190f45)) (q (w 0x17bc2dd85930f42 0x27441e47a18afe 0x29ae1a3804b013b 0x182c5af86210c71) (w 0x25e41284aa9980e 0x2b8e30b85b2959f 0x1d12576c0ef0621 0x1d342b04745840e))) (q (q (w 0x29ac02588ea9627 0xaa41564347868e 0x264e4c9883294d7 0x2060c580830101) (w 0x8a425b83630651 0xdd44a9408385e6 0x38d448549538f22 0x1cf43cb4b3b945e)) (q (w 0x2d461108e32969b 0x25c204ec8eb0139 0x28b457149718bee 0x9fc31c4a2d84da) (w 0x18446634ae38bee 0x19da5d4c9fb06fe 0x331c4db860f1432 0x286633785f70bea)))) (q (q (q (w 0x1fe2317c62f198d 0xfdc47e4beb8386 0x18be2fb862e9803 0x1004666857d0889) (w 0x12a433085c1106a 0xc641f08829106e 0x1cec35a8ae0888b 0xf8406e84c7068e)) (q (w 0x20c463c87c90952 0x50c41a4445888a 0x111441282e71582 0x20ca0a1c823068e) (w 0x50e41e8143195e 0xdfc663861713f5 0x301e1568674888b 0xb82616cc790f91))) (q (q (w 0x28e05580a3054e 0x1d32153c4a91535 0x149c05642e18612 0x32fc29c86150613) (w 0x1fa453f82e11066 0xb861a3848f1526 0x12a41708a9b1069 0x301a170c83b0a8a)) (q (w 0xcfc1c04c079262 0x70c08c8a6298b7 0x20c429987e90952 0xb844188c2d068e) (w 0x31d406e8c2c98eb 0x3682170c2e11062 0xaec3814c2d85ce 0x50c170882298eb))))))))) (q (q (q (q (q (q (q (q (w 0xb8630b8ade8287 0x20f256fc6031bb9 0x3ec5c94c778286 0x216e2ab885a81f7) (w 0x358a54cc4ff1531 0xf3c4f24b9385e6 0x2ef613a8bbc93cb 0x1a8a5d9c4af1765)) (q (w 0xbcc70d46a3810a 0x247608b891c9947 0x202256fc5d915bd 0x3546c848098432) (w 0x1e00388929953 0x2e8a449c3cb1a99 0xdf44c54ba39782 0x224e5c588929317))) (q (q (w 0x50c33085bd1819 0x204467b86fe9717 0x1fa237fc347023e 0x1f2447a8573154a) (w 0x1ad4560883b0dfe 0x12a41f08b4f0e76 0x33044194573868e 0x50c5c588250ae6)) (q (w 0x26dc2fe866e8ae7 0x2cbc65e8c0d1686 0x50e2b9814305e6 0x297c41881c31399) (w 0x20c237fc3470fce 0x1bfc3e48c7915ae 0x50c41a88250802 0x50e1a384a90ae6)))) (q (q (q (w 0x1cdc3ae8bef033d 0xd1c25483e1169e 0x360c46b819e8ae7 0x50e0a183470ae6) (w 0x15ce0e6806b02a9 0x1bfe4278ac110a9 0x2e337800b078d 0x16923f3c1431079)) (q (w 0x354c6634811982e 0x53a47acbf71432 0x274c35549cd8386 0x23ac26c87e693a7) (w 0x34a20a1c3470286 0x35c3f444d9856e 0x72c0e887c48fcf 0x28dc3228a169433))) (q (q (w 0xda45694a37823e 0x1cec580873094bf 0x303441988251436 0xa9a254c3470952) (w 0x2d0c41a88a50a7a 0x24ec2de883b06d2 0x31433084a9195e 0x31dc1a383a30286)) (q (w 0x12545448d24854f 0x20f249dc1d30953 0x18544f642a7854e 0x20c24f6c57f0b7a) (w 0x1f9c3e442a7854e 0x50c63c85330fcf 0x38c3f64143854e 0x2a2607187fc854f))))) (q (q (q (q (w 0x20f256bc1e316d5 0xbe416341438286 0x237c4af88d69603 0xd1c5248d83033e) (w 0x35c3fe41438286 0x24ec3e1419f8fba 0xaf415d86de868f 0x257e4f481248dbf)) (q (w 0x26da04ec1430139 0x2720a1cb5f12e2 0x308c32c409d8096 0x6400983d892e3) (w 0xbe45164b8b802e 0x8a44db83290c9a 0x2b8408c89289783 0x305e04e882c9253))) (q (q (w 0x1bca481c903029d 0x1efe3df830b03f2 0x308e29285350159 0x24c263bce450ad1) (w 0x2acc4254cab8732 0x23dc0a74cbb908e 0x151408c8569197b 0x20c42478cbf8372)) (q (w 0x20b45608ab31076 0xddc5824cc5813a 0x20f466287c8960b 0xcc2662c1b9077a) (w 0x14f42b24ccd85ca 0x3252669cc1519a3 0x32ac675c5250a6a 0x331666287c899e3)))) (q (q (q (w 0x31d61d78c750765 0x3416290852f12d1 0x341e2fd83ed0b31 0x18b2662ccc51061) (w 0x3312684c27904e2 0x1992662cc170a56 0x27426a88b90b8a 0x1ad43ab8c288ccb)) (q (w 0x14dc52c8119029e 0xbc14382149a23 0x34443324d298496 0x14d43d14665998a) (w 0xa941364d118a4a 0x199452488d29a67 0x292442b4665998a 0x106611484189a97))) (q (q (w 0x2746a6c52b1171 0x199666286651492 0x10626a9c4d51b15 0x2b3c5a880710afe) (w 0xd943c883bb03ce 0x2d8c6a9837706ea 0x31321b2c4d50452 0x7d42c685e71766)) (q (w 0x10743e182d90492 0x534031806b00d2 0xfec35a8901121e 0x2a043ab874d0e96) (w 0x23bc46e848f0ad2 0x6e41b285c30b7e 0x8a446985450232 0x14ac52488a711d6)))))) (q (q (q (q (q (w 0xd9604e8a491172 0x19941b28a4910dd 0x14d47034365998a 0xeba20cc5370a4a) (w 0x22440e189cd1b5a 0x10e41b2466586ae 0x21e40dc83bc959f 0x1fd2567c365159e)) (q (w 0x31362958b518a66 0x1fce1ec83d50fe5 0x27421c852b10e9 0x1b7221ccacf06ca) (w 0x1b72567c35106b2 0x268a6a9c35306b6 0x268e0fc870507ca 0x265c25788210e51))) (q (q (w 0x6ac70c499789ba 0x35ae4a98d8a9ac7 0x10e666284d50872 0x360604e852b10bd) (w 0x53c0e285370fd9 0x218c08c809d10be 0x19643cb86b51b02 0x1f521b2c3650872)) (q (w 0xd9404e84398a56 0x1e543a98bba9b03 0x1f8c3ec86591777 0x1f3c6c087cd0286) (w 0x13546b58365198a 0x360666283650f9a 0xd946c08a490fc9 0x1e143504365998a)))) (q (q (q (w 0x87c67c86cf0962 0x843f082770666 0xc7c4098ce9052e 0x1ad434a890f1b52) (w 0x19643cb878b0dfa 0xc6400282e712fe 0x7141de421f823e 0x14dc3f5852b1096)) (q (w 0x167404e821f108e 0x9c41da43bd86ca 0x27023c2c3550616 0x2b84662c6ab122a) (w 0x245c6d44ae186ca 0x24c40e28383029e 0x20142958d1111a6 0x47c52488b90a6e))) (q (q (w 0x352c1b2809d077a 0x2b8441343bd877a 0x14ac4164917877a 0x352e1de809d15c3) (w 0x20ec0a788f71419 0x254c3f48a0b038a 0x27441688310a6e 0x245c1b283bd023e)) (q (w 0xef61de88231a96 0xd943e788e10fc9 0x33aa1b2c3bd0f96 0x2743ea85ab1262) (w 0x1e5c37e83650b57 0xef43e587e50cb2 0x23de1ab8da286cb 0xd9448bca490f91))))) (q (q (q (q (w 0x3543f44365877a 0x5c00c83d2877b 0x22521f6c3f107da 0x19c3444ceb83a2) (w 0xf341e784da9a97 0x19c2018904879f 0x241622484248807 0x1fe20e6c1cd1a79)) (q (w 0xd9406a85370a56 0x362e29588789b03 0x2746c08c4d1159 0x311a6c0c36501aa) (w 0x14e44b44d9185ce 0x1e543a98c289b3b 0x3544028da38cb2 0x36961b28d810a6e))) (q (q (w 0x2746d28da31171 0x14dc4024d819b02 0x292429b83bc9b4b 0x36b629b87f8877b) (w 0xd966c083bd06c9 0x36041deca491059 0x2d9a1b2c365013a 0x37ba634c65518d2)) (q (w 0x14ac4234d818a6a 0x212a6d7c365013a 0xd9442b8daf1b46 0x36062928d809b5f) (w 0xd946d78a491045 0x10e604e84391b5f 0x13546b58a7f0f9d 0x123c32c87950ea6)))) (q (q (q (w 0x1f9421c87d90f92 0x35ae6d787e31b5e 0x1d4c6b581bf19a5 0x33c43e786590f2a) (w 0x10e43ec809d0faa 0x1f3221ccdaf0fca 0x1f2c3f2843911c2 0x1bf42d587cf1b5e)) (q (w 0x1f2c3f286590f2e 0x10e66d789171b5e 0x1822d5c12f1c61 0x245e20885b90902) (w 0x354c06680df0d11 0x354e1cc863099e3 0x343a06fc0df0e09 0x36c61cc8d6b8a4a))) (q (q (w 0x24a435689a91269 0x282a494c0d519be 0x11c431e4a0b92a6 0x53c3758ce89b9b) (w 0xdd447f803a8dd7 0x19bc31083be8077 0x37760958afe8c43 0x18826fec5370fdd)) (q (w 0x9fc6e6462185b6 0x26aa6e6c6730cda 0xb9c08f81c501aa 0x381632783289c03) (w 0x4ac6d48dc90df5 0x1ef624887bc9b93 0xf7a4cec99d16c5 0x28543e943df8916))))))) (q (q (q (q (q (q (w 0x26ca704c2e70256 0x18c05249b3922a 0x383625a86509c17 0x3822504c03b1411) (w 0x34ac6114e098802 0x17dc13f863c9c23 0x20d470488269c2f 0x173441285c10b9a)) (q (w 0x2ea41d082a50c7e 0x24c419f8e170702 0x183c33984710a7a 0xd5c3f64e099c22) (w 0x38043e44e1b90b2 0x360c4114e018fd2 0x29061308a409c3f 0x92c01789df0cdd))) (q (q (w 0x142c52a402f9a52 0xc7c321881093bf 0x2c643e44811942e 0xb9470680ac942f) (w 0xe0c303831d08be 0x1bbc37e86750efa 0x35143a386010536 0x100c2708cc91206)) (q (w 0x100418c8005023e 0x20cc2be859d0b02 0x24c415289928807 0x171c5868c2313d2) (w 0x1fa42a284030b06 0x14dc52c85350c3e 0x20d2201ca17196a 0x2092201c4031582)))) (q (q (q (w 0x100e6578403181a 0x204651b86471021 0x79a4c9cb770cdd 0x303c2fb86330562) (w 0xefc18b80350cde 0x297c3308c21099e 0x198c58c853716d6 0xd63b68caf06e2)) (q (w 0x14d42678993062d 0x35aa158c66306e2 0x37346634633936e 0xadc0f8476d8c1e) (w 0x7c63078d590c7a 0x37024c9c54f1829 0x14f46ee4a378356 0x23fc46588630cf2))) (q (q (w 0x9845058d530c22 0x297c3c8862094bf 0x18cc3b68bf48c43 0x1bae08f86ea8c67) (w 0x18cc1ab80d510c6 0x21e40e184d51096 0x226413886dc8c67 0x2ecc1d5864505da)) (q (w 0xa3c567838b188e 0x117c0e188cd111e 0x54c3f086ef12be 0x1bf435a8901121e) (w 0x1e343c580c50e22 0x223c32d8d2f0f2e 0x331c431811f0386 0x35ca1d5c60f17ee))))) (q (q (q (q (w 0x1e4244cc5250a6a 0x348a52fc2db17ce 0x70469e4b6b8736 0x2f9e368877896ef) (w 0x2042691c2ed1a05 0x1e0c4984811823e 0x2daa6acc8791a7b 0x11cc3394b6b8c36)) (q (w 0x8bc20885b89b83 0x2cdc556422f8c32 0x104608f878b1bda 0x53a6e6c6011559) (w 0x47c0e180d5198a 0xc7429e8a14998b 0x100432882e51946 0x292426588cb0b02))) (q (q (w 0x47c662884b0cc6 0x21e449883831062 0x132e44c85370ff2 0x201a2afc55f1131) (w 0x191c40e48078aaa 0x33160958a158fa6 0x37aa4d1c0d91345 0x16dc48a890f07f2)) (q (w 0x295c0a982170d56 0x15dc70c45b7823e 0x37343394a578cc6 0x24a466f853d0d56) (w 0x14f466449298232 0x14f42704ddd8c02 0x47c3c58411121e 0x29c144802a8823)))) (q (q (q (w 0xa2629e89728057 0x1d4c29b81870fd1 0x19da0c3c65d0f2a 0x128404d4deb8a7a) (w 0x641ec8b788137 0x149400b801307da 0x12fc49844a18a6a 0x2de60c38830897f)) (q (w 0xed41d782bd0ae9 0x190c71084e09c1b 0x1592712c8f30802 0x19743ca87531ac6) (w 0xe242c54187830e 0x162e36d8e0d159e 0x61c0df81b31bf9 0xfec4cb418797da))) (q (q (w 0x358e29b8802932f 0x237a6fecc8f1105 0x177a715c5d9101a 0x313a2efc5d70bb2) (w 0x203459f86d70536 0x2b3c7064c4f9c56 0x38ae644879e9c1b 0x36f20c3c545030d)) (q (w 0x1b434d86810962 0x2bec21084270046 0x21126dec0850802 0x2eb42c540cd819a) (w 0x38ce1ab88949c63 0x27a267ac11f19e9 0x2876179837b143a 0x38d643f8bc510d1)))))) (q (q (q (q (q (w 0xed271dc4390fb9 0x2c341a6856b1912 0x1d4c3cb87110bde 0x11c43394c898f2a) (w 0x2c3425086130c1e 0x24943284613840e 0x2496516836905ea 0x316a332c0d50cc9)) (q (w 0x35ac3b684a10506 0x12862f7866f0a6e 0x1b0c33e889b0d0d 0xba4175811d03fa) (w 0x53c3c2830b0526 0x3543cf83af060a 0x1a5435a871106ae 0x552175c6590f2e))) (q (q (w 0xd5c06a82eb0d76 0x19643cb86950d6a 0x1aee295883085d7 0x67457f4a2d830e) (w 0x6661da83ad0332 0x21e2567c6ef159d 0x365a310c1870c42 0x14d401782cf0776)) (q (w 0x1d8c59f82171c32 0x194c2e786550f16 0x61c4648879145a 0x21e43ec83490c42) (w 0xbe2958a2d030e 0xeee20084110ca9 0x2264655841110c5 0x14ac0c384010caa)))) (q (q (q (w 0x14dc65487f88823 0x28dc4354621830e 0x10440174a37933e 0x10460c38d8a805f) (w 0x1042654c0d51a5d 0x2e7440e402f805e 0x2e761ab8d8c8823 0x243c3cb86fd1989)) (q (w 0x2bfa6c5c6550f16 0xcbc33d810d0a7a 0x36365ce8dac95ff 0x180410b8aff0706) (w 0x212c464880d167e 0x218c352802f030e 0x1e2c38887631b16 0x61c3ec86550f2e))) (q (q (w 0x1a962958a2d005e 0x18ca57fc1070ef5 0x14dc44c87f90756 0xeae0c388c90746) (w 0xeaa319c1c31c65 0x28b401786a50a56 0x27343778e0c9b17 0x47c57d8d978386)) (q (w 0x1ad4388815d1b5a 0x1e2c3b1890f0f2e 0x2334447857d0cba 0x1b3c7124e33830e) (w 0x1f1c6f24e3f8d02 0x37963b1890f0802 0x223c2be865d0f16 0x24043cb86951346))))) (q (q (q (q (w 0x2fa24d1c65d0f1a 0x268c2048b3d008a 0x1e2c3b187970d6a 0x61c4688e330cba) (w 0x28742a483109347 0x218c4d1884b05e6 0x14ac0c388d11c66 0x1a94516802f1b16)) (q (w 0xbc29588c8805f 0x70c175402f830e 0x226452f866e85d7 0x17bc2e4852b10f2) (w 0x1fe40f888628a93 0x13542af88990942 0x15241d185ef05fe 0x183c5718c5a83e3))) (q (q (w 0x157c44c81f10cde 0x17bc2a483a30a56 0x22620f8c2ff0b92 0x128629581871ab2) (w 0x14f40d08dcd0cf5 0xaf45a286d11c4a 0x243c3cb87110332 0x100432b878b0ec6)) (q (w 0xd5c6d641998706 0x61c466838b0332 0x1e5c3888d8c8333 0x7c446881990cae) (w 0x28b401784a1030e 0x2d1c3fc41998a56 0x21e470a8537069a 0x81c1a48101062e)))) (q (q (q (w 0x6642c187d91096 0x6660c38a2d005e 0x6620f8ca1d1c25 0x85c6ff41998a56) (w 0x100435a88111026 0x3464062865d0f2e 0x2ee41b88dbf12f2 0x21e4310884b040e)) (q (w 0xbac6d64549830e 0xbae0c385490b06 0x204410c8d971b59 0x2334447811f15f6) (w 0x1e5c35a8711030e 0x19743c58763121e 0x23440f888630802 0xbac42585490c26))) (q (q (w 0xbc0cc852b030e 0x47c50a402f945a 0x1bbc5374199921e 0xbae36786d30d02) (w 0xbc0c3852b1195 0x343c4eb8862805f 0x212c26a85251b62 0x61c5bc88790692)) (q (w 0x21e22a4c1870fb2 0x20c431811f146e 0x2de42a481471b5e 0x20e0c3802f10f2) (w 0x212c0418357168d 0x1e46e94549830e 0xca415b878705ca 0x6c41c1888d1336)))))))) (q (q (q (q (q (q (q (w 0x218c11485ab173a 0x2de404183570a92 0x195c3cb86950e22 0x61c425802f0872) (w 0x157e4cb84e08a93 0x15260c385491b59 0x1f4c5a382e513e9 0x40432b87970dfa)) (q (w 0x2c0c3f08d968c27 0xeac08f88d102a6 0x223c30987d90386 0x1c445bc8083119a) (w 0x243c3cb86b50dfa 0x61c2a486570f16 0xc3c0ac83288107 0x218c11482f3143a))) (q (q (w 0x2de40c3802f0106 0x14ac0c38dad0a92 0x1bbc53786888107 0xeae250808282b3) (w 0x1bf44e08bc110c5 0x61c42586590f2e 0x20c2bf85bf027e 0x24942ca4187805e)) (q (w 0x61c3a2820709be 0x2de42df813f0756 0x14ac01780830afe 0x20f2041c83d005f) (w 0x174a0c3c02f150a 0x18c20c3c1871632 0x19842e883ab9412 0x1286017883d104e)))) (q (q (q (w 0x38043a58ce311ed 0xe0c29b85450aca 0x20c470881bf1262 0x61c04186610ba2) (w 0x19ba26fc8230942 0x13547048d6b0c6a 0x1a46f2874a8a93 0x10044f1856900ce)) (q (w 0x20ec24785450c27 0x20942be81d10a92 0x20f441988290f92 0x128441a83a3005e) (w 0x208c41884df030e 0xbc559883c830f 0x137e55987e48943 0x20f20c3c4a1030d))) (q (q (w 0x100c4184549942e 0x61e0c380830807 0x61c2e886610105 0x100c21c41878942) (w 0x61c04185c1150a 0x2d9c4d9874a8807 0x20ec2a48c0d104a 0x61c2018439005e)) (q (w 0x303426588628807 0x20c21c84030fb2 0x20a201c3a3030e 0x209a201c4031632) (w 0x20c20184390562 0xac60418b19030e 0xd42e08a850871 0x61c04184030562))))) (q (q (q (q (w 0xd6017883d1566 0x2ff20c3c4790559 0x154c2bf85bf027e 0x54c0648d4a8563) (w 0x19743cb86b5029e 0x177a201c1b71136 0x20da250c8e7091e 0x2332265c6610b8a)) (q (w 0x37645d8848f0562 0x20dc3c982290efe 0x132c47588d70cb6 0xac643488c111be) (w 0x2fbc29583e11165 0x23340a184a08a93 0x20dc480877f0a92 0x21a432d878d0f26))) (q (q (w 0x237c26588eb0562 0x1e2c3b185a08287 0x1964158c5db0bb2 0x132e2a984f107f2) (w 0x16a42a4c7631959 0xfe42768df1042e 0x16a62a985db0bb2 0x54c06e804705e1)) (q (w 0x1ad43248b97029e 0x19643cb878d0562 0x43409d8713003a 0x21fc0db85a9157a) (w 0x129c2598acd1166 0x9742ee8af90996 0x154c434889b0bb6 0xac627289c884bb)))) (q (q (q (w 0x34bc0a980db1c95 0x2e5c15884f9021a 0xfe42028217036e 0x1ad43b185a10b46) (w 0x96432d87970f16 0x21a444d85db0bb2 0xbc4566887e85e3 0x154c12e84fb1166)) (q (w 0x13a471a425d90d2 0x100c369881685e3 0x100e0dc815304b2 0x20dc4ba820b12c1) (w 0xbcc1948383136e 0x168c10b840310a2 0x1c4c00e85db0bb2 0x1e2c3b181390276))) (q (q (w 0x1e5c35a815300c6 0x21a40dc810d0cb2 0x50c178825d119a 0x41c595420b9182) (w 0x8341bd8a2a85e3 0x18c440544cb9036 0xe6433a8cab065e 0x27ec33744e590fe)) (q (w 0x26dc1cf87ff0bfa 0x168c10b832f0cca 0x1c4435a86950ec6 0x139432c87970f16) (w 0x176c2ec84cb10a2 0x43c34044cb8b3a 0x87443f86cf0806 0x2ccc71c804d1886)))))) (q (q (q (q (q (w 0x1ad43b188371272 0x2f343cb878b03f2 0x176412c85d70cb6 0x97446688691136) (w 0x85c2a48b328807 0x100c42882f3065a 0x176410584cb11ae 0x82e460814310d2)) (q (w 0x168c1fc82171925 0x19643c587630b42 0x22ca201c5db0bb2 0x33f406e87ff0a6e) (w 0x6e43cb86b5029e 0x7c441b44cb8cb2 0x7c608684cb10a2 0x54c5f7841d1271))) (q (q (w 0x1e2c35a89010ec6 0x235c32d87970f1a 0x100c08681b903e2 0x176412e88cd0416) (w 0x7c60a188c110d2 0x87403484ad16c1 0x1ce42d18b6f169e 0x1d643af87630e46)) (q (w 0xf845028bd9080a 0x172c47388d7091e 0x9642eb86611a56 0x37444d85db0bb2) (w 0x82e5bf88b3106e 0x1644143862f0bfd 0x2d0c515866f138a 0x82c42882598cc2)))) (q (q (q (w 0x7c44758ab9119a 0x7c60a188c110d2 0x5c00980190e25 0x5c00987128417) (w 0x154c57c880f0a5e 0x2af42a9867308f2 0x12cc27d84f084bb 0x7c60f887de8807)) (q (w 0x132e1d7834d17e9 0x6ac0df879b10fd 0x319c32c88ea8a93 0x16462a4853d1a7e) (w 0x16a63c9877f0941 0xe0c4db85490995 0x1e5c38885a90cee 0x13942c8865910d2))) (q (q (w 0x23ac434859d026e 0x140c12e44cb98ce 0x21a409b84cb119a 0x50e460814303e2) (w 0x82a0f8c3e117dd 0x1682105c5210a5e 0x131212ec5db0bb2 0x3740a744cb93ba)) (q (w 0xefc1a58c2089cb 0xd5c5a6865a8a93 0x168663f8bd88b23 0x16a643a802f10ed) (w 0x175e423809d1091 0x2742edc02f1059 0x188603587b48bbb 0x18be017809d0e4d))))) (q (q (q (q (w 0x20b2318cb631079 0x198c283863596c6 0xbc42b46318c62 0x18c2324c8471976) (w 0x22d2318c635005e 0x2cc41682f3096e 0x18c40ee8bcf09d6 0x32a445c46358a56)) (q (w 0x18d43248ae114ae 0x7743fa81ab0aba 0x14ac3ea86310232 0x7746b28d868c63) (w 0xb2c5b186210356 0x18d655c88b9108e 0x12dc27581391169 0x1f54711863505e6))) (q (q (w 0x18c4570852b1156 0x13ae1f08bd8896f 0x198a318c06b1b0d 0x18c231acb630aee) (w 0xb2c3db8b630356 0x231c71187f701ae 0x12dc04e87d70c6a 0x27441742cb959a)) (q (w 0x2b3416584b70c63 0x12de318882c8597 0x25a2165c67f0595 0x5ba31acbfb013a) (w 0x20f203fc10b00fe 0x192627884a71386 0x20b43248c851045 0x4c2a8857908de)))) (q (q (q (w 0x31ec09a813100fe 0x14bc28181e31572 0x2b203fc5210a66 0x126624c85210a5e) (w 0x78c2bc85510159 0x1926290852f0a06 0x1924260849900fd 0x1544680807e8933)) (q (w 0x140c0f1852b1a0a 0x1544680407f8932 0x148417180ad0933 0x2c341e0852f054a) (w 0x23b456b83711576 0x16b428181e300fe 0x15446e0857880ff 0x19262f68d2e85c7))) (q (q (w 0x16c2332c00f0279 0x53a33fc615081a 0x2042352c153003e 0x21e2204c21b0812) (w 0x9fc33746cf9bfa 0xcbc152826d0502 0xa9609b832d05f2 0x1314021802313c9)) (q (w 0x1d160a781550992 0x54c02280470b49 0x33945e345a597c2 0x340a3acc9750cb2) (w 0x1a940a982ed008a 0x1ad43ac831d0642 0x19643cb86fd1722 0x1f8632784f08ebf))))))) (q (q (q (w 0x204e1ea83d709e1 0x205e430809d10bd 0x16a444dc04b10ed 0x9b41a08aea916b) (w 0xf0c1e283c104fe 0x31e445643418732 0x23de695882c8787 0x38fa492c2f91841)) (q (w 0x1140918dcf0046 0x2a0448787630e3e 0x249c3a5874f13c6 0x221c53f8545037e) (w 0x336c24784010632 0x23dc45b83bd1162 0x198c28688ad028e 0x19d423e880a924f))) (q (q (w 0x202e1cc832f0cee 0x23dc1de892710ea 0x25861008248924f 0x249c331815b0f35) (w 0x1004545499790ea 0x6fc2a2810d1337 0x23dc45b83bd1162 0x265c49381371156)) (q (w 0x24a45a843c38786 0x23de1e187d50802 0x23de47b8259108d 0xe6433b8ddd0ce9) (w 0x22bc2be88f710ea 0x8f78802 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,32040223843353881234153476),(2,1491011),(3,11438305440071300866067),(4,11806353092076257116189),(5,8855464088258764832928),(6,207993875794555023565875363844),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(21,515044718533180521813973803150),(23,14295179351),(26,125358621130839),(29,16174817469),(37,8120885333),(42,761166616981053492),(43,13825794191),(58,1004369244941197344),(63,123709488111769),(64,47189743978921096183509525336372183057),(65,136353737408599),(66,548888),(70,62871706577752443885592712),(72,13577312588992682000429),(77,103908144218140),(78,712789),(79,972894631594926228),(81,4868293345967529398097962876371080),(86,119860593524904),(88,124824616366432827151122451),(90,1396149973036736537),(95,1878104410854039637),(96,1040450275608510671),(97,968373436022988947),(102,4464382312055480492051),(111,11363649242107862032389),(115,981897982156128310),(116,200118431785009),(117,1612345298024325127),(120,1031423831812808851),(125,707149264137011284),(146,846776247426293908),(150,8560320698774942154901),(159,1044961022799356073),(160,117659959230615),(161,7181353014),(164,7140255030608345825821808380272665),(172,1002816059063645395572853194758),(174,13208377720165357772847),(176,1603336998386032676),(184,19647332235249081641074710),(188,99517749117092),(191,4464404830053617344532),(194,186922681524277),(195,1080995317645107374),(198,29319587378427800590688276),(199,3468280650073100206105),(204,124833028320454756947910681),(207,8486204919017993052181),(230,1261043631469543441),(246,815235655193903188),(247,66526158282805),(248,195720251220053),(249,4021795576570601553969),(253,1315079681447600132),(254,1315106069726666756),(261,15101182059),(263,8707908163811694452869),(270,1324087980348203014),(271,36573769570976976991363092),(279,1040455772629491847),(281,70126220951332925597876358),(291,100616454529047),(294,1585389670891126816),(298,175926222905361),(300,16711606453),(301,7464518503638437286079958513975362),(302,196819762864198),(303,32038895677780574146437148),(306,12545173125541331902493),(308,15976758415610691887133),(309,119989023840511190087385094),(310,12483674284),(318,1116971880478351369),(324,193529012559901),(332,1396146124410445839),(334,1387138925356941332),(336,126941269622481847775969294),(337,1035927981732978822),(338,968374537078227097),(339,6715317451105015078933),(342,1080995317645164718),(344,977399330800853158),(348,106113073053720),(355,102266461036689),(357,15101075639),(368,1044962122512392367),(369,1013428677844263072),(373,730469250420861735095045865478),(375,59243416400319521383055493),(376,1031441424804364421),(388,113263389245597),(401,3579051200253008257049),(412,15237452002731642806327),(414,124826092151012864009969687),(416,1049465719723843744),(417,136904768757975),(419,74958714018894321384169534),(420,8265100717857529208985),(430,98963563479092),(431,32038784983802034472189980),(433,106115691372716),(434,8523206493555462152217),(435,103915996954781),(438,106115691421877),(441,8264843990133075779605),(459,100617462071460),(466,1026939476591943827),(467,968378385771577497),(468,1085495068914647204),(469,1974465),(475,959370086871089305),(477,544992185599582233),(478,136904701542484),(481,1121512867729973332),(484,80273342496835),(487,188022797295683),(488,15973753047),(489,108311694327940),(490,109411205955716),(491,116008275722372),(492,124804368744580),(495,1477236209624916038),(501,11953940565911115702276),(502,1031444175731146949),(505,116561924366468),(506,8412688192241069621380),(507,16175079631),(513,1013431976379195590),(516,463918594066161671),(517,12027736550504854511622),(520,103374595022295088895549462),(522,117661570228358),(523,126457663250566),(524,14295875612),(529,3136252767544002420756),(534,69521425955105635693084806),(536,111230362923552012587901008),(537,15053020595190753755202),(539,112709740839044),(540,127005673848919),(541,113809252466820),(543,126458937524252),(544,120406322233476),(545,123708883837075),(546,127006278082717),(549,1661864000788758560),(550,544951499508334612),(553,1085498367650930864),(555,7464206539423253388438570249797636),(558,131957302001805),(562,1612345298024800335),(563,180326282944580),(565,108211847827261846859669536),(566,124825649582289029129879566),(588,8302007728900203085969),(592,202326246514785),(596,4169401045560502517777),(603,14363033768),(607,1396229689777250357),(613,12545173125540996358164),(620,761198506106298407),(623,1013427024348250136),(626,10330559516384881221654),(629,1603340847884836949),(631,14966907031),(651,8855247886883912065045),(654,8191327264457945718919),(676,8892199942722308948122),(678,959366238378950809),(687,59157582676319694354885823030234365956),(691,34156139337734041719144480),(697,1261043631469527057),(698,14905446628856175190060),(704,15436906723),(709,435580207154399965940830382033066233430045),(711,8120885315),(712,4464404828952964866068),(719,1603338098971279396),(720,544994935452770372),(722,886449696736189497494751879175),(724,963875881494413376),(725,1040432130579177619),(726,123708011520153),(731,4827787959666002072814074915397640),(747,117661972725812),(749,92367097618516),(750,11275280471),(751,202326246514768),(752,125351037239324),(753,30830043577577798159638532),(757,1639371844329504812),(758,810733705034899477),(767,1080994217999302828),(771,1648379043718479918),(772,906265804603555089398026919989),(777,17115798362060730315556572930930638873),(782,968391031027835033),(784,954842291477094409),(786,954851641890349191),(791,657599221734514775),(792,14362673237),(793,4464404833901908041753),(794,981902380739707084),(804,445705567858057050195505651734),(805,120411020517526),(818,819738705199775877),(821,1076483463760838684),(830,1751936540138848260),(831,1044962122311327951),(832,1769950938648330244),(833,1787965337157812228),(834,69520355926840925008314536),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,1878060425020088388),(839,124258908332215),(840,2629753),(841,1445708813008764960),(842,3547445),(843,1860039978257006617),(846,1441205211435089980),(847,544971292731129881),(848,1769972931565568044),(849,15717068780756244143063044),(850,1261025489527685125),(851,1396198901975277618),(852,557121682587909296765692002332),(855,3449113),(856,2951785314162053398536),(857,3514649),(858,3547417),(859,3318043),(860,3416349),(861,14295564384),(862,3547421),(863,3514655),(864,3547423),(866,2400521),(867,32040223861371028388487172),(869,3350821),(870,3186983),(871,72543814182980427578867744),(872,3252519),(874,33853944744784538091667500),(875,14499618272979467206722),(876,1783483730447679532),(877,14942340130748496445506),(878,1819512527466643500),(879,15089945617330784911409),(880,11363487112521276694548),(883,3318085),(884,8449424029661579591814),(885,26296350433634148407255060),(886,999917878962176135),(887,14942159953224739758086),(889,51177427936563469212387987540404125700),(890,29319661219447290957545510),(892,3449143),(894,3547447),(895,1121495270778781748),(896,4464494909193460293657),(897,14905446628856040955950),(898,11363649242107861958661),(904,3547457),(905,80273342496875),(906,92368775725188),(911,3449161),(912,3481929),(913,3514697),(914,1026900988382969956),(915,954843394345042004),(916,14610298737421724516418),(917,864771401797632064),(918,1080944183911415920),(919,963850593599782998),(921,193520556580881),(922,29319919496390568237596692),(924,3514709),(926,1950091627557322772),(927,12953297049),(928,3449175),(930,6896712543703238274698767224741908),(932,819735405523927094),(937,3514721),(938,1035908187637710950),(940,36572404399325531397685270),(941,110025384171170425272369220),(942,3481957),(943,20106723535092572172617941517043179542),(944,105559559241756),(945,3383655),(946,113262583849024),(947,3449191),(948,3481959),(950,132505044230327),(951,15237433991081509568537),(957,684627416702812184),(959,3481969),(960,972865490711134341),(961,15369511103),(962,96725429056282854917668884),(963,1008886589873487968),(964,810728206269186100),(967,3449209),(968,12953559214),(972,657604719426961424),(973,12953510048),(974,100617260728486),(975,544971293066657824),(976,132506655170772),(977,1117012568181407864),(980,1540278906014343187),(984,1031424932129874068),(985,9150409303414520447096),(990,1035907085978312785),(991,51177428023221085793878941840464576518),(995,1540287703248216083),(1000,30528992813381748808515604),(1001,1396163717603188786),(1008,999917878962077875),(1011,756690509506453525),(1016,106115624304813),(1017,70126220757662196286144644),(1024,83569326391320),(1027,15503990991),(1028,13209264929289064030255),(1029,1080990367359623318),(1030,1612349146651205719),(1031,999919528296767638),(1032,3800421130838347137049),(1033,8191327264453851922564),(1034,1026940575633997924),(1035,117661972742198),(1036,8560113501852780404871),(1037,100617462055062),(1038,1540287703248683030),(1039,13134590742771008118852),(1040,1603343596529541197),(1045,544968543817842708),(1052,97866333864068),(1058,544968543952085012),(1065,99516809453721),(1069,120410953269398),(1070,99516809379987),(1077,106115020169376),(1081,100617260728470),(1088,8560329705973257527431),(1092,851246854389088288),(1094,4464404828953770197021),(1096,1387207095547764756),(1097,1010270297401675909507230244912),(1098,544971293200973856),(1099,1117016417612955768),(1100,123159598186592),(1101,963875881494421568),(1102,13209409048328652177495),(1103,1035926876180766772),(1104,1085497268071956649),(1106,122058677108918),(1108,1116972980930379896),(1114,117660630065216),(1121,123707272380444),(1127,15369748673),(1132,100062001020956),(1136,544983388030165045),(1140,1657386792527716423),(1142,1013416031178588313),(1144,1441187618913443869),(1145,1540287703718486098),(1146,1117025211021435000),(1147,5050884559977079665993725994762262),(1148,104465887043734),(1149,846776247090651269),(1150,136354543026296),(1151,12953575596),(1152,3416421),(1153,28412966809682178847457300),(1154,1477225213166403592),(1155,1540284404713701401),(1156,11363577188362718978073),(1157,11363577188362450542617),(1158,972895731106570438),(1159,3383639),(1160,4169428084752600719427),(1161,108210298300744259275636758),(1162,3383607),(1163,69823804943402543954854023),(1164,1265545583842967574),(1165,18740379584583234373206036),(1166,382841706145816601),(1167,6247229765882061438279230744051718),(1168,1071984270166614182),(1169,10330568524683647590420),(1170,1085473625350758577),(1173,1540282755446104086),(1174,1396149973036736534),(1175,824256599484965011),(1176,1695934),(1177,12953509983),(1178,11363568183911840456729),(1179,1067469667436363860),(1180,1612349146651205702),(1181,508960088569397265),(1182,19647332235247982129446932),(1183,977373488384573524),(1184,1387141674270367780),(1185,812168457827089335622758875140),(1186,1535780805556174880),(1187,240188780329896536974230421536),(1188,1008928926306238620),(1189,544969643463712806),(1190,1031448572636536996),(1191,3416405),(1192,1855536378629718081),(1193,15503728829),(1194,1085495068914892996),(1195,544988887534665760),(1196,1589822351347335190),(1197,32039855016569794759639046),(1198,228704928792608),(1199,99517480640660),(1200,6494033129601170997381),(1201,3579091736498885148704),(1202,2892097),(1203,11400380605617169367072),(1204,981901280825409620),(1205,16175128639),(1206,2793593),(1207,1441205211435032624),(1208,544988887064780855),(1209,193520556818461),(1210,544971293200875552),(1211,2398346975799809384470),(1212,106115355779241),(1213,954869236693827668),(1214,8301994206003069091976),(1215,544965795038658580),(1216,1441256895997812768),(1217,9150274193224595308596),(1218,1585329197751476241),(1219,262470492037476332793191841836),(1220,824256599686299783),(1221,12147990675),(1222,117110606307475),(1223,1085473625820594345),(1224,7047480494406002516116),(1225,132506655138011),(1226,100617260548159),(1228,106115154460822),(1229,34155954870293305093259286),(1230,8006756223335087284377),(1231,106115020169364),(1232,104465886789779),(1234,103366375415956),(1235,105015844151461),(1236,3416373),(1237,18135842874288826065534996),(1238,2793781),(1239,2924885),(1240,1076464776828543126),(1241,1860039978256965687),(1242,855784546259771542),(1243,12819292332),(1244,3579051200253008281620),(1245,6641553030194527731764),(1246,7895931627206777421888),(1247,725165861937872960),(1250,1679548),(1251,8523413684433733386406),(1252,116010759012502),(1253,1531270607113969684),(1254,10330469431197724491796),(1255,132507057840311),(1256,106114684526745),(1257,1265541735216627734),(1258,1855518784765788192),(1260,8523427186985137373320),(1261,7969714102104837128325),(1262,1387154318989631508),(1263,1121528812661973145),(1264,436893149018226720),(1265,3579091732649788833800),(1266,32039670540121858879045636),(1267,436893148883714056),(1268,12685058222),(1269,100617461989524),(1270,136904701681871),(1271,187472101801992),(1272,193520556310545),(1273,1044961022799618212),(1275,66526963302417),(1276,1396149973036736550),(1277,12685000861),(1278,100616858050710),(1279,1531270608053510173),(1280,596742111554383391329491157126),(1281,1589806406750928928),(1283,1026926273861558336),(1284,16174817471),(1285,16175128769),(1286,193521630584864),(1287,188572754493472),(1288,3579091736498079531033),(1289,136904768676053),(1291,136903493222424),(1292,702645111263600673),(1293,186923755413586),(1295,1697903792319922196),(1296,124259512541362),(1297,1026919676791791668),(1298,1026920776303419446),(1299,4464621008333893271569),(1300,186926976639044),(1301,103366375415972),(1303,11363577185613537116185),(1304,1648379043718479911),(1305,15973728319),(1306,132504104640672),(1308,3023201),(1309,4169450602749797728288),(1310,4169419077552741859360),(1311,1477236208819634246),(1312,105565935550637),(1313,4169401056556021448724),(1314,1873559573903187993),(1315,66525822763076),(1316,16711999657),(1317,7261894950865896364831164070223904),(1318,11363577184513824161817),(1319,12138101729434332725256),(1320,154487893917728),(1321,3579028655863706583048),(1322,136905372663977),(1324,864776896871931929),(1325,1400637077976170504),(1326,3136252754899148914708),(1328,15973490871),(1329,3136315805293932101652),(1330,815247201072816281),(1331,131951059804241),(1332,1396146124410372121),(1333,1080995317645164721),(1334,1396151622304055321),(1336,1589824000614776857),(1337,1396146124611698710),(1338,103374594950228148538884118),(1339,8560320698775009263749),(1340,1540278906014556182),(1341,1080943083527086112),(1342,62870636653085369849487502),(1343,1585320400987488321),(1344,29319919505397767626555414),(1345,124259109626003),(1346,136904768659609),(1347,4868332964280174423327107244474504),(1348,8486204891529061244949),(1350,136904768675993),(1351,72845455238512379174199438),(1352,1396151622304178214),(1353,29319661241973536102719517),(1354,851246854389030941),(1355,1531270607113986077),(1356,999917329071923353),(1357,4169428084752600719442),(1358,10883889788148015767558),(1359,96718234826099057001496593),(1360,193520556761153),(1361,29319919505397767626743840),(1362,34155881083312062117453853),(1363,972895731307806868),(1364,132506722296001),(1365,1612349146651058246),(1366,15237506057473788264470),(1367,869299193835159697),(1368,6715317487940734992405),(1369,16711950549),(1370,125907034874016),(1371,106115489857681),(1372,16711950551),(1373,12148154541),(1375,977387234159567001),(1376,16712081639),(1377,1013428127752831126),(1378,72544367589844176610787472),(1379,972895730301067411),(1380,9150553435095270719608),(1381,15101255870),(1382,123709488111799),(1383,2150098845719558013830939430526982),(1384,106115557081245),(1385,1026924081684324520),(1386,24181099080591836279111688),(1388,896316943107244164),(1389,126457663250599),(1390,123708884025396),(1391,279808000370424893023302664236),(1394,1540205),(1395,8892344072205848141984),(1396,1040455769877504071),(1398,846776247694598291),(1399,131956697694380),(1400,1657386790648406055),(1401,869295345343258784),(1402,8264952076524132671509),(1403,1261021641035644935),(1404,999917878961954963),(1406,3088727),(1407,64381978300462753186365464),(1408,824257149979140241),(1409,4464621008333423632416),(1410,869295344135151761),(1411,106115154460838),(1412,1013431976379195542),(1413,103366240837765),(1414,16175112380),(1415,8302003195060381991048),(1416,1080981565830127687),(1417,228704928907344),(1418,1044962122310688903),(1419,106115020095636),(1420,16711852185),(1421,9187437930889862357145),(1422,124807187701924),(1423,1477242804748099601),(1424,124806717800596),(1425,1396163717603188774),(1426,12752134319),(1427,1067447680156934276),(1428,1040432131183132807),(1429,1031423832416747653),(1430,131403921899695),(1431,12282380463),(1432,100617462079638),(1434,1013428677844287638),(1435,14899077183),(1436,1819509227992162308),(1437,762659319474357768217977626628),(1438,1612345298226036774),(1439,1612345298226176038),(1440,106115154485398),(1441,12685074613),(1442,1783483730917580844),(1443,544971293066715165),(1444,7969952822021810364549),(1445,1818687),(1447,1531279404348096532),(1448,123709285892124),(1449,508966138030858257),(1450,824258248953725061),(1451,67103352950438941372235908),(1452,1085494516071604360),(1453,1085494515803168934),(1454,6752319063033396625460),(1455,16175128766),(1456,1328598175166021636),(1458,1396214294936739865),(1459,1585329197751476249),(1460,103366241173637),(1461,123708951240879),(1462,1531270607113789465),(1463,1477242806694608904),(1464,1040437629077045417),(1465,3136252754899148898312),(1466,107606942578448361570607172),(1467,1261023840260243473),(1469,131957302001829),(1470,15384967400829514850324),(1471,16711868629),(1472,14647012062339038109700),(1473,123314603042287727034376258),(1474,193520556793888),(1475,15089914069593136472110),(1476,909407),(1477,124809201172684),(1478,67103352950413652806238343),(1479,1396163717401862163),(1480,1396149973036507155),(1481,1031424932129742981),(1482,1085495068914892964),(1483,1261054627055607827),(1484,9150589481488167305336),(1485,1117010918779633784),(1486,1441187619047645213),(1487,3136225745946238197780),(1488,1117009819402207352),(1489,59152937974807478921969944492704645156),(1490,981897982156210240),(1491,999917878962176023),(1492,132503836221597),(1493,1657428024549556304),(1494,1585329197751574560),(1495,1261025489527570439),(1497,188022595969049),(1498,1396149973036711961),(1499,15975303740284452683798),(1500,1031430430090764457),(1501,1697919188435918913),(1502,4132561606655657517102),(1503,954863182198022167),(1504,1044962119425294505),(1505,131404324577447),(1506,14899749047),(1508,1612345298225864751),(1509,544991086826258468),(1510,544994935452770340),(1512,3088665),(1513,544953148775776264),(1514,1261043631469543432),(1515,1085495069048963248),(1516,1603340847884836932),(1517,15839273141),(1518,106115154485412),(1519,2302073),(1520,1612345298225651719),(1521,1441255788969967648),(1522,108312969494662),(1523,3006759),(1525,8264843959344669401113),(1526,66526963810336),(1528,16175055055),(1529,3088743),(1530,16174776493),(1531,16174719149),(1532,71939277589828544830562471),(1533,981902380337037398),(1535,132506050814133),(1536,136355616923768),(1537,136353267556472),(1538,14899749036),(1539,131956831928494),(1540,1396149973305188374),(1541,1697916439925268548),(1543,132503634878638),(1544,999917328065020051),(1545,8264848494286016135264),(1546,16175128798),(1547,14228455511),(1548,186923084324932),(1549,1878104405485199428),(1550,122059683848382),(1551,3136225745946238230553),(1552,132504104681649),(1553,14295875752),(1554,132504104640681),(1555,3456759802610970293228846808983953707041439748),(1556,193520556761113),(1557,869294244891959444),(1558,11363577191111229612061),(1559,1085495069048881318),(1560,194069507112980),(1561,131956832190670),(1562,7181434908),(1563,16174792879),(1564,15053002578593220976646),(1565,12987985061900917964832),(1566,1261025489527685127),(1567,66526963695648),(1568,886461785994385625646570528800),(1569,106115154362518),(1570,100616455241875),(1571,1396151622304153625),(1572,11437445232199360462895),(1573,11437445226701466550279),(1574,15100182556),(1575,59487618042913527563070806783777407042),(1576,108209708004950944006979590),(1577,1040457421293019305),(1578,7674638256168252850309),(1579,8892393620047616409769),(1580,1585320400517718048),(1581,7084410015749225414812),(1582,120411020517574),(1583,107605171299158485925003268),(1584,8120868931),(1585,1531279404347629573),(1586,131407076188294),(1587,16711868569),(1588,544997683828891673),(1589,1585320401456857105),(1590,15089819494550180372486),(1591,1612345298024652847),(1592,72846562326913268172849286),(1593,846776247694631065),(1594,1000352269977598010409617891360),(1595,34156213124710336557350944),(1596,16711950489),(1598,7969961814378463568020),(1600,999899184982425748),(1601,1477236208819552264),(1603,1585329197751148561),(1604,113950150874283341861363744),(1605,977398225181523992),(1606,8191327264458147291289),(1607,544997683829129248),(1608,8560113505701406646407),(1610,981897982155882520),(1611,262463238002884740209226858500),(1612,4169428084752130506774),(1613,126458804101254),(1614,1612350795918622799),(1615,4169459609949052469280),(1616,1585320401457250329),(1617,122058677067955),(1618,71636529450430094686429326),(1619,62870636653085369849487496),(1621,13893116087),(1623,16712081637),(1624,106114214764697),(1625,972895731307823254),(1626,16174817461),(1627,1531279404347662361),(1628,1540287703718486038),(1630,1589788262325731348),(1631,436896997979660308),(1632,16711999717),(1633,33853944744784538091667493),(1634,12618969118932505993271),(1635,15973408940),(1636,33249260510085932839911446),(1637,10810269458237556883522),(1638,855784545655636019),(1639,1008926177527193756),(1640,193529012559904),(1641,1585399575488503840),(1642,7969961830873688367239),(1643,186923755413524),(1644,3579091738698243637270),(1645,1121515609998917656),(1646,12617964804669589348377),(1647,1261055727976554521),(1648,9150292209824074612856),(1649,15237433991081979469849),(1651,123708011520157),(1652,1387141674270367764),(1653,4464548950739855573017),(1654,1950088877368877076),(1655,1121519466880598168),(1656,262463237855265752723526688774),(1657,887312492832915590),(1658,84628017354219986402648089),(1659,10330613566177009647636),(1660,30830043577577798159613956),(1661,1441187618577842208),(1662,1261037034668236822),(1663,869291496783978649),(1666,123709286891604),(1667,1031448573777649828),(1668,1657386790648389669),(1669,193520556818449),(1670,3136225745946036871188),(1672,136353737719928),(1673,1013428126947401881),(1674,8781695141205171814550),(1675,1933373),(1676,1031427680908943508),(1677,136904567357609),(1678,2695289),(1679,131957436235919),(1680,8043649699386536173714),(1681,2150098842696874529921138170052612),(1682,11806425167262682431505),(1683,762659319474267695125717221380),(1684,71637415128336662732808358),(1685,16712081577),(1686,11363577188362316300317),(1687,544953148775776276),(1688,3506297),(1689,105015844151468),(1690,1193490186344906756),(1691,972895731106570390),(1692,1657386792662081584),(1693,15369511085),(1694,15369625793),(1696,15168323635),(1697,11806208975238779346969),(1698,3800484194429417340950),(1699,1441187619047702553),(1700,1441187618913443865),(1702,136354542321748),(1703,544965793629282324),(1704,104466155495590),(1705,16174817463),(1706,8892402629995650343087),(1707,5756032705080064180249),(1709,72845344589573134576918664),(1710,1657386792661819409),(1711,999919528296767623),(1712,132506520559773),(1713,131955690438684),(1715,869295345343258793),(1716,1085497268139319472),(1718,7969961829224420925593),(1719,968374537145360519),(1720,1603336999258464292),(1721,1008926177124515936),(1722,1026942767542566966),(1723,954848886466486293),(1724,71939646596761015184359593),(1725,11806425149670160703520),(1726,11363649248705133297709),(1727,66528037576736),(1728,117111814258740),(1729,16711983273),(1730,126459139735730),(1731,544953148775759880),(1732,869295345141883030),(1735,72846082459332233862955144),(1736,1396151622304178201),(1737,65289927183388373549236359),(1738,7047039072364092661780),(1739,3568500366793346693032449944603238202729480198),(1740,66526963810333),(1741,869299193499558033),(1742,981901280825024596),(1743,130856783372460),(1744,11363577191111095369757),(1745,66526963752985),(1746,136353737015324),(1747,10367565622014466637846),(1748,11437373172956055117849),(1749,235852828254240),(1750,123159597285404),(1753,11806353092076257017881),(1754,132506655170726),(1755,1071984270166999175),(1756,1324114369768120326),(1757,968374537145335961),(1758,7261949488229886841417075192430608),(1760,14899880143),(1761,10330559516384411435016),(1762,12544168813478311010341),(1763,1657456062095695889),(1764,3210012722242485723161),(1765,12544240880419607060505),(1767,1477237308465479748),(1768,124259244089522),(1770,1040435979809603753),(1771,999898077618159668),(1773,15503966383),(1775,7969961814378463568008),(1776,1085497268072390852),(1777,2150170653798360943369593620054020),(1778,8376890211578125284721348141170692),(1779,869283249036984348),(1780,126457663250575),(1781,1556575),(1782,13909236883231651323929),(1783,981897982156111924),(1784,8191327264456335212694),(1785,32040297616812779986280454),(1786,10330424396850718212115),(1787,15385039467769401614361),(1788,11806425149670295044141),(1789,193520556679200),(1793,15089819494548301324294),(1794,116011228913830),(1795,981897982155915292),(1797,7674638247921714298889),(1798,8194885795656482901271741005561885),(1799,106115489931424),(1801,1031427681043259561),(1803,1085498366040187053),(1804,12953395360),(1805,7084369465202650300469),(1806,6715425574331791884309),(1807,136904567062580),(1808,108209708004949294739537943),(1811,83567179104280),(1812,1013393484746760213),(1813,596758434118744785913412812832),(1814,6678405983748827086872),(1815,824258248953741447),(1816,3925366735148544090211014647609288722236047389),(1819,100617461874836),(1821,810731502656217112),(1822,9150287705672744869909),(1824,70126220951324678992216199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243c5568b8909c1 0x1f5408c88f6924f 0xef445848f78786 0x33ba47bc8f71253) (w 0x23de47b83c309aa 0x1fca4cbc50114a9 0x8a4127881900f2 0x24d440e45ab8b56)) (q (w 0x1ab435589a9121e 0x22b240cc0d5139a 0x173a4d1c09d005e 0x93c16d89791772) (w 0x155c6f749c18492 0xbc2eb49c38ab2 0x140c2bc49d79092 0x28161c5874893eb))) (q (q (w 0x13d250ac1bf1129 0x12cc09b8a991936 0xff42104a1d89fe 0x1e62232c465145b) (w 0x17ec2cc4a378376 0x9ae068826a8bf7 0x295610d84050b4d 0x13c252bc4ad0989)) (q (w 0x67461f4a5f8a7a 0x11bc20b419d8ac2 0x29be31788a888df 0x1d7a4fac55313e9) (w 0x1d4c1264a8b822e 0x112e2258d38957b 0x2c2256bcc310ac1 0x24546234ae18aa6)))) (q (q (q (w 0x2bae1c18d4695c7 0x381a57dc50109e1 0x1dec0e18b098a66 0x11042a988130a06) (w 0x35ca599c4370876 0x10ec2208b33037e 0x35c5844b33886e 0x1c9c281877b1a5e)) (q (w 0x100c409810d1152 0x11042a98ac315f6 0xf5c21b843b07aa 0x145452f4b099666) (w 0x1c9252fc653191e 0x29246c1875509d6 0x17945b3874d1202 0x51c52f87a30cde))) (q (q (w 0x130459983d707aa 0x10dc21d8b091ae6 0x30244c34a5f8882 0x2eb45c285470e92) (w 0x1bf43a9810d026e 0x14f43cb879509f2 0x319c4548c8f0caa 0xf5c1ea83c90e26)) (q (w 0x2d3452f877a969b 0xaec15e83af069a 0x35cc59983b30e2a 0x110421b843b1612) (w 0x2d363a98b6694bf 0x10ec5848c691ae5 0x1e225b1c441086e 0x14dc30e801b06ae))))) (q (q (q (q (w 0x2d8c5bf87a296f3 0x297c3938b790ef6 0x10ec59983af07a6 0x1dea52fc441086e) (w 0x2c246b9850516ce 0x1d4c22084370876 0x2de652f86630e1e 0x2de45c4c6591151)) (q (w 0x1e3e52f870b0f1e 0xf5409b807509f1 0xe2c3c74a5f87ae 0x2ec6179865096f3) (w 0xf5c1ec8b790e92 0x2ee65a5878e96f3 0x31406e84d30e4d 0x13a433188a91a5e))) (q (q (w 0xf5c1e9810d1772 0x2de65bc87891666 0x1c5452489b5180d 0xe2c3a48b630f46) (w 0x110421b843b16f2 0x26d63c783830c3e 0x319c4548a5f1409 0x10ec5848d731666)) (q (w 0x1e3e3c78441086e 0x1e3e3c789b50ef5 0x2e4418e80671a45 0x1abc37c81530d4a) (w 0x26d615e8a8a8df3 0x32e06580db0d11 0x2692269c4fb09a5 0x35c3c48e0706de)))) (q (q (q (w 0x314269872701ba 0x28160dc84e489a7 0x1e6252fcd830e29 0x2c38e81db163e) (w 0x187c29d83771836 0x2e941f085830982 0x10dc220843b0f1e 0x297c40a4a8b8aba)) (q (w 0x10dc220843b1516 0x2bea52fcb7f0e4e 0x319c64a4a8b8aa6 0xf545458d7314be) (w 0x10dc220843b07ae 0x1e543a9856094bf 0x154c6b9848f0a7a 0x196422084370876))) (q (q (w 0x1e52545ca5f1152 0x1e2257dc1b91b56 0x2d2c18e82e7156a 0x325409b815b0e92) (w 0x10ec3c78ba515f6 0x43427884370882 0xf5c1ea8a8b09f2 0x1c5257dc7970dfa)) (q (w 0x34bc0d68e0719ce 0x1dec086813d09a6 0xf4c57d8d730a06 0x110421d878f174a) (w 0x13e452f88a9086e 0xf5c1ea8a8b09e2 0x2e945e2813c89a7 0x10dc220843b0f1e)))))) (q (q (q (q (q (w 0xf5c1ea8a8b09f2 0x38642ea823295f7 0x2bec09b815b1866 0x2e941ec861f09a6) (w 0x10dc220843b0f1e 0x2a2c27884f914be 0x22a432c83d707aa 0x14f4619423394be)) (q (w 0x35cc00d81c51336 0x187c08f8ab30a6e 0x2c6c3bd8a490eaa 0xbfc38980550e4e) (w 0x8cc5fd83d307ae 0x134e22084370876 0x134c3a482f31071 0x2745fd44d38e2a))) (q (q (w 0x110421b843b0466 0x10e42e28a849073 0x30cc29e8a9a8b8b 0x1d5430f8ab31ae6) (w 0x134c41c87270b8a 0x10dc21d823317f6 0x14ac6b94a5f8882 0x135c08f86129517)) (q (w 0x14f40dc899b0c86 0x123c58c8c330ef6 0x1d5452f83c90c3e 0x134c41c87270b8a) (w 0x10dc21d823317f6 0x10ec2208a8b0882 0x1c5441c8727086e 0x16c411485d489a7)))) (q (q (q (w 0x134c53744d78b72 0x10ec21b823317f6 0x89c12444d38882 0xc1407281fc8b8b) (w 0x17561a782e90606 0x184e07780fd0e5d 0x1cba3aac1331c5d 0x1cba41cc12f0266)) (q (w 0x272a52fc07300f2 0x253c4d48da101c6 0x2e3c6d4800c94df 0x3102006c319000a) (w 0xa82545c57d18de 0x130a150c5a30ece 0x5864a7890102c2 0x1d9e08881591c19))) (q (q (w 0x2a6e03480671bc9 0x11d605584750141 0x266a2f8c5f10b25 0x12145404afb8256) (w 0x274c0a94b098a86 0x13da4e9c0670436 0x2eba599c47908fa 0x1240a94b6380ce)) (q (w 0x15f45e54b7980ce 0x2ee60d98c3e975f 0x9d613d82750f3d 0x9ee033811b17a5) (w 0x16d25e3c3831259 0x2e40c94bcb8afe 0x146c0c04bcf8166 0xfae22483ea8303))))) (q (q (q (q (w 0x9a63ab82690e99 0x2fa613982710615 0x146423884511bdd 0x2ff615a809897df) (w 0x1e22562cac50ce9 0x2842604c1350262 0x36ac3b54a118a7a 0x1804307880d10aa)) (q (w 0x1fac0e28a110ce6 0x213c44f85371b02 0x142c42587cb0872 0x21345bf88490a0e) (w 0x338c3a58c288ed7 0x387c3b58662901b 0x213e55c884a8ed7 0x227e3b58ab90bad))) (q (q (w 0x28464fd8c1b1489 0xd3429e8693075d 0x9841338aef114a 0x123c19187eb1422) (w 0xe0c42685cd10aa 0x74470f88471446 0x1f2c44f884b1082 0x1a4e3b585d718ce)) (q (w 0x160432882e502e1 0x138c4e28d79069a 0x229408b89c309ce 0x387c13082670566) (w 0x212c42081d10706 0x319c3e5883f113e 0x1a4c32f876b0bae 0x284419187ea89cf)))) (q (q (q (w 0x21044268855091e 0x211c5118c670f96 0x212c3b585d71c3e 0x2fc46f7465f913e) (w 0x1a4e29c85271386 0x197c34985ed173d 0x211c1c1883f09ce 0x175c63387cb03a2)) (q (w 0x227c42588410ed6 0x34ac1cf865e89cf 0x1eb2273c82309ce 0x1c7429d8b1f03b6) (w 0x288c619868d087a 0x15744118a491c32 0x1f2c70f884d108e 0x270c504885518ce))) (q (q (w 0x17943b585d7138a 0x139c47f83750cde 0x139e3b585d7109e 0x6b42478945196d) (w 0xec04d87cb10aa 0x213442383a318ce 0x2b2c425853d1c3e 0x139c33b89c3138a)) (q (w 0x352232fc76b0bae 0x123c349c56912ca 0x18441978855107e 0x213e42081bf055e) (w 0x15f42758cc31ae1 0x158c0ba86ff090a 0x1d743a6818916ce 0x1cec39b894f0d7a))))))) (q (q (q (q (q (q (w 0x27ec3f585ed196e 0x198c3e584e9109e 0x387c426884318ce 0x111c29e8675108e) (w 0x19dc4e189c5069a 0x212c32f8841037e 0x1dac2eb84e71596 0x1244528857289cf)) (q (w 0x1bfe5f1866e8cbf 0x139c42b84d513ad 0x19d453583be8ed7 0x227e49283be909f) (w 0x2c32492c4e710ad 0x15aa166c2cd0f22 0x357c20b4965997a 0x12045fe4a0998ba))) (q (q (w 0x1a403386829423 0x12cc27f84f0948b 0x11cc5f7867294a3 0x2f8e0df8c3e94d7) (w 0x149c3f584831771 0x2b7442584511bde 0x72c61f4a6b94d6 0x2fc61ee84c897df)) (q (w 0x24925fec1bf1081 0x34d40364a6b94d6 0x2fbe2478bee981b 0x1f2c2f681c30e89) (w 0x253c3cb86b510a2 0x312a614c7eb0f1a 0xc9427c40eb81d6 0x154c6194c318c9e)))) (q (q (q (w 0x312e1c588949883 0x31ee29c85271bdd 0x183c63fc5590ce5 0x28561c58a14990b) (w 0x270c29c8d990fd5 0x139c42b89d70a7a 0x13e40ad84f09387 0xec5fa8c0489e3)) (q (w 0x30646614c939082 0x122c4a7868d02c2 0x195461f84630f1a 0x324c0e5846397da) (w 0x288c4e18c7b0fd6 0x2b744258d81108e 0x139c42b884d1086 0x32c43f5484d8c3e))) (q (q (w 0x31ee4fb89249387 0x42a649c9d71249 0x4d40b2816d09fe 0x15e2085c00f002a) (w 0x42c4eb4a6b94d6 0x270c0c18073124a 0x77c63d87ac8217 0xe8c08581ab1376)) (q (w 0x26ee20984f48217 0x270e17d81390659 0x2d2263dc53d1bad 0x154c5354b4981fe) (w 0x123c64288549937 0x212c6c081b3187e 0x249429b852b0fd6 0x14a62948dee924b))))) (q (q (q (q (w 0x19da654c2730765 0x9cc3af4cad80ea 0x32f62428c589977 0x338e0638a450e51) (w 0x27fa28fc51f0a51 0x1d5c34a80e313ba 0x27aa294c74d129e 0x277640d80ef041a)) (q (w 0x4fe2bf85bf027d 0x2cc016804f0e4d 0xcfc13f8d3299cb 0x1f5c06a87f69a03) (w 0x1eb2687c8491a07 0x313a5bbc0d516ee 0x190c7104c4f8b3a 0x1d8c48784e109b6))) (q (q (w 0x105423b8c1c9a47 0x43c08a8c96983b 0x43c08a8682992f 0x12f625e86509a67) (w 0x23e24d2c33f1349 0x194405b89a5017a 0x28aa05bc2f30afe 0x9b410685950516)) (q (w 0x2f605b857f045a 0x24be05e82f3125d 0x8342ca828b0629 0xa2c596826c8517) (w 0x2dc05e85b3125e 0x2caa05bc2f30afe 0xa2a05ec211025a 0xbcc2bf820d025a)))) (q (q (q (w 0x15fc1188e40925f 0x1fcc38a49a585e6 0x15fc05e80b7134a 0x17c400b40bd85e6) (w 0x105432884b507da 0x183405e857f05e6 0x165c53b83d2882b 0x8446298714896b)) (q (w 0x10542da8231096a 0x105605e857f016e 0x8c41ea82110969 0x2dc2bf85b30b62) (w 0x134c39645f1817a 0x1cb625a82110c1b 0x83414584cd0b2d 0x17419889b70ca2))) (q (q (w 0x15fc39682310b6a 0x105405e80b705e6 0x81c37440bd8be2 0xa2e2bf80b7096a) (w 0xc5220ac4131101 0xf4c01c8be506d2 0x12d43748596896b 0x314c116892f04da)) (q (w 0xa2c05b82f30b6a 0xa2e2bf80bd082a 0x165c1f78a210025 0x2dc17983d50422) (w 0xa2c206857f082a 0x16fc41d40b7817a 0x17ea05ec0b70b76 0xa2e108801307de)))))) (q (q (q (q (q (w 0x288414589c30465 0x2dc2d782f30afe 0x2f605e840d0826 0x8ce05b85bf1059) (w 0x20f21f7c04b105d 0x16fc1f785bf0b7a 0x2f611980bd016e 0x2dc2df85bd0105)) (q (w 0x2dc2df882f017a 0xbcc2bf80bd1ba2 0xbcc2bf8dd08107 0x8341bd8314817b) (w 0x16fc017882e8467 0x16f441e80bd016e 0x2ca205ec0b70b7e 0xbcc5c9860d0266))) (q (q (w 0x18321f7c0b70b76 0xfba079c0f30206 0x8b41cb410393ba 0x16e430c8178845b) (w 0x1834108828b045a 0xbcc2bf8a210276 0x5e604180b70b76 0x8463ea809d0fad)) (q (w 0x2dc2df8179096d 0x4e425b4179817a 0x2f405b85bf02f2 0x1942081c10302f3) (w 0x16fc05e84b70976 0x8b62bf82f3016e 0xcc2106c20d1299 0x183411885b90ce2)))) (q (q (q (w 0x12dc51085590516 0x16fc04180bd02f2 0x15fc17980b70b76 0x4241194231845a) (w 0x201c29989b70516 0x8c427b85151596 0x40c25b8a21045a 0x16fc04180bd02f2)) (q (w 0x15fc17980b70b7a 0x2de0dd87b88107 0x164a05ec9b71aa1 0x12c424410387da) (w 0x231a0bcc84710ae 0x8c645c822d813a 0x8ce1f08c0b0cb9 0x2bfa1cbc2f9134d))) (q (q (w 0x11453a43ed81ea 0x243c3cb86fd008e 0xd643af43ef8f16 0x12660f28498896b) (w 0x133659e8a311271 0xc84352804d0019 0x1bf408f8ded1246 0xc7a006c7970d6a)) (q (w 0x2d3a2c9c31d1b72 0x1b2433e80cb095a 0x16be03380690d86 0x34122ddc4bb0f11) (w 0x14ac44c45f18a56 0x186609b88388bf7 0x27d21f6c10107d9 0x15646e046e983c6))))) (q (q (q (q (w 0x1d7e0998d928e5b 0x5821fdc3fb1611 0xe243ac416187c2 0x1fce2a2880c8eb3) (w 0x274a0e7c1cf0cbd 0x6bc040465f8236 0x6be1e7855e8103 0x18321e7c1cb1c61)) (q (w 0x35b43a4455f8026 0x22ba406c3d507ae 0x220645e8839813a 0x5540a9811b1c05) (w 0x1a2c7018df49133 0x226644c806900ce 0x248e43a809d10ed 0xcce19a83330639))) (q (q (w 0x1bb219ac0fd062d 0xbc458492f8aa6 0x291436c494d813a 0x6f42a28956934b) (w 0xa7c2d34957892a 0xfac21249a7852e 0xb9c35343eb884e 0x1a9e5278b1e884b)) (q (w 0x2c1a4e9c2e71279 0x4cc1a08af3046a 0x1bf43b18912846b 0x2b121a0c7970f16) (w 0x10c1f749138732 0x2504678829c87df 0x12ac256895a93bb 0x2cd24fac4c9098a)))) (q (q (q (w 0x28c628181310976 0x56c1e2823f0469 0x2c1c1cc86630cc2 0xdd43f8415b9332) (w 0x8fe7018c38846b 0xe4c1b1897912c1 0x12540de856a8727 0x195434b878a8fe3)) (q (w 0x241421346978802 0x1ddc3bc86d7148a 0x344c4eb46078c0e 0xc723bbc4e710ae) (w 0x1de648a890f14f2 0x4f2482c0cb0db9 0x25645504a4f8022 0xff44f049598a8a))) (q (q (w 0x12bc4b149e1890a 0x46464c44af8a7e 0x29d6165884092c7 0x16aa53bc13713ad) (w 0x13e22d5c5bf0406 0x104c53cc4d70ce2 0x16ac10087891926 0xa941244aa189ce)) (q (w 0x29e4209878900f2 0x2d6c55085ab09ce 0x2724196864d05f6 0x275c4fe8229065e) (w 0x2582152c4e710ae 0x29e4209878900ee 0xadc15f87ad1926 0x19543cb87110766)))))))) (q (q (q (q (q (q (q (w 0xbec32689c913fa 0x6dc42a832f0706 0x310c42082a50f96 0xcb45ad84e710ae) (w 0x4fe4fe813f0452 0xa0403e8031041d 0x16ac12589d905a2 0x16fc02e8bc10406)) (q (w 0x732018c22918a6 0x210402ec65517a2 0x1f62738857059e 0x185428f8c871095) (w 0x288c1fc884709ae 0x1c8c3a98429084e 0x34c442a849309ce 0x139c42b813f0062))) (q (q (w 0x1744208b710c9a 0x1eb403e824b0b86 0x18c03c80770f96 0x43411484e710ae) (w 0x29dc3e54031827e 0x92416887ad00fa 0x215c09f810d0452 0x6dc5e9405d89ce)) (q (w 0x1f617d8b071082 0xc45ae87890f96 0x8a402e8063009e 0x139c42b813f021a) (w 0x13c03e87888063 0x434273885700c6 0x1e3a02ecb5d0f96 0x1f664989c30276)))) (q (q (q (w 0xbec3c4813b1925 0x215403e884116e2 0xc4100805d16b2 0x19ea018c13f0452) (w 0x9b44e3861709de 0x26dc6ea864d05f2 0xc609f82290062 0x1a42d7864318bd)) (q (w 0x9b202ec155169e 0xc4411407d8d1e 0x157430f835c8063 0x17b45f88c28827f) (w 0x253c56e853308be 0x45470141cd8f1a 0x1ca4522815502a6 0x15a2107cb970866))) (q (q (w 0x2fb442b42a5890a 0xd7642581bf09ce 0x2224586451f827e 0x321433b884d0706) (w 0x212c0df851f0a7a 0x275c2738857027e 0x310228fc4e710ae 0xc41e8877708f2)) (q (w 0x1d4c50688548063 0xc442581bf0f2a 0x147c26081790caa 0x83a018c4e710ae) (w 0x5e65c28dfb197a 0x6dc0bc81cd1095 0x1ad43a980310f96 0x214432a87970f2a))))) (q (q (q (q (w 0xc627388571086 0x275a0e6c1d318d5 0x139c42b8847124a 0xa542d340318062) (w 0x269c4ba820f8522 0x147e32e878b0ec6 0x20722d3c11909c1 0x21022d5c65515fa)) (q (w 0x5e22d7c0310f36 0x31ec5f641798372 0x139c42b80310632 0x29d22d7c5af0356) (w 0xc62d7884b0062 0x16be6738b051225 0x208c65889730fd5 0x212c32a87950ea6))) (q (q (w 0xd7442084e710ae 0x210c428817886bb 0x1e5c35a88470f96 0x249432c87950ea6) (w 0x215c425876b1092 0xd761ae868f89ce 0x321442685c91911 0x19643b588491046)) (q (w 0x1dde27388571096 0x1e263478cb11045 0x139c42b8d7f1095 0xe2c692481d90aa) (w 0x2542dd84f8909b 0x30241ae853d08f6 0x256347876b1092 0x1e2442087771039)))) (q (q (q (w 0xa3459345bb8fd6 0x37bc6f4885a851b 0x315c22d876b1092 0x16ec0c18095051a) (w 0x1ec16e80ab151e 0x59204ac68f1046 0x1ec05580950066 0xce41182dd0d1e)) (q (w 0xcc0ef87771081 0x27dc3d640338d1e 0x212c27388570066 0xcc2418c3e8067) (w 0xce42584e710ae 0x302403c82011401 0xb6c60282610066 0xc43bb88410216))) (q (q (w 0x14f43b588491046 0x2152019c68f06ba 0x215c42580331afe 0x2ff4425403389ce) (w 0xcc0d58e190066 0xfe460840339046 0x42e09f8032812b 0xcc28485030bad)) (q (w 0x215c1e889d6827f 0x1721aec03309ce 0x1ad45bb45bb8386 0x7943cb8d2f0fd6) (w 0x196c08b81ab03ba 0x215c01984fb1936 0x175e018883f09ce 0x27d4347c11b15ed)))))) (q (q (q (q (q (w 0x1e5c3c686b5129e 0x1ac0da8bd28ed7 0xe2c0dd8a26836b 0x30ca3c4c7ad0eef) (w 0x192442347ad887a 0x1fc3e585d7035a 0x139c42b80331926 0x12d444a45d78fd6)) (q (w 0x20fc42188510386 0x12d627388570062 0x4fc53581e10f11 0x175c42084b50f96) (w 0x2154018883f0fd6 0x42c27388570aa6 0xcc6498acb0706 0x1f2a085c0330a66))) (q (q (w 0x2b7209fc503022e 0xd76019835d08f2 0x4341ae813f09ed 0x20fc64985530216) (w 0x37a2018c0330062 0xbdc576403388f6 0xb345698c208217 0x20ba09fc2db06e2)) (q (w 0x340431e42cd9c32 0x155430784970cf2 0x2c34290852f17f6 0x28d4018435d8bde) (w 0x12d61b8803088f7 0x20ba273c52b1155 0xc122ebc03110d6 0x38c173835712ce)))) (q (q (q (w 0x14842978bfa8c93 0x3ac09086888f13 0x1b2434382ed063a 0x9c401481fb0d86) (w 0x24043b185890b0e 0x1e5c3c6878b0dfa 0x15545fd45878afa 0x104c4e3454f8a9e)) (q (w 0x34f43c1884e8d0f 0x1fae01788388f97 0x2d9a40ec1d10f3d 0x2e62411c1d11406) (w 0x2ba431548398ab2 0xe442f1483f8842 0x210604e88b68bc7 0x1eb2421c09d1189))) (q (q (w 0x14a42b147ad8aae 0x8de1558236908f 0x97a155c02f1081 0xc7c18e8333052e) (w 0x112408d8de284bf 0x55425684ab0046 0x2db42b2814f0ad6 0x1ad40e280d7098a)) (q (w 0x1d4c3c6894f0f2e 0xd2a420c6590f2a 0x2fb2424c26d11fe 0x2dec18b484b8a7a) (w 0x1832428c3710cde 0x317a42ac13b0272 0x227c34248578d92 0x222658580308d0b))))) (q (q (q (q (w 0x1fd244fc0dd143d 0x22c2489c7f7013a 0xc2492c8bf013a 0x12c4564961981e) (w 0x253445f49679176 0x269e4d188ba929b 0x24224ebc7eb1179 0x12f400c4909869e)) (q (w 0x276623984a2897b 0x22ea4fbc5011061 0x141c41849fd813a 0x283e50784e09403) (w 0x288e70e8a25098d 0x2092513c61518fd 0x2ae425b4a6b9492 0x20ba53bca4914eb))) (q (q (w 0x330453b80351572 0x292441d4a779492 0x149c51380ac94f3 0x1fa2222c445138a) (w 0xf8424784450646 0xc8e4198b7f105a 0x33041918c670f91 0xc8e53c8a6b1492)) (q (w 0x343a222c3990469 0x2c4a535c8ab0a6e 0xd44174a7982c2 0x29246608323096e) (w 0x6060c081928647 0x292453b83231061 0xc8e47b88aa8327 0x64a47bc5271b39)))) (q (q (q (w 0x1d4c0bc41939582 0xbdc07a831494ef 0x2a8617f8438951f 0x2b1601881051855) (w 0x2542569c11f1399 0x5c24a8c48f1366 0x11c6064add8716 0x279c4dc84ad003e)) (q (w 0x1a72574caa5147a 0x2b5c18087570e22 0x1a761f08a790ac2 0x22b2332c0110cc9) (w 0x16f401a49fd93fa 0x643c786348b7b 0x14bc2958013002e 0x2b5e5ba80308f1f))) (q (q (w 0xdb655b836d155d 0xc2557c10d1a6d 0xa441d643118622 0x2bce28584b695db) (w 0x26e257bc3e11059 0x14dc3fb4afd8396 0x198c2828af295ff 0x2bce52487c91492)) (q (w 0x157a582c01307ad 0x110c291855f802e 0x642af44438a62 0x14c608b8bd48a47) (w 0x157e52489f70cc5 0x2744fbca49105d 0x21da2afc3bd0abe 0x157a584c8790a02))))))) (q (q (q (q (q (q (w 0x157e52486631402 0x1c243568c3d1b2d 0x28060e18319000a 0x31411a81b91b29) (w 0x64c1b8885115de 0xc4560855f15e6 0x330433184fd105a 0x198211aca49105e)) (q (w 0x8d426a85110b7a 0x15743318af3028e 0x144211aca490abe 0x2bcc0a384d50a6e) (w 0x16f62af855d0cc6 0xdf429389c50159 0x16f4018882f144e 0x5c58245bd9492))) (q (q (w 0x16da25ec4bd1583 0x170457981930c16 0x141e7883a8b6f 0x1c3c41b88270632) (w 0xf3e35a87570d66 0x54c1e7896b0b6d 0x167448a8007148a 0x157c52c8319000a)) (q (w 0x8d40c98af3023e 0x1e36885bd0fd2 0x2b4c0a980c71489 0x1439480070d56) (w 0x47c2af8a590632 0x8d4413819315e6 0x1e2de87e9106e 0x308a1e7c53f19b1)))) (q (q (q (w 0x107462f883313da 0x164c322864719ba 0x19c33e82eb0d86 0x2b4c0a986a5018e) (w 0x1bf435a8901121e 0x37ec3ab874d0e96 0x1fa41fd83cf000e 0x142ce811f104e)) (q (w 0x16f452c81930632 0x2bcc0a38511046a 0x20bc2af855d0cc6 0x253c3a68cd2800f) (w 0x29643d08833196e 0x16f43f48af3046a 0x1c27e882d0abe 0xf6c21845b78cc6))) (q (q (w 0x1dfc66b84c91066 0x28343a68751129e 0x29642db883b091e 0x1fa406b855f046a) (w 0x13f44168af30b7a 0x1e5248663000e 0x8d64e285190a45 0x112a218c2911be5)) (q (w 0x27da2afc2910536 0x51c00382ff06ca 0x14e4291436595e6 0xd3c6f945b78a4e) (w 0x170641089e48b7b 0xd942808a491061 0x3740c681928da3 0xf84368800715e6))))) (q (q (q (q (w 0x1fa408b8cfc831b 0x1cec35a81931492 0x1c57980dd19ae 0x1d9450585b68f43) (w 0x6341b28a270f42 0x1bc439c8cd6831b 0x20cc16e88a08f43 0x15cc5b387bb11b6)) (q (w 0x21ec37886b30ea6 0xd344a9866d1216 0x7146ca457381ba 0x149c2ab87fb0cee) (w 0x6342b989c5102a 0x64c00380dd0da2 0xd945138cc115e6 0x198c1b284fd077a))) (q (q (w 0x6361a7893c800f 0x64e29285350a45 0x18840a94365944e 0x15ce0028178877b) (w 0x23c2368c217185d 0x3d442e48158e12 0x22860e18d5690bb 0xc24b5c1b7104d)) (q (w 0xdb4018436f86de 0x27b64a784c886db 0x2f6c01849f781ba 0x2bce39684429493) (w 0x241a53acab314e9 0x13f441784010e82 0x20c4416850b0f92 0x1d06003883514ea)))) (q (q (q (w 0x20bc24785451941 0x20b428587c909fa 0xeac41d8a751062 0x2743a0c7410e9e) (w 0xc442387e8960b 0xd341b883770a7a 0x17440dc87cb119e 0x123c00387410cc2)) (q (w 0xeac41d8a751062 0x2c1441785050f92 0x1d0615b8d3886e3 0x1f461f481f90fa1) (w 0x19ca1b8c3710cc5 0x1564486884788f2 0x2c162598c23121b 0xdc441e802f105e))) (q (q (w 0x197457b8c0a9617 0x11644a488cf1066 0x20b42ae8bdb0bca 0x24b2589c371107a) (w 0x27fc1c184a7174e 0x14f437e894f0cee 0x19645f687970f1a 0x20bc58980310366)) (q (w 0x20f4585882d013a 0x20f2589c18306e2 0x3662593c3710cb2 0x2ca61b8883d0a7a) (w 0x38c69d8cd71065 0x1eac0ef8a350062 0x1e344a7856b0922 0x157428a87950ea6)))))) (q (q (q (q (q (w 0x35fc41d8c050982 0x2ca41b8883d0366 0x28d61b8883d0cb2 0xdc441e85db105d) (w 0x2e1439445db946a 0x53c0a980c7148a 0x7146fd8117197a 0x1d4c2ed84ff0f92)) (q (w 0x2c9c3cb87950d6a 0x20a45898a35105a 0x161c31445db906e 0x1e4c3b1877f02ba) (w 0x196c2be86010f16 0x20ec1c188330ce6 0x24c469e8559106a 0x14e40568a27190a))) (q (q (w 0xbfc5ed85270bca 0xdc441e88371052 0x29f22c3c537096e 0x1eac3e481d505aa) (w 0x1fc405a848108e6 0x20ec1c188ff0ce6 0x2b464289310ab2 0xc425b85390a4e)) (q (w 0x1d4c3cb86fd0b0e 0x20f429b86590f2a 0xff423642d586e2 0x76c16f808c87fb) (w 0x6740cd892c811b 0x176c16a87e888db 0x12de499882485ab 0x161e41281ab0f35)))) (q (q (q (w 0x5e44168cab1845 0x20ec16f8d9b0f92 0x342c3d58587191e 0x12dc1cc88371052) (w 0x1e543a987970d6a 0xdc441e88250cba 0x12de17d899885bf 0xb7a2c3cb690061)) (q (w 0x187c2d742d585aa 0xb7e16a883103ba 0x45c0da8ab70f55 0x20bc56885030f92) (w 0x20b4221809d16d6 0x77430f85790a5a 0xb7c41282d51062 0x110a16fc371107a))) (q (q (w 0x20c430f82df0aaa 0x14b441842df85aa 0x2bcc417444385aa 0xb7c221882d013a) (w 0xb7e16a88310c3e 0x110e16a8acb1061 0x20f422185dd105d 0xb5435d444386e2)) (q (w 0x1f243f38d0c8a5b 0x20b404e882f0dd2 0xe0c1cc88250a5a 0x1fa416a88310886) (w 0x1484056444385be 0x20bc22184510e5a 0x15e616a8831013a 0xf122d7cbc51049))))) (q (q (q (q (w 0x19e4300862b056e 0x1dfc22185710906 0xdc441e86550f26 0x115a2b8c2d51062) (w 0xc842088b8f04f6 0x46441281ad0d4a 0x1dfc2b883830732 0x1e4c37e86b5121e)) (q (w 0x1f2432a87970f16 0x20a427d893f105e 0xb544188371107a 0x110c24182df0fd2) (w 0x20b45858579105a 0x2c2c41642df8af2 0x4640da44118af2 0x20b420884fb105e))) (q (q (w 0x7943e487ab0af2 0xdc441e82df03c6 0x6d216fc2d51062 0x154c2d78411822e) (w 0x20f4416809d105e 0xb54418852d06e2 0x274566882e8887 0xb54418852d105a)) (q (w 0x86410d89048ae3 0x20cc6da88348af3 0x131450d8579042e 0x2ed4190864705da) (w 0x1bf44a783c50706 0x45c32d87970f1a 0x1eac0f28571104a 0x9bc41b88290886)))) (q (q (q (w 0x20bc2a98c0505ae 0xdc441e882d013a 0x20c429682df1076 0x11bc62e42d785aa) (w 0x127405689931abe 0x140c0f186e915ce 0x20bc2a982d70f92 0x20c4296882d013a)) (q (w 0xb5616f883b05aa 0xc216bc4011a45 0x355433a4105820a 0x385c62d42df8c22) (w 0x1d340bc44438cea 0x150c152446f8d5a 0x3e607c8030854b 0x14b621e85571411))) (q (q (w 0x1c1a17bc2f70061 0xbc45945718ef2 0x16be40385f08af3 0x22da2edc4d5134e) (w 0x21ac61281ab1afe 0x12c2ee85db005e 0x1ed42a28d0a8c57 0x18ac21c8e1903be)) (q (w 0x176c3ca8753005e 0x10e602586550bba 0x176e0e180d50f09 0xc2315c72d0dd1) (w 0x7fc018437986f2 0xbf617f82fc83ff 0xc2187c30f0061 0x23e401843138626))))))))) (q (q (q (q (q (q (q (q (w 0xd861b080308cf3 0xc2080c1010061 0xc5c0184315862a 0x1ba647d8030862f) (w 0xc2077c0ef0061 0x3f401840f581ea 0x41e083803081fb 0xc2102c2050061)) (q (w 0xbfc1c042f385e6 0xbd617a80308703 0xc21b4c3690061 0xbfc10a4207840e) (w 0xc361868030842b 0xc21bec37d0061 0x28ac018437b86f6 0xd9e1b380308e5b))) (q (q (w 0xc247cc9eb0061 0x2d0401848fb956a 0x187630e8030920b 0xc2499cabb0061) (w 0x2d0c018493f93d2 0x206e40d80309333 0xc24f4cb310061 0x2c8401849eb963a)) (q (w 0x28ae5aa80309413 0xc251acbdd0061 0x2fdc0184a7d97fe 0xe961d28030956b) (w 0xc255dcbc30061 0x34640184acd996a 0x2b9e679803095a3 0xc2061c0c30061)))) (q (q (q (w 0x358401841ed83da 0x15362a6803095e7 0xc23d8c7b10061 0x31cc01840f181e2) (w 0xd261a480309617 0x2bd2476c8ed0061 0x328c0184af585fe 0x17b617f85ec9627)) (q (w 0x145a58ece2d0061 0x384c018451785fe 0x21ae43580309643 0xc258bcb170061) (w 0x267c01849919322 0x2c9e6128030933f 0xc255fcabf0061 0x32040184a6594ca))) (q (q (w 0x214e42980309653 0xc247ac8f50061 0x262c0184125824a 0xede1db80309317) (w 0xc2595c2ff18b5 0xbfc694495f92be 0x2cc617f8e3a965b 0xc24e0c9c10061)) (q (w 0x2c6c018425984b2 0x1d563aa80309637 0xc24c6c98d0061 0x38dc0184b359762) (w 0xa2e1458030967b 0xc21f6c3ed0061 0xbc401840f381e6 0x836106803085e3))))) (q (q (q (q (w 0xc2041c0830061 0xbfc5354335866a 0x184e309803094d7 0xc2511c2ff1445) (w 0x4fc0184a8f951e 0x42e0858030827f 0xc2428c8510061 0x217401840bf817e)) (q (w 0xbfe17f84428063 0xfa61f489cb0e09 0x8426386471499 0x353c43044438046) (w 0x18640b24705918e 0x24a649488b890bb 0x1c124e5c2e71a59 0x1962382c1ad01ae))) (q (q (w 0x2ce23b5c0d70ed6 0x23041f083dd0db6 0x12ac26480291116 0x287c4e58277098a) (w 0x244c22f85d701c6 0x1e5c34a85330f12 0x205c32c878d129e 0x244a13bc2cb1156)) (q (w 0x78c0ee82110e0a 0x22ac32982cb04ee 0x113606b844c84ef 0xd341bb8d030609) (w 0x1c164d78cb68baf 0x26be33785e509d6 0x51c4d787a10bad 0x24c43c445d785ce)))) (q (q (q (w 0x1fdc2eb88bd0f06 0x37400388bf0a66 0x22ea2ebcab31156 0x27445f47a18596) (w 0x193c1884a1f9252 0x2d0617a86509673 0x1e8a0bec51b02f9 0x1dea28dc51908a2)) (q (w 0x10e44554b43901a 0xc425aac9291162 0x4ac64c4b59896a 0x2d762ab867296b7) (w 0x85c3008b2d0c71 0x15146a24b2d9992 0x1f841894b698256 0x2db656688c496d7))) (q (q (w 0x132e4d4894f0995 0x6560ca81970639 0x65e173835702e1 0x25f257fc35715fd) (w 0x404078834914be 0x1eda5b8c877105e 0x6ac0ef856b0922 0x2dde29987f696eb)) (q (w 0x31e44634b7b86ae 0xec61c583b0971f 0x231a5c9c1bf0ad5 0x944f24b999a56) (w 0x335c64e8821080a 0x15f45528a3d02c2 0x1d8c33085cb117a 0x1d343a5894f1202)))))) (q (q (q (q (q (w 0x123c46081cb0ad6 0x2bba5d3c007117e 0x214c1be81ff040e 0x23144638ba70fee) (w 0x2ec65c788bb1732 0x123c346874d1725 0xf844628b8f1176 0xe2c29e869c9783)) (q (w 0x1794337836b114a 0x19842e588bd1782 0x2ec42478ba70fee 0x2e3c45d8b99118a) (w 0xdae463831910ee 0x51c1b58cdb0cc5 0x198c463436b918e 0xf846c188bc8d3b))) (q (q (w 0x38c0e5848f1372 0x2e9c69588c4974f 0xcb45808248974f 0x2174076872f044e) (w 0x2c060ea807b0c32 0xf6c5d8c1bf1371 0x1ec58080f705de 0x22f41f08bb085df)) (q (w 0xa1c33742098412 0x32442e5821506fe 0x89c19682f9058e 0x186442e80ed0e5e) (w 0x1fdc0ea82ef0412 0x51c66d807b174e 0x21dc1b588610d3a 0x23145c788bb091e)))) (q (q (q (w 0x1702104c8c71732 0x28f450d89e1080a 0x172c45e821587c2 0x1d344a789010cc2) (w 0x82407281bf0ad6 0x1a740a38cdb1182 0x2e3c45d848f10ee 0x1c45f8b99118a)) (q (w 0xdfc6634209918e 0x327c2f286010cde 0x231415f81d316a6 0x231c1b588611a56) (w 0x8243db849110ee 0x1fda104cb8f1176 0x1a7466d8209174e 0x21dc5c788bb028e))) (q (q (w 0x18644c44209918e 0xb1e17980fd0c26 0xb1c51586191679 0x8261b588610412) (w 0x231c104832502b5 0xbe44bc83be82b7 0x1e40ad83930652 0x34ac40582090c32)) (q (w 0x56e46380070412 0x56c1048d890f21 0x9b44ce8662858f 0xc944bc82490402) (w 0x1e42177c07905f2 0xb1c30c82ef1ace 0x56e463820902b6 0x261a163c75d0b3d))))) (q (q (q (q (w 0x7dc2f3854106a6 0x35c427585630102 0x1d743a68c9d02ba 0x1cdc4a786bd0ec6) (w 0x38c264873b0e62 0x57c3fb87b7133e 0x23040d581d703be 0x123c0ad88611116)) (q (w 0x22fc2be8d2b118a 0x360c45e83e1000e 0x8240a3866319b6 0x38645c788bb118e) (w 0x22aa0adc82f0412 0x340431c415d985a 0xdf458542098cea 0xa6c14f894a85df))) (q (q (w 0x22ec0df81708537 0x5bc0b28509021a 0xd3452f838b05ca 0x2b4407888610626) (w 0x2dc408087b1040e 0xd346254171905e 0x4043d88ad110c2 0x5c40d5815b16e2)) (q (w 0x2b444174171905e 0xc6c26c8974853f 0xc3c43082e50716 0x1bf41038b2100e6) (w 0x184c0ad86590f2e 0xa7c07c87f70362 0x1fda192c34d105e 0x6ac0d8816501f2)))) (q (q (q (w 0xe2c33c886086ff 0x56c1bf88950706 0xdfe0788a5f064a 0x51630988f90289) (w 0xadc1c586910759 0x16c099824910c2 0x3c452f837f028a 0x20bc192815b040e)) (q (w 0x3e41b7829e80b7 0x21dc0ef82cc81e3 0x12545b6414580b6 0x22ec3fb81c90ad6) (w 0x9dc07887950ea6 0x5143db815b02e2 0x56c32a805b10ee 0x3c64c7868480b7))) (q (q (w 0x21da0a2c9e51b95 0x40a0b8c8c50756 0x269a081cb8b0bde 0x45c43041c98a56) (w 0x1494081429f8232 0xdfe42a8678864b 0x243c3b18aab09b5 0xe4e2a18603080e)) (q (w 0x19dc1c18b9d04b1 0xbc41e8371104e 0x101c4a88824880f 0xbc41e8371104e) (w 0x1366172832a880f 0x25da26dc0470d15 0x32146114509821a 0x150c634883a8a87))))))) (q (q (q (q (q (q (w 0x14ac41885dd105e 0x20922e0c2d5104e 0x14f42a0858b1532 0x150c41d8c8f0a8e) (w 0x1e5438887531bf6 0x20a441b865d0f2e 0x17043e485dd105e 0x1fa429588310396)) (q (w 0xb5441345438a6e 0x64a2a1c5430b17 0x13f458245c1921a 0x65a2eec543107a) (w 0x20f20cbc38b0256 0x101a309c5430cc6 0x1f245b387570e22 0x183c41d86130a16))) (q (q (w 0xdc441386731846 0x14ac41885dd105e 0x1fa2203c543107a 0x1aea203c4070a6e) (w 0xdc44b581191336 0x1c41a84070a7a 0x17744178543107a 0x184e2a1883d142e)) (q (w 0x308c238847d0c6d 0x20ec20385c70bde 0xd42a1883d0c26 0x3232203c5dd105e) (w 0x4d40b2447d8a06 0xe2c496406f80de 0xf7424584208a87 0x184e65488948bbb)))) (q (q (q (w 0x70c17185030f91 0x2b2c1c188950356 0x101c416809d105e 0x20f42978521015a) (w 0x27d230cc7e914ea 0x2092342c1550086 0x1fc16587c90ed6 0x20b404e882f106e)) (q (w 0x253c3424691880e 0x34bc3cb878d0d6a 0x1f243f381c30cb2 0x209c203882d106e) (w 0x1484056845f0d22 0x1fa453a883d0a5e 0x1c5432785868d0b 0x140c28e8a31121a))) (q (q (w 0xd5c342851d8aa2 0x1a444138619069a 0x14bc29080ad08be 0x29d441e809d105e) (w 0x1866203882d0fd2 0x13e2342c03f13e9 0x332a348c4bb0272 0xa40fe84ab07ba)) (q (w 0x37444f84c50992 0x24b21eec78d129e 0x1862024c9f90092 0x1ad453b46198a66) (w 0x1aee3cb87950d3b 0x2f8c41347158cb2 0x2bcc41d848f05aa 0x2d9a3b5c6191062))))) (q (q (q (q (w 0x18043e486271472 0x19bc3398c670bca 0x1564247876b107a 0x2bcc1be80ad1076) (w 0x186441885270a72 0x101c416809d105e 0x28a3b5c2d5104e 0x5541bd806303d2)) (q (w 0x1ad422d8451138a 0x2d9c3d687570a76 0x1c3f481cb0c3e 0x20b43f381cf0f56) (w 0x20c463387c9080e 0x822051c2d5104e 0x2c342f7893f0c22 0x1864051883b0b8e))) (q (q (w 0x101c416809d105e 0xb7c49f40a38ed6 0x123c41d8b0d0bde 0x1e543a9856b0906) (w 0x72c051883d0cb2 0x1864418876b0fd2 0x22051c2d5104e 0x1594384853d1696)) (q (w 0x38c1ab82690996 0x209c203882d0396 0x2e4c41341cf85aa 0x2b920f4c48f05aa) (w 0x1804159862713f6 0x1d443bf86770ce6 0x321441d848f03d2 0x149c29c80ad0ab2)))) (q (q (q (w 0x20c405181cf0fd2 0x20b404e882f0c32 0x9ac4fa40a3880e 0x13242248744815b) (w 0x7a65148314839f 0xc52134c407182d 0xa4c3df4449818a 0x18660e88ceb0f3e)) (q (w 0x11c01284ad0d45 0x286c0b08b670842 0x20c42478b6f19ae 0x2bdc0c1882d0a66) (w 0x253c0518833080e 0x119c0e6806c804b 0x9ac34087290d36 0x253c66b46a381a2))) (q (q (w 0x1d1406e86a28e8b 0x11c2f3894f1832 0xfa2351c48f0842 0x2dbc35183e981ca) (w 0x20dc01285331062 0x1e5c34a8af71052 0x1d4c391878d129e 0x101c416865d0f2a)) (q (w 0xb5441380a31066 0x20cc203882d0466 0x306c4ae40258146 0x123c0e8837d0e8b) (w 0x20cc1b8882715ee 0x1c2e88a8d0f92 0x9441e80a30c3e 0x20c23b5c407105a)))))) (q (q (q (q (q (w 0x17443b587ab8686 0x20f4051861f000e 0x17441a1476b804a 0x20f4051861f000e) (w 0x27dc2374343804a 0x20c433385050f92 0x1c2e8876b0686 0x20dc30f8025107a)) (q (w 0x101c57b882d1052 0xc22012c0a31066 0x9441d8c850a72 0x253c6e28160804b) (w 0x22646fd84328613 0x130c25586d48687 0x9e432e878d129e 0x102e2058c8288df))) (q (q (w 0x1c5c62f80010042 0x12ac21986d70d96 0x320a000c6431ae2 0x18c2230c42908c2) (w 0x96203882d004a 0x12ae4e589a91029 0x1c3d68ccf1865 0x20b454687e68a0b)) (q (w 0x9a44178025080e 0x199e0e58a428c63 0x2bdc2e886310f56 0x20b405188331076) (w 0x20bc01287e9080e 0xdc4413800704d2 0x20b463387e68ba3 0x9a44178025080e)))) (q (q (q (w 0x9e45c286d48c63 0x1d743a684eb1ae2 0x26e439b894f0916 0x72c4f0863119ae) (w 0x20a457b8a751062 0x943f48407105a 0x20d42be8371104e 0x187c0518833000e)) (q (w 0x14bc25e42798ba2 0x22942c08b411442 0xf4453e8b130c16 0x209c537855307ee) (w 0x20bc01287e905aa 0x28c4198af704d2 0x101c416865d0f1a 0x16ea16ac279107a))) (q (q (w 0x2bdc231437181ae 0x20f405188331052 0x72c203882d04f2 0xb5441880250fd2) (w 0x1fa216ac58b0c3e 0x9e441e802517de 0x1e3a231c2d51076 0x1484159893f0a3a)) (q (w 0x1f2441d83d11596 0x253c57b8a6f06e2 0x1e3448087970d6a 0xb5413c883d0cba) (w 0x28c41980250fd2 0x20c44148407105a 0x96134882f08c6 0x162a051c5210f1d))))) (q (q (q (q (w 0x117c2914025804a 0x9a6297852113ea 0x1e5c0d686fd04bd 0x196c4bf8d4f1056) (w 0x9da13cc2e7022e 0x2e3c16ac4c1013a 0xb140124407813a 0x118e65c88c6858b)) (q (w 0x335a25ec5ad0049 0x1f5469e87db1c52 0x1e344a7852b097a 0xf842f684c88a3b) (w 0x147628e865a8b17 0x14ac1088ab90fc9 0x346c01245ad8a3a 0x1fc63c82308b77))) (q (q (w 0x1476295851d0b5a 0x8c42d6cd830049 0x220455c88dc8ba3 0x1bda318c52b1a7a) (w 0x2ed41f080dd13da 0x22e42a886770706 0x147429582e70462 0x2ae42eb46318c62)) (q (w 0x155433b45d7813a 0x244c28e8dc90706 0x175c55c85331156 0x155628e86310a56) (w 0xe8c13c85331aed 0x14ac45985550a3a 0x1e341f083088baf 0x353c0d68c348c63)))) (q (q (q (w 0x15742eb80dd04f2 0x14762aa851d0746 0x17c22aacb990049 0x15562aa851d013a) (w 0x922ebc51d11f9 0x15562aa85d7132e 0x235a2ebc52112d1 0x82c13c41f183e2)) (q (w 0x3742aa851d0746 0x82c2908c948417 0x147429785d70a3a 0x148a105c52b097a) (w 0x82c28e852f0a42 0x337c49386aa8417 0x24cc080897a84f3 0x101c4768b170782))) (q (q (w 0x101e25a807f03c6 0x3144cf44bd8416 0x1476200849315aa 0x188428e8b27116d) (w 0x21ac0d581e50f6a 0x22ac5aa811f004a 0x147625e87d50416 0x21ac0d581e50779)) (q (w 0x12f45ef87d5004a 0x82c28e8ab91172 0x14764358024877b 0x12f43ea81170779) (w 0x45c35343bd8a56 0x1f0c13e8e3d07c2 0x155646e87e511de 0x15be105856f0a39)))))))) (q (q (q (q (q (q (q (w 0x4c00c813d16ad 0xbdc5ac413d802e 0x175c05984f28baf 0x2ce2b7820b0976) (w 0x10ec20787e10621 0x82c25a80b30212 0x4f429983bd0982 0x12f4290852f0ade)) (q (w 0x81418b40b38632 0x222411b89c08213 0x17bc2e9898f040a 0x103409f863f0c7a) (w 0x3c33284f71666 0x15bc09e84970166 0x2ae425e84b50632 0x2ce29785210416))) (q (q (w 0xc3c56a83f90fc1 0x155408b8493040e 0x23bc3e1827d1c7a 0x6d43d3413d8fca) (w 0xae46a780d7022e 0x9443581ab027a 0x2cc29185510932 0x12d429085330a5e)) (q (w 0x12f41de820b1572 0x82c2bb886a8167 0x1742059c0250166 0x2cc1de84c105aa) (w 0x4f44d78880827b 0x1c45f85331226 0x2cc10882d50462 0x12f41de84c1013a)))) (q (q (q (w 0x2dda059c20b096a 0x4f655988ab135e 0x1aac45b8d971899 0x1de410c8d2b0e0e) (w 0x27420088111166 0x45c18c8005027a 0x2cc55989230716 0x4fc204813c827f)) (q (w 0x2acc0038653143e 0x4fe63c8210827b 0x4f65598881027a 0xc5c17b82050c5d) (w 0x6d604e81ed0622 0x1d641ac83511be5 0x2d1c0d88cc51646 0x22cc0da803f0256))) (q (q (w 0x1bf448780bf1156 0x244c3cb878d0f16 0x8c410885330cb6 0x2cc09e89231102) (w 0x14cc48941b58a56 0x22ac1f083710417 0x253c3cb86b5000a 0x248c32d878d1202)) (q (w 0x352216ac3190166 0x2b4c13d8759159e 0x15e408f8c4d0386 0x1c4435a82d5013a) (w 0x2204118865b0f2e 0x4f40da852b1246 0x4f60598319000a 0xbc2d48b471225))))) (q (q (q (q (w 0x2741be834d0166 0xb566958230836b 0x23ba1b8c4df0421 0x2392249c8b71566) (w 0x14d444b8ddb198a 0x2acc49f890f122a 0xd346a4870705aa 0x244a16ac09d0926)) (q (w 0x126640284939566 0x23940d7853d1bb5 0x243c35781990d4a 0x47c383870b122a) (w 0x28044808d4911d6 0x47c55988eb11ba 0x35220ccc28f0386 0x24a4200838b0ae2))) (q (q (w 0x27416a893f0332 0x6d424c8371023e 0x66609e837d069a 0x21d416acab31109) (w 0x2cc04e81b50332 0x191c5714199827a 0x1402e8b4f0d56 0x35c1f081c30632)) (q (w 0x1a40ac885680bb 0x273434781550222 0x1402e873b0d6a 0x22fc2be81c30632) (w 0x1c1406b83e1000e 0x2cc43b8ab31156 0x6d6088815880bb 0x1f5c02e8b47118d)))) (q (q (q (w 0x66443b88bd0fee 0x4f41be834d0166 0x1fdc5a3836a80bb 0x1741be834d10ee) (w 0x24a202ec13d0166 0x24544878cc50a56 0x4f41a688f10e0e 0x4f454a805d013a)) (q (w 0x244c01784988333 0x21d42d482d486e3 0x17404e83710332 0x176059813d06fa) (w 0x240a09ec2d51245 0x24743eb4199823e 0xb56059836b1156 0x27408f88191899))) (q (q (w 0x1c50f82d5027e 0x2cc09e852b0462 0x18c46fb413d80ba 0x364445a413f8f1a) (w 0x196c3cb86fd0166 0xdae1f084e685ab 0x335c3fb85371155 0x3a44a143718dc2)) (q (w 0x1a6c44a83ad0376 0x1dd436c8681070a 0x22ac636826b01a2 0x7e41b883010a56) (w 0xb541b585a10b3e 0x142be8c4901d6 0x253c37e87110632 0x1e2c3b1878d1202)))))) (q (q (q (q (q (w 0x1a546be87950e46 0x174173865b0f2e 0x23044eb80b3116a 0x13464140e9827a) (w 0xe24576404d808a 0xc64002804d19f2 0xfa40688a910612 0x1e344a786fd0e22)) (q (w 0x1a541b587950e46 0x2cc45a865b0f2e 0x2dec18240eb89ce 0x196c3cb869501d6) (w 0x2cc45a805d05ce 0x1f4c074813d13ae 0x196c45a87970dfa 0x2cc02e82e7027a))) (q (q (w 0x2532074c02500bb 0x2742d740eb998a 0x1bf43c5890f01d6 0x2742d4865d0f2e) (w 0x6c40cb40eb8166 0xb562388dc0827b 0x26dc30d8615180d 0x81401a4309998e)) (q (w 0x2014463813d066a 0x4f418b43358462 0x100411788e486d7 0x263432688a9141e) (w 0xdac1098311024a 0x1514095813d0202 0x14dc40281cb066a 0x19b464288c70462)))) (q (q (q (w 0x300446985f70bde 0x16041a28a20824b 0x252433b8c15114a 0x300c68887a30462) (w 0x17bc22c8c01024a 0x1cda092c3190746 0x84e66b83e1058e 0x9403b80711151)) (q (w 0xb1e3698c50845f 0xcd617989910651 0x921a2c7b10049 0x34ac01242038406) (w 0xdc62e4802486d7 0x27aa1c2cb210049 0x8a40124499869a 0x12f62a98c148453))) (q (q (w 0x10a4210801f09b5 0x136e0d5856a8843 0x19f2198c4ed0661 0x164a088c1110236) (w 0x4445398dc3008a 0x11659d86c30d9a 0x112088ca971005 0x1e5c37e86b50d2a)) (q (w 0x92022c2e70cb2 0x2743db411b80f6 0x191c53144df8f6a 0x10d421e853a89db) (w 0x2cc1658860887b 0x156c29285108aa3 0x194c0ad85510cc6 0xe062db83808aab))))) (q (q (q (q (w 0x98413382350aaa 0xe0c60389310cee 0x8d22adc36b000e 0x19dc13082670702) (w 0xdac0038c071262 0x5743fb43818746 0x2d9c45d85330a56 0x1bdc37d89a90ea6)) (q (w 0x2314430829f125a 0x56c3eb855b06d6 0xac3db415d8ca6 0xf8413f871d163e) (w 0x22ac1ab89af1bee 0x14cc55985770fee 0x56c3eb88c5117e 0x360c45e89b70ca6))) (q (q (w 0xe040ae80250cc6 0x10d433984731a3e 0xae003836b1866 0x33bc5b38aff1405) (w 0x194c0ad87d71176 0x5742b6802a82bb 0x56c3eb81b70cc6 0x156c1b588c50ca6)) (q (w 0x218408b891a8057 0x6ac2ad87d71956 0x14442608a6b1c32 0x56c01285510cc6) (w 0x57601588770ca6 0x21dc0ae85551865 0xae1b580070056 0x14441b589310325)))) (q (q (q (w 0x21846c1805d0cc6 0x56c012802b04b2 0x133c4af415d8ca6 0x21dc1a6882284ff) (w 0x9fc130839b15de 0x22ec288815d0706 0x9646c1886100ba 0x56c3eb802b0cc6)) (q (w 0x941b588c50ca6 0x17606e89aa8057 0x1e320aec07b10b9 0x170c012427f8996) (w 0x10d61a480248703 0x77c3db8495187d 0x21dc0b881ab137a 0xb3443b449582b6))) (q (q (w 0x30a24ac3a3092a 0xf4c1b7836102fa 0x30e080861d15ce 0x5ac0bec0531965) (w 0xd8627f8101026a 0x30c5a4897d0869 0x40427f84b306c2 0x12d418b40c3892a)) (q (w 0x9221ac0fd06c3 0x10d621a8205840a 0x922aacacd10a1 0x424012425384a6) (w 0x156e0ff80248213 0x1fc3c380ef0bad 0x9221ac435092a 0x15be0b6856d80e6))))))) (q (w 0x922b8c5cb0049 0x12d44e2422b8456 0x13d42ac8ac10b27 0x5409a864b09ee) (w 0x9ef 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,32522068897121822232387686919896344485337493946420),(1,32040223843353881234153476),(2,1491011),(3,2040039),(4,11806353092076257116189),(5,8855464088258764832928),(6,933433086857085603257308643353),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(18,168),(21,16711860310),(23,14295179351),(24,117108995416116),(25,15436669071),(26,125358621130839),(29,16174817469),(34,2454424132036148072999772351569924),(36,1396149973036736519),(37,8120885333),(38,1477236208819298311),(42,761166616981053492),(43,13825794191),(45,1031441972680376372),(46,25691887514817985297719318),(55,7932820611758059298951),(58,1004369244941197344),(62,1017928976788996268),(63,123709488111769),(64,5760466794301891623963564903137297),(65,127008962437172),(66,548888),(70,72845455400660107969831048),(72,13577312588992682000429),(74,999917324843769927),(77,103908144218140),(78,712789),(79,972894631594926228),(81,123708883476545),(86,983027153798351774229889196038),(88,124824616366432827151122451),(89,15101075511),(90,1396149973036736537),(91,1008885487811174433),(94,102816619528358),(95,1878104405485199412),(96,1040450275608510671),(97,959372833770356788),(101,14942245541958624911366),(102,4464382312055480492051),(111,11363649242107862032389),(115,981897982156128310),(116,125359426814007),(117,1013427572023418935),(119,84122639949876),(120,8892366577557923397815),(121,1080950232232017972),(122,117107988783156),(124,86321931657268),(125,707149264137011284),(126,84122639835188),(128,117108257234996),(129,72846340952475784739143884),(130,117108525670452),(131,117107988668468),(132,103364026212404),(133,103364361871412),(136,102767549807021980660564021),(141,10268844169),(146,74962293214187769215590455),(150,8560320698774942154901),(158,391848905400557597),(159,1697912590560567321),(160,117659959230615),(161,7181353014),(162,56494340006366492162824743079242678276),(164,7140255030608345825821808380272665),(172,1002816059063645395572853194758),(173,117658012811350),(174,453137137397975134399347327062),(176,229254953082916),(184,117655261069376),(188,106395802780203537243062297),(190,7969961830870466764935),(191,4464404830053617344532),(192,56826376431345253139759244),(194,186922681524277),(195,1080995317645107374),(198,19647332230744382502076436),(199,3468280650073100206105),(201,16107872462),(202,1396146124410331163),(203,3210026233041367859229),(204,28412966809694823700963348),(206,1585333595798110271),(207,8486204919017993052181),(215,7221384604042931439805398318759940),(218,8215069155850231644273202386100230),(228,117662039351392),(230,1585320401457127441),(231,6896712543703238288210665618481172),(244,102765631444746093971669044),(246,689132665597231156),(247,66526158282805),(248,195728371441749),(249,4021795576570601553969),(253,1315079681447600132),(254,1315106069726666756),(255,95119098552372),(257,15369347237),(258,11074052148),(259,125905424130100),(260,1085498367919587517),(261,123709421158428),(262,1031448572636536884),(263,1612345296145489967),(264,117661972496408),(265,463926292660912148),(266,59157542111500487125363482126794883076),(270,1324087980348203014),(271,36573769570976976991363092),(276,15503646887),(277,15503515783),(278,136353804124245),(279,1116972981668618360),(280,136353804877944),(281,66527702065237),(282,131956362297532),(283,1035932929870848134),(287,2069018730951779147328130038013958),(291,100616454529047),(294,1585389670891126816),(297,127555161325704),(298,175926222905361),(300,16711606324),(301,7464518503638437286079958513975362),(302,196819762864198),(303,6287809439765410196378455652925462),(306,12545173125541331902493),(308,102767550117767056413851654),(309,14647097636781151133702),(310,12483674284),(314,544995482657988640),(315,8301998720050741059670),(316,31133049903826639631097878),(317,544965793629282311),(318,1116971880478351369),(319,1697903792789823508),(324,193529012559901),(325,8449626719135353315380),(326,130302598029444),(332,1396146124410445839),(333,544996581498593327),(334,1387138925356941332),(335,117659958190103),(336,272377942098479825194458595342),(337,1035927981732978822),(338,1585320400987480096),(339,6715317451105015078933),(341,131949516423255),(342,1080995317645164718),(344,977399330800853158),(348,106113073053720),(354,12953460911),(355,122114716113760614338707462),(357,15101075639),(358,117660697493590),(362,1712335),(363,15238334719805694337078),(367,132506990543023),(368,1044962122512392367),(369,1013428677844263072),(373,730469250420861735095045865478),(375,97867072217140),(376,1031441424602669108),(377,12282388532),(378,12550823988),(379,12013690932),(382,837769598262722613),(383,72846562218814781816799285),(388,131955288367276),(390,103914923008052),(391,103366039732276),(392,103366039601204),(393,97867541938228),(394,846774597487591476),(395,103365100077108),(401,9187505487084369928276),(402,8892375604549931090124),(408,64987548226606215304986790),(409,1396149423549374486),(410,6752269530584723914804),(412,15237452002731642806327),(414,124826092151012864009969687),(416,13909308940825219350550),(417,479164097754709434170648748361524084736025),(418,125906363514932),(419,74958714018894321384169534),(420,8265100717856723771444),(430,1085493419378917462),(431,32038784983802034472189980),(432,106113879146548),(433,106115691372716),(434,131956899242197),(435,103915527053364),(436,12685107252),(437,2040049),(438,106113610686516),(439,106115556941876),(440,16175145189),(441,8264843990133075779605),(444,103915459944500),(445,12684992564),(446,12684861492),(447,8855405533766356074548),(448,16175145191),(450,125906699345972),(457,15237519568273341603919),(459,860288146155643045),(466,1026939476591665204),(467,968378385771577497),(468,1085495068914647204),(469,1974465),(472,11806208974138932330528),(475,959370086669557812),(477,544992185599582233),(478,123708010823735),(481,1121512867729973332),(484,80273342496835),(487,436899197472735254),(488,15973753047),(489,108311694327940),(490,109411205955716),(491,116008275722372),(492,124804368744580),(494,7646730894091290038621710716338201),(495,1477236209624916038),(500,12545173134338767101957),(501,99143871148965503038455812),(502,959348643239198744),(503,1697904891965546503),(505,116561924366468),(506,8412688192241069621380),(507,16175079631),(509,436896997912608790),(510,124825649622829122424791054),(513,1013431976379195590),(515,123708011388980),(516,463918594066161671),(517,6653437517734696996826168367841286),(520,66524144672785),(522,8560329705974398378119),(523,126457663250566),(524,14295875612),(528,123624766480033544593907730),(529,3136252767544002420756),(530,1396198901975277621),(534,69521425955105635693084806),(536,32040297616814429253722118),(537,15053020595190753755202),(538,7121132336868596826164),(539,112709740839044),(540,127006546010199),(541,113809252466820),(542,123159531085980),(543,126458937524252),(544,120406322233476),(545,841892317138354110433968857093),(546,12953510061),(548,846774597486805013),(549,34156213124694392430788640),(550,544982286102372374),(553,1085498367650930864),(555,7464206539423253388438570249797636),(558,131957302001805),(560,12101519022650376617992),(561,103372308125947652242915350),(562,13209345994085242626116),(563,180326282944580),(565,108211847827261846859669536),(566,7140175739883330064578650854301729),(567,2454448893557016928792927384649765),(570,7637744768020833730696),(573,132504104468532),(574,8302034750498168823961),(585,1121520016635953180),(586,117660697436246),(588,124805576106036),(592,202326246514785),(596,4169401045560502517777),(597,3136239259495443111965),(599,436899197473046560),(602,12953559092),(603,106115154231443),(606,132506655138007),(607,1396229689777250357),(613,1878047777884643348),(614,110629920867955135417532486),(617,80273342496881),(619,614090803816416130059610931383),(620,104465886789683),(621,193524851810384),(623,117661972430864),(626,10330559516384881221654),(627,123709420126292),(629,1603340847884836949),(630,3136176193705483616276),(631,14966907031),(632,8191322758108935364761),(635,65289927250960509901529140),(642,75264487717094423462051996),(644,5571209477225103900701),(651,8855121764102300934165),(653,1117015317161820280),(654,12953321524),(655,4464575975086600085536),(657,131956026753228),(660,1589817401732931613),(662,126458535805143),(664,1261043633482833928),(673,1396151622304178198),(676,8892199942722308948122),(678,959364588171894836),(679,1013432526067826774),(680,123709421002838),(682,125357278789684),(685,11611185204),(687,34155733365231637632442400),(691,34156139337734041719144480),(694,10268778631),(695,972865490711134343),(696,16712016101),(697,106395803122482057531007001),(698,14905446628856175190060),(700,66527634841684),(704,15436906723),(707,103366039478324),(709,12544488615234027298869),(711,8120885315),(712,4464404828952964866068),(713,13758898228),(719,1603338098971279396),(722,886449696736189497494751879175),(723,1540282755446259737),(724,963875881494413376),(725,544992185599803414),(726,2040037),(727,15503990868),(731,16107815069),(733,16711983320),(734,2150187977402386592745276683116550),(736,1080982672254869714),(738,6752301057431852613767),(746,762659319474357773715938648108),(749,96725429056282854917644313),(750,1477234009796354118),(751,202326246514768),(752,125351037239324),(753,252559717614778690169397649412),(757,1639371844329504812),(758,702645110458195989),(765,14295875680),(767,1080994217999302828),(771,446469076843822189383541004618663333142546),(772,906265804603555089398026919989),(774,131951194325124),(777,11806461178467313885216),(780,3434479474853625405713238317720496279262494726),(782,968391031027605556),(784,954842291477094409),(786,954851641890349191),(789,1013428127551463577),(793,4464404833901908041753),(794,981902380739707084),(804,210469454010727376716709494813),(805,120411020517526),(815,3800277004653611393031),(819,34155733455306929922613268),(821,1076483463760838684),(828,104465886789684),(830,1751936540138848260),(831,1044962122311327951),(832,1769950938648330244),(833,1787965337157812228),(834,12544394014352011280404),(835,69823804979442337566736519),(836,1823994134176776196),(837,1842008532686258180),(838,1878060425020088388),(839,1261038133911388167),(840,999917328065290387),(841,240188780329896535874383118361),(842,3547445),(843,544992186270933017),(846,130882047757133743477243929),(847,544971292731129881),(848,1769972931565568044),(849,2556465989797432646157206282801919250403300015970596233220),(850,1261025489527685125),(852,557121682587909296765692002332),(855,3449113),(856,2951785314162053398536),(857,3514649),(858,3547417),(859,3318043),(860,3416349),(861,13909322466469521932313),(862,3547421),(863,3514655),(864,3547423),(866,2400521),(867,32040223861371028388487172),(871,72543814182980427578867744),(872,1085495069048881191),(874,33853944744784538091667500),(876,1783483730447679532),(877,14942340130748496445506),(878,1819512527466643500),(879,15089945617330784911409),(880,11363487112521276694548),(883,3318085),(884,846769649215381556),(885,26296350433634148407255060),(886,999917878962176135),(887,14942159953224739758086),(889,51177427936563469212387987540404125700),(890,29319661219447290957545510),(892,69952773377026010453851045877095014422),(894,3547447),(895,1441281627493220384),(896,4464494909193460293657),(897,14905446628856040955950),(904,3547457),(905,80273342496875),(906,4464589500730231504921),(911,3449161),(912,3481929),(913,3514697),(914,1026900988382969956),(915,954843394345042004),(916,14610298737421724516418),(917,864771401797632064),(918,103366375276596),(919,963850593599782998),(921,193520556580881),(922,29319919496390568237596692),(924,3514709),(926,1950091627557322772),(927,12953297049),(928,1657421977235603553),(930,56823240201086359009001504),(932,819735405523927094),(937,3514721),(938,824251650810110004),(940,4464404830053214715926),(941,110025384171170425272369220),(942,3481957),(943,7969961814378463568007),(944,105559559241756),(945,3383655),(946,113262583849024),(947,29233155004771096109321829946189740869758008614918),(948,3481959),(950,132505044230327),(951,15237433991081509568537),(955,544997681681326097),(956,15237402456538739040278),(957,684627416702812184),(959,3481969),(960,972865490711134341),(961,15369511103),(962,96725429056282854917668884),(963,1008886589873487968),(964,123709421109334),(968,12953559214),(972,657604719426961424),(973,12953510048),(974,100617260728486),(975,544971293066657824),(976,963876435411075158),(977,1117012568181407864),(980,1540278906014343187),(982,131956832166103),(985,9150409303414520447096),(990,1035907085978312785),(991,51177428023221085793878941840464576518),(995,1540287703248216083),(997,1080990369775624380),(1000,30528992889942942473682949),(1001,1396163717603188786),(1013,125352446558295),(1016,193521630584849),(1017,436896996771946521),(1024,83569326391320),(1027,15503990991),(1028,13209264929289064030255),(1030,65289927048272686871511094),(1031,999919528296767638),(1032,3800421130838347137049),(1033,8191327264453851922564),(1035,117661972742198),(1036,31133049881308641494245398),(1037,100616857894964),(1038,4464548950739721256985),(1039,13134590742771008118852),(1040,1603343596529541197),(1041,4169401045560502747161),(1045,544968543817842708),(1052,1117015317564457080),(1055,7464738892633390684198739775094832),(1056,299613529620333006754272223257),(1057,131955757547605),(1058,544968543952085012),(1059,14899863751),(1060,7121289987050045800602),(1061,122603667464224),(1062,11806425167262682374161),(1063,8855473096557531218108),(1064,1080989267847708724),(1065,90170490822708),(1066,1080982120351064196),(1069,120410953269398),(1081,100617260728470),(1088,125358688600164),(1092,103363288014900),(1094,4464404828953770197021),(1096,1387207095547764756),(1097,1010270297401675909507230244912),(1098,544971293200973856),(1101,963875881494421568),(1102,13209409048328652177495),(1104,702640711069343769),(1106,122058677108918),(1108,1116972980930379896),(1114,117660630065216),(1121,123707272380444),(1127,15369748673),(1132,100062001020956),(1136,544983388030165045),(1140,1657386792527716423),(1144,1441187618913443869),(1145,1540287703718486098),(1146,1117025211020935220),(1147,116562058256468),(1148,100616321007668),(1149,125907034701876),(1151,12953575596),(1152,3416421),(1154,106115154231348),(1155,1540284404713701401),(1156,11363577191111498047513),(1157,11363577188362450542617),(1158,118761685926095),(1159,3383639),(1160,4169428084752600719427),(1161,117661972529180),(1162,3383607),(1163,69823804943402543954854023),(1164,1265545583842967574),(1165,18740379584583234373206036),(1166,382841706145816601),(1167,6247229765882061438279230744051718),(1168,1071984270166614182),(1169,117661972824128),(1170,126458200227942),(1171,1860043276791889942),(1172,116556286443604),(1173,1540282755446104086),(1174,1396149973036736534),(1175,1013428677844287623),(1176,1695934),(1177,11879686196),(1178,11363568183911840456729),(1179,1067469667436363860),(1180,1612349146651205702),(1181,508960088569397265),(1182,19647332235247982129446932),(1183,12685000756),(1184,1387141674270367780),(1186,1535780805556174880),(1187,240188780329896536974230421536),(1188,1008928926306238620),(1189,544969643463712806),(1190,126458199482470),(1191,3416405),(1192,508960090045816887),(1193,15503728829),(1194,1085495068914892996),(1195,544997683829071889),(1196,436896997308899350),(1197,32039855016569794759639046),(1200,132503634821172),(1201,4169428084752130506777),(1202,3579028655863706599444),(1203,1008923978503233632),(1206,2793593),(1207,1441205211435032624),(1208,544988887064780855),(1209,193520556818461),(1210,544971293200875552),(1211,2398346975799809384470),(1215,544965795038658580),(1216,1441256895997812768),(1217,9150274193224595308596),(1218,1585329197751476241),(1219,262470492037476332793191841836),(1221,10537295924),(1222,117110606028852),(1224,7047480487808127369268),(1225,132506655138011),(1226,100617260548159),(1228,12685074484),(1229,34155954870293305093259286),(1231,106114214690868),(1232,104465886789779),(1233,123153423269975),(1234,262463237744553761984097697801),(1235,123159664599136),(1236,3416373),(1237,18135842874288826065534996),(1238,2793781),(1239,6936439698007452262425),(1240,1076464776828543126),(1241,1860039978256965687),(1242,20106865610995303219308230485129560089),(1243,12819292332),(1244,3579051200253008281620),(1245,8523368657784918950023),(1246,7895931627206777421888),(1247,725165861937872960),(1248,614087779841380869586895831092),(1249,118209782268051),(1250,1679548),(1251,8523413684433733386406),(1252,116010759012502),(1253,11363577188362450542621),(1254,10330469431197724491796),(1255,132507057840311),(1256,106114684526745),(1257,19647332235249081842401300),(1258,1855518784765788192),(1259,125358687854692),(1260,1080995317242536140),(1261,7969714102104837128325),(1262,6247244621162348395399592877989894),(1263,1121528812661973145),(1264,463924093235265568),(1265,3579091732649788833800),(1266,32039670540121858879045636),(1267,436893148883714056),(1268,100617059221556),(1269,124807187562548),(1271,187472101801992),(1272,193520556310545),(1273,1044961022799618212),(1274,12544263398417475207174),(1277,12685000861),(1278,123159665344608),(1279,1531270608053510173),(1282,10330613577174004998166),(1283,1026926273861558336),(1284,124805576818740),(1285,16175128769),(1286,193521630584864),(1288,16040190086),(1289,136904768676053),(1290,544988885588344887),(1292,702645111263600673),(1293,186923755413586),(1294,8486470664936548933766),(1296,124259512541362),(1297,841868142201076057502747377717),(1298,1026920776303419446),(1299,15503909071),(1301,824251650474549300),(1302,1477237307995709508),(1303,11363577185613537116185),(1304,123709487784083),(1305,15973728319),(1306,106115154346036),(1307,5387097861545668386849),(1309,4169450602749797728288),(1310,4169419077552741859360),(1311,1477236208819634246),(1312,105565935550637),(1314,1787965337627672585),(1315,66525822763076),(1316,15839273012),(1317,7261894950865896364831164070223904),(1318,11363577184513824161817),(1319,819738705199677573),(1320,999917329072046233),(1321,3579028655863706583048),(1322,1612349146650828807),(1323,186922681139219),(1324,864776896871931929),(1325,1400637077976170504),(1326,3136252754899148914708),(1328,15973490871),(1329,3136315805293932101652),(1330,783716505653289012),(1331,131951059804241),(1332,1396146124410372121),(1334,1396151622304055321),(1335,15384967400829850394653),(1336,1589824000614776857),(1339,129667624807785148856156185),(1340,3726679203735935778852),(1341,1080943083527086112),(1342,132506050814004),(1343,1585320400987488321),(1344,29319919505397767626555414),(1345,124259109626003),(1346,136904768659609),(1347,4868332964280174423327107244474504),(1348,8486204891529061244949),(1349,108210667235642776568061984),(1351,959370085729984564),(1352,1396151622304178214),(1353,29319661241973536102719517),(1356,999917329071923353),(1357,1022569605905532871670086443017),(1358,10883889788148015767558),(1359,96718234826099057001496593),(1360,127003794268213),(1361,29319919505397767626743840),(1362,34155881083312062117453853),(1363,972895731307806868),(1364,132506722296001),(1366,15237506057473788264470),(1367,972895731106570263),(1368,6715317487940734992405),(1369,16711950549),(1370,16174653492),(1371,106115489857681),(1372,16711950551),(1373,131404324462644),(1374,1932166842198655008),(1375,977387233354129460),(1377,1013428127752831126),(1378,959372834509135924),(1379,972895730301067411),(1380,9150553435095270719608),(1381,15101255870),(1383,2150098845719558013830939430526982),(1384,1031427680103465012),(1385,84628017399257081986621460),(1387,107606942578404380031615028),(1388,896316943107244164),(1389,126457663250599),(1390,2398346975799809409046),(1391,279808000370424893023302664236),(1392,123709488275606),(1394,1540205),(1396,1260129593911829918435383096547992961105985552),(1397,1441256888481579033),(1399,131956697694380),(1400,1657386790648406055),(1402,8264825944947502260245),(1404,999917878961954963),(1405,34155954870293305093447712),(1406,29319587432472646057697300),(1407,7896165777551680577589),(1409,4464621008333423632416),(1411,106115154460838),(1412,9187455935386055524416),(1414,16175112380),(1415,8302003195060381991048),(1416,1080981565830127687),(1417,122058677051444),(1418,1044962122310688903),(1420,16711852185),(1421,9187437930889862127668),(1422,5608481308422950846488),(1426,12752134319),(1427,132504104542260),(1428,999899183841443892),(1429,7084410015748688412725),(1430,22016455609106519833512836051286216206241862311958),(1431,12282380463),(1432,684603224292237336),(1433,1076479072627450006),(1434,124258908299316),(1435,14899077183),(1436,116011094409268),(1437,762659319474357768217977626628),(1438,100615381483572),(1439,1612345298226176038),(1440,124258908332084),(1441,65289927016740892275294232),(1442,1783483730917580844),(1443,544971293066715165),(1446,1932106369059004441),(1447,1531279404348096532),(1448,123709285892124),(1452,106114818670644),(1453,4169428084752130695200),(1454,15973703895),(1455,16175128766),(1456,1328598175166021636),(1457,153933775577095),(1458,1396214294936739865),(1459,1585329197751476249),(1460,3800484196078684921894),(1461,67103352950434544265363508),(1463,1477242806694608904),(1465,3136252754899148898312),(1466,106393368201834164099227734),(1468,1261029338288168967),(1470,15384967400829514850324),(1471,16711868629),(1472,14647012062339038109700),(1473,123314603042287727034376258),(1474,193520556793888),(1475,15089914069593136472110),(1476,1693489809132142724),(1478,67103352950413652806238343),(1480,1396149973036507155),(1481,193520556703809),(1482,1085495068914892964),(1483,1261054627055607827),(1485,1117010918779633784),(1486,1441187619047645213),(1487,3136225745946238197780),(1488,1117009819402207352),(1489,59152937974807478921969944492704645156),(1490,981897982156210240),(1492,132503836221597),(1493,1657428024549556304),(1494,1585329197751574560),(1495,544992186539212836),(1497,188022595969049),(1498,1396149973036711961),(1499,15975303740284452683798),(1500,66526963695645),(1501,1697919188435918913),(1502,4132561606655657517102),(1503,954863182198022167),(1506,14899749047),(1507,1396220891536728086),(1508,1612345298225864751),(1509,1044962122512515238),(1510,544994935452770340),(1511,6936696433976968110220),(1513,544953148775776264),(1515,1085495069048963248),(1516,1603340847884836932),(1520,1612345298225651719),(1521,66526963695681),(1523,3006759),(1524,1387137825576951828),(1525,8264843959344669401113),(1527,544997683828891677),(1529,3088743),(1530,16174776493),(1532,71939277589828544830562471),(1533,981902380337037398),(1537,136353267556472),(1539,131956831928494),(1545,8264848494286016135264),(1546,16175128798),(1548,186923084324932),(1550,117661100392582),(1551,3136225745946238230553),(1552,132504104681649),(1555,3456759802610970293228846808983953707041439748),(1558,11363577191111229612061),(1559,1085495069048881318),(1560,8191322751510859112615),(1561,131956832190670),(1563,16174792879),(1565,12987985061900917964832),(1567,66526963695648),(1568,1080990369507369166),(1569,106115154362518),(1570,100616455241875),(1571,1396151622304153625),(1572,11437445232199360462895),(1573,544971293066715168),(1574,15100182556),(1575,7261379967809664439706084396597314),(1578,7674638256168252850309),(1580,1585320400517718048),(1583,107605171299158485925003268),(1584,8120868931),(1585,1531279404347629573),(1586,131407076188294),(1587,16711868569),(1588,544997683828891673),(1591,1612345298024652847),(1592,72846562326913268172849286),(1594,1000352269977598010409617891360),(1595,34156213124710336557350944),(1596,16711950489),(1598,7969961814378463568020),(1602,16174997711),(1605,977398225181523992),(1607,544997683829129248),(1610,981897982155882520),(1611,262463238002884740209696759812),(1612,4169428084752130506774),(1614,1612350795918622799),(1615,4169459609949052469280),(1618,71636529450430094686429326),(1619,62870636653085369849487496),(1621,13893116087),(1622,855750457237970976),(1623,16712081637),(1625,972895731307823254),(1627,1531279404347662361),(1629,164714279199478351238307587385444461125654),(1630,193520556695584),(1631,436896997979660308),(1633,33853944744784538091667493),(1635,15973408940),(1638,855784545655636019),(1640,193529012559904),(1642,7969961830873688367239),(1643,186923755413524),(1645,1121515609998917656),(1646,12617964804669589348377),(1648,9150292209824074612856),(1649,2150158270771006118225883240243209),(1650,954846144130785364),(1652,1387141674270367764),(1653,4464548950739855573017),(1654,1950088877368877076),(1658,84628017354219986402648089),(1659,10330613566177009647636),(1660,30830043577577798159613956),(1661,1441187618577842208),(1662,1261037034668236822),(1663,869291496783978649),(1664,12819341489),(1667,1031448573777649828),(1668,1657386790648389669),(1672,136353737719928),(1673,1013428126947401881),(1674,8781695141205171814550),(1675,1933373),(1678,2695289),(1679,131957436235919),(1680,8043649699386536173714),(1681,124832438024648248009474102),(1682,11806425167262682431505),(1683,762659319474267695125717221380),(1685,16712081577),(1687,544953148775776276),(1689,1787965337627713540),(1691,972895731106570390),(1692,1657386792662081584),(1694,15369625793),(1696,15168323635),(1697,11806208975238779346969),(1700,1441187618913443865),(1702,136354542321748),(1703,544965793629282324),(1705,16174817463),(1709,72845344589573134576918664),(1710,1657386792661819409),(1711,999919528296767623),(1713,131955690438684),(1716,1085497268139319472),(1719,968374537145360519),(1720,1603336999258464292),(1721,1008926177124515936),(1722,1026942767542566966),(1723,954848886466486293),(1725,11806425149670160703520),(1726,11363649248705133297709),(1727,66528037576736),(1730,126459139735730),(1731,544953148775759880),(1735,72846082459332233862955144),(1739,3568500366793346693032449944603238202729480198),(1740,66526963810333),(1743,130856783372460),(1745,66526963752985),(1746,136353737015324),(1747,10367565622014466637846),(1750,123159597285404),(1753,11806353092076257017881),(1755,1071984270166999175),(1757,968374537145335961),(1758,7261949488229886841417075192430608),(1763,1657456062095695889),(1767,1477237308465479748),(1775,7969961814378463568008),(1776,1085497268072390852),(1779,869283249036984348),(1781,1556575),(1782,13909236883231651323929),(1784,8191327264456335212694),(1787,15385039467769401614361),(1788,11806425149670295044141),(1789,193520556679200),(1793,15089819494548301324294),(1794,116011228913830),(1797,7674638247921714298889),(1798,8194885795656482901271741005561885),(1799,106115489931424),(1804,12953395360),(1805,7084369465202650300469),(1808,108209708004949294739537943),(1811,83567179104280),(1813,596758434118744785913412812832),(1822,9150287705672744869909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213c2a482f51841 0x7fc1244549877e 0x152447f83b9004a 0x104c029805f096a) (w 0x192c69084f7081e 0x125421a8135002a 0x7d41f08bae80bf 0x81c01243b9862e)) (q (w 0xee4207c8c9040f 0x234c46584b5062e 0x193418843b998ce 0x16e415a809689ef) (w 0x13dc1158061122e 0xee420981df096a 0x4d402f815f02c6 0x125421a80c3115a))) (q (q (w 0x1860bd884880bf 0x17c04bce0f0049 0x140c2b7405f896a 0x10d409a805f03c6) (w 0xbdc189405f892a 0x252440740c381de 0x1cfc0ab843d0a46 0x267c70c8abf0b26)) (q (w 0x1254593855d0692 0x26e202fc05f004a 0x22a20bdc3e10922 0x1ba0f1c131026a) (w 0xbd41a542b581f2 0xd2e632867a8693 0x92124c2490049 0x6cc4dc4225844a)))) (q (q (q (w 0x10d60d9856a8773 0x13d2084c0fd0211 0x4d40b580531672 0x496092866e80a7) (w 0x29e2029c05302b5 0x49446e88ef091e 0x1d5418b886f03ea 0x221429e802515a2)) (q (w 0x49447a886e892b 0x167a092c05f110a 0x28fc472871d1202 0xf8427c83f90826) (w 0xc4446e81f50c9e 0x9409a8ad1062e 0x125409288ef091e 0x140c27f88d31172))) (q (q (w 0x14e02f815b00a6 0x17a092c8390ce5 0x2c941df4495813a 0x23fa2a4c8ff04da) (w 0x1514456456f8ab6 0x2d6417a85488b43 0x170e25a83170ab6 0x7d41868ae50b11)) (q (w 0x9410b80731382 0x1e2c4808763167e 0x16742be86550f1a 0x170c0f6898300be) (w 0x123c2d0856680e7 0x179449b81ab056e 0x19bc47d8783077e 0x17c20388ad096a))))) (q (q (q (q (w 0x1cc2e18101115e 0x198c0af851c80e7 0x17c04e85c300e6 0x17c21c892880e7) (w 0x170c08080731162 0x14f44a2405f892a 0x274633815a80e7 0x6ac551415f8ca6)) (q (w 0x24a42008e190b42 0x194c2478c6702b6 0xf0c42f83bd115a 0x7b6012815f1632) (w 0x16840958b2d16d1 0x15f401285cd05b6 0x22dc2008caf115e 0x217c1de88ad03da))) (q (q (w 0x56c58c89290786 0x57c329805f18ce 0x7b6127802482bf 0x93e29a8525002d) (w 0x234a186c5591829 0x114431b43bd934e 0x10e61fc86d0880f 0x19ec1c18ded0642)) (q (w 0x1e5c37e860b023e 0x19d44c08452892b 0x176c14986f28a3b 0x10c3888695075e) (w 0x361c697879f0f2e 0x159e06a83570cb2 0x116628c845917f5 0x146628c853517f5)))) (q (q (q (w 0xbcc194822106cd 0x22c5e7818086cf 0xd220c0c26306f2 0x1ba4136877b0172) (w 0x19e41b382210302 0x1f1458e8991066a 0xb440ff85c48173 0x89c0388329136e)) (q (w 0x6ec3d280250172 0x2e60d582f30362 0x1543fb8137161d 0x6c43fa87ff0ff2) (w 0x9840ff854d14ca 0x15603d81ab05e6 0x10ec16e80571b1d 0x1ee03d860d0f0e))) (q (q (w 0x1ec0c0c0fd1455 0x26dc40d8329025e 0x1d540df82f300aa 0x3bc59e40558172) (w 0x1d540c08a37025e 0x6dc01280b900aa 0x6c40db87c480ab 0x6fc0db87d880f7)) (q (w 0x28645f587d88173 0x6ee0df87868303 0x9205bc1bf016d 0x920ffc2f31ade) (w 0x70c3f24227844e 0xbc4894335900a 0x156c39643498fee 0x11621bcc93f06cf)))))) (q (q (q (q (q (w 0x26dc53e866f1262 0x218401788168a9b 0x155c2ac85228b13 0x261c5c18c588b87) (w 0x17160df8355170e 0xe1c3a98b85130d 0x22543ca8489091a 0xaec0df865d187e)) (q (w 0x21a42b9448d857a 0x1e543a987970d6a 0x15ce42f886f0caa 0x39e29c852701cd) (w 0x335a2e5c53711ed 0x17244aa45cd92da 0xb2c05987488b93 0x174e1d5860c8ba3))) (q (q (w 0x26a43c68c671711 0xb9c0628357060a 0x14dc4068aa70036 0x174c39583d309fe) (w 0x1e8c4ef8024860b 0x1834182872f005e 0xc1621b84410876 0x2c6c397802f1151)) (q (w 0xf5c1e983050c3a 0x175e695860c860b 0x175c01a85c70205 0x10ec220802f0f46) (w 0x229201ac60d086e 0x159429e8a7d1682 0xf6432e87950ea6 0x18345bf88a903a2)))) (q (q (q (w 0x174c395852b0f0e 0xd439783050ef6 0x1724012410387ae 0xf4c1ec860d0b8f) (w 0x175e06a84188b93 0x10c30c83570831 0x1e5c34a8d871a5e 0x1c4c2e487250cba)) (q (w 0x2dfc45481d10792 0xd4397852b0f0e 0x40c2eb85d30e56 0xd621d83050ef6) (w 0x1e52081c1b91a9d 0x1ad438983c914ee 0xd4393865d0f2e 0x6ac42584f0860b))) (q (q (w 0x18d41eb83d51c32 0x10ec21b8441006a 0x225418084c68833 0x1dcc2ba858d0eb6) (w 0x37ec61d86db0daa 0x1e543a987231202 0xf843c6894f1832 0x1e5c34a82e71afa)) (q (w 0x5743a485d38cba 0x1084248879903aa 0x1d6c26380c501a2 0x37ec21986db0ee6) (w 0x306400d81bb197a 0x240453787230ea6 0x19743c68795129e 0xf8401284190e56))))) (q (q (q (q (w 0x1c4c26985c90e4a 0xd4393809d0792 0x11041828c950aba 0x6a0aec43b086e) (w 0x37469781c30a66 0x204c08685030ef6 0xf5c1ea85531586 0x10ec21b84410c6a)) (q (w 0x174439580350e4e 0x29720aec15d0f0e 0xc160e883e101ba 0x18340ae836b0f45) (w 0x57621d84370882 0x8ca20cc36b0c19 0x32f43098dfb0daa 0xf2426981bb0716))) (q (q (w 0x1e1c01a87270e4a 0x15e20ddc4191152 0x17c15c43c9813a 0x10862a9854e8573) (w 0x232238c4710a35 0xe6c61b408d893e 0x124e55c849289a7 0x33ea28dc0071865)) (q (w 0x1c26b454f836e 0x8fe1e6823e89af 0x17521e6c0e50fa1 0xa5c2af425784ae) (w 0x36e06d8442852f 0x92221c57d0b49 0xb4401242cf859e 0xb4e169802485a3)))) (q (q (q (w 0x92100c2010049 0xb6c01242d985b2 0x157e2df802485b7 0x9216ec2dd0049) (w 0xb2401242398472 0x90e12180248593 0x9203cc0790049 0x1c4012407780ee)) (q (w 0x906120802480e3 0x92110c2210049 0x91401242238446 0x8ee11d8024848b) (w 0x9211ec23d0049 0x944012424b8496 0x9462ec8606804b 0xd341be88f10035))) (q (q (w 0x1e3438880bf02ba 0x140c5a186590f2e 0x10dc21d84410c6a 0x51c01a87270e4a) (w 0x22a40ae805f0e56 0x30640dd401b8832 0x1e54388894f0ea6 0x1cac32b87970f1a)) (q (w 0x1c9c1f0815d00be 0x10644548725006a 0x2cd43a4401b8036 0xf5c0ae83d90036) (w 0x134c34f872a8037 0x2d04328896105ca 0xf5c0ae860d07b2 0x1064454801b0ef6))))))) (q (q (q (q (q (q (w 0x25d465d83ae8037 0xf5c1ec8b34806b 0x171c0ae801b0e92 0x6e30683d307b2) (w 0xcb20aec1f50891 0xd5c3fa80fb044e 0x7d4183830b05ca 0x2fcc59f40fb818a)) (q (w 0x3c61cc80f08377 0x183430583d50b61 0x8a419743d387b2 0x18341c083d287ab) (w 0x544010830687a7 0x270c00d415181b2 0x295c33e430780f2 0x1dc05543d78d1e))) (q (q (w 0x1cf21ecc08905a2 0x159c6c387970042 0x106606a83570cb2 0x295c34444378386) (w 0xdc431d40cb8196 0x37c4d68c628883 0x57c43e40df85ce 0x9b2269c0070fba)) (q (w 0x6a2b3c2d30592 0x1e42b68241188a 0x231c20085a68483 0x16961148b068af3) (w 0x1f522dfc1191031 0xbc49245c7805e 0x6a2e4c4d51542 0x31f43c0875f01da)))) (q (q (q (w 0x175610082488ba3 0x4ee113813b065d 0x5b22ebc3551bf1 0xb2c3e645d98236) (w 0x7543bb87b88be3 0xe2c4e94607937e 0x18662b88a128c2b 0x18be2b884eb1191)) (q (w 0x310a24fc49f0149 0xdfa318c133044e 0x12b4613437f8732 0x2de16e80b68c6b) (w 0x36ec01282f90acd 0x18ee37087f88c6f 0x18ea325c3f10c39 0xc4a31dc0c51826))) (q (q (w 0x11dc56d4665840e 0x5f6027817c88ef 0x1992336c229060d 0x2a1217bc3a505ee) (w 0x27445646658ae2 0x94c15181ec8cf3 0x198c28586788547 0xcb41cb80248cf3)) (q (w 0x8841364397865e 0x21cc4db82f9065e 0x1a7e16982528d1f 0xef626a86790779) (w 0x1a9e11483810049 0x6c16780790ba9 0x193432782fb00fa 0x17562d286310452))))) (q (q (q (q (w 0x9e01480270539 0x99c3268c1d138d 0x1694318822904c2 0x12da133c3990baa) (w 0x30c00d429d825e 0x9162b68079048a 0x23cc0d0819b1129 0x19643c5890f0b56)) (q (w 0x46440c8dac896f 0x1c46583bd0fb2 0x16ae12c84d513fa 0x92a1cbc39703d9) (w 0x29122eac3291a02 0x17d420346cb8f8e 0x27142ab8d72880f 0x254c51388cf0d9b))) (q (q (w 0x289c3668bc48da3 0x1fe2366c9a712a6 0xf8426480e30b6e 0xd9445646d39192) (w 0x253c3688a270da6 0x1b464d3865b0f1a 0x1e5c37e8b65061d 0x23fc43182870cb6)) (q (w 0x35cc4988cab0706 0xae45248593096a 0x20ac0868ccc850f 0xddc3fc80d519fa) (w 0x196c3cb86b5069a 0x298460382af138a 0x269c3d682870732 0x2d3c0ae8d708daf)))) (q (q (q (w 0x1ba616d89d082bb 0x271449f845105bd 0x19ac5ae42df8bea 0x321430f85391ae6) (w 0x17ea2fac9a70ff2 0x38c265466b990a 0x22b42fa870586ae 0x269c32d878d0cd6)) (q (w 0x2c342c045f590f2 0x2e943088b5c8cd7 0xec64282df127e 0x216410b8dba8e27) (w 0x1a543b18ce90b46 0x13243e7873b0e62 0x19342bd83db0e02 0x1c061b885950b36))) (q (q (w 0x2cac43e80e30506 0x19dc60a860110ea 0x17bc2ab8b5d0a4a 0x32143b287ef069a) (w 0xa0e58687130076 0x159c4bf80bd10b1 0x19040fa82030472 0x21f430083710e02)) (q (w 0x21d46f082ff01c6 0x2e9429a845508a2 0x1fbc1a685ef0506 0x1c4c01d8c850eca) (w 0x4c442d40bd961a 0x149429684170a2a 0xa0e2ce86530473 0xb7c43a80e30b99)))))) (q (q (q (q (q (w 0x21ec1418ba50a6a 0x32143b287ef017a 0x2d742038ba48507 0x21f430582ff8702) (w 0xa0e00d8c850506 0x1b52203c0e30e69 0x1c8c60c81f708ca 0x253c0b0868d0ec6)) (q (w 0x15f43c6878b0f2a 0xec4e2441787c2 0x8e2141c2830b9b 0xa0c00c8557182a) (w 0x8e664286530036 0x21ec43e841710e9 0x4c22385350b9a 0xc741c186770aae))) (q (q (w 0x321432d87970dfa 0xa0e08682e7000a 0xc760dc80dd1a9d 0x330a20bc8750f9e) (w 0x15f4275859f08ca 0x9fe13f865a88cb 0xa822cfc1f50491 0xa6c5e4821918de)) (q (w 0xd4c34186d90532 0x253c265876314ae 0x1e343c581f70dfa 0x196c4bf83cd0f2e) (w 0xa66071857d05ce 0x94a09dc3990275 0x88c028826d0ab6 0xa862ad824a80a3)))) (q (q (q (w 0xc5a1e6c55b061d 0x2be22b7c3bf0ade 0xc1c00d8ac708ee 0x58e2b6807902c6) (w 0x88c267817d0491 0x41c17a801b12c2 0x12d45478317061e 0x193c1e6430785b6)) (q (w 0x12d4498890d11fe 0xb3c67f8110879b 0x200a088c05f04c2 0x6ac0eb8a67080e) (w 0xefc1e0853d05b2 0x253c08888ff0cee 0xf8402f865b0f1a 0x84c0fa824a8223))) (q (q (w 0x19d407182af0552 0xe6c47185cf1006 0x4443c8895306ee 0x44602f865311b6) (w 0x112216cccab0325 0x81c49f89f51626 0xe6e1d18c2d14aa 0xe84520833f15dd)) (q (w 0x5c00c801a867f 0x14bc29080138026 0x21ec0598d748033 0xf0616588668743) (w 0x21d405982cb10bd 0x11265138018880f 0x1caa23bc21b13e9 0xf72290c1090216))))) (q (q (q (q (w 0x1e341ad894f196e 0x9fe06b865b04fe 0xdc42f982d30c81 0xdc4103859a87bb) (w 0x154c497842c8a5f 0x7960f2836c885b 0x13aa1b6c62b1881 0x92a2e6c7db0bca)) (q (w 0x125c009405180a2 0xe0416d8bd708a6 0x18f224bc60b1326 0x31d224ec49d0bf2) (w 0x2e1464786db0342 0x6860df8cbd1bf6 0xcc25d855917f1 0x2a400d80571a3e))) (q (q (w 0xce11382d107b2 0x1b6c29e8a3318e9 0x37ec5c28cbd191e 0x2fbc3f643d9837e) (w 0x17ce431885910da 0x17e62fe82030b29 0x15b4315c0790035 0x11d402b80a08c7b)) (q (w 0xb441298025050a 0x371c1ec40a18236 0x1c060d58a7a8c83 0x2e72389c24102d9) (w 0x22cc0df87850d8e 0x3dc489859104ca 0x6c0b7801d018a 0x1c4c099812f0c7a)))) (q (q (q (w 0x1c4432985cf0b06 0x1e344a787970d2a 0x28453d401d8cba 0x2232050c1bf0d1e) (w 0x3dc1298913056e 0x18f400d816f006e 0x6fc0508133025e 0xe0c26c401d803a)) (q (w 0x3144898b9d0dc2 0x904380816b03aa 0xde329850f134e 0x299c4c28a7f1189) (w 0x326445540a189be 0x7544898265116e 0xdc08680a101ef 0x253c3cb86950e22))) (q (q (w 0x19743ca87530f1a 0x25340d589a7116a 0x22d4329850f003a 0xb441294037934e) (w 0x28610187010236 0x299c53f8cd71155 0x99407d4133818a 0xb440ea82531226)) (q (w 0x194c287816b0266 0x1e344a787970d2a 0x22d432e87950ea6 0xe0c69240fb934e) (w 0xbec53f832b118a 0x46c31e84df14ce 0x1a3c050888101f6 0x1e543a987970e22)))))))) (q (q (q (q (q (q (q (w 0x2864d388b50cba 0x177c53f86411189 0x1e5c38884df14ce 0x1e4c3bf87950ea6) (w 0x28408680f70cba 0x1e5c34a8147010a 0x22d432e878d129e 0x7401b81ab134e)) (q (w 0x22d44a6850f0b12 0x2fc432401d934e 0x17cc1be8853040e 0xde42f86550f1a) (w 0x4dc4f483791035 0x218c2b987cc8143 0x265444a40f78ca6 0x325c3448c7481f7))) (q (q (w 0x32f45c2825a8267 0x1f8c2478dfb07b2 0x1c440df81ef09ca 0x1e543a987970d6a) (w 0x90632e87930efe 0xf8427586a316dd 0x7bc27287e30fba 0x1e3448087970d6a)) (q (w 0x19743ca87530e46 0xde60d087e284b7 0xde41ecc1ef02f1 0x1ad438881ef0482) (w 0x19743ca87530f2e 0x2d9c45b42418b06 0x19743ca87530faa 0xde41f4825a89b3)))) (q (q (q (w 0x1e5c34a87110fb6 0x1e543a9878d129e 0xf640f781bf0cba 0x1e5c35a84d90482) (w 0x90632e87950ea6 0x21c443a81790f9d 0x1d4c3cb86b50482 0x4ca120c65d0f2a)) (q (w 0x361c3c2811501b6 0x2bd405c8b971a5e 0x22b443c88d10fb2 0x5e4455425b911e) (w 0x1c5445543799116 0x2d9c15543d99116 0x19743ca875307b2 0xd9a155c2110942))) (q (q (w 0xe0c63a436786f6 0x2e1429e86db0cee 0x6fc65e8c8f1bf6 0x1e54388875309b3) (w 0x2164436865d0f2e 0x13540a18147010a 0x16466bf888289cb 0xb4404584751749)) (q (w 0x1fbc3d785390236 0x16440d581b3037a 0x46c65345918f5a 0x95429187c105aa) (w 0x32f440189870a72 0x51c04284d9170a 0x1c0212acdfb04de 0x136412a880303aa))))) (q (q (q (q (w 0x1d4c3d68147010a 0x253c34a82650f2a 0xadc44a834f0f1a 0x19743cb87110766) (w 0x9561308c070706 0x46c0ea808b08e9 0x349429c87b50a46 0xd5c15b88b70fea)) (q (w 0x6fc44a83b304aa 0x164432e87970e22 0x1a3c1308c070706 0x50c3d684e5026e) (w 0x754019408b89aa 0x13e43dc863d0562 0x2ccc23c8d5d0d22 0x156416a86730c02))) (q (q (w 0x2e743fc85391ae6 0x1dfc1308c070706 0x1e5c3c9868f0e22 0x23444318655026e) (w 0x743d6808b10f2 0x1914693401d8ca6 0x22e44d88748067 0x2bba12ac3bd1175)) (q (w 0xac64cc8367070a 0x218200ec01d006e 0x96a01bc85f0096 0x1c4426a81430482) (w 0x253c3cb86950d6a 0x90600e865d0f1a 0x19743c9877f0555 0x7412089670116)))) (q (q (q (w 0x96e36f84328483 0x7407b82410561 0x32f45c38432803b 0x146248a15170a) (w 0x1e5c37e82e70632 0x196c3ca87531bf6 0x238c0d085428483 0x1c4418c80050482)) (q (w 0x1e543a987970dfa 0x1e4c3bf84a10cb6 0x6720d0c1bf0cb6 0x196c24787950ea6) (w 0x90630183fc833b 0x674496819b0ac1 0x1e543a987970dfa 0x2420cdc48f0cb6))) (q (q (w 0x66c6bf409184e6 0x740d088830337 0x1e5c37e846c833b 0x30fc32d87950ea6) (w 0x39401384c88343 0x1e344a787970d2a 0x7cc21442ab8cb6 0x13ac1f084610cd2)) (q (w 0x1b412b833d075a 0x1b0c36c8c750e06 0x19f434186890d32 0x86c49685d70242) (w 0x14548838b0eee 0x2404388878b0632 0x31243ca87230f1a 0x1e5c34a82ab0dfa)))))) (q (q (q (q (q (w 0x23440f9c2e70cb6 0x233445688cb10f2 0x67600e8147033a 0x92401282070b9d) (w 0x191c4ad84c284af 0x85c190831b0242 0x6c01f856d04ae 0xadc1a681090216)) (q (w 0x28541c58b85197a 0x1c4432981bf12de 0x1e344a787970dfa 0x1dfc25087950ea6) (w 0x2f8a16ac65d0f26 0xcf645b8321891e 0xb5600e819d05aa 0x26c3f782b50a41))) (q (q (w 0x1fc40d581b30f5e 0x1e543a9848f187e 0xb5404588830caa 0x103c187409b833a) (w 0xb94322864702ba 0xadc12b82170636 0x194c44a83b3069a 0x253c3cb86fd0e22)) (q (w 0x57632a878d1202 0x262c03781090f0d 0x6c43fc80f906fa 0xef445d815d0356) (w 0x1ddc3dc811b0716 0x26c456887911a2 0x1b0a037c01d033a 0x35fa04dcb3b07ae)))) (q (q (q (w 0x676037815d8172 0x140ce81790fc5 0x1e543a987970d6a 0x19743c9877f0942) (w 0x67600e831900de 0x141c581170069 0x12840e880358632 0x1e5c38887930efe)) (q (w 0xe2c4da42578cba 0x74418c800512de 0x12840ce87d5116e 0x1e5c3c987110efe) (w 0x676037801d0cba 0x21fc43a87150f9d 0x7418c8005033a 0x233401a419d80de))) (q (q (w 0x1e5c38888790fb2 0x67443c80b90caa 0x19aa00ec01d00de 0x2c4c452865106d2) (w 0xb7c00985570972 0x1192037cc850142 0x39c3f6419d9832 0xad6668867681cf)) (q (w 0xad41c18d171129 0x1d4c09b868f0bee 0x39c15ac65d0f2a 0x11ac23740e7990a) (w 0x15f427583e11ae2 0x37ec5d48b0d117a 0x39c2c488bf1226 0x12c0a380850c3e))))) (q (q (q (q (w 0x1d4c3c587631202 0x1e5c34a82650f2a 0x39e32e878d129e 0x1bc2c489990a99) (w 0x12c00e80e7156a 0x1d4c39940e7837e 0x4a16ac6590f2a 0x46c0ea83d79ab6)) (q (w 0x1fec3dd852705ba 0x21430f81f10ba6 0x30fa1fecc85028e 0x17bc586834d1c56) (w 0xb541fe440f86e2 0x30b4207878d1202 0xb5632c87970d2a 0x187c16a85d31179))) (q (q (w 0x7c40258147010a 0x19643c68901081e 0x6761f0819c85ab 0x1bc45f88bd1bf6) (w 0x21430f840f05aa 0x1e34480894f028e 0x1d4c391878b0ec6 0xb5602586590f2a)) (q (w 0xf5e16e811b07ad 0x39e07382d50039 0x39a16ac52707ad 0x5e43e240e7837e) (w 0x1d4c3cb86b50a72 0x321429680130f2a 0x19743c6894f030a 0x1f5a1ebc04b0286)))) (q (q (q (w 0x50c1eb837986f2 0x1d4c3cb86b50096 0x1fea1ebc65d0f2a 0x103c0f885d30a72) (w 0x9940c289010c3e 0x1e5c34a878d129e 0x14b400981bf0cba 0x103c45e43fd990a)) (q (w 0xff43eb81d1027e 0x145400e826507ae 0x1e5c34a804b0ca6 0x39c32e878d129e) (w 0xf5e16f801284cb 0x275a1fecc850a5a 0x7442078dfb033a 0xff43eb88bf1116))) (q (q (w 0x145400e861f04ca 0x24044a7804b0ca6 0x1c8c3c587630f1a 0x39c32e87950ea6) (w 0x6fc15a885e81cf 0xd3c5de8bd8833b 0x24e444a83b30836 0x19cc33b86010706)) (q (w 0x37ec61f85650a7a 0x1c4430f840f115e 0x1e2c3b1878d1202 0xb9c62487950ea6) (w 0x99632e87970dfa 0x72c3da82d50fe9 0x67413281ab03a6 0x22c400e806f190a))))))) (q (q (q (q (q (q (w 0x2f9c10e419d81ce 0x1fac59f84cd17c2 0x187c20782a50a3e 0x1d4c3c587630802) (w 0x1ed210ec65d0f2a 0x6ac0e9816d0236 0x1004493810d043a 0x26cc32e878b1156)) (q (w 0x74e455865d0f16 0x1fac6fd84af189d 0x100430f840f054a 0x1e543a9878b0ec6) (w 0x143c0e9421d8cba 0x22c400e8653033a 0x14e43fa419d81ce 0x32141fe80130832))) (q (q (w 0x14b40e888871166 0x1f543298515003a 0x22aa0e9c0e7033a 0x1f540e881d3043a) (w 0x39c44388b1033a 0xa0c11c40e7803a 0x4dc09a806f10b2 0xfe4296885b0a2a)) (q (w 0x119422385dd174a 0x2f4503887b1832 0x7430f8653190a 0x24044a7808b10e2) (w 0x1c8c3c587630f1a 0x21d443e86550f2a 0x6842b040e781ce 0x22ec2fa806e833b)))) (q (q (q (w 0x17d41fe406f8096 0x12c45d806f0a2a 0x194c00e80e7115a 0x225409b8e1a803b) (w 0xb8c1c18b330356 0x310456583d10a66 0x1c143c6406f8a06 0x74037820b0caa)) (q (w 0xe0c354880281cf 0x3104565853305c6 0x1e5c34a8c2d0a06 0x186c19f41a18caa) (w 0x74e6208acb07a2 0x68446288c103e5 0x51c00e809d01ce 0x1d8425389fe81cf))) (q (q (w 0x248c2818c41121a 0x19543c6894f01ce 0x1ba073c01d0aba 0x24943fe8a8902fe) (w 0x74073887d0a66 0xe0c31988c280df 0x2b0a073c7cd1596 0x107408684c7094e)) (q (w 0x5fe1fc8d871a5e 0x1bfa0d0c5330039 0xc241c1807b0bfa 0x24e20f9cc411596) (w 0xd5c3e287fb02fe 0xe0c300807b075e 0x17b456583d103e6 0x253c3cb87110342))))) (q (q (q (q (w 0x1e34073878b0ec6 0x39e00e806f0cba 0x1f743fe807b0831 0x2740a180e70a66) (w 0x1e344a78185003a 0xa03dc06f0cba 0x2114484813f0556 0x17b43ff87c512fe)) (q (w 0xb9c37e8c490a66 0x19743cb8695185a 0x7403d8c2d087e 0x1bc32e87970d2a) (w 0x14cc21b83488007 0x27400187d71182 0x1e344a78185003a 0x1fba001c06f0cba))) (q (q (w 0x310422f853304fe 0x19743c6894f030a 0xc49187cf10fe 0x2daa001c01d00de) (w 0x11e4599820702ae 0x31041e881d305c6 0x1be2a985030142 0x1e945778ca50cdd)) (q (w 0x24fc1cd81ab056e 0x1f341d783ad1aba 0x180468f82b308e6 0xf44158845f0706) (w 0x15744008c411596 0x350c46c407b8aa6 0x157456582b10706 0x39e32e87970e22)))) (q (q (q (w 0x19bc0538c550519 0x24fc0d588a1056e 0xacc23983af075a 0xf4429983831a3e) (w 0x6d2053cc411596 0x39a0abce0d04f6 0x1a54388807b1a92 0x1d8c3c6894f0f2e)) (q (w 0x19743c9877f0f16 0x1ec05387e280f7 0x1ee32e87970e22 0x19bc3e6839b0b99) (w 0xac422f86010566 0x20046208acb07a2 0x189a073c5530aba 0x2ac42f281c3039e))) (q (q (w 0x117c300866f11b2 0x31041e882b10a66 0x2c4c18a417f8aba 0x31406b85e1040e) (w 0x29542f2826909d6 0x15741e886010cde 0x6dc01a41a18aa6 0x6d63cb8711006b)) (q (w 0x1ad40bf81cf8cba 0xd3407387930efe 0x24043c5876300f6 0x1e5c34a878d129e) (w 0x21b20bfc06f0cba 0x39c0bf82b10342 0x1e5c34a807b069a 0x1d8c3c68901129e)))))) (q (q (q (q (q (w 0x1ee037865d0f16 0x177c12e841f0a61 0x27403d87df0286 0x1e2c3b187970d6a) (w 0x1bc32e87930efe 0x361c033826880f7 0x1f743fe819f0386 0x253c03d88df0a66)) (q (w 0x1ee037865d0f1a 0x35c4e68b0302ad 0x3a402d87d70386 0x1c4435a80370692) (w 0x196c3cb82b10a66 0x1ec46288c11116 0x1ee001801d013a 0x7645c6862b02dd))) (q (q (w 0x327206bc50301f2 0x1bc3e740e78c86 0x216449f81a082af 0x2b2c1e882b10566) (w 0x24044a7815710fe 0x19543c587630f1a 0x7403d892310fa 0x1c4405340038006)) (q (w 0x3ea03dc6550f2e 0x11f46ef864f0356 0x312a053c503026e 0x31421281670356) (w 0x18f4053885f108a 0x1bf42a98a310a06 0x2b2a053c6570f2e 0x195c3cb871115d6)))) (q (q (q (w 0x2d42053c0a70faa 0x29e05380fb86ae 0x2843fa8b4710bd 0x29c2a98a3101ae) (w 0x28600e800310ea 0x29c050807b0fa9 0x1ee00e800310ea 0x18a40ac82bb1c19)) (q (w 0x217c5c88a550386 0xe0c3008c4d0bca 0x2b2c1e8866f0562 0x1dfc45b88871166) (w 0x1c4437e86b50ec6 0x19743cb878b0f26 0x1ec1a6806f0faa 0x22c443a801d014e))) (q (q (w 0x7e45b0406f8006 0x9bc181891f1c42 0x12dc34786470c86 0x249c08681230252) (w 0x100444380eb10be 0x1a5445887631156 0x3ec32a878b0f2e 0x3ac158885e80f7)) (q (w 0x1bc03d80a19156 0xe00e800310ea 0xc037c3f70031 0x321400c4003803a) (w 0x1ee1ae80e8803b 0x2ab428f854b04a1 0x4640db85a71766 0x1f1c3ca87230802))))) (q (q (q (q (w 0x29e32a878b121e 0x21b42478bb90fd9 0xabc1d340d790c6 0x32ac5308399055a) (w 0x35e001873f01ae 0x3ae3fc819b1005 0x252c16782170495 0x233c1c188ff0b9e)) (q (w 0x3ee02f86530cee 0x366442787830da5 0x7d407d853d0ab2 0x38c4e5897f069a) (w 0x253c3cb869501d6 0x1cfc02f865b0f1a 0xd0206bc00301ae 0x3ae20281270436))) (q (q (w 0xe646558377109d 0x123c26d879a81f7 0x148a091c7950ea6 0x49e3ec8cab0dae) (w 0x7bc35d81230fc5 0x81451a41238caa 0x50c093812306fe 0x14b426a800301ee)) (q (w 0x48e32980d70a2a 0x12840cd86bb0fc5 0x1e4c3bf8319000a 0x113412f41278caa) (w 0x1f644858117145e 0x1bf41738127119a 0x49e32a87970d2a 0xa1c0abc4a102f1)))) (q (q (q (w 0x141d181270572 0x1d4c3cb86b50632 0x19543c9877f0f2a 0x164c1e68012824f) (w 0x48c296812682b3 0x194c06b85150006 0x3cc167806081af 0x8842e7831704a6)) (q (w 0xe1409c82051112 0x12d4482837f160e 0x18609d865305e6 0xa9c3c18cd710c9) (w 0x274402f80f1077e 0xc06b82db0076 0x2f43fd40f192da 0x27d420d825c8247))) (q (q (w 0x48c07184c90ad6 0x37ec65e86d509d6 0x23fc0d5826f170a 0x187c1d183bf078e) (w 0x1d8c3c68901129e 0x1243ca87530f16 0x1bf401d83bf0706 0x15aa091c6590f2e)) (q (w 0x1e543a981230f7a 0x196401d83c70356 0x2c3414c88c88247 0x48c6f388cd1196) (w 0xf1c1c181df0092 0x1e5c37e803b077e 0x21402f80f10cb2 0x35c16d89d1028e))))))))) (q (q (q (q (q (q (q (q (w 0x354c3e640f18006 0x195463086ba8247 0x48e26a81430246 0x4c3ed85390b15) (w 0x253c1d18c85017a 0xff418e86550f1a 0x3c428a81230a5a 0x2f600180d70ca6)) (q (w 0xff4586813f1191 0x2f43ec86550076 0x194c06b80f10a2a 0x20840a240bd8006) (w 0x288c0d683e90886 0x1e0c22f87ed0742 0x21b46208acb0a66 0x13540a185530746))) (q (q (w 0x1a5435a836d0be2 0x1e34480894f0f2e 0xb2c32a878b0ec6 0x26bc1d040d78782) (w 0x2b2c46c8783096a 0xe8c2f8806110ce 0x1eb41b685530aba 0x7741b7809680c3)) (q (w 0x18606b8060812f 0x26e18c80050135 0xc05e80b300c1 0x1fd200ec0bd003a) (w 0x22dc247873f1772 0x186001801d115a 0x2dbc010801f12fd 0x6e4656401f804e)))) (q (q (q (w 0x22dc45680030732 0x9e00e80610faa 0x323c05ec3831bd5 0x217c17381b9176a) (w 0x22dc03087d5004e 0x19543cb86fd115a 0x27c43da4027803a 0x6cc01d83c703be)) (q (w 0x1e543a989d10fea 0x4a030c2db0caa 0x18c33b808d0ab2 0x1ed45e983831aee) (w 0x104408b8bb50206 0x14543ea852d0372 0x354c42f82e700c2 0x19543cb86fd004e))) (q (q (w 0x7445680030ca6 0x14542968158804f 0xc329802700be 0x7400183a3080e) (w 0x9e0eb89da803b 0x6c01384350fed 0xde414e86310c7a 0x1e5c35a88c10006)) (q (w 0x123c32a87950ea6 0x18600e804b118a 0x26a046cb750599 0x2343eb80dd027e) (w 0x1d4c0308037003e 0x1ad434a894f0e46 0x1e343ca88bb118a 0xc32a804b0f2e))))) (q (q (q (q (w 0x18600e86530a1e 0x18430f809d02e1 0x18600e80030746 0x9c64781b30fe9) (w 0xa74318801b0b42 0x255c6de409b915a 0x243c0a3809b10be 0x109c031878b0ec6)) (q (w 0x1c8c20088ad091e 0x2fa204dc6550f2a 0x83c50682c10296 0x14fc34586e51126) (w 0x1ea403586cb00ce 0x8c04d87d50292 0x123c1c98dcf084e 0x100445688870746))) (q (q (w 0x1d8c48787970d2a 0x1e543a987230f16 0x1ae32a87930efe 0x27443fa85a112e5) (w 0x241c3ea409b915a 0x1ac45b82db0136 0x1e2c3ca890f0ea6 0x22ac45684010caa)) (q (w 0x194c28780611162 0x101a030c01d0006 0xe8c0308277013a 0x1f5a030c01d0006) (w 0x22ec460888b0d3a 0x195402587970f2a 0xc030805f003a 0x22bc0dd865680d7)))) (q (q (q (w 0x12d45838385042e 0xeec42f409b85e6 0x22c445587d50136 0x18402f801d00d6) (w 0x7045e9406b8006 0x217c26f8621023e 0x244c3ea809b03ca 0x9dc4928097013a)) (q (w 0x74030805f00d6 0x122462c40038006 0x171412d83b4803b 0x1b6c63a838d070e) (w 0x1e5c3888bad003a 0x2e143c6894f030a 0x1860df87950ea6 0x1ae02586591182))) (q (q (w 0x25e002848d0f3d 0x24fa04dc5570a45 0x215419485870442 0xbcc1b38873136e) (w 0x3c62ad869e81af 0x2334091c0350fb1 0x4e61f3881e824f 0x16541ed864d03d1)) (q (w 0x92209fc5e50b36 0x4a0a4c3271a02 0x52e69e87ad0a72 0x22420b7c5570025) (w 0x301c4278b2f069a 0x1f2a0bfc3991956 0x1a540bf4185896a 0xd4c0668682833f)))))) (q (q (q (q (q (w 0x40a066c9870e52 0x45c50241a1818a 0x2dbc3518232835b 0x253c391875307d2) (w 0x1e5c3c687950d2a 0x218c4328a250caa 0x14434885910da 0x24040f880608377)) (q (w 0x2c20e0c6590f1a 0x1a0406884ad0242 0x6f4023806d0d36 0x123c5238b6f032a) (w 0x35fc0e08a070556 0x1e5c37e878b05ce 0x11e32c87950e46 0x220c46d81bf0ba5))) (q (q (w 0x1e3448081f1008e 0x121c20540478cb2 0x1c6434c8af100da 0x484345867d19f2) (w 0xe2c3bb804d125a 0x2344026c3e91522 0x11a058c8791192 0x13542ce80b10abe)) (q (w 0x1e5c34a86fd0abe 0x1e54391878d129e 0x6ec32c87930efe 0x1952023c0050abe) (w 0x2164436886300c2 0x104c50840b190d2 0x15e02b85b30b6a 0x2c2068c48f0339)))) (q (q (q (w 0x184c2de41958336 0x25bc50a82910092 0x1c4454881bf0716 0x66e32c87970dfa) (w 0x1dfc250859d1106 0x2c40ca86590f26 0x9cc2de41958006 0x25bc14883af0092)) (q (w 0x67654881bf0716 0x46c209863b02c9 0x24b43dc85b5021a 0x2a441c58777042e) (w 0x181c34a86fd05ce 0x30b43fc857f11a2 0x23220ddc69510f2 0x1f6446881bb009a))) (q (q (w 0x1c8c3bf819510f2 0x1e4c37e8695129e 0x19643cb878d0f2a 0xc2ce80470162) (w 0x542023c4d5000a 0x1a5435a82e7022e 0x6d2026c6590f2e 0x19643c6890103e2)) (q (w 0x167402680450b06 0x105c43c40458006 0x11c0a380f7008a 0x1ac4214045800a) (w 0x1f62026c045008f 0x114026806b84aa 0x23041ec88ba809b 0x22c02680dd043e))))) (q (q (q (q (w 0xc2ce8045006e 0x4dc3368396806f 0x157c2bf84150452 0x13603087e2808b) (w 0x13540a180450caa 0x167c2c640b18632 0x37ec4ba86d5056e 0xf840df8c19197a)) (q (w 0xe0c137806111b6 0x270c197868f0c7a 0xc6426a8143026e 0x1e34480894f010a) (w 0x13432e87950ea6 0xc11480b10cba 0x13618c84d50286 0x135a058c40d0b6d))) (q (q (w 0x2c40a8c4f90ce2 0xe0c3888b9d0ff2 0x2724197864d0f2e 0x4dc6dd80450caa) (w 0xc114804d0fb2 0xfe468e8a3e809b 0x2724326887b02a2 0x4dc6dd8045065e)) (q (w 0x220c43c87cf091e 0xc01b8229009a 0x1360a18060808b 0x26dc03e864f0661) (w 0x2f2c170857f0bf2 0xc030c2290abe 0xc6426a804c8163 0x30ec0a2404d8cba)))) (q (q (q (w 0x13446d8dfb07c2 0x361c69780db0086 0xc6426a814303a2 0x253c3cb869501ba) (w 0x1e543a987230f1a 0x2322026c0b10cba 0x1e344a7804d19ae 0x13606e80b10cba)) (q (w 0x134438871510f1 0xc6426a8143008a 0x11c0354037806e 0x222c4608714808b) (w 0x12c45d4047813a 0x22c0228047009b 0x11240014037806e 0x24744364045806e))) (q (q (w 0x140c09b8df0808f 0x231440380a28117 0xdc04e80451246 0x2dc28e40378006) (w 0x32145ae801308a6 0x11632c87970e22 0xdc00183810c16 0x273c104866e8147)) (q (w 0x321417f40b18c16 0xc01b80a30c16 0x18e424d84588147 0x7343db82dd0c7e) (w 0x14f432a87950ea6 0x182c04e88bb0ce6 0x1a9a05bc0030702 0x4bc1ce863d0ace))))))) (q (q (q (q (q (q (w 0x8a44908d150652 0xda06dc60b0702 0x28c49180a3016e 0x1084169849c8147) (w 0x4be3058673198e 0x218425e809d00f5 0x28c25e809d025e 0x1fb201bc003006e)) (q (w 0x123c39f82a70772 0xdc4368a250f9a 0x1522051c6530ae6 0x327a097c953088a) (w 0x1fb430082b70366 0x1e0c4a98675077e 0x3dc051848f0e7e 0x28e01b800310da))) (q (q (w 0x4be2d282f9025d 0x28e01b80030146 0xc05186cd10c5 0x18043a040a3806e) (w 0x5164a98675077e 0x1400f848f08ad 0x1c8c3cb86950632 0x19643c9877f0f2a)) (q (w 0x252c024892d0242 0x145c08140498706 0x1240a241218fc6 0x1dfc3cb86fd0b3a) (w 0x28c00186590f26 0xa244014049806e 0x124088873f119e 0x19643ca8753006e)))) (q (q (q (w 0x155c2db853a8223 0x289c4a988cf138a 0x4440248120828b 0xdc00186d10146) (w 0x2d7418680128093 0x282c02440a38c16 0x6201bc0370006 0xde0018037100e)) (q (w 0x156c11e868707a5 0x214c08484f705ea 0xdf407c82ef1316 0x35c00185f30093) (w 0x185c6db4111806e 0xbd42ad83d304da 0x262c429810909ee 0x4861be80f905de))) (q (q (w 0xc06b81110be6 0x35c07b4111806e 0x4a088c0370222 0x65664282df16ba) (w 0xc08881b58c16 0x26c5944111806e 0x81c33f812d13e6 0x1fea04dc57f0abe)) (q (w 0x5820ddc8db17de 0x1240dd878d03ea 0x44418c809b0caa 0x20fa0e0c003006e) (w 0xc3a0e6c48f07c2 0xadc0e641d385ea 0x24fc08441cd8492 0x734115822507a6))))) (q (q (q (q (w 0x1e5439181c10186 0x91432a87930efe 0xc6404d80490376 0x70600180370222) (w 0x37ec2618c3b0001 0x73640183e10396 0x261c19c83e10001 0x2e1400e80970c26)) (q (w 0x4e40df8b030716 0x6ec0e681c10af6 0x1e2c00284d50b3a 0x1c8c4a787970e22) (w 0x24040f887950ea6 0xc6404d86550f1a 0xc01b80490222 0x1fbc24784348383))) (q (q (w 0x1e543a981c11106 0xc01b80490caa 0x19540b0878c8093 0x7ec362806c8383) (w 0xffc23485e91aba 0x121c0108a3f11d2 0x20ecc3e108c2 0x7040ec8a1b1042)) (q (w 0x21e446888c907c2 0x13542ce80490383 0x1c8c4a78147000a 0x7c43c9877f0f2a) (w 0x26c32a878d1202 0xc01b81110632 0x42408583d28093 0x16c42da822b1576)))) (q (q (q (w 0x7d424c80968217 0x42c2bd8d71037e 0x1c8c2478a3f07f2 0x1e3448081f10f2a) (w 0x73400180370caa 0x1426a859d0376 0x1e543a98723129e 0x19543c6890103e2)) (q (w 0xdc09083190136 0x119c00040978006 0x123c50d85611042 0x25c441887b140e) (w 0x253c00284d50b3a 0x7c43ca87530e46 0x26c32a878d1202 0x70400180370632))) (q (q (w 0x1c8c3bf81f10092 0x1e543c9894f1202 0x51c04d86550f1a 0x135401b80030b3a) (w 0x1260888319000a 0xc6400281790fb5 0x1e543a987970d6a 0x19543c6890103e2)) (q (w 0x20840ec8000812f 0x253c6348a1b02c2 0x14000c3e11202 0x1e54391878d0632) (w 0x167432a87930efe 0x24040f8809b89aa 0x157c04b86550f1a 0x306461d83428217)))))) (q (q (q (q (q (w 0x4863f183e103a2 0xc6400280970216 0x1c8c4a787970d6a 0x24040f887950ea6) (w 0x42e2af86550f1a 0x1408581571c4d 0x1d4c3cb86b50632 0x19543c9877f0f2a)) (q (w 0x48e09188788217 0x7c43cb87110216 0x157c32a878d1202 0x357c527880e8217) (w 0x27cc29183f30aae 0x15fc10385970cfe 0x7c404d812082af 0x24043918753012e))) (q (q (w 0x1e343ca86b5129e 0xc6400286590f2e 0x21fc0bc8e26812f 0x1ad418c8005012e) (w 0x19543ca87530f2e 0x25c0f88122812f 0x1e5c3c687111202 0x42c18c81570caa)) (q (w 0x44402486530a2a 0x6d2024c003006e 0x1260018049006e 0xe0416482250049) (w 0x8a41b3879c804b 0x222c000409785e6 0x646288771182 0x445e805b06f1)))) (q (q (q (w 0x1d4c3bf809d1182 0x1e543c986b50e46 0x167432c87970f1a 0x13402480370006) (w 0x2dc43b40018092 0x60008049013a 0xa024c2f30b49 0x1fea026c001028a)) (q (w 0xf8456b409b8a4e 0x21040ac84b50136 0x253c480804d03e2 0x1415c86590f1a) (w 0x17c07b86530a2a 0xc01b80010092 0x81c0968360809b 0x28a04dc57f0abe))) (q (q (w 0xb6c305838108a6 0x2de25a80be8147 0x19643c6809b1192 0xdc00080a3009a) (w 0x2dc3c6404d8006 0x26c0258655117a 0x13400180370002 0xde00184490003)) (q (w 0x27400188070f11 0xf5a000c0370002 0x217a01bc99307ee 0x1674030804d8336) (w 0x21d445688b30006 0x2a1c3fa40618002 0x104c5ce82d10132 0xe0c1cf87b5081a))))) (q (q (q (q (w 0x1a3c31e898502a2 0x270c326864f065e 0x22dc4568dbb026e 0x1e543a987970e22) (w 0xc11480010cba 0x26463487d48133 0x13400088ad116e 0x22b445980030b3a)) (q (w 0x136000887500c2 0x22ac32c8bbb116d 0x40268875115a 0x22dc06888ac809b) (w 0x217c32c87950ea6 0x4001804d025e 0x8a41d38266809b 0x3242f140618732))) (q (q (w 0x45c53486a517a6 0xb9c0dc8103016a 0x19643cb86b50dfa 0x26e1c080b08133) (w 0x21d2058c003009a 0x182c00080a3008a 0x116001804d0702 0xb9c02287d31155)) (q (w 0x217c32c87970dfa 0x21d2022c0010162 0x1341c080451552 0x22a022c0010006) (w 0x16bc001404d8aa6 0x2e4a022c001008a 0x419e408b891e 0x15ba058c001115a)))) (q (q (q (w 0x5142ff82810342 0x22b42c98a49096a 0x12442f805f0faa 0xc02280b110ea) (w 0x368c15c40498002 0x25c42f897110ea 0x22b40008003008a 0x12602480011156)) (q (w 0x28204bc0030892 0x404b8049008a 0xc02281b50093 0x26dc2b382a0812f) (w 0xbcc1148329073a 0x25c445540a18702 0x124050885f012e 0x44568003008a))) (q (q (w 0xc0228049006e 0x1e5455e8494806f 0x6ac24188ad0cb2 0x1f5423d8bd7092e) (w 0xdc43a805f05b6 0x217c04b88ab0702 0xc02280490142 0x26c46cf40018002)) (q (w 0x30c201bc261073e 0xcbc195867b030e 0x15c5434037806e 0x12605c8c8e808b) (w 0x15e1e88b330031 0x1b6a04bc1450f95 0x2865c28dfb197a 0x19dc64282df02dd)))))))) (q (q (q (q (q (w 0x654308893e8163 0x1bb41a540b5961a 0x2de27f84b314a2 0x13cc05b810d178d) (w 0x13fc25985350b86 0xc8442c40b78002 0x2da05fc86d10c6 0x2fc32c87970dfa)) (q (w 0x148c4238a50816f 0x2dc30e84550b86 0x2de00084ff0a5a 0x218c42c8c690f99) (w 0x1f8a05fc0b710da 0x2dc05f825702ba 0x19743cb8711024e 0x220a05fc0bf016e))) (q (q (w 0x1e543a98879141a 0x6e405f80d18cba 0x2dc05f88790f9e 0x1c403b860c816f) (w 0x2a646bf87e280e3 0x454c80b90002 0x12602487e280ef 0x341a03bc077016d)) (q (w 0xe5c32685cf0406 0x5f4113868f15b2 0x4dc00a800f19aa 0x43298a1d09fe) (w 0x14f42e18049001f 0x170a00ac0b700ee 0x3e0008a99001e 0x2dc00780150fb1)))) (q (q (q (w 0x1a2438186f2802b 0x361c08a810f00d2 0x1a5438887851a5e 0x358a024c65d0f2e) (w 0x35c63488a30832 0x135418c81430002 0x1de00a81d1016e 0x36b205fc10f0265)) (q (w 0x50c44780d70832 0x2e400084d50632 0x1dc00a80b7001e 0x5629a8000801f) (w 0x1f3c43c81b901a1 0x3c00080b71532 0x5b40d586ce80ef 0x287427f813702fa))) (q (q (w 0x1b3a068c0010f9e 0x1dc29e80d10372 0x3e05b800f10f2 0x321403bc5250025) (w 0x9c42ba40b78a6a 0x10b4423840281a3 0x4259800f09f6 0xbf206bcbc5001f)) (q (w 0x11e432884f90176 0x19dc3398581072a 0x2ee61984b31a7a 0x35e06b800f0002) (w 0x155407bc4cf1219 0x35c25981851866 0x64a007c001001e 0xd9400740d78182))))) (q (q (q (q (w 0x1d9c6cb400f8002 0x405b800e8207 0x155c00a8012801f 0x6a007c00f0ab2) (w 0x27a00ac8551342 0x27e25984ff0202 0x6a40d380af02ed 0x270c31e410b8126)) (q (w 0x4461c082290c6e 0x198a08ac13702c9 0xba40c6412189d2 0x1c3c3578a768247) (w 0x1b0408541278e16 0x46c3ab86b7150e 0x171436e845f0a8e 0xafc15d825b0f86))) (q (q (w 0x23ac0c1855d056e 0x1822085c355037e 0x1d4c050801d0efa 0x1c1c3878adf122a) (w 0xd54085896f0896 0x23ac1738123127a 0x1a543c240a1837e 0xdc41d4410b8e22)) (q (w 0xc2c46e83db03ea 0x26a406e8df716fa 0x1102091c3af0e12 0x45c56e412d8bde) (w 0x218c090868e8267 0x11e02387e28243 0x19220a1c1370ba1 0x7842ec4151856e)))) (q (q (w 0x245412f8a2e82af 0x17435686ab1352 0x6e41738117035a 0x29145c0815282b3) (w 0x4ec1cc801482bb 0x2cc165886e802b 0x16ea0b7c8850277 0x1cfc44241778a02)) (q (w 0x714676875682f3 0x4bc437418581aa 0x309c0148a2e830f 0x12b41ad89a9122a) (w 0x17452e86ad0d56 0x33f41c8838f14c6 0x14cb9f022e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,15436775545),(2,1491011),(3,2040039),(4,11806353092076257116189),(5,8855464088258764832928),(6,933433086857085603257308643353),(7,1761401),(9,14631420108),(10,1080982121022414980),(11,119860593524871),(12,1843406),(13,9798992004),(14,1585329197751590944),(15,812181757523940812705887592453),(18,132506654728328),(19,7969862720892540354693),(20,144296839109091880320597726069313740414996),(21,16711860310),(23,14295179351),(24,117108995416116),(25,762659319474420824110318911492),(26,11806461201007503663129),(27,72544035679068984404533398),(29,16174817469),(34,2676405244246220165400376275472668703635677320),(35,72542264476329302475415605),(36,2454434025279854961002930810069012),(37,8120885333),(38,1013428125940629657),(40,8560127016499953066036),(41,614075084644440797446239076404),(42,100609676443681),(43,123709555400854),(45,1031441972680376372),(46,25691887514817985297719318),(47,12953264180),(48,127006546518169),(53,123159664394264),(55,1974497),(56,131951194415241),(57,1535850074990051360),(58,1004369244941197344),(59,14295875788),(60,10268778629),(61,1085491219616415799),(62,1017928976788996268),(63,123709488111769),(64,5760466794301891623963564903137297),(65,127008962437172),(66,548888),(69,193521630584897),(70,12987471704324922155094),(72,1657386790648520749),(74,999917324843769927),(75,72543998794588037716648124),(76,36573769616019020713467929),(77,16175128759),(78,712789),(79,968391031631585332),(80,1520415180202847955513555032376843922917442338314789494804),(81,132506655056065),(83,36574138577933638279110681),(86,983027153798351774229889196038),(88,132505581109300),(89,15101075511),(90,132506520838196),(91,16174997717),(92,123155503390753),(93,594280740282933132886992666677),(94,778303),(95,3568273057008357710963401692836658060894191620),(96,1040450275608510671),(97,90170222338100),(101,122416283404793580322078724),(102,11053788194325089048065172304459215672598304178180),(104,122105418783589787157012517),(107,8855477605656193310930),(109,132506654793881),(111,30528513139489035794980869),(115,1612350795918499919),(116,125359426814007),(117,207264854499335),(119,84122639949876),(120,1085495065156059188),(121,1080950232232017972),(122,117107988783156),(123,968391031967572117),(124,86321931657268),(125,1080990367359623325),(126,84122639835188),(128,117108257234996),(129,3568500366793346693032449944603239852265381894),(130,117108525670452),(131,117107988668468),(132,103364361756724),(133,15975173130948329078804),(136,1085494518219202713),(138,7932924198398115086472),(141,10268844169),(144,75263897416776613951701046),(145,41210956227178173613104252750047477785),(146,1117023563901665400),(147,11843287130214052151321),(150,1085498367449628848),(151,15503728823),(153,2398346975799809409049),(156,13134590742771008184397),(157,136354542919800),(158,391848905400557597),(159,841869352861051788079726764084),(160,117659959230615),(161,7969961814378463600793),(162,72544072604087278695514305),(164,7047507517102942773384),(165,8855473109203391357085),(168,438256465979047411183517958173),(171,1013428673683046545),(172,262472607915861026183003209753),(173,117658012811350),(174,983009018435182895615164170244),(175,16711688345),(176,229254953082916),(177,8486470648442398122121),(183,136354542321728),(184,117655261069376),(187,136904567431383),(188,1116979029519302720),(189,3726679198784576192529),(190,972895731307323527),(191,93096143583415856485802004),(192,1008892088639037473),(194,13023838195442925150233),(195,1117019714133884982),(199,3468280650073100206105),(201,16107872462),(202,132507124817972),(203,3210026233041367859229),(204,28412966809694823700963348),(206,792375320804832673815572439093),(207,130875075446373018195370004),(215,7221384604042931439805398318759940),(228,117662039351392),(231,544993833390628889),(233,103366643712052),(241,9150553418602596302968),(246,127554490237064),(254,1315106069726666756),(255,118209782014004),(256,11611185285),(257,15369347237),(258,11074052148),(259,15369281588),(262,1031448572636536884),(264,117661972496408),(265,463926292660912148),(266,59157542111500487125363482126794883076),(272,12282355879),(273,11745419399),(274,15503581351),(275,12282290311),(276,15503646887),(277,15503515783),(278,136353804124245),(279,1116972981668618360),(280,136353804877944),(282,131956362297532),(283,1035932929870848134),(285,11208532105),(287,252565763055637102942576877574),(288,124825760303293564682100750),(289,11879620745),(290,128103373414452),(291,100616454529047),(292,96768164659336),(293,127555161342116),(294,1585389670891126816),(295,14295875719),(297,127555161325704),(298,123159664861280),(300,16711606324),(309,14647097636781151133702),(310,12483674284),(314,544995482657988640),(316,31133049903826639631097878),(318,1116971880478351369),(325,8449626719135353315380),(331,4169401045559495942176),(333,544996581498593327),(335,117659958190103),(337,8560325178182092259462),(342,1080995317645164718),(354,12953460911),(355,122114716113760614338707462),(356,16174686383),(358,117660697493590),(359,12953460909),(360,11879686289),(361,16174686381),(363,15238334719805694337078),(364,131955691102391),(365,16174817457),(367,16174915636),(373,730469250420861735095045865478),(376,1031441424602669108),(377,12282388532),(378,12550823988),(379,972894627433701428),(386,30528955996461392325713942),(387,8892299034558830247988),(391,103366039732276),(392,103366039601204),(393,97867541938228),(394,846774597487591476),(395,103365100077108),(401,9187505487084369928276),(402,8892375604549931090124),(409,1396149423549374486),(410,9150287705672744706081),(415,8855464081661560799406),(418,125906363514932),(419,74958714018894321384169534),(431,32038784983802034472189980),(433,106115691372716),(435,12282339380),(436,12685107252),(437,2040049),(439,106115556941876),(440,16175145189),(441,8264843990133075779605),(445,12684992564),(446,12684861492),(448,16175145191),(450,125906699345972),(466,1026939476591665204),(469,1974465),(472,11806208974138932330528),(475,959370086669557812),(478,123155570753623),(481,1121512867729973332),(484,8121049175),(487,436899197472735254),(488,15973753047),(490,127006345191574),(494,132506520780973),(495,1477236209624916038),(501,99143871148965503038455812),(502,959348643239198744),(503,1697904891965546503),(506,8412688192241069621380),(509,436896997912608790),(515,123709285892160),(516,463918594066161671),(529,3136252767544002420756),(536,32040297616814429253722118),(537,15053020595190753755202),(540,1085495069047840807),(541,113809252466820),(542,123159531085980),(545,108209191496116877589159943),(546,12953510061),(548,15503990999),(553,1085498367650930864),(558,131957302001805),(561,103372308125947652242915350),(568,136354408833144),(570,7637744768020833730696),(571,841831267048690502641673101332),(585,136904298430492),(586,933479635962138212448499851289),(591,72845344589564887233036424),(596,4169401045560502517777),(597,3136239259495443111965),(602,12953559092),(607,1396229689777250357),(613,1878047777884643348),(617,136896043286552),(627,123709420126292),(629,1603340847884836949),(630,3136176193705483616276),(631,14966907031),(632,8191322758108935364761),(642,75264487717094423462051996),(644,5571209477225103900701),(652,1004420378943668310),(653,136905305604302),(660,1589817401732931613),(663,1085497267937902644),(664,1261043633482833928),(679,1441187618577842201),(680,123709421002838),(682,125357278789684),(685,11611185204),(687,15638257893),(691,16174760113),(694,10268778631),(696,16712016101),(700,103372308125947652242915353),(704,15436906723),(707,103366039478324),(708,117659958976566),(711,8120885315),(713,13758898228),(724,963875881494413376),(725,9187487455635644801089),(726,2040037),(733,16711983320),(735,3800421128089433776153),(736,1080982672254869714),(737,131956362371276),(739,684613669652955160),(740,684613670659612725),(741,13825712212),(746,8560140531148065652900),(747,11806425149670294986797),(749,96725429056282854917644313),(757,1639371844329504812),(762,8892339555405772095541),(765,14295875680),(777,11806461178467313885216),(778,2398346975800010735636),(780,136904567349461),(784,954842291477094409),(786,954851641890349191),(791,881488572200653370440024850517),(794,28317776302992226065708179424734441930310205775876),(798,10268852361),(805,8449577176787116400692),(815,3800277004653611393031),(818,136904567333017),(819,34155733455306929922613268),(822,8523364136589280223366),(828,1121519462786007127),(830,1751936540138848260),(831,1044962122311327951),(833,1787965337157812228),(834,12544394014352011280404),(836,1823994134176776196),(838,1878060425020088388),(839,12282331286),(841,240188780329896535874383118361),(842,3547445),(843,544992186270933017),(848,1769972931565568044),(850,1261025489527685125),(855,3449113),(856,2951785314162053398536),(857,3514649),(858,3547417),(860,3416349),(862,3547421),(863,3514655),(864,3547423),(874,33853944744784538091667500),(876,1783483730447679532),(877,14942340130748496445506),(878,1819512527466643500),(883,3318085),(884,132504104444057),(885,26296350433634148407255060),(887,14942159953224739758086),(890,29319661219447290957545510),(892,69952773377026010453851045877095014422),(894,3547447),(897,14905446628856040955950),(904,3547457),(911,3449161),(912,3481929),(913,3514697),(918,103366375276596),(921,193520556580881),(924,3514709),(930,56823240201086359009001504),(937,3514721),(940,4464404830053214715926),(942,3481957),(945,3383655),(948,3481959),(950,132505044230327),(951,15237433991081509568537),(956,15237402456538739040278),(959,3481969),(961,15369511103),(962,96725429056282854917668884),(973,12953510048),(976,963876435411075158),(982,131956832166103),(985,9150409303414520447096),(991,51177428023221085793878941840464576518),(997,1080990369775624380),(1017,436896996771946521),(1028,13209264929289064030255),(1032,3800421130838347137049),(1035,117661972742198),(1036,31133049881308641494245398),(1038,4464548950739721256985),(1041,4169401045560502747161),(1052,1117015317564457080),(1062,11806425167262682374161),(1064,1080989267847708724),(1065,90170490822708),(1098,544971293200973856),(1102,13209409048328652177495),(1106,122058677108918),(1108,1116972980930379896),(1114,117660630065216),(1127,15369748673),(1136,544983388030165045),(1144,1441187618913443869),(1145,1540287703718486098),(1148,100616321007668),(1151,12953575596),(1152,3416421),(1157,11363577188362450542617),(1159,3383639),(1160,4169428084752600719427),(1161,117661972529180),(1162,3383607),(1163,69823804943402543954854023),(1164,1265545583842967574),(1165,18740379584583234373206036),(1169,117661972824128),(1170,126458200227942),(1171,1860043276791889942),(1172,116556286443604),(1173,1540282755446104086),(1174,1396149973036736534),(1176,1695934),(1177,11879686196),(1178,11363568183911840456729),(1181,508960088569397265),(1183,12685000756),(1184,1387141674270367780),(1187,240188780329896536974230421536),(1188,1008928926306238620),(1191,3416405),(1192,508960090045816887),(1196,436896997308899350),(1201,4169428084752130506777),(1202,3579028655863706599444),(1207,1441205211435032624),(1210,544971293200875552),(1211,2398346975799809384470),(1221,10537295924),(1222,117110606028852),(1229,34155954870293305093259286),(1233,123153423269975),(1234,262463237744553761984097697801),(1235,123159664599136),(1237,18135842874288826065534996),(1239,6936439698007452262425),(1243,12819292332),(1244,3579051200253008281620),(1245,8523368657784918950023),(1246,7895931627206777421888),(1249,118209782268051),(1250,1679548),(1251,8523413684433733386406),(1253,11363577188362450542621),(1254,10330469431197724491796),(1258,1855518784765788192),(1259,125358687854692),(1260,1080995317242536140),(1262,6247244621162348395399592877989894),(1264,463924093235265568),(1265,3579091732649788833800),(1266,32039670540121858879045636),(1267,436893148883714056),(1268,100617059221556),(1269,124807187562548),(1271,187472101801992),(1274,12544263398417475207174),(1277,12685000861),(1278,123159665344608),(1284,124805576818740),(1285,16175128769),(1286,193521630584864),(1288,16040190086),(1290,544988885588344887),(1294,8486470664936548933766),(1296,124259512541362),(1302,1477237307995709508),(1306,106115154346036),(1309,4169450602749797728288),(1310,4169419077552741859360),(1311,1477236208819634246),(1314,1787965337627672585),(1316,15839273012),(1317,7261894950865896364831164070223904),(1318,11363577184513824161817),(1321,3579028655863706583048),(1324,864776896871931929),(1325,1400637077976170504),(1328,15973490871),(1329,3136315805293932101652),(1334,1396151622304055321),(1336,1589824000614776857),(1343,1585320400987488321),(1344,29319919505397767626555414),(1345,124259109626003),(1347,4868332964280174423327107244474504),(1349,108210667235642776568061984),(1351,959370085729984564),(1352,1396151622304178214),(1353,29319661241973536102719517),(1356,999917329071923353),(1357,1022569605905532871670086443017),(1358,10883889788148015767558),(1359,96718234826099057001496593),(1360,127003794268213),(1362,34155881083312062117453853),(1367,972895731106570263),(1369,16711950549),(1371,106115489857681),(1372,16711950551),(1373,131404324462644),(1378,959372834509135924),(1380,9150553435095270719608),(1381,15101255870),(1383,2150098845719558013830939430526982),(1385,84628017399257081986621460),(1389,126457663250599),(1392,123709488275606),(1396,1260129593911829918435383096547992961105985552),(1399,131956697694380),(1400,1657386790648406055),(1402,8264825944947502260245),(1405,34155954870293305093447712),(1406,29319587432472646057697300),(1407,7896165777551680577589),(1412,9187455935386055524416),(1414,16175112380),(1416,1080981565830127687),(1417,122058677051444),(1418,1044962122310688903),(1420,16711852185),(1422,5608481308422950846488),(1428,999899183841443892),(1429,7084410015748688412725),(1431,12282380463),(1432,684603224292237336),(1435,14899077183),(1442,1783483730917580844),(1443,544971293066715165),(1446,1932106369059004441),(1453,4169428084752130695200),(1455,16175128766),(1457,153933775577095),(1459,1585329197751476249),(1463,1477242806694608904),(1465,3136252754899148898312),(1468,1261029338288168967),(1471,16711868629),(1482,1085495068914892964),(1485,1117010918779633784),(1488,1117009819402207352),(1489,59152937974807478921969944492704645156),(1493,1657428024549556304),(1494,1585329197751574560),(1499,15975303740284452683798),(1503,954863182198022167),(1506,14899749047),(1510,544994935452770340),(1516,1603340847884836932),(1530,16174776493),(1537,136353267556472),(1539,131956831928494),(1551,3136225745946238230553),(1558,11363577191111229612061),(1559,1085495069048881318),(1567,66526963695648),(1571,1396151622304153625),(1572,11437445232199360462895),(1575,7261379967809664439706084396597314),(1583,107605171299158485925003268),(1587,16711868569),(1592,72846562326913268172849286),(1594,1000352269977598010409617891360),(1595,34156213124710336557350944),(1596,16711950489),(1602,16174997711),(1605,977398225181523992),(1607,544997683829129248),(1611,262463238002884740209696759812),(1612,4169428084752130506774),(1615,4169459609949052469280),(1621,13893116087),(1625,972895731307823254),(1627,1531279404347662361),(1631,436896997979660308),(1635,15973408940),(1643,186923755413524),(1645,1121515609998917656),(1646,12617964804669589348377),(1648,9150292209824074612856),(1649,2150158270771006118225883240243209),(1650,954846144130785364),(1653,4464548950739855573017),(1658,84628017354219986402648089),(1659,10330613566177009647636),(1660,30830043577577798159613956),(1662,1261037034668236822),(1668,1657386790648389669),(1672,136353737719928),(1673,1013428126947401881),(1679,131957436235919),(1681,124832438024648248009474102),(1687,544953148775776276),(1689,1787965337627713540),(1691,972895731106570390),(1692,1657386792662081584),(1696,15168323635),(1700,1441187618913443865),(1702,136354542321748),(1705,16174817463),(1710,1657386792661819409),(1716,1085497268139319472),(1723,954848886466486293),(1725,11806425149670160703520),(1727,66528037576736),(1730,126459139735730),(1731,544953148775759880),(1746,136353737015324),(1747,10367565622014466637846),(1753,11806353092076257017881),(1757,968374537145335961),(1758,7261949488229886841417075192430608),(1767,1477237308465479748),(1775,7969961814378463568008),(1789,193520556679200),(1793,15089819494548301324294),(1794,116011228913830),(1797,7674638247921714298889),(1822,9150287705672744869909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722851 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea0c6c2d910dd 0x64c0c683190ab2 0x23ac17380288177 0x239406a81c5114e) (w 0x116c03880a48053 0x347c15682a903ce 0x1e6c23889490022 0x21bc5e2801514c2)) (q (w 0x2ec45c843d0052 0x4640288d30fca 0x71447781851419 0x20144698011030e) (w 0x23ac0ac40118fca 0x14dc45c81830746 0x563f288d30022 0x54437812f01f5))) (q (q (w 0x35a468840118022 0xb6c1b885ef002b 0x245431a8a628053 0x37c1c8838f06b6) (w 0x22e448d805d0d56 0x2e8408b8cfd11ba 0x23ac01d8c85161a 0x201406a81c5114e)) (q (w 0x354c437403b85ce 0x1f9446988e50076 0xee00880a30022 0x6e448d83831735) (w 0x14dc45c405d822e 0x172051c0dd00e3 0x234c01d80a30a72 0x2fd41b1405d8fca)))) (q (q (q (w 0xddc02e886f077e 0x4601d801105b6 0xa4c19d80af1349 0x6241da896502aa) (w 0xd5c06a80090bb6 0x1a405f403b83a2 0x259408581550086 0x1d5c38886b503a2)) (q (w 0x2214477848f16ce 0x17647588a711a6 0xe345a287031af5 0x2d8c344868318ea) (w 0x74402e80d90192 0x2d9c3ab87110d6a 0x229c469888511de 0x1763f2801111d6))) (q (q (w 0x48a051cc851a21 0x14a40e88565017a 0x201405b88b906ae 0x234c3f28011110a) (w 0x3214601401180ba 0x4602e8011015f 0x1f9202ec8850276 0x20141ab83350266)) (q (w 0x2a205bc2e700ba 0x26dc239857705a2 0x2b2c00c80570902 0x18c13e85530ce6) (w 0x1ab44e68155021a 0x21bc29588b90996 0x35419a8011016e 0x17440283570fca))))) (q (q (q (q (w 0x6429980108033 0x12cc64585c08023 0x440a384d51172 0x131407380808033) (w 0x1af44a787630f86 0x1d5c3a6874b03be 0xb140d98563078a 0x14f4472834d051e)) (q (w 0x1e0c0a28097180e 0x123c45388eb119e 0x201407184c111de 0x221400888d30032) (w 0x12e44e2853a80bb 0xb3c1ba83c709e2 0x158c29e867711fe 0x1d3451f83f90366))) (q (q (w 0x335c39b894f0e42 0x1304071805d11ba 0x221440280110032 0x6646988ef091e) (w 0x322c2b585291171 0x176008814709aa 0x2a624783570396 0x12cc0c98aaf12ed)) (q (w 0x2de17383571172 0x2dc05dc5290ad5 0x2a424783570396 0x93a05bc8ef11a6) (w 0x22e42598a1d1a6e 0x36ea06fc011026e 0x193469b84f515b6 0x80c2628599094e)))) (q (q (q (w 0x1d3446e894f0bfa 0x26e42b583db07c2 0x4dc34780df01c6 0x72c00880b710de) (w 0x23bc46980a9091e 0x35a054c019100a 0x2ec05bc8b90966 0x20141ab81cb00ba)) (q (w 0x234c477848f0032 0x1fc44240198152 0x1424570405d8022 0x1fc25588b880ff) (w 0x6402e82e706ae 0x18146ae407f900a 0x1c3435c877f0102 0x117c0718a9f0e12))) (q (q (w 0xdc56d88b90706 0x154c689804d15c2 0x23941ab88a711d6 0x55c3e1805d038e) (w 0x23bc0088503026e 0x201400c807f10de 0xc6a00cc0190892 0x1bdc242873908ee)) (q (w 0x272c26585630de2 0x13607182e70a52 0x17644283ab0031 0x13203fc0a30031) (w 0x2cac33b838b0a7a 0x2c342f7859b0406 0xd5c0e583a311d6 0x23741b884c907b6)))))) (q (q (q (q (q (w 0x30b4378873919ae 0x17403f88b901c6 0x62026c019100a 0x134469806f80de) (w 0x23c24f404d91ca 0x377c34781eb05a6 0x5f402c8839026e 0x322c50e8a991966)) (q (w 0xe8c00c814709aa 0x134437813700ba 0x46c25240598022 0xf74101825308a2) (w 0x28b203fc2d306e2 0x5d422786d5090a 0x1d740c4818b17b2 0x1cec39b86bd0e42))) (q (q (w 0x1fc46e8cd707c2 0x234c30f88a7190a 0xd5c09b868f04de 0x22e407181cb11ca) (w 0x13443788d300b2 0x44402801900ba 0xe0c0a88452809b 0x182c5af88b9024a)) (q (w 0x72c02680190146 0x16602e880511a6 0xe0402c811110dd 0x1bc02680190022) (w 0x3143428ce08033 0x254213404d91d6 0x1340b280630c7a 0x22e400c845f0ab2)))) (q (q (q (w 0x1d344a7801109fe 0x90202cc74f0e3e 0x2a1c02680930a8e 0x1d343a58059129e) (w 0x234c477848f0032 0x46c0b284ff1172 0x5e400c40598022 0x3b431e405d8022)) (q (w 0x282031c16d02d2 0x2b4135842b085e 0x312410d834f0db2 0xe2c54885d7075e) (w 0x1c4447588a705ce 0x1d344a787570dfa 0x23bc24781bf0ad6 0x13407384c480df))) (q (q (w 0x1564601404d818a 0xb4402c4037806e 0x166008801903aa 0x642548383006d) (w 0x4409b88d311de 0x4dc34780590f86 0x15ac45c806f10de 0x239400c801109fe)) (q (w 0x234c0df88ef091e 0x1c400c403780ba 0x58c026816a80b3 0x4dc0a1894f0ec6) (w 0x15ac437874d0e96 0x6fc01b805900de 0x123c47280190022 0xde469805d11de))))) (q (q (q (q (w 0x14cc01b80af0031 0x8ac48b40378032 0x15fc2af85b4809b 0x6fc4dc83e111ba) (w 0x31467084130456 0x22e446988ef091e 0x7541a3405989fe 0x21ba037c0190022)) (q (w 0x1bc1c1838b07aa 0x19fc022406f806e 0x582022c57f0abe 0x11446e8cd70602) (w 0x24ec1d782b70f86 0x454437838b12de 0x1d344a787570e22 0x22e402c81bf0ad6))) (q (q (w 0x4400c803709fe 0x23bc247805d00de 0x2134437404591a6 0x15b408d866d0f86) (w 0x15ac3ab8711008a 0x442478037037e 0x11646988ef00ba 0x338426284a71375)) (q (w 0x25bc4374059818a 0x1640b5856d0cda 0x1d5c3a68711129e 0xdc00c80110ad6) (w 0x2dc01b406f837e 0x75402c816680e3 0x1d343e1894f0236 0x1c4037856b057e)))) (q (q (q (w 0x640088045037e 0x174477848f006e 0x14e4251404591a6 0x25bc15b80ab08ea) (w 0x1f0c38881d5010e 0xe2c2b5893b0eae 0x78c31e886f037e 0x1740228131026e)) (q (w 0x6400888ef091e 0x14e4092401191a6 0xdc00880190c16 0x4422480368023) (w 0x1a5435e803a8023 0xde2d687da8033 0x2efa01dc9ef0991 0x2fa022c00702fe))) (q (q (w 0x1a5402288750216 0x1d5c03380690e22 0x221c506896514a6 0x6e445b848f1166) (w 0x19dc4988234808b 0x246c4d58383069a 0x293202cc2e7022e 0x24432386c903fa)) (q (w 0x132c3bf84c50196 0x1d440338695129e 0xf841f187570e9a 0x26e45068a530796) (w 0x1d74275405d891e 0x174022406f8e6e 0x67c39d405d8022 0x236c02c8cd710da))))))) (q (q (q (q (q (q (w 0x11a02cc0070b5a 0x27ec29d40478632 0x17942f5866f088e 0x1a3c3b884eb04c2) (w 0x7dc0868d330eba 0xc145b987370042 0x236c1f08cd70426 0x220c023886d0b5a)) (q (w 0x6e43d6804500b2 0x174451800711c6 0x4428084fd0372 0x188452d892c808b) (w 0x24c408b81db0706 0x27142e5885f0016 0x1c0a5837701f6 0x18041a68baa808f))) (q (q (w 0x15641c18673075e 0x172c388877f1262 0x21d45b387570ea2 0x22dc24781b9008e) (w 0x13f40228d7701ba 0xf8401b40458022 0x1f8c24780111372 0x1f141bb8ab6808f)) (q (w 0x6ac0de81b30f4a 0x1640df87ce80b3 0x42023c04700b3 0x253c4808215006e) (w 0x1f743ef856b0e9a 0x1f8c2478011000e 0x336c02380e500b2 0xde00884d5008a)))) (q (q (q (w 0xdd448581210a09 0x1794337834d06ee 0x1cdc34a875d0c5e 0x23241f084c90e76) (w 0x232c45685ad0cc2 0xaec5254045800e 0x15f45b980670f7e 0x1a5439887630e22)) (q (w 0x2e41f084c90e76 0x13ac2f2866f069a 0xf8426487370eba 0x11458485ad1192) (w 0x233444787d909aa 0x2bd446880071196 0xdc28084fd115a 0xacc19f40378022))) (q (q (w 0x42022cacb07a2 0x217a01bc0370cc6 0x319c00840478786 0x4d469b4037806e) (w 0xdac01b405d8876 0x2a8447240118022 0x1c609d88d2806f 0x10040e28a711419)) (q (w 0x4ec472880511a6 0x231c55082310a6e 0x1f94008888511de 0x4401b88c680ff) (w 0x20604e88b8806f 0x231c043c1d112c5 0x1f9401b88ef0022 0x14ac469403780fe))))) (q (q (q (q (w 0x231c040803700ff 0x1b6c16340378022 0x37ec1fd83cf11ba 0x100447588a70052) (w 0x35467a814d00ce 0x6e408c8885006e 0x369400888c70fca 0x1da43a5809d1172)) (q (w 0x1d1c3a1890f0d6a 0x15143f288e50af2 0x231c5508011118e 0xde44280710022) (w 0x2394200811912b1 0xdc4698011118e 0x444638aa10fca 0x1c62958230806f))) (q (q (w 0x21ba01bc011006e 0x18437e8d11097e 0x32642b488e50eae 0x8c444280370a8a) (w 0x23bc2478011118e 0x14dc0d9880480c3 0x18603080110462 0x2a043b4848b189d)) (q (w 0xfec20083cf0e86 0x23e46388a708c6 0x20140d98a0b11ca 0xa4374854511ba) (w 0x8c44638885006e 0x186030861f0022 0x4ac43784450d1d 0x231c0308885021a)))) (q (q (q (w 0x2cdc54f40618022 0x80403e40919aba 0x3814124864d0f66 0x8a430b8329065e) (w 0x227463b88e5056e 0x1514247867b0c02 0x46c3a58763121e 0x1d443bf80910f86)) (q (w 0x123c53f87570e22 0xd5c09e886f11de 0x18400888c70396 0xfc42e7407d806e) (w 0x924129803d0452 0x46c07f82010112 0x4a454e403d85a2 0x373c16b89e30962))) (q (q (w 0x229c20088f308c6 0x243c24788c70a8a 0x22a448b8d108113 0x1ecc196864d05f6) (w 0x46c03e89b7007a 0x22e41ab80910f86 0x1dfc3ab87111526 0x22447282290ea2)) (q (w 0x29fc3a5874f0e3e 0x4f443781cb091e 0x444638061006e 0xadc63b403d91de) (w 0x8042dc82490c02 0x1ecc27789c70c7a 0xcbc32682f905f6 0x239411485450652)))))) (q (q (q (q (q (w 0x1d3c38f80370112 0x23bc2478a7f0e96 0x18409e886f0396 0x1f601e8011118e) (w 0x46c05282850491 0x11c415b87c308fe 0x26dc4a38a9f1a22 0x8a401e807d0706)) (q (w 0x1c4438f808911ca 0x22e43ab874b0e9e 0x23bc2478a9314fe 0x21bc2a283570396) (w 0x444638061027a 0x2fd46634037806e 0x22e4688876d0c1e 0x4f44378037013a))) (q (q (w 0xde00888c700c2 0x8c201ec95110dd 0x4401b88050a6e 0x1860b788d2806f) (w 0x27401b8d4d11a5 0x219a01bc011118e 0x1f600384d3023e 0x1c2698cf510cd)) (q (w 0x1c4435a80188113 0x369a00ccb670eae 0x19da048ccf5023e 0x1ad41c18757049a) (w 0x1f404480d51236 0x123c5ad83a31662 0x348c35a82ea80fb 0x44c08e87570e96)))) (q (q (q (w 0x1514200899b0ad2 0x1c03e87cd10ce 0x21f203ec48f000a 0x22603e8007032e) (w 0x243c3b1871f1b79 0x1f3c3a5874f057e 0x1804048856b193e 0x246200848f0ce6)) (q (w 0x224048853d15f5 0x6442c408980fa 0x1f404488690f9a 0x66200cc005091e) (w 0x35408f891b017a 0x238c3f18b1110da 0xdc01580070032 0x64c28840198022))) (q (q (w 0x32fa03ec6631956 0x440158b3101aa 0x15f443d4089806e 0x278c3a58a9b0b5a) (w 0x1f3c43885450ad2 0x1b2048c4010632 0x19f41c18699153e 0x24d430080230cea)) (q (w 0x23cc44e8dcf0962 0x1a5448787630e3e 0x1d2c3a780430e22 0x24444cd89e30eae) (w 0x2441ab85450ad2 0x123c03e80890802 0x6400880370056 0xb642df88828047))))) (q (q (q (q (w 0x8c47187e3116e 0xac04e80070032 0x660d98011006e 0x1ff43e289631005) (w 0xdc008802b000e 0x6600c87c50372 0x274011cb1910e9 0xdc008802b02be)) (q (w 0x440158019032e 0x2c6440b4043806e 0x6401b80110086 0x10c0e580228087) (w 0xac00c815f013a 0xf0a011c0370022 0x2c6448940439632 0x27400c80430046))) (q (q (w 0x6601b80110056 0x232c200811f04f1 0x32ac2fd4023800e 0x16ac43c801113fa) (w 0x1ac3fc802310c6 0xdc008802b0032 0xdc008802a8033 0x1f540af88748047)) (q (w 0x1ae55984068087 0xdc00c8023013a 0x1f60ad87d680db 0xd5c008861510c1) (w 0x2062044c1c301aa 0x219a048c011053e 0x1c04480910dd6 0x70c06a8357006e)))) (q (q (q (w 0x2acc191406d80da 0x44044c09d0b5a 0x640368023006e 0x3a428685ba8047) (w 0xdc55988170422 0x1b601180190022 0xdc008808900f9 0x8e011801900da)) (q (w 0x8c00c8493006d 0x8e0dc8c988033 0x8a036c5370031 0x249445680430232) (w 0xac04e800700da 0x22da011c011006e 0x6401180438a6e 0x4401b802b013a))) (q (q (w 0x2260df8c988047 0xac0038c991249 0x4640e88011006e 0x27403688ad0046) (w 0x24600880370056 0xac04e8951008d 0x4410880370022 0x27403688ad0122)) (q (w 0x8c00880370056 0xac04e80190086 0x62008c011006e 0x1f52008c0110a66) (w 0xdac0084019808e 0x1db41924011806e 0x34e2011c535161a 0x1e5c37e829b1012)))))))) (q (q (q (q (q (q (q (w 0x1e4c3bf878b0ec6 0x4201bc0110cb2 0x35fc0084043801e 0xbc46240478372) (w 0x440078001008e 0x1b600789a6808f 0x1f5a023c0470022 0x3c26080470b8e)) (q (w 0x21da023c0110002 0x14ac02340918aa2 0x2023c0110002 0x2312049c0110a56) (w 0x3c3eb4095801e 0x22fa052c0110143 0x26445d40a9801e 0x4204cc0110086))) (q (q (w 0x3c43040ab8002 0x140088099015b 0x44007807a8133 0x11c04c80ad00f7) (w 0x26c05440998022 0x26602380990022 0x26204dc00f1181 0x21da04cc0110b92)) (q (w 0x3c45d40af801e 0x187c0078170816f 0xfaa05cc011008e 0x1a2452284050886) (w 0x1ad436e86d90dce 0x1c8c3c587630f2e 0x168a05dc6550f2a 0xa4414a86c90066)))) (q (q (q (w 0x43c54589750d12 0x19c0348049192e 0x1a54388814f1b0e 0x1e5c35a878b0ec6) (w 0x42019c0110caa 0x6dc01940498bea 0xcc0db87848067 0x19543cb86950e22)) (q (w 0x26c00880b90132 0x3c44540338022 0x20740688cea80d3 0x197c34487031282) (w 0x1ec624804903a2 0x1e5c34a86fd05ce 0x1a404d83a30caa 0xe1c05d407b8022))) (q (q (w 0x4440e8ceb0526 0x10c57f40bb83a2 0x32405580dd0176 0x4404d806901b2) (w 0x275c1b880228177 0x20741388bcd0086 0x2ac05d835504ea 0x32403d80ad03a2)) (q (w 0x139a011c01101b2 0xe8c01180490086 0x2e4034803301ba 0x8e0088099008e) (w 0x268c019c02f080d 0x1a5c00840438022 0x4402580428093 0x4430f8049014e))))) (q (q (q (q (w 0x26402380230b1e 0x10e05280238022 0x44021804b0b8d 0x14d403b40238046) (w 0x11e04888ba8087 0xca024c3c91181 0x269c0238033813a 0x1a600787f68097)) (q (w 0x4d431e80270035 0x952013c0630262 0x4400780230126 0x9e013802280c7) (w 0x8a03bc02f0021 0x22c04a407b81b6 0x19743ca875300f6 0x18c00880ad0022))) (q (q (w 0x4203dc011005e 0x18a045c07b11c2 0x1e5c38886fd033a 0x1674045809b0cb2) (w 0x8a03dc01100f6 0x19643ca8753011a 0x1ec057800f0022 0x9a031c01100c6)) (q (w 0x8c0eb82cd09fe 0x440178062804f 0x2852031c0110002 0x1ee03b801115fe) (w 0x21dc03d81c90021 0x34244ee407b80ee 0x2eb42a380eb019a 0x123c00f8541006e)))) (q (q (q (w 0x1fdc0d589bd191e 0xe8c0138171059a 0x1c8c3a9877f00f6 0x1e5c3ca87930d2a) (w 0x1dc46080a90cae 0x18c0118147010a 0x24c428c401f8022 0xd5c00483830cee)) (q (w 0x1c4443b85370fee 0x1dc00886570f2e 0x1d2004c0110392 0x443cd8bc50356) (w 0x5c400f88610f42 0xc03b80090746 0x44007801100c6 0x27d422f80168007))) (q (q (w 0x2601f85390a4e 0x81c1b88a091729 0xbdc02e40118006 0x192c25984ff0202) (w 0x16a00bc0430006 0x7e0018017005e 0x85c1fc89c711c9 0x151437a8a811336)) (q (w 0xb940e5848f0256 0x214c402837b05ea 0x21bc03f8003040e 0xc5c504866511de) (w 0x81c00888f90626 0x460ad80030202 0x7c0088b191109 0x46001805f002e)))))) (q (q (q (q (q (w 0x5e008802f0141 0x7e00184d10629 0x7b2011c09b0069 0x9e2af822b162a) (w 0xd1417880f50035 0xde00182f303fe 0x12d438880351169 0x193432a801f0f2e)) (q (w 0x17bc1b88b950a5e 0x5c0078049040e 0x714506401f8006 0x73c02585370fee) (w 0x231432a87950ea6 0x12400b802f003e 0x91c697401f801e 0x15401ac221112a))) (q (q (w 0x16a41a6893f018a 0x162451a8385068a 0x81c00b800f003e 0xc1a00bc0030982) (w 0x322c2dd401f8006 0x135400b80110fca 0x186405a88ee8087 0x2d3437d40498006)) (q (w 0xc54172804b988e 0x124103803710de 0x1760018619110a 0x123c0e8811712c9) (w 0xdc437805d018a 0x18640218049110a 0xe2c411405d802e 0xdc437805d069a)))) (q (q (q (w 0x5c44280430092 0x7c3e540378c32 0x9c0018207096a 0x27ac18b81071152) (w 0x5c01b84b5151e 0x1fc0018619040e 0x159a00fc0170c32 0xdc4586801506d2)) (q (w 0x23ba00ac0030bde 0xf2013c015010e 0x23bc01388e50106 0x231c00887e5002a) (w 0xc00b8885003e 0x259200ac01700fe 0x314247811f038a 0xc5c477886f100a))) (q (q (w 0x81c01483850a6e 0xc09d88d3096a 0x443f288c7002a 0x462d6801f002e) (w 0x56001805b0fad 0x2b1200bc12b0111 0x1c44011401f8006 0x32013c6590f2e)) (q (w 0x196426081b70716 0xa60018030801b 0x2bf2018c77913a9 0x4b43ea8b1d0906) (w 0x92c00d8abb01de 0x31401c82c900a2 0x28241ed893f06d2 0x17bc5ca852f13d6))))) (q (q (q (q (w 0xc1b882070022 0x6c03c82a2806f 0xf600087e48073 0x88c49f81d304d9) (w 0x15b412981ed1266 0x89449f40438006 0xe403c810903da 0xc06180430036)) (q (w 0x28ec49f813e8087 0x94c0f682b70446 0x81c06180390ada 0xc2b5874d129e) (w 0x155c504828a8073 0x6c33d80fd0ab2 0xadc1248223046e 0x30c313862d0c02))) (q (q (w 0xa2a024c003040e 0x19ec2bd85590aae 0xabc11b85a30036 0x188c12482170446) (w 0xec40018207056e 0x30c1a6893f0092 0x1d2c3b187570e22 0x23942b587510efe)) (q (w 0x72c01c824510de 0x22e41038853100a 0x12202dc0030022 0x8342cc826d0bca) (w 0xbd406284c907b6 0x16c18789eb062e 0x1d344a78039048a 0x72c2b587510efe)))) (q (q (q (w 0x22e41038853100a 0xe6001848f0022 0x23bc01c855f0085 0xdc10380110002) (w 0x4401e8003002a 0xe60088000806f 0xe43f2805f1109 0x20201bc003006e)) (q (w 0xde01c80370022 0x22e404e80b5118d 0xe400188ef0022 0x2d9c37c874e8093) (w 0xe2c4b782bd0576 0x22e40028117024e 0x12443788eb0022 0xe401b888503a2))) (q (q (w 0xdc25a8096806f 0x231c024855d0c3e 0xe400888b9013a 0xaa01bc5ad0006) (w 0x49c6a44049813a 0x176001837c80b7 0xc4a031c003061d 0xc18840758006)) (q (w 0x1e6001831680ef 0x3d203dc0030209 0xc07e407f8006 0x20e00181068103) (w 0xbd2042c00305e5 0xc25a40878006 0x236001872c8117 0x27a2048c003127d))))))) (q (q (q (q (q (q (w 0xc4f540938006 0x25e0018a34812b 0xd7a04cc0030749 0xc2c340a58006) (w 0x2a60018b12814f 0x262a055c0031651 0xc12c40af8006 0x2e600183b6816b)) (q (w 0x317a05dc0031319 0xc1f640bd8006 0x30e0018a48817f 0x3e2064c00310a1) (w 0xc08040cb8006 0x346001836e819b 0x81a06ac00301e5 0xc02f40d78006))) (q (q (w 0x366001855480bf 0x81206dc0030b25 0xc02940dd8006 0x156001805480a7) (w 0x91206fc0030ab5 0xc16f40e38006 0x39e001838481cb 0xd9a075c0030689)) (q (w 0xc07840ed8006 0x146001805081df 0x2c2078c00303fd 0xc0ca40b18006) (w 0xe001809e81e7 0x40a03bc0d100ed 0x8c204fc7070d56 0x445c40d18092)))) (q (q (q (w 0x3e605b88d281eb 0x78a07dc001118d 0x154c02b80ab0102 0x3e406b87e50a06) (w 0x15e01c88c7006e 0xdc040c53301f1 0x13b448c89cc8157 0xcd433b8383022e)) (q (w 0x4407a8e3d100a 0x2cc44240fd828e 0x154c02b80ab01fa 0xdc07c8039118e) (w 0x16b400880f5013a 0x1f641de80f880af 0x5dc000886e8157 0xdc02b88630022))) (q (q (w 0xde02b8011102e 0x15e04882210ba9 0xca4564802d0291 0xe404882210126) (w 0x3ac07380d7010a 0x35c02b402d806e 0xb42b880e7010a 0x33940a4402d806e)) (q (w 0x4411080930652 0x3ac07380d7010a 0xdc0738091006e 0x5401a80908073) (w 0xd34008809d01a2 0x15407580c501ce 0x5601c802d006e 0xdc00880971245))))) (q (q (q (q (w 0x46016801501ae 0x6a00ac00101a1 0x1d2016c07f0106 0x2f201ac08301ba) (w 0x1a3434485850d92 0x33c032890102c2 0x5ec4f3874d01c2 0xf840e584910e66)) (q (w 0xe606e8078806f 0x2ec05f80558036 0x6c041803880af 0x15606a80548073) (w 0xe2032c07b00ed 0x179c34640398176 0x21c05c407787ce 0x94077809104da))) (q (q (w 0xbc44240258702 0x20e2c4886e80ff 0x1ec03280dd07e9 0x1e200fc011003e) (w 0x275c46e406581be 0x2b3c56940798022 0xc420486ab0432 0x47c20087791022)) (q (w 0x270c1148d848063 0x3c4053801b0976 0x231a03dc011010a 0x17c3f240878056) (w 0x4ec03f4093910a 0x4407440338066 0x23740078078812f 0x1ccc16140798022)))) (q (q (q (w 0x25bc54586a10dc6 0xd6438887630ea6 0x1e5c3c5879506a2 0x26c0348657168e) (w 0x28c47740a7815a 0x6fc05340b380fa 0x29c29580b6814f 0x29e03c85370166)) (q (w 0x2ac0df8545011d 0xbc04180710256 0x1c603c80a709aa 0x6c42958d7f0155) (w 0x1942047c53700d2 0x12cc00188390152 0xe8c047807d0fca 0xe008859d0b02))) (q (q (w 0x14ac00180170155 0x1c400184d50106 0x2882038c0010007 0x39433880130152) (w 0x4e07980b1190a 0x174057805300a9 0x1d3403b89e480a7 0x27842b580e1080a)) (q (w 0xf845528667147a 0x32c0294077891e 0x1dc02280f880a7 0x23bc02988050362) (w 0x16742c083a30026 0x1c400888eb00f2 0x3d401e8015013a 0x8c05640038006)))))) (q (q (q (q (q (w 0x1e5c3888001005e 0x21ba011c0030cae 0xb9405188ef0096 0x12cc295865101f2) (w 0x231c001859d0b02 0x380a01ec0110046 0x33dc0d184330082 0x151c2a081390a62)) (q (w 0x63c48086b30d7e 0xccc19b86f70df6 0x1061c5811705da 0x10415d82bd0149) (w 0xe2c60f8d490a9e 0x1062be81d1024e 0xacc4028091135d 0x3e456583d10a66))) (q (q (w 0x3d400988ef0082 0x16041d188c7007a 0xc03c80050b3a 0x44011886f11d6) (w 0xf61c587f28027 0x4c26a80e911a6 0x44001802310de 0x4e541801a8007)) (q (w 0x232011c085165d 0x13c4db80df0292 0x4c113832d0652 0x1ea009c085006a) (w 0x4c01180fb0122 0x442ce85810006 0xc00980f5013a 0xe008859d0b02)))) (q (q (q (w 0xb9418d803f0861 0xd341a880b900ae 0xe2c5a3896f0c26 0x1e5c37e87110396) (w 0x1a404b80ab0cae 0xc04d88610a6e 0xbc000800f0fae 0x218401380238002)) (q (w 0x340004027801e 0x1dbc21c84e0801b 0x243c1c084950a7a 0x9a01fc11f0f16) (w 0x236a006c023001a 0x235c46a8103007e 0x191c66e841d017a 0x33e4364831f0c8a))) (q (q (w 0x1a9406383ef0dde 0x70c4e681530eb2 0x14001811f001a 0x1e5c35a86fd0e22) (w 0x1e2c487878d1202 0x4401180270cb2 0x3ca006c00f0106 0x231c00188e50c16)) (q (w 0x322c0608d108047 0x14a013c8c70966 0x2ba201fc7e50046 0xfc40281cb006e) (w 0x123c013892907c2 0x239447788dd000a 0x4400680230006 0xde22480f8804f))))) (q (q (q (q (w 0x231c00188e5004e 0x340114027801a 0x151c5db87568047 0x8fc4dc401d803a) (w 0x29419b801d147a 0x36cc13980670576 0xe2c02d81270d62 0x74424783e1022e)) (q (w 0x21bc46e88eb000a 0x60c01188ef004e 0xc00685371252 0x307a00ec0810022) (w 0x1ad40ae403f8716 0x25943ab80d3018e 0xd4415d86d9141a 0x123c478854f06b2))) (q (q (w 0x31c67c4041822e 0x27343528b79052e 0x1c2c48a86af14da 0x3e408b80410e0e) (w 0x21bc47580050a56 0xcd440288ef0006 0x9c0118147003a 0x199c01b4041801a)) (q (w 0x1044948e3d07c2 0x231c00188e511ba 0x8c4778027028e 0x44006801d100a) (w 0x90c6388c2e803b 0x94021856d0476 0xc472860b0702 0x343f2801d09aa)))) (q (q (q (w 0x2bc40108ba28047 0xf9437a864316de 0x6bc49584dd02e6 0x243c38f877f034a) (w 0x1d3c3a886c11202 0xf3c3ab874d0e96 0xe2c2a28a7f07f6 0x860e5848f0256)) (q (w 0x237400288eb10de 0x23bc00e8537100a 0x8e008800d0046 0xc01180151251) (w 0xf400e800d09aa 0x56006886f003a 0x234c00e84d501d1 0x44006886f002a))) (q (q (w 0x16040098000801b 0x13c01640158022 0x37c03180750292 0xcb41948001136e) (w 0x3404280150452 0x6c0278148802b 0x6e042802900c6 0x8a419480ed136d)) (q (w 0x34042801511ca 0x142c0b540038006 0x194c633807c801b 0x33400640158006) (w 0x10f44a4851a801b 0x5c45b401d938a 0x19e400680191162 0x31e41b58007002a))))))))) (q (q (q (q (q (w 0x2c64001400d8006 0x3404e8014802f 0x22dc04488ac801b 0xdac00380151162) (w 0x43400b800318f2 0x319c001400d801a 0x36001800d0092 0xc00680e30cc1)) (q (w 0xdac0328aee801b 0x8464540158022 0x14dc33187d90f8a 0x1f8c3ef86531566) (w 0x4400187db06d6 0x3400287cd0faa 0x1f1402e8744802f 0xf84247805900ee))) (q (q (w 0x1f7c0248ab90fb2 0xdac3f180070fba 0x5c00887db0006 0xf7c671400d801a) (w 0x1aac38d89cd02a6 0x47c49383fb079e 0x604401802b1622 0x2acc29b8b7f11a2)) (q (w 0x236c43688e311ce 0x440a38005000e 0x666a0804a802f 0x46464c803d10cd) (w 0x13f401581d1000e 0x341b580170cc6 0xe2404f40218006 0x10042048031124e)))) (q (q (q (w 0x23340c087f9023e 0x14dc45d88631196 0x8433184fd0a0e 0x51c0028007002e) (w 0x16001836b001a 0x160428284e30031 0x442ae8007116e 0x98c2e188a4802f)) (q (w 0x6602e8aef138a 0xe8c2ae8511002e 0x3442f836b028e 0x4400280030cc6) (w 0x22b455c80e8802f 0xc002885f002e 0xe8c00c40058022 0x5e008800306d6))) (q (q (w 0x74400b803f1005 0xc1b580050092 0x14f43494019801a 0x5c00e8505069a) (w 0x15742608019091e 0x14024800d03a2 0x1fb200cc00306d6 0x219c4368077002e)) (q (w 0xdac00c886910ca 0x1400180070092 0x66008800d03a2 0xf840c083730845) (w 0x2ae443188c9002e 0x340a380030092 0x2d40088019000a 0x1fc43b40038006))))) (q (q (q (q (w 0x1600780f50006 0xc007802f02e1 0x22141d588ee801b 0x30fa006c003001a) (w 0x17c0508069038a 0x17c289801f005e 0x123c2ae800f000a 0x2e82002c0f5001a)) (q (w 0x221404580c901ee 0xc30f80110966 0x173c117804c802f 0x254028814103ce) (w 0x2c13182cf01be 0x36c5d0803915de 0x264442801f0116 0xc04981470a26))) (q (q (w 0x187c00280170022 0x1607a855d001a 0xcc023400d80da 0x1407a8003001a) (w 0xc0028061001e 0x26dc06f801a800b 0xd41148329065a 0x1604009400d810a)) (q (w 0x4407a8005001a 0xc1d58884800b 0x3600284c10002 0x79c4ec8a111c15) (w 0x64416786730076 0x2c41c8625018a 0x36c06c8aef08ba 0x23bc247808b0186)))) (q (q (q (w 0x51c46e83e1001a 0x404988d3110a 0x4400280030982 0x142608001045a) (w 0x14260800102de 0x47c64c40018006 0x14dc04387cf14b2 0x21f43298b7f1632)) (q (w 0x41b58883000e 0xc43c88590006 0x3140378008800b 0x19bc00a80550bca) (w 0x21f443f805d015e 0x21ec000836b000e 0x32da003c0110006 0x1c3f7850500e6))) (q (q (w 0x12463387cf0372 0x21ec247800510ea 0x21e4000836b1106 0x405a80110006) (w 0x2ae45598922800b 0x160008003000a 0x433184cf01b1 0x2a003c011000a)) (q (w 0x36c06c801d0322 0x4002836b0116 0x1aa002c0070022 0x12400080050006) (w 0x80051572 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h44 h52 h58 h59 h62 h64 h79 h81 h92 h100 h110 h122 h123 h126 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3956,(R u1 Z3 1),(R u1 Z3 1)⟩,Z921,(R u36 Z1773 36),Z2806⟩,⟨⟨Z261,Z4074,Z261,Z261⟩,(R u85 Z1106 85),(R u101 Z2000 101),Z3319⟩,⟨Z501,Z1305,Z2255,Z3601⟩,⟨(R (R Z670 u69 69) u79 79),Z1547,(R Z2537 u81 81),Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2862⟩,⟨⟨Z400,Z4094,Z400,Z400⟩,Z1154,Z2057,Z3401⟩,⟨(R u15 Z524 15),(R (R Z1366 u28 28) u59 59),(R u126 (R u110 Z2358 110) 126),Z3656⟩,⟨(R u15 Z743 15),(R Z1600 u79 79),(R (R Z2615 u52 52) u59 59),Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4035,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1025,(R u101 Z1898 101),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4127,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1203 u20 20),Z2117,Z3467⟩,⟨(R Z561 u79 79),(R u85 Z1478 85),(R u15 Z2386 15),Z3719⟩,⟨Z788,(R (R Z1655 u92 92) u128 128),Z2678,Z3914⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z477,Z4149,Z477,Z477⟩,Z1230,(R (R Z2195 u44 44) u59 59),Z3539⟩,⟨Z606,Z1527,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3783⟩,⟨Z821,(R u36 Z1726 36),(R u101 (R u85 Z2742 85) 101),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3983,(R u1 Z11 1),(R u1 Z11 1)⟩,Z925,Z1785,(R Z2832 u63 63)⟩,⟨⟨Z285,Z4082,Z285,Z285⟩,(R u85 Z1110 85),Z2019,Z3325⟩,⟨Z507,(R Z1313 u58 58),Z2262,Z3615⟩,⟨(R Z694 u46 46),Z1558,(R (R Z2563 u52 52) u58 58),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4020 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,Z971,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z404,Z4098,Z404,Z404⟩,(R u85 Z1159 85),(R u57 Z2067 57),Z3420⟩,⟨(R u15 Z530 15),(R (R Z1389 u92 92) u123 123),(R u110 Z2366 110),Z3665⟩,⟨(R u15 Z749 15),Z1614,(R Z2620 u59 59),Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1036 u92 92),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z462,Z4133,Z462,Z462⟩,Z1215,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3495⟩,⟨Z570,(R u85 Z1490 85),(R u15 Z2395 15),Z3756⟩,⟨Z792,Z1659,Z2686,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4059,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1068 85),(R u37 Z1970 37),(R u57 Z3124 57)⟩,⟨⟨Z481,Z4155,Z481,Z481⟩,(R u57 Z1242 57),Z2203,Z3563⟩,⟨(R Z614 u92 92),(R u126 Z1533 126),(R (R Z2460 u44 44) u64 64),Z3789⟩,⟨(R Z826 u79 79),Z1732,Z2766,(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,Z1810,(R u127 Z2841 127)⟩,⟨⟨(R Z298 u69 69),Z4086,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1130 21),(R u36 Z2029 36),Z3333⟩,⟨Z515,(R (R Z1337 u92 92) u122 122),(R Z2271 u100 100),Z3619⟩,⟨(R u110 Z710 110),(R u15 Z1570 15),Z2580,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4025 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u37 Z1882 37),Z2889⟩,⟨⟨Z429,Z4117,Z429,Z429⟩,(R u85 Z1169 85),(R u57 Z2080 57),Z3436⟩,⟨Z542,(R Z1393 u123 123),(R u110 Z2370 110),Z3707⟩,⟨(R u15 Z780 15),(R Z1630 u64 64),(R Z2641 u123 123),Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1040 u92 92),(R u110 (R u101 Z1933 101) 110),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z469,Z4137,Z469,Z469⟩,Z1220,(R u110 Z2161 110),Z3501⟩,⟨(R (R Z589 u28 28) u44 44),Z1503,Z2413,Z3761⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),(R Z2696 u100 100),Z3926⟩⟩,⟨⟨⟨Z173,Z4065,Z173,Z173⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R u127 Z3257 127)⟩,⟨Z489,Z1256,(R Z2217 u123 123),Z3569⟩,⟨Z618,(R u126 Z1539 126),Z2466,Z3813⟩,⟨(R u21 (R u1 Z847 1) 21),Z1758,Z2791,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,(R Z1815 u100 100),Z2851⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4090,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1141 21),Z2046,Z3351⟩,⟨(R u15 Z519 15),Z1341,(R u110 (R u101 Z2304 101) 110),Z3651⟩,⟨(R u15 Z730 15),(R u127 Z1586 127),(R Z2592 u122 122),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4029 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1016,(R u101 Z1892 101),(R Z2907 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R u121 Z2102 121),Z3452⟩,⟨Z554,(R u21 Z1456 21),(R u126 (R u110 Z2375 110) 126),Z3713⟩,⟨(R u15 Z784 15),Z1640,(R Z2646 u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1052 21),(R u110 (R u101 Z1939 101) 110),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z473,Z4143,Z473,Z473⟩,Z1225,Z2188,Z3521⟩,⟨Z593,Z1514,(R u127 Z2425 127),Z3775⟩,⟨Z816,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3931⟩⟩,⟨⟨⟨Z181,Z4070,Z181,Z181⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨Z497,(R u121 Z1274 121),(R Z2222 u123 123),Z3575⟩,⟨Z650,Z1543,(R Z2486 u128 128),Z3821⟩,⟨Z903,Z1765,Z2795,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3957,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,(R u36 Z1774 36),Z2812⟩,⟨⟨Z262,Z4075,Z262,Z262⟩,(R u85 Z1107 85),Z2011,Z3321⟩,⟨Z502,(R (R Z1310 u28 28) u58 58),Z2256,Z3602⟩,⟨Z671,Z1553,Z2541,Z3832⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4017 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R (R u36 Z1840 36) u44 44),Z2863⟩,⟨⟨Z401,Z4095,Z401,Z401⟩,(R u85 Z1156 85),(R Z2058 u100 100),Z3412⟩,⟨(R u15 Z525 15),(R Z1367 u59 59),(R u110 Z2359 110),Z3658⟩,⟨(R u15 Z745 15),Z1606,(R (R Z2616 u52 52) u59 59),Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4036,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R Z1205 u20 20),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3488⟩,⟨(R Z563 u79 79),(R u85 Z1481 85),Z2387,Z3721⟩,⟨Z789,(R Z1656 u128 128),Z2680,Z3915⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,(R u85 Z1062 85),(R u37 Z1960 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z478,Z4150,Z478,Z478⟩,Z1231,Z2197,Z3546⟩,⟨Z609,Z1529,(R (R Z2457 u44 44) u46 46),Z3784⟩,⟨Z822,(R u36 Z1727 36),(R u101 (R u85 Z2745 85) 101),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3985,(R u1 Z15 1),(R u1 Z15 1)⟩,Z926,Z1791,(R u127 Z2837 127)⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,(R u85 Z1111 85),(R u36 Z2022 36),Z3327⟩,⟨Z510,(R (R Z1314 u28 28) u58 58),Z2265,Z3616⟩,⟨(R Z697 u46 46),(R u15 Z1559 15),(R (R Z2565 u52 52) u58 58),Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4021 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,Z972,(R u37 Z1873 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,(R u85 Z1166 85),(R u57 Z2070 57),Z3432⟩,⟨(R u15 Z531 15),(R (R Z1390 u92 92) u123 123),(R u126 (R u110 Z2367 110) 126),Z3668⟩,⟨Z777,(R Z1627 u28 28),Z2626,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1037 u92 92),(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨Z463,Z4134,Z463,Z463⟩,Z1216,(R u110 Z2144 110),Z3496⟩,⟨Z576,(R Z1496 u125 125),(R u15 Z2400 15),Z3758⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),Z2688,Z3923⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4060,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1073 85),(R u37 Z1972 37),(R (R Z3129 u62 62) u63 63)⟩,⟨⟨Z484,Z4156,Z484,Z484⟩,(R u57 Z1245 57),Z2207,Z3564⟩,⟨(R Z615 u92 92),(R u126 Z1536 126),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3791⟩,⟨(R Z827 u79 79),Z1737,(R Z2777 u62 62),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z932 u81 81),Z1811,Z2842⟩,⟨⟨Z300,Z4087,Z300,Z300⟩,(R u21 Z1131 21),(R u36 Z2030 36),Z3337⟩,⟨Z516,(R (R Z1338 u92 92) u122 122),(R Z2274 u100 100),Z3620⟩,⟨Z718,Z1580,(R Z2588 u122 122),Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4026 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z983 u81 81),(R u37 (R Z1888 u5 5) 37),Z2897⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R u121 Z2093 121),Z3437⟩,⟨Z546,(R u21 Z1449 21),(R u126 (R u110 Z2371 110) 126),Z3708⟩,⟨(R u15 Z781 15),(R (R Z1631 u28 28) u64 64),(R Z2642 u123 123),Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1041 u92 92),(R u101 Z1934 101),Z3052⟩,⟨⟨Z470,Z4138,Z470,Z470⟩,Z1221,(R Z2167 u122 122),Z3505⟩,⟨(R (R Z590 u28 28) u44 44),Z1506,(R u127 Z2414 127),Z3762⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100),Z3927⟩⟩,⟨⟨⟨Z175,Z4066,Z175,Z175⟩,(R u21 Z1078 21),(R u101 Z1987 101),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨Z491,(R u121 Z1265 121),(R Z2219 u123 123),Z3570⟩,⟨(R u15 Z621 15),Z1540,Z2468,Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1760 u100 100),Z2792,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4003,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z956,(R u36 Z1819 36),(R u127 Z2852 127)⟩,⟨⟨Z366,Z4091,Z366,Z366⟩,(R u21 Z1142 21),Z2047,Z3352⟩,⟨Z520,(R (R Z1363 u28 28) u59 59),(R u110 (R u101 Z2311 101) 110),Z3652⟩,⟨(R u15 Z731 15),(R u127 Z1588 127),(R Z2593 u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4030 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,(R u101 Z1894 101),Z2908⟩,⟨⟨(R u65 Z446 65),Z4124,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1191,(R u121 Z2106 121),Z3454⟩,⟨Z558,(R u21 Z1461 21),(R u110 Z2377 110),Z3715⟩,⟨(R u15 Z785 15),Z1646,Z2674,Z3910⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1053 21),(R u110 (R u101 Z1940 101) 110),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z474,Z4144,Z474,Z474⟩,Z1226,(R (R Z2191 u44 44) u59 59),Z3522⟩,⟨Z598,Z1517,(R Z2430 u79 79),Z3776⟩,⟨Z817,Z1712,(R u37 (R u21 Z2719 21) 37),Z3932⟩⟩,⟨⟨⟨Z184,Z4071,Z184,Z184⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨Z498,(R u121 Z1277 121),Z2250,Z3578⟩,⟨(R (R Z666 u69 69) u79 79),(R u126 Z1544 126),Z2488,Z3823⟩,⟨(R Z904 u20 20),(R u36 Z1770 36),(R u126 Z2796 126),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3958,(R u1 Z7 1),(R u1 Z7 1)⟩,Z923,(R u36 Z1775 36),Z2813⟩,⟨⟨(R Z270 u5 5),Z4076,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),(R u36 Z2016 36),Z3322⟩,⟨Z504,(R (R Z1311 u28 28) u58 58),Z2259,Z3613⟩,⟨Z683,Z1554,Z2548,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4018 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2875⟩,⟨⟨Z402,Z4096,Z402,Z402⟩,(R u85 Z1157 85),(R Z2059 u100 100),Z3415⟩,⟨Z528,Z1381,(R u126 (R u110 Z2361 110) 126),Z3661⟩,⟨(R u15 Z747 15),Z1608,(R (R Z2618 u52 52) u59 59),Z3895⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1031,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4129,Z459,Z459⟩,Z1213,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3489⟩,⟨(R Z564 u79 79),(R u85 Z1484 85),(R u15 Z2389 15),Z3722⟩,⟨Z790,(R (R Z1657 u92 92) u128 128),Z2682,Z3918⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4057,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,Z1235,Z2200,Z3547⟩,⟨(R Z612 u92 92),(R u126 Z1530 126),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3786⟩,⟨Z823,(R u36 Z1728 36),Z2753,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z927,Z1808,Z2838⟩,⟨⟨Z288,Z4084,Z288,Z288⟩,(R u85 Z1112 85),Z2025,Z3328⟩,⟨Z512,Z1331,Z2268,Z3617⟩,⟨(R u110 Z701 110),(R u15 Z1561 15),(R (R Z2567 u52 52) u58 58),Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4023 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R u37 Z1874 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4115,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),(R u57 Z2074 57),Z3433⟩,⟨Z532,(R (R Z1391 u92 92) u123 123),(R u110 Z2368 110),Z3670⟩,⟨(R u15 Z778 15),(R (R Z1628 u28 28) u64 64),Z2627,Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨⟨Z465,Z4135,Z465,Z465⟩,Z1217,Z2152,Z3498⟩,⟨(R Z587 u44 44),Z1500,Z2409,Z3759⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2691,Z3924⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4061,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1983,(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z486,Z4157,Z486,Z486⟩,(R u57 Z1248 57),Z2211,Z3566⟩,⟨(R Z616 u92 92),Z1537,(R u110 Z2462 110),Z3792⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,(R Z2778 u62 62),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z934 u81 81),(R Z1813 u100 100),(R u127 Z2849 127)⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,(R u21 Z1133 21),Z2031,Z3339⟩,⟨(R u15 Z517 15),(R Z1339 u122 122),(R Z2275 u100 100),Z3639⟩,⟨(R u15 Z725 15),(R u127 Z1583 127),(R Z2589 u122 122),Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4027 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z985 u81 81),(R u101 Z1889 101),Z2898⟩,⟨⟨(R u65 Z437 65),Z4119,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u121 Z2096 121),Z3439⟩,⟨Z547,(R u21 Z1452 21),(R u126 (R u110 Z2372 110) 126),Z3710⟩,⟨(R u15 Z782 15),(R (R Z1632 u28 28) u64 64),(R Z2644 u123 123),Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4046,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1045 21),(R u110 (R u101 Z1936 101) 110),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z471,Z4141,Z471,Z471⟩,Z1222,Z2170,Z3517⟩,⟨(R (R Z591 u28 28) u44 44),Z1511,(R u127 Z2416 127),Z3763⟩,⟨Z814,(R u101 (R u65 Z1698 65) 101),(R Z2699 u100 100),Z3929⟩⟩,⟨⟨⟨Z178,Z4068,Z178,Z178⟩,(R u21 Z1080 21),(R u101 Z1988 101),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨Z495,(R u121 Z1268 121),(R Z2220 u123 123),Z3572⟩,⟨(R u15 Z622 15),(R u126 Z1541 126),(R u110 Z2472 110),Z3817⟩,⟨Z883,(R Z1761 u100 100),(R u126 Z2793 126),Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z4006,Z35,Z35⟩,(R Z957 u20 20),(R u36 Z1822 36),Z2855⟩,⟨⟨Z372,Z4092,Z372,Z372⟩,(R u21 Z1143 21),Z2051,Z3359⟩,⟨Z521,(R (R Z1364 u28 28) u59 59),(R u101 Z2317 101),Z3653⟩,⟨(R u15 Z734 15),(R u127 Z1592 127),Z2594,Z3870⟩⟩,⟨⟨⟨Z87,(R Z4031 u20 20),Z87,Z87⟩,Z1019,(R u101 Z1895 101),(R Z2909 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4125,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1197,(R u121 Z2109 121),Z3458⟩,⟨(R Z559 u79 79),Z1470,Z2382,Z3716⟩,⟨(R u15 Z786 15),(R Z1653 u92 92),Z2675,Z3911⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1057 21),(R u101 Z1941 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z475,Z4145,Z475,Z475⟩,Z1227,(R (R Z2193 u44 44) u59 59),Z3524⟩,⟨Z602,(R Z1524 u62 62),Z2435,Z3780⟩,⟨Z819,(R u36 Z1723 36),(R u37 (R u21 Z2720 21) 37),Z3933⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4072,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z3317⟩,⟨Z499,(R Z1282 u81 81),Z2252,Z3579⟩,⟨(R (R Z668 u69 69) u79 79),(R u126 Z1545 126),(R u57 Z2490 57),Z3824⟩,⟨(R Z906 u20 20),(R u36 Z1771 36),(R u126 Z2797 126),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3981 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,Z1782,(R Z2830 u63 63)⟩,⟨⟨Z284,Z4081,Z284,Z284⟩,(R u85 Z1109 85),(R u36 Z2017 36),Z3323⟩,⟨Z505,(R (R Z1312 u28 28) u58 58),Z2261,Z3614⟩,⟨(R Z693 u46 46),(R u15 Z1556 15),(R (R Z2562 u52 52) u58 58),Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4019 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z403,Z4097,Z403,Z403⟩,(R u85 Z1158 85),Z2064,Z3417⟩,⟨(R u15 Z529 15),Z1384,(R u126 (R u110 Z2365 110) 126),Z3663⟩,⟨(R u15 Z748 15),Z1609,(R (R Z2619 u52 52) u59 59),Z3896⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4039,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1034,Z1905,(R u57 Z2928 57)⟩,⟨⟨Z460,Z4130,Z460,Z460⟩,Z1214,(R (R Z2141 u44 44) u58 58),Z3491⟩,⟨Z565,(R u85 Z1487 85),(R u15 Z2391 15),Z3724⟩,⟨Z791,(R (R Z1658 u92 92) u128 128),Z2684,Z3920⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4058,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z480,Z4154,Z480,Z480⟩,(R u57 Z1239 57),Z2201,Z3560⟩,⟨Z613,Z1532,(R (R Z2459 u46 46) u64 64),Z3787⟩,⟨(R Z825 u79 79),Z1729,Z2765,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3989,(R u65 Z19 65),(R u65 Z19 65)⟩,Z928,Z1809,(R u127 Z2840 127)⟩,⟨⟨Z289,Z4085,Z289,Z289⟩,Z1129,(R u36 Z2028 36),Z3331⟩,⟨(R u15 Z513 15),(R (R Z1336 u92 92) u122 122),(R Z2270 u100 100),Z3618⟩,⟨(R u110 Z707 110),(R u15 Z1565 15),Z2568,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4024 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R u37 Z1879 37),Z2886⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z3434⟩,⟨Z541,(R (R Z1392 u92 92) u123 123),(R u126 (R u110 Z2369 110) 126),Z3680⟩,⟨(R u15 Z779 15),(R (R Z1629 u28 28) u64 64),Z2630,Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1039 u92 92),(R u37 Z1915 37),(R u121 Z2944 121)⟩,⟨⟨Z466,Z4136,Z466,Z466⟩,Z1219,(R u110 Z2156 110),Z3500⟩,⟨(R (R Z588 u28 28) u44 44),Z1501,(R u127 Z2411 127),Z3760⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),(R Z2694 u100 100),Z3925⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,Z1076,(R u101 Z1985 101),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z488,Z4162,Z488,Z488⟩,(R u57 Z1251 57),Z2214,Z3568⟩,⟨(R Z617 u92 92),Z1538,(R u110 Z2465 110),Z3810⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,(R u126 Z2790 126),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,(R Z1814 u100 100),(R u127 Z2850 127)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4089,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u21 Z1140 21),Z2045,Z3341⟩,⟨(R u15 Z518 15),(R (R Z1340 u92 92) u122 122),Z2276,Z3644⟩,⟨(R u15 Z727 15),Z1584,(R Z2591 u122 122),Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4028 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z988 u81 81),(R u101 Z1890 101),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4120,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,(R u121 Z2100 121),Z3447⟩,⟨Z548,(R u21 Z1455 21),(R u126 (R u110 Z2374 110) 126),Z3712⟩,⟨(R u15 Z783 15),Z1634,(R Z2645 u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),(R u101 Z1937 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z472,Z4142,Z472,Z472⟩,Z1223,Z2183,Z3519⟩,⟨Z592,Z1512,(R u127 Z2420 127),Z3764⟩,⟨Z815,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3930⟩⟩,⟨⟨⟨Z179,Z4069,Z179,Z179⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨Z496,(R u121 Z1271 121),(R Z2221 u123 123),Z3574⟩,⟨(R Z643 u5 5),(R u126 Z1542 126),(R u110 Z2474 110),Z3820⟩,⟨Z901,(R Z1762 u100 100),(R u126 Z2794 126),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4009,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z959 u20 20),(R u36 Z1825 36),Z2859⟩,⟨⟨Z396,Z4093,Z396,Z396⟩,(R u21 Z1144 21),Z2053,Z3375⟩,⟨Z522,(R (R Z1365 u28 28) u59 59),(R u110 Z2356 110),Z3654⟩,⟨(R u15 Z737 15),(R u127 Z1597 127),Z2610,Z3871⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z1022,(R u101 Z1896 101),(R Z2910 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4126,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,Z2112,Z3465⟩,⟨(R Z560 u79 79),(R u85 Z1475 85),Z2383,Z3718⟩,⟨(R u15 Z787 15),(R (R Z1654 u92 92) u128 128),Z2677,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z476,Z4148,Z476,Z476⟩,Z1228,(R (R Z2194 u44 44) u59 59),Z3525⟩,⟨Z604,(R Z1525 u62 62),Z2444,Z3782⟩,⟨Z820,(R u36 Z1724 36),(R u101 (R u85 Z2736 85) 101),Z3934⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4073,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1104 85),(R u101 Z1999 101),Z3318⟩,⟨Z500,Z1288,Z2253,Z3589⟩,⟨(R Z669 u69 69),(R u126 Z1546 126),(R u121 Z2516 121),Z3829⟩,⟨Z920,(R u36 Z1772 36),Z2802,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
