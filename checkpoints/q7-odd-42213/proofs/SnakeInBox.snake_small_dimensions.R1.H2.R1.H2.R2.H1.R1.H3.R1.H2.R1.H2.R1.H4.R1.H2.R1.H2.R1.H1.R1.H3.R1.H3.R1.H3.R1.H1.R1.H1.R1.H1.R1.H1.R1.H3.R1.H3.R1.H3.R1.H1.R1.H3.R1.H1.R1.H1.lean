import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2510461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 4094009357) (lf 14966972615) (lf 9445818463007429755056)) (node (node (lf 112711552868493) (lf 16644923512) (lf 112711552868493) (lf 112711552868493)) (lf 1482805) (lf 122060287959238) (lf 17249067201)) (node (lf 18143619768341) (lf 17114341567) (lf 106993846205060452603936802) (lf 3162439)) (node (lf 55528894341157) (lf 56630687883271) (lf 893035) (lf 126454038577176))) (node (node (node (lf 1409359877) (lf 876611) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 101553901350691461298487312) (lf 141303956185305)) (node (lf 7674638256168252850316) (lf 12752142502) (lf 16846135515) (lf 3318163)) (node (lf 972865490711117960) (lf 35738289143840) (lf 130307497435301) (lf 3277149)) (node (lf 1324083581831888902) (lf 57179973910536) (lf 16175177933) (lf 15435874332))) (node (node (node (lf 7231862348606289805445) (lf 131955623329876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622097) (lf 14430134419) (lf 17249034429)) (node (lf 29138736029715) (lf 12819325083) (lf 12839352759550854397980) (lf 3178789)) (node (lf 3394471143134332141580) (lf 1153027620096835744) (lf 1071984270166999238) (lf 3342703)) (node (lf 128104984289447) (lf 1679437) (lf 110621361574202983892762670) (lf 12886278208))) (node (node (node (lf 1677795335) (lf 16643981408) (lf 1677795335) (lf 1677795335)) (lf 106114751766673) (lf 990909030104334484) (lf 69827176546366)) (node (lf 83418980732527781374738436) (lf 12685107381) (lf 17114587355) (lf 3244337)) (node (lf 53328528777233) (lf 55531042086981) (lf 132506789404901) (lf 126453501706256)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 62129722499121) (lf 116560312827956)))) (node (node (node (node (lf 286739) (lf 136352327729216) (lf 286739) (lf 286739)) (lf 12685025453) (lf 16040714383) (lf 811091)) (node (node (lf 9731956871) (lf 139654083887216) (lf 9731956871) (lf 9731956871)) (lf 32988906012692) (lf 136903762043033) (lf 17249018097)) (node (lf 17593863946260) (lf 1564859) (lf 59930162520133) (lf 3342663)) (node (lf 99517413531813) (lf 127008023044231) (lf 1941739) (lf 136349643374616))) (node (node (node (lf 4630683653) (lf 16107044931) (lf 4630683653) (lf 4630683653)) (lf 4058562945784431820814) (lf 114912791199888) (lf 16712007896)) (node (lf 1543675923) (lf 12752142502) (lf 14698569883) (lf 3178765)) (node (lf 12550627475) (lf 106115691421873) (lf 1062975421309026468) (lf 3162467)) (node (lf 127005338443943) (lf 745551) (lf 15906480301) (lf 16643981340))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 62126769446929) (lf 50583239802900) (lf 17248919741)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 1826911) (lf 3211559)) (node (lf 14966841505) (lf 680003) (lf 1071983720075411622) (lf 3309947)) (node (lf 128104447385737) (lf 6241755205) (lf 140203907735759) (lf 14362673238))) (node (node (node (lf 9739988966106397196292) (lf 15772450916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 132503030800529) (lf 52232641470487) (lf 141304358887615)) (node (lf 99516071190661) (lf 12685058221) (lf 17114587343) (lf 3178813)) (node (lf 53330676293657) (lf 117111747289221) (lf 132506789404841) (lf 139647641436176)) (node (lf 1532079) (lf 6376005711) (lf 508966138500743216) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 7583965263) (lf 2056419)) (node (lf 11745222791) (lf 103915996995749) (lf 136354006220952) (lf 1157564758855909568)) (node (lf 119307817394325) (lf 17114325167) (lf 486445941139456068) (lf 3260747)) (node (lf 125906229469349) (lf 4765294601) (lf 1941613) (lf 12080021532))) (node (node (node (lf 11074084997) (lf 17046683715) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 5704933395) (lf 13946306040904549089338)) (node (lf 3025491222364862709779) (lf 4094124059) (lf 53332555817045) (lf 3227925)) (node (lf 18143888236565) (lf 106115557105825) (lf 495453140528414790) (lf 3195245)) (node (lf 11745419399) (lf 1794253) (lf 62129856897103) (lf 12885426211))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 119311307530389) (lf 137454792966332)) (node (lf 29138736029701) (lf 33539064504349) (lf 69825498701911) (lf 3162411)) (node (lf 122058542678170) (lf 1728707) (lf 7047274597) (lf 98965710602256)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 140203773452463) (lf 1376363))) (node (node (node (lf 92918464454789) (lf 15435915366) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 51682885648406) (lf 140203773386943)) (node (lf 810731505810817156) (lf 69823350956079) (lf 53332689952801) (lf 3211583)) (node (lf 12953329809) (lf 1026932878448541828) (lf 136904835899561) (lf 98966247473176)) (node (lf 1417261) (lf 5302181903) (lf 141303419363561) (lf 136351522422836)))) (node (node (node (node (lf 1597587) (lf 15301640259) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 7584096337) (lf 1859763)) (node (lf 114909770817677) (lf 99517749035156) (lf 6241869907) (lf 3227907)) (node (lf 972865490711117960) (lf 35738356260897) (lf 125909316706469) (lf 3162451)) (node (lf 810742502202318980) (lf 7047094281) (lf 13429720636300764741676) (lf 14227767324))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 14430150867) (lf 17114816731)) (node (lf 14161240211) (lf 8254906427) (lf 53332555767837) (lf 3293463)) (node (lf 51131384569877) (lf 1153027620231151792) (lf 131407277777095) (lf 3244399)) (node (lf 1035923583082487942) (lf 1925327) (lf 69826438291535) (lf 786467))) (node (node (node (lf 13356032135) (lf 15435874400) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 119311307415701) (lf 69827243663423)) (node (lf 46731190509573) (lf 33538661785629) (lf 12913288357932669026382) (lf 3309867)) (node (lf 18143888220177) (lf 6778626117) (lf 66528037642341) (lf 116557896908816)) (node (lf 385069) (lf 15906480325) (lf 9372026984762365821102) (lf 17047027838))) (node (node (node (lf 1155085) (lf 139653412798566) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 122609976631495) (lf 1153061708313116862)) (node (lf 47830433718279) (lf 12953575611) (lf 53332622835744) (lf 3178821)) (node (lf 319523) (lf 6912925767) (lf 1117020816129425576) (lf 116558433779736)) (node (lf 7315267629) (lf 14027448519) (lf 9445818464107210014896) (lf 116561118134336))))) (node (node (node (node (node (lf 286725) (lf 12885778496) (lf 286725) (lf 286725)) (lf 7315365933) (lf 16040714439) (lf 1007715)) (node (node (lf 112711552835717) (lf 17046683755) (lf 112711552835717) (lf 112711552835717)) (lf 33538661834773) (lf 122060220809414) (lf 141304358969585)) (node (lf 13745439023113) (lf 12953575599) (lf 15504023779) (lf 3211591)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 909419) (lf 10201423896))) (node (node (node (lf 2483101701) (lf 1925187) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 132505178595473) (lf 140754200363224)) (node (lf 7674638256168252850312) (lf 1556658) (lf 14832853147) (lf 3326211)) (node (lf 1269787) (lf 292768064666468384) (lf 1062977070778040516) (lf 3342685)) (node (lf 1324114368157466630) (lf 647245) (lf 16175177901) (lf 876572))) (node (node (node (lf 1105927) (lf 136353669906516) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 1744981) (lf 16846266589)) (node (lf 46730922074131) (lf 16845889723) (lf 14832853205) (lf 3227941)) (node (lf 3394471141484863324172) (lf 1597507) (lf 1071984270166999206) (lf 3252619)) (node (lf 128104447402121) (lf 5436448837) (lf 140203907735783) (lf 1376323))) (node (node (node (lf 1140924421) (lf 17046683744) (lf 1140924421) (lf 1140924421)) (lf 132504104607917) (lf 990910679573102740) (lf 69827176415294)) (node (lf 99516071190675) (lf 106115557138605) (lf 140202699579599) (lf 3309873)) (node (lf 53330676293661) (lf 55531042021381) (lf 136904835916005) (lf 15771762704)) (node (lf 1433773) (lf 8707854109071898083468) (lf 508967238281003088) (lf 117659824472116)))) (node (node (node (node (lf 548883) (lf 139650862661696) (lf 548883) (lf 548883)) (lf 15906250925) (lf 8781650092566125265038) (lf 811059)) (node (node (lf 11745239183) (lf 139654620758136) (lf 11745239183) (lf 11745239183)) (lf 29140413874196) (lf 136903762026649) (lf 17249018049)) (node (lf 13745371906056) (lf 17114325179) (lf 59930162520101) (lf 3162443)) (node (lf 95119098552453) (lf 963883583311200390) (lf 1958123) (lf 139648178307096))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 1728595) (lf 2056315)) (node (lf 5570207763) (lf 1531963) (lf 16846119067) (lf 3326221)) (node (lf 14698111123) (lf 106115691421857) (lf 1062977070777794724) (lf 3309923)) (node (lf 11342766215) (lf 12175328519692063703106) (lf 8855504637150434525356) (lf 17046683676))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 11215908654132681342992) (lf 46734747664404) (lf 140754267504860)) (node (lf 15944596496389) (lf 1548349) (lf 53332690034775) (lf 3227943)) (node (lf 14966841487) (lf 811075) (lf 1908841) (lf 83572547584016)) (node (lf 128104984289417) (lf 7315497029) (lf 140203907735727) (lf 1376352))) (node (node (node (lf 84122371432583) (lf 131956697071716) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607889) (lf 47834326425623) (lf 141304358756543)) (node (lf 117108257235077) (lf 864795044787683500) (lf 1144036915530088654) (lf 3244349)) (node (lf 53330676293649) (lf 125907840311429) (lf 136904835915945) (lf 10200776728)) (node (lf 1925295) (lf 7449747535) (lf 132507192107241) (lf 12080472116)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 62128917192783) (lf 2056403)) (node (lf 927837190414786694) (lf 103915996881045) (lf 136354006204568) (lf 3162371)) (node (lf 119307280490633) (lf 2089151) (lf 486445941139456036) (lf 3293515)) (node (lf 125905424130181) (lf 7047094343) (lf 62129722662989) (lf 12885426204))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 6107619411) (lf 2089211)) (node (lf 10403094675) (lf 8254890043) (lf 53332555816989) (lf 3211543)) (node (lf 33537319477269) (lf 141300197728433) (lf 495453140528414758) (lf 3309933)) (node (lf 15503581351) (lf 1925325) (lf 62129856897071) (lf 1597475))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 117112149942421) (lf 140753327849660)) (node (lf 46730922074117) (lf 35738221977645) (lf 69825498701903) (lf 3195179)) (node (lf 122058542678158) (lf 1859779) (lf 66528037642343) (lf 105562780467216)) (node (lf 1044928033423917192) (lf 15906513101) (lf 131407143362735) (lf 1925288))) (node (node (node (lf 92919001325701) (lf 15772467302) (lf 92919001325701) (lf 92919001325701)) (lf 11289668610479358230546) (lf 47834259308566) (lf 1153061709118554334)) (node (lf 954846693886673028) (lf 1432179870104240174) (lf 53332555735073) (lf 3277119)) (node (lf 106113677861009) (lf 1630279) (lf 136905372803241) (lf 105563317338136)) (node (lf 3288703013) (lf 7449862223) (lf 141303419363537) (lf 139650057355316)))) (node (node (node (node (lf 106662426886276) (lf 15302418532) (lf 106662426886276) (lf 106662426886276)) (lf 1433647) (lf 6510223377) (lf 1728691)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 8255152219) (lf 3252619)) (node (lf 118757994471572) (lf 35738356162593) (lf 130307766132933) (lf 3277139)) (node (lf 1026915284316102788) (lf 57179973926980) (lf 16175177957) (lf 14362001436))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 14698586323) (lf 17114816699)) (node (lf 945853788618653843) (lf 4501284810151336230938) (lf 53332555702301) (lf 3326231)) (node (lf 2213753419977885646860) (lf 1153027620231151776) (lf 128108608413863) (lf 3260783)) (node (lf 97318121824421) (lf 1794243) (lf 69826438291503) (lf 1925155))) (node (node (node (lf 891803995215036551) (lf 876640) (lf 891803995215036551) (lf 891803995215036551)) (lf 106114751766697) (lf 990910679573217476) (lf 69827243532351)) (node (lf 46732801187861) (lf 11658630518499585654812) (lf 12913288357382577635406) (lf 3326251)) (node (lf 35736342732825) (lf 6778691653) (lf 7584161893) (lf 117657408552976)) (node (lf 368675) (lf 13758931085) (lf 9372022478413690945710) (lf 105565196386356))) (node (node (node (lf 9887797121270329483268) (lf 16107044971) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532083) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 1252013892092182534) (lf 140200686117051) (lf 53332488618016) (lf 3227973)) (node (lf 417827) (lf 5839052807) (lf 1117024664621465768) (lf 117657945423896)) (node (lf 4094009381) (lf 14966989007) (lf 8892402629997261095088) (lf 117660629778496))))) (node (node (node (node (node (lf 155655) (lf 15772155968) (lf 155655) (lf 155655)) (lf 7315234829) (lf 13893165199) (lf 1007699)) (node (node (lf 112161729912964) (lf 17047576702) (lf 112161729912964) (lf 112161729912964)) (lf 29140480991253) (lf 136903762043093) (lf 141304358969537)) (node (lf 18143619768329) (lf 140200686117039) (lf 1053968771944571074) (lf 3227975)) (node (lf 10773132750418740527108) (lf 127008023109831) (lf 876643) (lf 15771828248))) (node (node (node (lf 4630585349) (lf 1597547) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 132505178579089) (lf 17181909224)) (node (lf 7674638256168252833928) (lf 1458342) (lf 16846151899) (lf 3350935)) (node (lf 1270064574820999186) (lf 35738289045536) (lf 1062977070778040484) (lf 3211615)) (node (lf 11745435815) (lf 630851) (lf 15906676941) (lf 1925148))) (node (node (node (lf 1543577607) (lf 139652204838996) (lf 1543577607) (lf 1543577607)) (lf 35737416605713) (lf 51132995510293) (lf 16846266557)) (node (lf 29139004465171) (lf 12550824091) (lf 14832804045) (lf 3309861)) (node (lf 10805797007) (lf 565315) (lf 1044962122311188646) (lf 3187075)) (node (lf 97318121808009) (lf 6241787981) (lf 132507192058063) (lf 1597608))) (node (node (node (lf 1677795333) (lf 126459138850916) (lf 1677795333) (lf 1677795333)) (lf 106114751733905) (lf 1761367) (lf 69826371108926)) (node (lf 117108257235091) (lf 12953559221) (lf 14967038159) (lf 3326257)) (node (lf 35736342700049) (lf 97926681115943859833552900) (lf 128108608659625) (lf 131951059927056)) (node (lf 1532077) (lf 1695823) (lf 508967238281003056) (lf 12080382004)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 1712209) (lf 679987)) (node (lf 13892722831) (lf 270245118056103956) (lf 136354006221012) (lf 17248952513)) (node (lf 17593863946248) (lf 17114325179) (lf 55531981545509) (lf 3195211)) (node (lf 125905692598437) (lf 1035941177349128326) (lf 1925347) (lf 286748))) (node (node (node (lf 9463472261) (lf 16643981379) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 5839167571) (lf 8523833435)) (node (lf 1812127763) (lf 4228358203) (lf 9224371956933029675162) (lf 3211535)) (node (lf 14698373275) (lf 141300197744829) (lf 1892455) (lf 3342691)) (node (lf 15503532199) (lf 1695949) (lf 1957999) (lf 1376291))) (node (node (node (lf 4764917767) (lf 14362173526) (lf 4764917767) (lf 4764917767)) (lf 11216124826914795126800) (lf 50583239688212) (lf 140754267504828)) (node (lf 29139004497941) (lf 35738222026805) (lf 69825498701915) (lf 3309863)) (node (lf 104464343318670) (lf 1614019) (lf 62129454243941) (lf 9663905808)) (node (lf 792726454291169416) (lf 7315628109) (lf 132507191861423) (lf 15302197348))) (node (node (node (lf 92918464454791) (lf 136354743648356) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 52232641372183) (lf 140204578824415)) (node (lf 117110136316053) (lf 1564735) (lf 53332690051153) (lf 3277117)) (node (lf 10805780625) (lf 125908377182341) (lf 136905372803301) (lf 10200834072)) (node (lf 1925307) (lf 6375989319) (lf 141303419363565) (lf 15772057652)))) (node (node (node (node (lf 1204359) (lf 786499) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 6510223437) (lf 2056371)) (node (lf 1187857) (lf 103366241173668) (lf 1794139) (lf 3187075)) (node (lf 119307817394313) (lf 17114325167) (lf 468429893160960036) (lf 3342667)) (node (lf 125906229502117) (lf 5436399625) (lf 62129722662957) (lf 548892))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 5839151123) (lf 2056411)) (node (lf 12013707411) (lf 4228341811) (lf 51133398294557) (lf 3227927)) (node (lf 51129505521685) (lf 141300197630113) (lf 468430992672604198) (lf 3342701)) (node (lf 127005338427527) (lf 1695939) (lf 69826572574799) (lf 14227767331))) (node (node (node (lf 11208351879) (lf 139652339056726) (lf 11208351879) (lf 11208351879)) (lf 106114751783057) (lf 121510599237829) (lf 2089087)) (node (lf 46732801155093) (lf 35738221977629) (lf 69825364451415) (lf 3244331)) (node (lf 122058542629006) (lf 1613893) (lf 7584161895) (lf 9664225296)) (node (lf 1044931881915957384) (lf 14027432077) (lf 140203773255855) (lf 16107503728))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 1482931) (lf 51682885550102) (lf 1153061709118554302)) (node (lf 954862087049461892) (lf 1432213954964701230) (lf 53332622934096) (lf 3326271)) (node (lf 105563922038928) (lf 5839118407) (lf 1117024664621465828) (lf 10201096216)) (node (lf 4094042157) (lf 7449731087) (lf 141303419347177) (lf 12885450816)))) (node (node (node (node (lf 1089541) (lf 15435874371) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 7583965201) (lf 137454121795762)) (node (lf 7674566190327676371080) (lf 103366241058964) (lf 6376087635) (lf 3260675)) (node (lf 118757524668552) (lf 35738221944865) (lf 130307766132901) (lf 3178845)) (node (lf 1026919682631049348) (lf 57179302821896) (lf 132507057823949) (lf 786460))) (node (node (node (lf 13221666949) (lf 14227955796) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 14295916691) (lf 16846119099)) (node (lf 1220629) (lf 12819341499) (lf 51132995575837) (lf 3277083)) (node (lf 3394345040695296950284) (lf 9445602264933595480224) (lf 131407143526599) (lf 3285391)) (node (lf 92919941079177) (lf 1925339) (lf 110620845065368920025317422) (lf 17046683683))) (node (node (node (lf 1122313) (lf 1925216) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 990910679573217428) (lf 69826438225983)) (node (lf 46732801122309) (lf 106115557187765) (lf 140202699612375) (lf 3178801)) (node (lf 53328528777241) (lf 5704818693) (lf 8121032805) (lf 9664462864)) (node (lf 483373) (lf 15906611405) (lf 1974385) (lf 12080144436))) (node (node (node (lf 95117487743109) (lf 16108052592) (lf 95117487743109) (lf 95117487743109)) (lf 1466515) (lf 122060287959250) (lf 17249067257)) (node (lf 1252047976952643590) (lf 12953575599) (lf 1859683) (lf 3293509)) (node (lf 811043) (lf 6912794631) (lf 1117024664621449384) (lf 10201333784)) (node (lf 3020201997) (lf 16040730831) (lf 9445818464107209818288) (lf 12885688384))))) (node (node (node (node (node (lf 548871) (lf 131954281152576) (lf 548871) (lf 548871)) (lf 11879686309) (lf 16040845519) (lf 1007667)) (node (node (lf 1216014781417381894) (lf 136355548954736) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 32988906012708) (lf 119311441764505) (lf 141304358904001)) (node (lf 18143619751945) (lf 17114341567) (lf 1876069) (lf 3293511)) (node (lf 10773348923200854310916) (lf 118211393151111) (lf 1007723) (lf 131951596797976))) (node (node (node (lf 2483200005) (lf 1925315) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 131955422773452) (lf 17181909208)) (node (lf 1204243) (lf 1556646) (lf 14967070875) (lf 3211529)) (node (lf 1270064576834265106) (lf 35738154827808) (lf 1044961022799544484) (lf 3318163)) (node (lf 96218610196615) (lf 647235) (lf 15906676909) (lf 16107044892))) (node (node (node (lf 2617319431) (lf 14362083414) (lf 2617319431) (lf 2617319431)) (lf 62126769446957) (lf 50583239802948) (lf 17248919773)) (node (lf 46731190509587) (lf 16845856923) (lf 121510666338508) (lf 3326245)) (node (lf 14966595727) (lf 581699) (lf 1071984270166769830) (lf 3219847)) (node (lf 128104984289445) (lf 7315529805) (lf 132507192058031) (lf 14228455508))) (node (node (node (lf 1677860873) (lf 15301697636) (lf 1677860873) (lf 1677860873)) (lf 132504104607913) (lf 52232641470535) (lf 141304358887647)) (node (lf 117110136283283) (lf 12953559213) (lf 17114587351) (lf 3309875)) (node (lf 53328528744465) (lf 125908377247941) (lf 136905372803303) (lf 136349106503696)) (node (lf 1925293) (lf 5436465223) (lf 508967238012370992) (lf 125356405981236)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 6510223439) (lf 67076786634802)) (node (lf 113811198713999) (lf 32988905898004) (lf 119311374647448) (lf 141303956250817)) (node (lf 17593863929864) (lf 1564847) (lf 59930162274341) (lf 3244363)) (node (lf 99517145063557) (lf 5436399685) (lf 2056427) (lf 1376284))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 6107603027) (lf 8523833403)) (node (lf 5570224147) (lf 4094124083) (lf 1810525) (lf 3178773)) (node (lf 119859250946194) (lf 141300197744817) (lf 61029808136231) (lf 3178861)) (node (lf 127004935774343) (lf 1679555) (lf 69826572574823) (lf 12080021539))) (node (node (node (lf 4765048839) (lf 15772336214) (lf 4765048839) (lf 4765048839)) (lf 106114751783081) (lf 121510599237843) (lf 140754267373756)) (node (lf 46731190542357) (lf 35738222026781) (lf 53332690001999) (lf 3326247)) (node (lf 122056529363086) (lf 1630403) (lf 66527500755045) (lf 11275468816)) (node (lf 1044931881915957412) (lf 14027432133) (lf 140203773452495) (lf 15436415078))) (node (node (node (lf 92919001325703) (lf 139653278580836) (lf 92919001325703) (lf 92919001325703)) (lf 3959857203) (lf 51682885648454) (lf 140204578824383)) (node (lf 117110136283269) (lf 69823350956091) (lf 53332690051105) (lf 3309885)) (node (lf 12953329817) (lf 954875284410613892) (lf 132506789388457) (lf 11275534360)) (node (lf 128655344124076) (lf 7449731143) (lf 132507192107185) (lf 131953475846196)))) (node (node (node (node (lf 1597575) (lf 1597536) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 62128917192781) (lf 1859795)) (node (lf 26940249612297) (lf 103366241173652) (lf 6376104027) (lf 3195139)) (node (lf 87971199090824) (lf 1581121) (lf 486445941139210276) (lf 3211601)) (node (lf 125906229436549) (lf 5436383241) (lf 13429734148749316948012) (lf 1597468))) (node (node (node (lf 11074117765) (lf 14227865684) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 102157552558725185994768402) (lf 2056379)) (node (lf 14161191059) (lf 4228341787) (lf 53332555767885) (lf 3277079)) (node (lf 51131384602653) (lf 869299194305052832) (lf 495453140528185382) (lf 3211631)) (node (lf 15503515783) (lf 1794255) (lf 69826572574767) (lf 14362001443))) (node (node (node (lf 13355835527) (lf 15301640288) (lf 13355835527) (lf 13355835527)) (lf 132504104607919) (lf 121510599237781) (lf 69827243663455)) (node (lf 29139004465157) (lf 35738221912093) (lf 69825364418639) (lf 3260715)) (node (lf 1318945) (lf 5704884293) (lf 8121032807) (lf 13087408144)) (node (lf 1044931881915941000) (lf 14832738501) (lf 8855513644349823500462) (lf 16644374648))) (node (node (node (lf 756688309476966532) (lf 136354877866086) (lf 756688309476966532) (lf 756688309476966532)) (lf 12550840499) (lf 122610110881991) (lf 1153061709118423230)) (node (lf 47830433718291) (lf 12953575611) (lf 53332622934048) (lf 3350935)) (node (lf 303139) (lf 6912860231) (lf 1080992019110461608) (lf 13087473688)) (node (lf 3288702989) (lf 4058707078566841466894) (lf 141303419347121) (lf 13087801408)))) (node (node (node (node (lf 872488965) (lf 15436636262) (lf 872488965) (lf 872488965)) (lf 4228259887) (lf 62128917192721) (lf 2039929)) (node (lf 7674638247921714299016) (lf 12819259559) (lf 14967087323) (lf 3293443)) (node (lf 118757994471560) (lf 35738289143856) (lf 128108474179749) (lf 3195229)) (node (lf 1368103) (lf 57179973926920) (lf 132507057823917) (lf 15301640220))) (node (node (node (lf 13221798021) (lf 15772319828) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 14698602707) (lf 17249034477)) (node (lf 15944596496403) (lf 12685107379) (lf 12839366271999406604316) (lf 3326235)) (node (lf 3394471143134332141588) (lf 1153027620231053472) (lf 131407143297191) (lf 3309935)) (node (lf 128104447402149) (lf 1053962173398220994) (lf 110621361578709332567638062) (lf 12080971828))) (node (node (node (lf 1140924423) (lf 16107044960) (lf 1140924423) (lf 1140924423)) (lf 132503030833321) (lf 972894631594852500) (lf 69827176546398)) (node (lf 83417800140907063963435012) (lf 12953559227) (lf 14967070935) (lf 3211569)) (node (lf 35736342732817) (lf 6778560517) (lf 8121098345) (lf 125353990062096)) (node (lf 483363) (lf 14832738445) (lf 62129856716849) (lf 13087703092))) (node (node (node (lf 112709673787525) (lf 16643981419) (lf 112709673787525) (lf 112709673787525)) (lf 12550824083) (lf 118761685926086) (lf 17249067249)) (node (lf 1253401) (lf 1581247) (lf 6913040483) (lf 3342661)) (node (lf 1351717) (lf 56630687948871) (lf 1925227) (lf 125354526933016)) (node (lf 7315234853) (lf 14027448463) (lf 9445818464106941382832) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ba318c5870c61 0xb543d4488d86f2 0x224613a82a2911f 0x7ba449c42d08e1) (w 0x198a17dc2fb060a 0x35414448958c0a 0x1a543608186912f 0x24a44cc00d0d26)) (q (w 0x18642a140938476 0x22762d786609137 0x11742cd803d06e1 0x10ec31a864b08b6) (w 0x2286033810c913f 0x192a451c60d08e1 0x10b422448a58c66 0xb540668288914f))) (q (q (w 0x9ec09748a98c1a 0x19f445248ab84fa 0x1fbc2cd87e6915b 0x22c634587fc915f) (w 0xbe617c830303dd 0x14c2459c16f023d 0x22cc3ed48b589fe 0x18cc340864e916f)) (q (w 0x19f4345880a9173 0x22f62cd88a49177 0x22fe40588070ffe 0x22f63ec88bd0f99) (w 0x1d1c38648c18faa 0x2316319864e9187 0x11ba463c2e51171 0x154c2f348c9885a)))) (q (q (q (w 0x233645987fc9197 0x22ec44586811011 0x233e18982a69177 0xa8a468c6090a29) (w 0x166c29148d38626 0x11bc302865e91ab 0x2366216844a91af 0x234a46dc6330c99)) (q (w 0x21a40f748dd84ea 0x215a46fc1890322 0x1acc07d48e18a9e 0x1e4407687988d67) (w 0x239612d81ee91c7 0x239e25785910ca1 0x181c137865f05e9 0x1f1c07687be91d3))) (q (q (w 0x23b62cd865291d7 0x1932350c6a10d71 0x3b442246b98c2a 0x1c9c38948ef8fe6) (w 0x23c60f083ab0db2 0xb9c2c585cb03dd 0x6ac15248f385be 0xfc41fa88d691eb)) (q (w 0xfd6133833887e3 0xcfa47bc2ed0545 0x193a47cc16f060e 0x1b6a47dc4af0596) (w 0x117236dc1e10d4a 0x225423748fd8872 0x24060d582a691ff 0x9f4151490385fe))))) (q (q (q (q (w 0x241e0d5805a920b 0x7ba484c60b0a29 0x139c23e490b8c6e 0x1ad63a186b4921b) (w 0xa5a487c5af0cc9 0x1a9435d491184ea 0x81c0f746bb81f6 0x20be417801a9227)) (q (w 0xa9a48ac1ad0a8d 0xc2c0f74917834a 0x246633e86248617 0x11fa48dc2ff0545) (w 0x18b4331491d8c36 0x248630d82a4923f 0x112a491c6350959 0x1b640f049258c1a))) (q (q (w 0x249e20185da8db3 0x24a62d1825f0c01 0x2112495c0bd0239 0x6b43e3492d8d06) (w 0x129e25384ea925f 0xa22275c63d0c39 0x230c39b49318c1a 0x24ce17885bd0756)) (q (w 0x18a249ac3550735 0x18cc33949378a76 0x24ee3a186989273 0x7ba49ec00d0daa) (w 0x12bc230493f85d2 0x24fe170893e9283 0x1c3a4a1c1ad0edd 0x24ee1d5800d1276)))) (q (q (q (w 0xa624a2c6150cf5 0x1344237494784ea 0x252e1ad84469293 0x1daa4a6c07103ad) (w 0x12e43b5494f82c6 0xb2c191495189f6 0x169429249538ca2 0x255e2ad839a92ab)) (q (w 0x2ea351c6a50d45 0x182428846a584f2 0xd6c1cd4959888e 0xc2410681ee92b7) (w 0x9d44488299052e 0x257e13d861c92bb 0xd5429149618c7a 0x198a4b2c44712c7))) (q (q (w 0x9ec0f749678c56 0x25ae31a861c92d3 0x25b625c80db0891 0xa2a4b7c53b0c49) (w 0x106427c497182fe 0x25d606d876a92e7 0x13da4bbc35b0ffd 0xd3c1c5497982d2)) (q (w 0x25ee20c84fa8717 0xc4c33a497d82d2 0x2606242862292ff 0xc9a31dc63b03dd) (w 0x107c27c4983847e 0x261e1ad844c930b 0x13ea4c4c0cf0f21 0x1a64006498b881a)))))) (q (q (q (q (q (w 0x183422446998d36 0x10fc275469b8516 0x26361ad87e689d7 0x17ea4c7c6db0e81) (w 0x88419249918b22 0x8fc19249938cc2 0x6cc4b482a2932b 0x266613a8294932f)) (q (w 0x7ba4cdc2c30c39 0xbb4330499d8352 0x26860ae8790933f 0x7824d1c0d50899) (w 0x6544cc493d927a 0x269e20c87d4934b 0x149a4d4c41b09f5 0xa224d5c17f06aa))) (q (q (w 0xd5422649ad8c0e 0x26c620c839a935f 0x1f6236ac6d503c1 0x180c28849b3835a) (w 0x1c3e38783aa936b 0x7ba4dbc15d09f5 0x10644ad49b985ba 0xd6c4ab495b8ab6)) (q (w 0x26ee25c87aa92af 0x11324dec05d021d 0xec14b49bf8972 0x270e25c878e9383) (w 0x33c22649c592f6 0x25ea4e4c4b9138f 0x92419249cb8972 0x1f040b489c4939b)))) (q (q (q (w 0x27164a1896f0d16 0x1f524e7c20d052d 0x6b44b78689138a 0x274606a828a938b) (w 0x18924e9c6890c49 0x33c3d349d58d16 0x5a40ae879293af 0x262606a898893b3)) (q (w 0x14924edc0670e9d 0x181c33149dd8b4e 0x278625b844693bf 0x1a4e34a86930019) (w 0x112234ac15d12f5 0x12e427b49e38972 0x279e0ae84f693cb 0x23224f4c3010ce9))) (q (q (w 0x163c31d49eb89a2 0x27b60b883368c77 0x13e24f7c1ad0f81 0x33c4f149f1872e) (w 0x27d6319867493e7 0x89c2de82ef131d 0x1f224c7c65f0cc6 0x271449749f7890a)) (q (w 0x6b44fb8936925f 0x5a44b9493789a2 0x27de34587c0938b 0x1a244fb89c50fa9) (w 0x250c4b7892f126e 0x27143d3492f835a 0x24bc4d949378f26 0x149a497c96f0cfa))))) (q (q (q (q (w 0xc4c33d494386da 0x26ce068810e92df 0xc824fcc4850c51 0x92419349fb85da) (w 0x27fe26884f493fb 0x54a500c26d0545 0x13443ec4a0385fe 0x9f430e4a058f92)) (q (w 0x134427b4a07887a 0x282e24586289413 0x229a506c1631395 0x1f62507c0db0972) (w 0x28463e387c913d6 0x14ec509c4890c51 0x19f45084a15925e 0x18940d68a1506e6))) (q (q (w 0x24bc29d8a0b0a76 0x284603a80a2925f 0x4843b480750fb1 0x285e21c847c942b) (w 0xb1616382c50c39 0x136c1d588c30e49 0x136e1248322858f 0x234a461c1630f31)) (q (w 0x28661898945928a 0x1e4250dc16d0145 0x107c27d4a1d82c6 0x26e617189b8943f) (w 0x1da2508c2691421 0x55c4bd4a2182da 0x28960b084f69447 0x1f2a513c48b0c45)))) (q (q (q (w 0x36c3d54a29835a 0x28b62c885e49457 0x144a517c43908bd 0x18242984a318c16) (w 0x26e251ac4731467 0x28de19f833b04aa 0x28e6326851d0529 0x193430a82070529)) (q (w 0x22c0514a3b8416 0x28fe2d7865e947b 0x9d44e0c9c11331 0x290e220847e9483) (w 0x14ca522c9770895 0x66c14a4a4789fe 0xa92524c1e504ee 0x100c2ec4a4b80b2))) (q (q (w 0x16e42dd88f0949b 0x29463048534949f 0x6e2529c5030a85 0x186c49082a30462) (w 0x295e028811e94ab 0x193252cc6030a61 0x98c17c4a5b8b22 0x112a52ec33b0682)) (q (w 0x29862168a5f931a 0xa92531c3730a91 0xa92532c47f0a76 0xbc08d4a67833e) (w 0x158c3144a69823e 0xbe4115833e94d7 0xbe2536c2e31372 0x29be19d834104c2))))))) (q (q (q (q (q (q (w 0xbe412a808b0479 0x29bc17189b914da 0x185452d851685c7 0x296e14e829702fe) (w 0x11d2536c1b30541 0xdcc29a4a7186f2 0x29d618082a094e7 0x193253bc3550a29)) (q (w 0x16bc41d4a798b36 0xde42394a7b9082 0x244e116891294fb 0xd0414b829d04ee) (w 0x2a06076845e94ff 0xe82541c6190529 0x186414c4a85883a 0x2a0621c8a80950f))) (q (q (w 0x32544c3e10109 0x15842a246a38d46 0x6dc1524a8b8a06 0xc2e188830a951b) (w 0xa92547c1970531 0x8c613a88910462 0x179a548c63703de 0xa62549c41d0b5e)) (q (w 0xbb415349cf939e 0x179254bc19f152b 0x16b433d4a998b5e 0x2a761bc88009537) (w 0xc3c153823302a5 0x2a7e11582a68467 0x14d2550c30b1121 0x2a961bc8aa389fe)))) (q (q (q (w 0x2a9e2c8862b0ca1 0x19d24aec23112b9 0x15404d4aa98c76 0x2dc30e4aab80a2) (w 0xb9c16f81ee955b 0x2abc11789f4955f 0x2ace30a86749563 0xcfa55ac5030a81)) (q (w 0x117a54fc2fd153e 0xbfc1534ab78066 0x146e28d864a9573 0x19e433b85cb0c75) (w 0x192c30885289577 0x7bc1868676957b 0x1624326430d8c76 0xa5c53f8abf8c2a))) (q (q (w 0x24a53fc2e50676 0x162c2ed40938812 0x175e2c585d68bb7 0x14121c6c34f0719) (w 0xd341b7450586a6 0xdc61a6837086df 0x16aa2ecc58b0bb1 0x162c49345ab8b12)) (q (w 0x2a062438a80924f 0x1662526c58b1499 0x16042cb45998b02 0x68e0bc81a28b2f) (w 0x9ca0bcc1790341 0xd2421b41a182f6 0xd961a2836484e7 0x6121c1c3470705))))) (q (q (q (q (w 0x160c2df418582ee 0x16fe2c185c0886f 0x14022dec5830b79 0x5dc0c345018b0a) (w 0x17062a88aa4830f 0x29ba51dc2e91475 0xeec44f4ac182e2 0xfc626b83f0913f)) (q (w 0x293a199c3331561 0x5c41714a4f8b06 0x2a4e2aa8a9285c7 0x3244cc1771131) (w 0x1a5c006469f8d3e 0x3634e800c8d2f 0x78234ec6d103c1 0x1b5c0f046d18da6))) (q (q (w 0x68637381a083c3 0xeaa369c70b0755 0x1c441d546d78e1a 0x1c2e38983aa8dcf) (w 0x9ca1d5c7150755 0x1c64139470d8e36 0x1c46396850084e7 0x1402389c72b0a01)) (q (w 0x1d2431845018e52 0x1c063a287008c63 0x1b4a34ec7450d39 0x1d1413946d38e8a) (w 0x14063a2850084e7 0x1cc238ac7470e3d 0x1d1c34b47198e8e 0x1b463a386d08d2f)))) (q (q (q (w 0x1ac236bc7470dad 0x1d0c36146b18e86 0x1b2e3a186ca8d87 0x1c1237dc7430df5) (w 0x1cf439d47058e86 0x3639e800c8e37 0x1b9a0f0c73d03c1 0x1c9c37e46e78e7a)) (q (w 0x1c1e39387068dfb 0x1c2a34fc7270d3d 0x1bdc37a470b8e4e 0x1b1e37b86c68deb) (w 0x1b3a35fc6f70d7d 0x1bdc35546cf8dee 0x1b9637b86e48d57 0x6a37bc8270035))) (q (q (w 0xd4400d43b5876a 0xd361a6801a86a3 0x6a38fc7b30035 0xd0c00d4727904a) (w 0xd3e1a7801a8687 0x6a1a9c3530035 0xeec00d43af875e 0x1ca63e2801a8777)) (q (w 0x6a395c81b0035 0x1fdc00d472d901e 0x1cee419801a8e63 0x6a39ec82b0035) (w 0x207c00d47439026 0x1d1e3bb801a8e8b 0x6a3a4c8170035 0x1d5c00d47778fbe)))))) (q (q (q (q (q (w 0x6e3cb801a8eaf 0xefa00cc019077d 0x5c1df40138026 0xefe0be8710802f) (w 0x1402388c17d0e25 0x265c153417d82fa 0x1c4e1d8889e8a03 0xa2a199c3290665)) (q (w 0x9bc49e47978c16 0x6441747b384e2 0x1f164408013002e 0xbaa3efc1ad0a89) (w 0x192c300863704be 0x1fde2b7859b0ca6 0x16ac407c2150c9d 0x205e18582a29027))) (q (q (w 0x1ca240dc2d5064d 0x1fa240fc0e501d6 0x170c2fc482586f2 0x10d41bd8698904f) (w 0x1fa2415c47108ea 0x21ba419c7ef0b5e 0x63c14c489f86b6 0x1fbc2ac87e6927b)) (q (w 0x2ac62ae886e932f 0x2102561c55d1071 0x21d2562c8390ab2 0xd42563c54f0ab2) (w 0x192a564c9210356 0x116c1ec88139026 0x2b362ae87e69597 0x170c567c1ad0a85)))) (q (q (q (w 0xcfa568c56f0a06 0xcce5578333060a 0x954569c2fd067d 0x2b5e1aa846095ab) (w 0xa52199c3330675 0x292652482770076 0xcec51d822d03de 0x24ea53fca7f0682)) (q (w 0xe8249dc431085e 0x5fc28a4ad98832 0x111c05e8609053a 0x8442d54adb889a) (w 0x2b7e492828895bb 0x194c327820b1215 0x2b8624286269217 0x29fa571c6330ced))) (q (q (w 0x8440cd4a7f85ca 0x185414a82970076 0xa5a572c6530c9e 0x7ba524c2771492) (w 0x247a130c26104aa 0x105c1d5491f899a 0x19643074ae78826 0x2bae30a865095d3)) (q (w 0x11fa576c5930bc5 0x32c0874aef8c26 0x13ec47385e895e3 0x2bce32e84f891cf) (w 0x2bd62c085830bc9 0x1ada57bc4410175 0x166257cc0fd001a 0x246a57dc70b0e66))))) (q (q (q (q (w 0x2f42254afd84ea 0x2c06258844695ff 0x12c4581c4cd09ed 0x2c1e286860e960b) (w 0x193a584c4dd0f89 0x2340504b0b8c6e 0x2c3e1838ae2961b 0x2c0a588c68109ce)) (q (w 0xd5428b4b038966 0x2c5626486629627 0x1f1258bc3dd0c9d 0x14c258cc4e509be) (w 0x2c7627f8b1b8b5e 0x4c00b80190e61 0x2c8628785e8963f 0x16d431784b711e1))) (q (q (w 0x247c332866309ea 0x4c00b873a9647 0x12bc2244b25910a 0x2ca62c885e2964f) (w 0x13ea595c3070679 0x160c2f14b2d882e 0x1a045874b2f8b02 0x2cce2d785e29663)) (q (w 0x198259ac4e50901 0x111a59bc21f0442 0x199259cc349068a 0x236a59dc21f0442) (w 0x2f40874b3d8d02 0x1b4c3978596967f 0x16040fc83c71683 0x2d062c08b409687)))) (q (q (q (w 0x24e25a2c1f90b2d 0xc4c5714b478cfe 0x2d2e2c285129693 0x24fa5a6c67f15c5) (w 0xeaa5a7c58b046a 0x139c4054b518dca 0x2d56026853496a7 0x2d5e110821d148d)) (q (w 0x14c25acc4ff0a25 0x24425adc3ed07e6 0x12c5aa4b5d85ca 0xc4c273867696ab) (w 0xa428a4b5f8c66 0x2d8e27f851096c3 0x26625b2c40f0e1d 0xf3428b4b6785ca))) (q (q (w 0x2fc2604b698792 0x1b9c34c87210186 0x1b6c39a4b6b8e1e 0x197a5a2c581168a) (w 0x198a5b6c5870b06 0x201a5b7c2ef0c5e 0x22225b8c67f0d02 0x2dce5b8880b0d1a)) (q (w 0x1e9a5bac3cd0a21 0x13fc5aa4b778cfe 0x2dee21c846096f3 0x192a5bec2cb0641) (w 0xfac32f4b7f8b22 0x2d2a5c0c4d309f2 0xfc1a64b4b8b02 0x2e1620d83a09707)))))))) (q (q (q (q (q (q (q (w 0x11225c3c0e70e55 0x1caa5c4c0c3015e 0x2e2e0098019002e 0x198a5c6c35516f5) (w 0x13242404b8f85da 0x2c7e4028b1e9723 0x2e4e1e183c712b1 0x19825cac3731721)) (q (w 0x49c0a04b978c5e 0x2e6e2d188da9733 0xe142054b9d85d2 0x139404684230b8a) (w 0x2e7e33f88c48817 0x150a5d0c7410b79 0x2e725d1c5c70366 0x5c3a14ba58cfe))) (q (q (w 0x2e9e42780190026 0x19da5d4c2ff0671 0x18cc33f8b9d0616 0x2eb621c84829757) (w 0x2aea5d7cb6f11e1 0x2aa25d8c68705f6 0x1a1c131825705f6 0x2ece1af839c9553)) (q (w 0x2ed613581710679 0xdc25dbc3730901 0x2ee622e845f07ae 0x19325ddc01101ce) (w 0xfa427b4bbd8c6e 0x24e411c830c977f 0xd541ce4bc195c6 0x2e0a5e2c45f1787)))) (q (q (q (w 0x4c1b84bc7802e 0x2f2622e845f07ae 0x1c2a539ca730905 0x1c3a5e5c4d3099a) (w 0x2c025e6c4d3099a 0x645924b01885e 0x121422e4b25910a 0x19f446d4bcf8872)) (q (w 0x2f4e25784f697a3 0x26e25eac3f9084d 0x2b041718a370472 0x95c0f742e382e2) (w 0x106c27c49b984c6 0x2e765ce82fa946f 0x6a5ebc3730905 0xb8c3af4bd981de))) (q (q (w 0x39c1a742e390d2 0x2f76272847a97b7 0x2f625efc2770535 0x132427c4bd981ce) (w 0x14125f1c47b17c3 0x8e42eb45058b1a 0x2f9e58b8bd097cb 0x22925f4c44106a1)) (q (w 0x2825f5c5a1098a 0xc5433a4bed8116 0xc3c5364bef8b96 0x2fc60338b8494db) (w 0x103c1cd83ed09f1 0x2fd6097815497e7 0x20325fbcb570649 0xf641b84bf99672))))) (q (q (q (q (w 0xd1c1a2839a97f7 0x2ffe0bf81d097fb 0xe6a600cb5b09f1 0x2efc27d4c0386ee) (w 0x301602e81d0977f 0xfae1f583e70a61 0xdcc1cd4c019802 0x30261cb810e980f)) (q (w 0x5e2605c737086d 0xb40504c0d86fa 0x6941504c0f8146 0x304e0ff81849823) (w 0x305629c84030719 0x13d260bc4890c4d 0x1adc07d4c198832 0x59c51b4c1b801a))) (q (q (w 0x28c0168084983b 0x58c4f2402d8142 0x30862eb8674983f 0xcca611c59b0c95) (w 0x26e456943338602 0x297652e82df155e 0xe72554c5c31551 0x36c3c74c2586b6)) (q (w 0x30a63428626984f 0x30ae3e685590fa9 0x2abc19c85ef1679 0xcca2f7c9f50b96) (w 0x14fc0dc4c2d8d02 0x27d2617c059046a 0x1a3452e4c318d02 0x30ce345862694bb)))) (q (q (q (w 0x11fa61ac6890c4d 0x10041c64c379242 0x30ee23f8c3988fa 0x5b408f4c3d8882) (w 0x14c2620c06b187f 0x1f3a621c5b106ee 0x24c33d4c458aae 0x31262d38650988f)) (q (w 0x2232623c615188d 0xa9c0cf8a5194a2 0x6542924c4b85da 0x157c3ea4c4d8b3e) (w 0x31462b38624989f 0x314e2a0892f0a85 0x27aa62ac5030a49 0x15b43124c5786f2))) (q (q (w 0x223262dc68318b3 0x140c2914c5d885a 0x10e423f4c5f8ac6 0x318e3448c5898c3) (w 0x29d24e3c35b138d 0x2ace0d985d11566 0x2b82632c4190bd1 0x7fc5a04c678d16)) (q (w 0x3dc07c86a298d3 0x20ae38783ab1056 0xfda635c20b0671 0xfc62da837507e2) (w 0x116a1fbc6c30e1d 0xde41cf4c6d86aa 0x31c61ad851498df 0x31ce0b88261066d)))))) (q (q (q (q (q (w 0x112a63ac6850ced 0x15342894c7786b6 0x132c27b4c7989fe 0x125c24e844898f7) (w 0x31fe281861c98fb 0x320622d803d08b9 0x25ea641c15d0211 0x134460f4c8582c6)) (q (w 0x32262e58678990f 0x322e1a283490895 0x322e64580db0f29 0xd141a3855f1361) (w 0x20642ae8510991b 0xd2c1a285910b36 0x19fc6468828991f 0x2fe425c87949923))) (q (q (w 0xa72649c80d17f3 0x170c3394c958322 0xd241a38948992f 0x10e4243890c9933) (w 0x6400983429937 0x327e16a8288993b 0x1741ce4ca181b6 0x329610881989947)) (q (w 0x46a653c5311039 0x2fe440a4ca982de 0xb9414e4bf9901a 0x32b627486789957) (w 0xb9c3264caf8b92 0xc82658c5a70c66 0x18cc5f74cb385aa 0x32de033810e996b)))) (q (q (q (w 0x11fa65cc16f0675 0x11f265dc47d0802 0x27ac4184cbd890a 0x2c5658a847c93d7) (w 0x5b465fc075022d 0x330e33e8ae29983 0x331622e83d708bd 0x1f0a663c46f1021)) (q (w 0xd1c4d84cc98ae2 0xe1c2404ccb868a 0x32f621c8cbc999b 0x2032667c015025d) (w 0x326440848c99192 0xd241a3846e99a3 0x19cc5f2867699a7 0x9a40448a1a97cb))) (q (q (w 0x106c20c87551052 0x75250dc06f081a 0xe1c2414cd580de 0x33664f2879499af) (w 0xd141a48aff0231 0x336e17c833695ff 0x1802464c0ed1191 0x15bc3e14cdd84ce)) (q (w 0x327600b8c9c99bf 0x32725dec59b1779 0x8b42fe4c9d9046 0x338e281852699c3) (w 0x33961a283470739 0x192a673cc8b1019 0xf3c1e9845b0c26 0x92420e85e699d3))))) (q (q (q (q (w 0x33b621f847c99d7 0x33be07580e50685 0x274a678c5730c49 0xff42fc4cf38ae6) (w 0x1ac635886ea99eb 0xc82375c67f1969 0x1cc1a14cb582c6 0x6bc0e94cf780de)) (q (w 0xd142a7851099f3 0x121c47e4cfb8696 0x137c23e4cfd81da 0x64c3e14cff887e) (w 0x11041c385270686 0x340623e84810c2e 0x340e646859b1051 0x205423f86170a46))) (q (q (w 0x18a44168d010802 0x33660ab8cd89a03 0xa94153827b1225 0x1f0c0d681d303aa) (w 0x34164118557103a 0x203257fccd915fd 0x127c40a8aff08b6 0x327421f847d0992)) (q (w 0x131422d4aff9a02 0x24ac2254cd98872 0x336440683450692 0xc41a1492b95fe) (w 0x186413e80510a4e 0xa9257fc2a3054e 0x6b467b8cd984fa 0x33de2ab881d0f86)))) (q (q (q (w 0x20b4495805d19ca 0x3294291492b8c52 0x2f44b84ca58a4e 0x9b430c811d0a4e) (w 0x20c418988d315fe 0x20441a483471292 0x237441849719256 0x232414c4aff89a2)) (q (w 0x9d457f87c30322 0x20441a389710fba 0x74a464c8151256 0x3324464492b835a) (w 0x2bfe2b287c292e3 0x2052664ccdf1051 0x2324664882d191a 0x16442f448c992e2))) (q (q (w 0x33260b5832692e3 0x3406411830b0a01 0x140c680818d0a4d 0x2052680caff0f86) (w 0x20c4464848919a2 0x340c4164cd19a02 0x2f408b4cd199a2 0x33de67b8d049a03)) (q (w 0x140c2918cd11029 0x110c5fc4aff95fe 0x166c33f864a99a3 0x89421b4d038c66) (w 0x1c6c29a85311a0b 0x11cc07d86b7191a 0x1c1a483a7068e 0x155c07f834b0016))))))) (q (q (q (q (q (q (w 0x121c40a88111292 0xd241a38cd1101a 0x19ec2f685228017 0x234c30a86190cee) (w 0x11bc41884c90626 0xe9e1a483471292 0x2bfc40e800b1191 0x20a462d89ea8017)) (q (w 0xe9a38dc3470aaa 0x332c41443a78ada 0x2044406871b074e 0x20b4244848b102a) (w 0x232457f881d0016 0x20642ad8cca8017 0x1c6e33e8626874f 0x28621d3c00b074d))) (q (q (w 0x132426888310b86 0xd241a3881d08de 0x67c46748c99052 0x2a8c57fc83113d7) (w 0x153c1a483471292 0x122c31348c99192 0x14442578b7e98b7 0x252457f853496ff)) (q (w 0x15441a58349068e 0x274e2b389d295ff 0x23244168aff103a 0x2c40c83a71052) (w 0x20442438a2e8017 0x55c5e943a78016 0x33bc029811f08b6 0x11f423f84c9074e)))) (q (q (q (w 0x2c40884870872 0x33ba005c81517f2 0x186c15143a780b2 0x2bfe0d682a49193) (w 0x332e019803d0239 0x1460288053186d 0xa2261bc1ab0f85 0x341e1518cd184da)) (q (w 0x20543aa841b17f9 0x152c67b4d0982e6 0xc4c6488ae299ef 0x11bc4a484c91062) (w 0x20544088349068e 0x13746634d0b890e 0x132420383d9193a 0xd1c57186750c96))) (q (q (w 0x3244319800b0692 0x329a648c8150626 0xbb433d85ad0b9e 0xb5427b83210992) (w 0x130c64e879502c6 0x18cc64884af098a 0x324640a834b068e 0x13e46778a1b0f85)) (q (w 0x1e5464e8163198a 0x11f426f84c909ca 0x20c44a488110872 0x20541a483471922) (w 0x3b44ae4a1b9a16 0x286e4118a1b0fba 0x3272648c0ed16b9 0x117466284010986))))) (q (q (q (q (w 0x121c21c847d08fe 0xd1c4a48814994f 0x342408f4cc78692 0x121c6538cef00a2) (w 0x286c3fa8cc71022 0x31ae63588da998f 0x9ec11a8aaf03de 0x30c434082a3054e)) (q (w 0x1fd466388310602 0xd0a50dc8231436 0x2c665827d186e 0x136c3aa4c378916) (w 0x30dc15382ed1882 0xd0c3ca82d502c6 0x332c13a827d0fba 0x30cc3fa88150016))) (q (q (w 0x2e2458c351052 0x10e423f83a7194d 0x20c440a8c991022 0x286c416848b0e36) (w 0xe9c00582a4874f 0x20b2005ca1b105a 0x2c2a58a0b19ee 0xe9e25786508017)) (q (w 0xa62005c00b1925 0x205250dc19101c6 0x55c08f400b8016 0x324e2d689f4986f) (w 0x2c6e1a583471635 0x14c2653c00b0921 0x187c6534cc78aae 0x33be13a82a4994f)))) (q (q (q (w 0x7bc64e863d140d 0x148c0c683671706 0x327267bc8230a4a 0x167c2ce81ef12c2) (w 0xe141c485c719ee 0x208c2818a8b0a86 0x25860d685690872 0x1d5428a826917fd)) (q (w 0x1574672805d00ce 0x15a40d689611032 0x1dd43e1834b068a 0x7fc2cb49618016) (w 0xd2c1a28cfb0a2a 0x323c2fd43a5874a 0x1c641d2881919be 0x89420681790d92))) (q (q (w 0x14d45fe82690b5a 0x339403387550a62 0x1f0c4b0881d0aae 0xd1c40a8c8d1052) (w 0x2c3ba834b000e 0x6444a34007994e 0x1e0038bf8874b 0x5c00980190e59)) (q (w 0x3a43964719907e 0xe245f4475581c6 0xa5240cc48108fa 0x23924b0c19104ee) (w 0x125c1d548e5849e 0xfc0cc4a8b879a 0x2fe6291820d17d3 0x8940bc4bfd8a4a)))))) (q (q (q (q (q (w 0x1f7a5ffc5310a6a 0x41427c4c8f8a06 0x15546214c9d873e 0x32406e86a29887) (w 0x5c00c8746994f 0x1a9266fc7850026 0x7ba352c43d01ce 0xc3c184893f1892)) (q (w 0x155c2af887499cb 0x33ee18589f499ef 0x192c10a82bd03dd 0x1ecc1444d098c9e) (w 0x342e246811a8f67 0xa3c138802b1835 0x74260dc4450512 0x3436038818b04ba))) (q (q (w 0x175a647c565191d 0x2a3a11dc23b0812 0xb0c5564d0f81d2 0x7bc38f8505155b) (w 0x1eec0c481ab035a 0x290415287ad04ea 0xc3c49f8295052e 0x1eb2688c2750f76)) (q (w 0x24fc14a8d110322 0x224413a87bb061e 0x24f6077893c9a23 0xa9a689c15b0211) (w 0x11c268ac1a5061e 0x294a68bc67b0992 0xe9c2234a538366 0x346e028811e9a33)))) (q (q (q (w 0x27d268ec19513b9 0xb2c3284d1f8b86 0xc9c25785911a43 0x107c0b584fb0bd2) (w 0x14f42414d238492 0x12bc27a4d258c3a 0x1c36373870c9a4f 0x120a694c3d906dd)) (q (w 0x336a695c67b0c26 0xb744b04cdb82de 0x34b60ac810e85bb 0x178a697c06f022d) (w 0x3343c64d318b5a 0x1ebc0bb828b1a67 0x75a69ac17b1a22 0xa8269bc0730316))) (q (q (w 0x36c3c64d3984f6 0x1ebc0bb817b0516 0xb541434d3b9a22 0x12dc5964d3d8f1a) (w 0x5dc0bd828a965b 0x112269fcd110f5e 0xb543c64d4181aa 0x34f23c6cd110f5e)) (q (w 0x5ec68887af02ee 0x350e2e58aae9a7b 0x4a621e81290175 0x38251ec2511479) (w 0x2400182db0d62 0xcca001c1df03b6 0x13dc26887bd02de 0x1ec400181390266))))) (q (q (q (q (w 0x34ec3b687bb0f1a 0x5dc0bd82870516 0x263dc8d110f5e 0x4e40998a090f79) (w 0x34ec3d880030d02 0x4ce316860e8007 0xa09cc3c50981 0x1ee469f82871a7a)) (q (w 0x1ebc0bb817b0012 0x13444bc40039a22 0xe69a80028013 0x2e041f386051291) (w 0x5ee20684f882ef 0x31420edc3011861 0x5a419341df8d06 0x1ac60d6838c8667))) (q (q (w 0x19f4570478d8802 0x1ed669d87b48f63 0x17e430083fd0bb5 0x1eee01f836e8f73) (w 0x1ed23decd330ed9 0x1edc69a876d090e 0x1e34152476d8006 0x1104521827d08fa)) (q (w 0x47402880730e3e 0x1ef43b680030f6e 0x34fc68887af017a 0x1c7e26489728007) (w 0x1dd2001c0030f59 0xd2c388400b8016 0xefe1a583be8e23 0x32c20bec34b02f9)))) (q (q (q (w 0x19fc68f476d8d02 0x1d5607687548eeb 0x291a3c6c54f1545 0x153c5bc47ad8a9e) (w 0x1ed61e88ce88f5f 0x1c4a3dbc5811515 0x153458e47138986 0x25e62a78b588f7b)) (q (w 0x30f22f0c5e11685 0x18cc5f34a09802a 0x22fe5b988be9517 0x2e72551c58115f5) (w 0x135c1f84afb8d0e 0x17be34085ee87e3 0x2eea50dc2791435 0x19f45454b1d887a))) (q (q (w 0x2d0e1e28b929517 0x2232188c3111565 0x10441f84ab389a2 0x290c564847e87e3) (w 0x2d660c48b668823 0x2e4e25884b70755 0x183a5cec019178d 0x60c1454bbb877e)) (q (w 0x2f9e216894a978f 0x194a658c5730f81 0x32c43124ce987b2 0xf5c3dd4cb18d12) (w 0x112c6538b929a23 0x11ca68fc0031296 0xde4699c43501ee 0xfc28f83709a6b))))))))) (q (q (q (q (q (q (q (q (w 0x34f61bc85309a77 0x10ac56b4d3f89fe 0x2e2a6a2c46f0736 0x18cc30e4b8b90d2) (w 0x168c17486529a8f 0x352e30484489a93 0x11c26a6c04702f1 0x6ac0e94d4f81ee)) (q (w 0x3c07a4d5180de 0x1c9426c4d53802a 0x12bc27d44d98dae 0xd642c985108e4b) (w 0x3bc5ed4d558c12 0x355e21f848297b7 0xc34986af01bd 0x356e0b084fa9ab3))) (q (q (w 0x32ae076818f1955 0x35762af855d10d5 0x357e20c841b0ec9 0x6240f5824f19b5) (w 0x358607682e5053a 0x12bc27d8157022d 0xdc4037841908c2 0x7bc1d986f710fa)) (q (w 0x186c64a8cab1ac2 0x62414b827704f2 0x32ae07682e5053a 0x1a340768abf052d) (w 0x99c66d8cab05ca 0xb9414e81891956 0x239466d4abf81da 0xa5c14e82770312)))) (q (q (q (w 0xb9455f885d01da 0x4c00c8756957f 0x24e2655c763002e 0x127427a4d618cfa) (w 0x8942f34d638932 0x7e45514d65843a 0x12026b3c5e30bce 0x16544784d6980a6)) (q (w 0xc28a85130796 0x18b426a865e9ad7 0x35be2ae839a9adb 0x118244bc26f112d) (w 0xf1427b4d718c2e 0x1a243114d7389f2 0x263e001898e9aeb 0x2c8a527c003149d))) (q (q (w 0xc3494b238006 0x36001800c8d27 0x24ea34bc0030d2d 0xc351493b8006) (w 0x1a6600186988d47 0x1b6234fc0030d3d 0xc36d46d98006 0x1b5600186d48db7)) (q (w 0x1b4234ec0030d39 0xc0f046d18006 0x2be60018af883c3 0x23c25d7c003175d) (w 0xc5b548f18006 0x2d160018b4496d7 0x306a415c0031055 0xc3d94c1b8006))))) (q (q (q (q (w 0xe0018ca68f67 0x214a653c5710c51 0x1dea6bbc789090e 0x35de6bb84850916) (w 0x35e603781ab03a9 0x35ee2b5857110c9 0x35f647883590a21 0x35fe41a84890ef1)) (q (w 0x36063c3848b1081 0x4e46c1c6e70e41 0x361e34f86d89b0b 0x362634f86cd02f1) (w 0xdec2de86990e71 0x362e446894907de 0x35fe30f8d771afd 0xa926c6c56b0c51))) (q (q (w 0x15942a14d8f9136 0x12b26c8c503035a 0x176c2fd4d938166 0xa940d281ee9b2b) (w 0x17ea6cbc6150c6e 0x1b126ccc211040e 0x1b2c0bc4d9b8d3e 0x10642f34d9d8daa)) (q (w 0x4c00b87489b3f 0xeaa6d0c85d0032 0xdd41cd4da38d46 0xfd43b74da5881e) (w 0xb94340878515f6 0x173c24f8cde9b4f 0xf743408c3115c6 0x36a61728b3d118e)))) (q (q (q (w 0x175c1178a230679 0x12bc172877d0f0e 0x7bc16e876e9b57 0xce43c2820b0b56) (w 0xf743408dab0baa 0x369c46382e5167a 0x13a466f4da79b52 0x1a046d38679093e)) (q (w 0xb9459e88c707ba 0x110423e4b3d860e 0x33a61eb8ce89b4f 0x19343298635098d) (w 0x350e6a18c309b53 0x36ae0ea8031039d 0x1e626d6c6150c95 0x36c606a8daf819a))) (q (q (w 0x4ba6d9c99d0a8d 0x120205cc0b90952 0x2262254c819071a 0x22661438289004e) (w 0x36d626b837508dd 0xbaa359c6970d65 0x1eca6dbc1e303d2 0xa3c07c802303e6)) (q (w 0xa1a6dcc109021e 0xe242a24dbb8302 0x2a46ac4dbd835e 0x1124207893a9ab3) (w 0x36fe1ab835d09f6 0x370626784cb0e1d 0x25a26e1c2210b79 0xa9c1518969834a)))))) (q (q (q (q (q (w 0xa9c4b488169b8b 0x371e185867a92d3 0x15226e4c3571b45 0x163c3264dcb835a) (w 0x1eec2924dcd8b12 0x16241d987bb8a46 0xc044424dcf8b1a 0x162425786529ba3)) (q (w 0x3756029838a9ba7 0x37326ebc52b10d1 0x150a194c32f0652 0x7043e9432f8ac2) (w 0x376e1c484829bb3 0x373a4d7c9af0a55 0x2edc29b4ddd93f2 0xa2406687a4976f))) (q (q (w 0x162c1948c309bbf 0x32ac11f8a929bc3 0xecc1de83b904ca 0x99c43e8de1110a) (w 0xde41cd4a938fa6 0x163c21c861c9957 0x378e13a8de18b1a 0x37326f2c0cd051d)) (q (w 0x2fa42914de785ca 0x6ec2924de98a4a 0x2a4c0d688729bd7 0x21cc2c6858b0a86) (w 0x1bda549c7d31526 0x7041534ded920a 0xca61948a930fa6 0x2a4e07180e90ded)))) (q (q (q (w 0x375a6f7c35b10d1 0x375e2c4835506b6 0x162c2c784c912dd 0x37ce1658dcc9be3) (w 0x20146fac1630f49 0x26544024df78652 0x163c33d82ed0652 0x265642e8df70b16)) (q (w 0x179c32e8df30645 0x15a443e86910832 0x1f4c11f854b0ad6 0xca440288851bee) (w 0x162c4ca8acf10ba 0x25ca4cac7d30b1a 0xca440289951bea 0x21743e9856910fa))) (q (q (w 0x21a446f8524932b 0x16342c481ed03d6 0x16342c58ace9bef 0x26546fcc7d3159f) (w 0x37ee16a87a4932b 0x248423e4dfd863e 0xbb46fe87ec9bff 0x37ca6fec2a704ea)) (q (w 0x198c442831f0cd6 0x201411f82a705da 0x18144ca84c90652 0x26541b984c908de) (w 0x37ce1c4884f00b2 0x6b45678dfd14c9 0x37cc1c5847708f2 0xca4402823f0772))))) (q (q (q (q (w 0x372a23cc9950fa6 0x1f4c4cac58d0b16 0x12bc004447988f2 0x29de53b84609b97) (w 0x20126f9c26d0541 0xc7a6fec3291bf6 0x201411f8dfd152a 0x37d41934e018652)) (q (w 0x3816219846e9c07 0x38067008cef0fd9 0x1b6a703c1690649 0x2232704c2cd05a6) (w 0xde45284e0b912a 0x3836165864c94a3 0x2252707cc5d107d 0x16423f4e11952a))) (q (q (w 0xe3427384829c27 0x11e470083b91c26 0x9d430e4e158872 0x5a41938dfb0fda) (w 0x217470a84870f0a 0x8fc2c6858f0872 0x37aa70ac329100a 0x37c45284deb8382)) (q (w 0x21cc2ab8e01033e 0x16246f54e1788f2 0x213a6f5ce010b1a 0x254a70ace151c2e) (w 0x13ec27c84af0cba 0x9a43b1841b02d6 0x21a452385af10fa 0x8fc2c4858f1bd6)))) (q (q (q (w 0x201442e8e01033e 0x11e443985570652 0x254e3e98e15110a 0x380270ac0590719) (w 0x37664a98dcf1bb2 0x1a9c0b5816900d1 0x105434b83270742 0x60c49d84311bfa)) (q (w 0xd6c1be85151a3e 0x20fc11f88230afe 0x291c1f784ff12a6 0x201442e854f0f1a) (w 0x21cc6ec88690652 0x37f6700819f08f2 0xa7405e83a7130d 0x254c41f85890b1e))) (q (q (w 0x37f43f68dd910d2 0x380a4a9ce010376 0x217411f89530596 0xca63e98329100a) (w 0x21744a9c4b9130d 0x2f4228883f0f4a 0x18a413a89470c3a 0x22040dd858d0b1e)) (q (w 0x38040e08df70652 0x37ac2e0886888a3 0x67c23c8873128f 0x7045094dd99c02) (w 0x37ae19488811c02 0x213a191c2ed0645 0x11e44398deb128e 0x1fb223cce01033e))))))) (q (q (q (q (q (q (w 0x20fc6eb84511346 0x38040e081bb13f2 0x11e43c283291102 0x19441658ade928f) (w 0x16242c78947095e 0x1e1422887ed01aa 0x27e441f8dd708f2 0x220470081c10376)) (q (w 0x376442743298652 0x31da194c7d30652 0xd6c46c445181aa 0x251e20c85e288f3) (w 0xde42aa8c9d08e9 0x3b414b49a38832 0x314c70788729baf 0x213c268858d0b16))) (q (q (w 0x217433e88851426 0x25ca6ecca0b0c4a 0x1a2443e8deb89a2 0x1e140b4867d110a) (w 0x21744ea88051bb2 0x12bc4bd4dfd8c4a 0x27243d24e018ca2 0x20fc6ee886906b6)) (q (w 0x1e146fe884f13f2 0x73a6ecc85d1bb2 0x1a7c3664ddd82fe 0x34fa701cbff1bfb) (w 0x316c3c24e0f8b5e 0x385e06d80cd107e 0x131c2278cd10c39 0x16341de83b30b1e)))) (q (q (q (w 0xb2c31387a51c2e 0x192c6e682e50fda 0x113e345858f0b12 0x1ef270bc17f051d) (w 0x10645994e1986f2 0x386e1ad85109667 0x34f270ec15d0f49 0x217270fc88d0c12)) (q (w 0xee45f284c91832 0x37642b9887d0ad6 0x163c2c4864b095e 0x27fe20c89fe9c43) (w 0x383c4278ae1098d 0x163c3258e21110a 0x152c2c483bd0766 0x15c4434856b10e6))) (q (q (w 0x383e6ec857310fa 0x1f4c70786210e35 0xdcc3de4e219bb2 0x13e426484811c47) (w 0x213c20c857110d2 0x20143108df51bd6 0x3884442885d089e 0x21cc2b9887d1c1e)) (q (w 0x113e6ec87d30ad6 0x18862ca859311e1 0x11226ecc2cb063d 0x15c1c64e0f8856) (w 0x377e1658dde9c43 0x163c4f44e259b9a 0x389e34389e98b16 0x162c2fc85690fa5))))) (q (q (q (q (w 0x38a6194858910fa 0x13443d7818315f1 0x33427c8109051e 0xb2c13887a502ba) (w 0x21744118dcd1c4a 0x21a43f6844f1102 0x17e4206856f1bce 0x162c2fe8e27110a)) (q (w 0x20143e983290b12 0x6626f3c87310fa 0x38a46f341998076 0x1a344024de78f0a) (w 0x304c2884e2590fa 0x16e432f4c138a2a 0x38946f34e2789a6 0x38961ad8ade9bcf))) (q (q (w 0xde421984d508dd 0x38ae1388af89c53 0x13ea716c16910b9 0x38be20a83a10792) (w 0x1a641af80270a29 0x43408787af0152 0x13fc22788811046 0xd6c061844a9c63)) (q (w 0x38ce411857f1276 0x10e43658bd717fd 0x18434c8e33107e 0x15fc5e68e3100ca) (w 0x213c26484ff1046 0x2dd427d4e3389a2 0x213a71ac41506b2 0x223471bc26d1bc2)))) (q (q (q (w 0x2c1424c860f107e 0x2ffa24cc4f70936 0x1b347188061072a 0x13e424c870b0e1e) (w 0x13fc6008e351c66 0x12660b488230afe 0x37ec2688e37050d 0x10343f6817f09f2)) (q (w 0x17ec6fb8dcf0a4a 0x16242c588690ade 0x1b7a6e7c3290b1a 0x93403280610d2e) (w 0x21cc2b48ace9bef 0x19fc4428dcf0932 0x126643e885d02d2 0x5a424c855d1b9d))) (q (q (w 0x21f433f888510ba 0x192a24cc44f1102 0x38b442e84fb095e 0x1f4c24c85fd081a) (w 0x162c2c7887d1bce 0x12663c283290b12 0x2be2567c2ef172d 0x4044534b899712)) (q (w 0x3e43514dcf9126 0x143c1434de781ee 0x21cc1b989949c5b 0x38ce0d682a69c63) (w 0x21743c28e1d12e5 0x7e42f14e378932 0xd5446c4e398bce 0x91c69083269c77)))))) (q (q (q (q (q (w 0x27a2690c5890b1e 0x256c43449e98d02 0x162c4ca8d9106e6 0x25fa4adc4990fa6) (w 0x25fe442858b0b1e 0x3dc07c80250d45 0xe6a4cac109021e 0x90c36c4e3d86b2)) (q (w 0x221271fcb97048e 0x1e926f8c4d11be2 0x9d430e842b13e6 0x27ce3c2858d0b1e) (w 0xb2c12188970db1 0x374c69085e71796 0x15fc25784ed096e 0x1e140b48e371046))) (q (q (w 0x177422786550d22 0x24ea690c3170932 0x113434d84170056 0x16bc69084fb0892) (w 0x21cc411857f09a6 0x43c0228e3712b6 0x27cc3f680d50212 0x27ce3c2849902d2)) (q (w 0x23c2690c4b709f5 0x25bc4424dd38486 0x13242c5858f13e6 0x12bc4be49f39c6e) (w 0x186c5eb85369c83 0x16bc1518e43833e 0x256c43982ff1572 0x37c44f4884f110a)))) (q (q (q (w 0x201424c8e370992 0x38da4adc85d13e6 0x213a4f9c85d1be2 0x256c41f89f31bc6) (w 0x38dc6f8884e93e7 0x9b46ef8e009bc7 0x12642c4858f1bc2 0x1fb46f187851c3a)) (q (w 0x21744ad883f13e6 0x126422788810abe 0x1e1618d85e68933 0xe6a4adc3c50bd1) (w 0x1b624f9c3e907da 0x22726efc2f105de 0x2a5444e4de194b2 0x34f429b8603033e))) (q (q (w 0x2a560198462913b 0x2a4a6f1c3ef0755 0x126408d811f00de 0x38060cf85369be3) (w 0x57c4e64e1d854e 0x38de06d87a4939b 0x27fa722c1f3050d 0x106c3b14e47895e)) (q (w 0x392e30185329c93 0x21ca726c5af147e 0xa9c719819f14a2 0x25244468e309c9f) (w 0x134472782ed112a 0x221644287d310ba 0x330405e8dfb0511 0x2212718cd230ec6))))) (q (q (q (q (w 0x9b47184e4f91ba 0x12643e9858f11a6 0x21f44028e4f0fda 0x217432a897f0cfe) (w 0x221644289e9110a 0x47a4bfcdf510b9 0x89c29949e9891a 0x25fc1904e318446)) (q (w 0x393e44882ed12ff 0x1cc08b815712e5 0x6ac14486f7017a 0xa8c153826d04fa) (w 0x1fb424c885d0fa6 0x394643e82ed1c9e 0x12c427f85e10a21 0x20fc434840f06b6))) (q (q (w 0x15bc19384f709f2 0x4740eb8157090e 0x2f40bf8073022e 0xa2414386f710e6) (w 0x9b413e81ab035a 0x208c3e982a3054e 0x213c24c885d0652 0xbb472787ed110a)) (q (w 0x20144bf88051ca2 0x393e019836e92ff 0x394642e81610f49 0x107c43e868d0bf9) (w 0x162c72884f9081a 0x162e42e83290b12 0x1d8c0b982e5066d 0x126417683290b16)))) (q (q (q (w 0x12e441f458b92fe 0x121c728c4f70f4a 0x2f408b811d02ae 0x9b46f680730512) (w 0x217415382a30356 0x1f4c442884f05da 0x162e2c587ed0932 0x46c2438e37107d)) (q (w 0x38de05e849902ae 0x106c3b18173197d 0x126442e8e3709f2 0x261c46f4cbf817a) (w 0x44c3d281cd0972 0xca40f681eb017a 0x1e920f5c85d0932 0x237e42e815713ca))) (q (q (w 0x106c50d8def0741 0x1d403787630dee 0x217424c805d00e6 0x2aac0b087628def) (w 0x7ac3d2808513ca 0x1bdc08b80e91526 0xca41d981e71be2 0x217455f883f11be)) (q (w 0x2164bf87d30932 0x9b44ef8dd10545 0x20fc4a9886883cf 0xf407585290f4a) (w 0x162415381ab1bda 0xca624c885d0b1a 0xca22c6c8df107d 0x121c2c6432985fe)))))))) (q (q (q (q (q (q (q (w 0x3854039847f022e 0x23240d581ad1bda 0xbfc24c83b9054e 0x32fc146817f0652) (w 0x162c442884f03ce 0x25fc3e980850fda 0x3b46fa8e50810b 0x2b6a0f3c85d0932)) (q (w 0x2a0441f835b074e 0x16241d9858f06e2 0x21a4442884f0932 0x79c64a829d031e) (w 0x1fb43e980850596 0x79c6fd808483cf 0x80c2f441e7900a 0x21f42578c18851b))) (q (q (w 0x163c6e6868d0ca2 0x214165885d0b12 0xd6c468408583ce 0x3284306896c83cf) (w 0x5cc72484fa8653 0xe9e42e849902ae 0x2a4c22680431b7d 0x1264411857f017a)) (q (w 0x33043b143b390ba 0x126427d83b30836 0x12e440281630fa6 0x1fb21d9c85d0f4a) (w 0x20143d283b30652 0x1540a743b390ba 0x2142648df103d6 0x38c0978a930fa6)))) (q (q (q (w 0x5bc1de81ed0932 0x45a0f5c3b30932 0xecc0f583a70dee 0x1e9425c87d30932) (w 0x1ac424141eb90ba 0x25b421582ff054e 0x1324442884f0772 0x1f4c1d9885d010a)) (q (w 0x240c0f587ed0f4a 0x285a0f5c7d30766 0x7ac41f81ed890e 0x1324442884f0932) (w 0x37434c4085810a 0x155c6fc887283d7 0x2142a5844f1102 0xfcc1f485e6810b))) (q (q (w 0x1a8c1c08472874f 0x2dd422343b39bce 0x1c8425f436186c2 0x1c8c25f43b98dce) (w 0x11cc2378de718fa 0x112422583c9068a 0xea425f43bd885a 0x113e18987748753)) (q (w 0x1e4a24cc0cf0f1d 0xec079457f85ca 0x1b4a2c4cb5d16ce 0x12fc1de871d07da) (w 0x112422583c918fa 0x379c5c943bd885a 0x112427784cf0212 0x18ac32f458b885a))))) (q (q (q (q (w 0x178c43d458d8ca2 0x1ac611f833c8b1f 0x1e3a318c6310c1d 0x11bc1c8810f02b6) (w 0x42a37bc42d0896 0x43a390c4730722 0x162c2778763804a 0x162e216844b0892)) (q (w 0x1f443e186f70f96 0x10b4390844a8def 0x1bdc57e87c08e43 0x1e961e184fa8def) (w 0x1bda3e9c1970e51 0xb5414746f78932 0xb6c0f086ec8fdb 0x1bb609b828e83c3))) (q (q (w 0x682402c3750755 0x379c40241a18d3e 0x6041474805868e 0x126c6f1482385a6) (w 0x1a7c6ef86630cca 0xeac37a82f2907f 0x197c4ef83ef044e 0x9bc16588b90fb2)) (q (w 0x274414787c10c0e 0x2014087802b02d2 0x12c4449846f0722 0x12bc1e487cb0b16) (w 0x1f4406a84490896 0x10b437b87bf0f86 0xd741ba8da28def 0x20fe351883e909f)))) (q (q (q (w 0x1e2a159c2b30c1d 0xa8a42ec771167a 0x2a5c48748698602 0x21454848739c9a) (w 0x22060db854490fb 0x22163158b8f0545 0x234604282f90545 0x36425a84bd1b45)) (q (w 0x18b41f783b891bf 0x19924a9c6630cca 0x22402d497f8b6e 0x2a4e5ae87709523) (w 0x2a5e31782ad0cc5 0x12fc38e83750da5 0x1c2c38844bf8792 0x18c2388c37506f2))) (q (q (w 0x18c61ba87110e16 0xaa4185c0850615 0xea61d183a89557 0x9c431882b30511) (w 0x112c2168711109e 0x12c425b8b930006 0x2f02159c375085a 0x214319864b0b4e)) (q (w 0x1c4633f885e8c63 0x19fc5a446318c62 0xb2c70b8abc95b7 0x213a59ec59b11da) (w 0x1ff25bac35706f6 0xf2c2f44b8f8d1a 0xee41e6895a9783 0x30665a4886292b7)))))) (q (q (q (q (q (w 0x256e1d3849712b5 0x2f065738bc10755 0x1ffa65fc3cb1545 0x1a043fe4dbf9662) (w 0x170c1974dcd90c6 0x373460c432f8a06 0x374626484cf09ae 0x2c3e3f98b0f0fb5)) (q (w 0x237a6f1c6110a45 0x1a0458740c7818e 0x21ea587c7f30fb6 0x1584291432f865e) (w 0x220c19788709bdb 0x140c6f6432f90ce 0x1fa445787ef1bdb 0x21417d4def8fce))) (q (q (w 0x7be04281ee85f7 0x140217cc08505f1 0x2144ae4501810a 0x244e042891292bb) (w 0x2aba560c0851581 0x21449f4aaf810a 0xc36042830c927f 0x205a550c0851541)) (q (w 0x2140094817810a 0x29fe0428a7e8027 0x242a537c08514dd 0x214130490b810a) (w 0x5e042801684c3 0x2eaa00cc0850031 0x2145e44bab810a 0x2ec60428bb09793)))) (q (q (q (w 0x26e22f7c0850bdd 0x21457d49b9810a 0x2aa60428aa895f7 0x30b252ec08514b9) (w 0x2146394c2d810a 0x33960428ce498e7 0x33ea684c0851a11 0x2144724cfb810a)) (q (w 0x336e0428cda91cb 0x37125cec0851739 0x2146e34dc5810a 0x36ce0428db29b8f) (w 0x350a4cec0851339 0x2144b44d43810a 0x2160428d9692d3 0x178c2f482210b7d))) (q (q (w 0x2c05486b29b2f 0x37d60b7877c9be3 0x1eaa6fcc0130eed 0x31c2254dfb91ba) (w 0x6400b87449c6f 0x1bdc3b74e498026 0x1f6c6a087729ca3 0x275e4eb87869ca7)) (q (w 0x26264c489750ee1 0x37e600c80171bf1 0xcec1a0825b05f5 0x6342cf85249cab) (w 0x167c2954e578ade 0x1fca72cc56f031a 0xc4c4b44e5b9456 0xdbc03981d69cbb))))) (q (q (q (q (w 0x330462381529cbf 0x311e697831311a6 0x23924bac0d512e9 0x5bc47c8e5505be) (w 0x2bec1fa4d2f8d02 0x4c00c872895f7 0xbec472833e9cc3 0x1a0472a82e705be)) (q (w 0xb943408afa9cab 0xbde17b88e495f7 0xb7c55788e515a5 0x398e5f7830c95a7) (w 0x322649f83151911 0x2ffa732c6eb0619 0x1242394e6796aa 0x30c6f3810d0d46))) (q (q (w 0x338a734c42d02d2 0xb4c36c4ce38aca 0x23743ec4e6b859a 0x1df406a87e49cdb) (w 0x15bc2cd852a9cdf 0x39ce27f85149ce3 0xa5c49f8d151cd9 0x39d613a88a7017a)) (q (w 0x229a73bc3290f1d 0x2b6c3f74e799312 0x13245bb8b489cf7 0x132473d88a701b6) (w 0x55c50f875096ef 0x287e3df8c4702da 0x107c623c16d0e99 0x342a73dc15709f6)))) (q (q (q (w 0x2f473ec4650886 0x2ddc50f80db1cf6 0x187c45380bd1cf2 0x39d43f28a1f8992) (w 0x39ee16988f096ef 0x2ddc73fc0db0f39 0x287e73a8a1f114e 0x287c3f98a2b0891)) (q (w 0x39a250fc42d1cea 0x231c3c94a2b81a6 0x19fc6448b9e918f 0x287c25c8dfa96ef) (w 0x37ee0c88ce29913 0x2162734c35512ee 0xa840cf81ad0a6e 0x136418983ed07e6))) (q (q (w 0x125c3ce84bd102a 0x32243e58275143e 0x12f60c48aa087db 0x1e42608c30b1821) (w 0x287c1f68c898972 0xdcc64788249ceb 0xfb473a87e49d03 0x94c12f81ee87db)) (q (w 0xa2c1378d6a9ceb 0x179c28785090486 0x1dcc3c38d670bc6 0x19ec340867f0b5a) (w 0x162c3198b490626 0x133c264842d0896 0x13b425b89891916 0xfb41408a1f092e))))))) (q (q (q (q (q (q (w 0x18c418e895a8b17 0x374442b810f051e 0xee41b180250056 0x125c25784c9077a) (w 0x2054216844b0792 0x206c1218db886c7 0x3744388815b05aa 0x205426484d91832)) (q (w 0x39bc22583c906c6 0x125c216858b0efa 0xd8e1f68281143e 0x16b43d08a471acd) (w 0x19ec3d3819f035a 0x2d24189867f119e 0x13b425b878f0c66 0x125c26484cf0972))) (q (q (w 0xd8c07f800b143e 0x175c1db8bf486c7 0x9f41f6c23b077b 0x19ec0f181e5035a) (w 0x397433f88cf11a6 0x13663198c190626 0xd8e1b187cb0992 0x1f022c5cc8f1001)) (q (w 0x6444cc46319662 0xc3c18481ee8e23 0x306627f8bfe92b7 0x218a6b5cc8f10f1) (w 0xd8e1b18a1f1376 0x1dca50fc06f13d1 0x373c359485d90ba 0x11bc27b8029009a)))) (q (q (q (w 0x229c05484471672 0x231a014c42d1126 0x12e43c884b9095e 0x1d8c22548c78052) (w 0x1d8e2168a2b1bce 0x1d8c27c83e71725 0xd1c3b581690ec7 0x12e4463889308de)) (q (w 0x231e1b1842d0052 0xc0419c825b12d1 0x28ac17389689457 0x10b472983010d02) (w 0x213a4b4c2811ca2 0x3dc216846f01f2 0x3544498c8b0896 0x12e4258842d0ed6))) (q (q (w 0xd8c4638969096e 0x25a606e8df0909f 0x10b4237804d114e 0xd6c1594b399126) (w 0x2ce44b488d91b73 0x10b4237804d1916 0x2ce61b188c71126 0x2ce40b487631a81)) (q (w 0x213c4498c8b08de 0x1d8e1b1842d118e 0x213e1338d430671 0x2ce63d388c78602) (w 0x342a6e7c6c91831 0x2f427b8dd182ae 0x187c2328443114e 0x2ce420f874c9ca3))))) (q (q (q (q (w 0x39540ab817309f2 0x1d4a59cc78f0d02 0x2ce43c94e53883e 0x347a59cce510972) (w 0xace15983751b72 0x347e27084e9163d 0x24fc73a85cb0bf9 0x192c32683d105c2)) (q (w 0xaca6dcc6330b42 0xd8c59c42b3885a 0x5c00d4b398ec6 0x13a4741c0130032) (w 0x19fc6dc8b7709c2 0x1d3403a89e896ef 0x2ddc3d38d23188e 0x110c319878f0f22))) (q (q (w 0x12e4257861f08ca 0xd8c3b18b390052 0x6b42748c209673 0x234c4678b490c2a) (w 0x5ac4c24b778626 0x11bc02689689843 0xa41598b389d0b 0x2c449846f009a)) (q (w 0xd8c216876301fe 0x1f941d288568567 0x11bc7348a9c8ec7 0x2ce649f864e953b) (w 0x2a8425e82e90529 0x13a46d044bd84ea 0x12f43e54e6989c2 0x20942374e878566)))) (q (q (q (w 0xacc74387e49d13 0xdd45ba8e369d0f 0x215a71bc4b5085a 0xd6c745c859191e) (w 0x112c237837306f2 0xa041b1842d1cde 0x39be15987cb1d0e 0x1942746c0ff12d1)) (q (w 0x13a41658da10b52 0x205426c8c1b09c2 0x12bc72e863301fe 0x13474684490896) (w 0x224c3e5842d08de 0xd8c74382b31cde 0x13661698dba8567 0x15a42e1825f0bf1))) (q (q (w 0x39be16a8c1a9b77 0x149a730c0171cc1 0x227a743c1c10376 0x112c1b983791ad6) (w 0x3a3e13a8afe9d1b 0x111c1aa8dfb113d 0x11bc3ec837910f2 0x3a461598363085a)) (q (w 0x13fc74884450a29 0x21bc0bf8e8f10f2 0x2f413a83a50532 0x21e214cc2b30fb2) (w 0xd541bc889f1bf6 0xd8c216844b08de 0x396c14c82b30fb2 0x18643ef42998566)))))) (q (q (q (q (q (w 0xa64746489f95fe 0xd8c15987d908de 0x2bf43df4299885a 0xf9c1d542b38f82) (w 0x13e45828d731bce 0xd1c268810101a6 0x55c4c2878686c7 0x1b419b868d0e96)) (q (w 0xce404881a700b6 0x23940f7874705f2 0x9dc13c8189031e 0x1dcc1728297053a) (w 0xacc05e83630ee2 0x25241b984d11126 0x144a048c42d0532 0x20ac3b5418f8b22))) (q (q (w 0xd1c2688db506ba 0x12c422583c91292 0x10b404884490972 0x6940f740918532) (w 0x21417c8ab90592 0x9d45ac85890166 0xacc5ae82e50886 0x9e668a893e834f)) (q (w 0x2cc0a843e79222 0x2cc16481ee8b13 0x24041538731034a 0x27040c4895b010a) (w 0x9e41f382751332 0x1f9415981a7010b 0x187c73e40918122 0x123446640b382de)))) (q (q (q (w 0x1194221874900de 0x38c14c84d10c3e 0x24415980b301d2 0x2ce14c84d10ffa) (w 0x69e65c82f70681 0xa6426880b30fc9 0xb260b780908167 0x38c0748a1f0035)) (q (w 0x110c72884b91a16 0xcda17bc61f08ca 0x45c17c829d038a 0xb24172829d0312) (w 0x27a20e2c2b30122 0x1bc30f84650886 0x38c07482f70e92 0x24415982c9038a))) (q (q (w 0x12e43c941c58166 0xbde25c8e508593 0x112a4f4c3e70565 0x27a405e842d153a) (w 0x71605982b3038a 0x2443f282f70f21 0x24fa048c1c50166 0x13443e540b38462)) (q (w 0xd746e441c58532 0x1f3467288908567 0x229c22584af06b6 0x257413a80bd110a) (w 0x71614c842d038a 0xbde06180d30d45 0xc9a4f4ce8f0f41 0x2a760fd8a1f83e6))))) (q (q (q (q (w 0x306265cc3e70389 0x33963bf87810f5e 0xe6a685c3450565 0x9e43884dc9878a) (w 0x1e04647877e84f3 0xdcc53e835b1ca3 0x339273ec42d08e6 0x39f42368aff04f2)) (q (w 0x135438586cd04ea 0x33961a2829909ae 0xee4672815b1329 0x229c1e483ab09a2) (w 0x112c1a284d709aa 0x32e414c842d017a 0x19824cac1c50122 0x1141ce4cb98b6e))) (q (q (w 0x31c672c37b08e6 0x134421684450f3a 0x3fc005829909ae 0xd6c3b140c7932a) (w 0x111c0e284d11cfb 0x31e2168299018e 0x112a746c95b054d 0x134421680c71cfa)) (q (w 0x1c42063c1c50532 0x6244ad4e7d927e 0x24fc4808e919332 0x39f407480e30e56) (w 0x2f4225835b1a2a 0x24fc7484e7d885a 0x71473e80c69d23 0x3643ce40c7932a)))) (q (q (q (w 0x11bc02683470d66 0x3fc21688930152 0x1aec5c94995818e 0xd1c05489950052) (w 0x31c449846f009a 0xa642168db501fe 0x1d8c6e884f88053 0xa4225835b071e)) (q (w 0x11bc30f84650886 0x39f40e280c7085a 0x3a3c3c04029838a 0x2a446f89e88d77) (w 0xde4026844b088e 0x36d423783471126 0x4ca3b1c299085a 0x2dd46f381a1077e))) (q (q (w 0x1d8c07b835d06b6 0x2dbc0e283790d76 0x10b4237804d068e 0xa6404880c71126) (w 0x245c49f40298052 0x323c5268d90818f 0x71626887e48267 0x198a1dfc0290532)) (q (w 0xa9c28a82ed0c06 0x35640d687e7004e 0x1f7471b88251d02 0x11bc02680290f7e) (w 0x10b422580a9088e 0x3fc14c83bf1126 0x16b427e85488ec7 0x20ac3168d6d0c1e)))))))))) (q (q (q (q (q (w 0xe8441283c5035a 0xea423783730fba 0x40c17b81a10e46 0x1dc41b180d3019e) (w 0x112c22380a90ec6 0x2dbc01487bf0fba 0x224c216846f009a 0x24614c8091077e)) (q (w 0x11bc0488e811319 0xa43df842d077e 0x10b473f844a8053 0x24614c84d10052) (w 0xa1a0d0c5690fbd 0x1794210436383fe 0x1140af865d073e 0x7f4239813b063e))) (q (q (w 0x2dd409381ff03e6 0x9c413781870566 0x10b416a8ca1051e 0x1c5c22284d10052) (w 0x1b1c37386bd0dae 0x135c26a83c90756 0xd6c1ae83450532 0xace1768e1c83fb)) (q (w 0xbfc039858901e9 0x1ff44668ca902de 0x119422181fd091a 0x132401482810c3e) (w 0xf241dc829909a2 0x13441a284d709aa 0x39fc45341fd8532 0xa64268802903fa)))) (q (q (q (w 0x1bb44d941fd8122 0x1c846f380250056 0xf241d584450052 0xd1414c84d709aa) (w 0x13441e483b90efa 0xd1414c84d709aa 0x39e2048c1fd0122 0x7f401480910502)) (q (w 0x7f6557833a8123 0xa6426880910f95 0xc7e2b4889e8123 0x32406e804d0d65) (w 0x224c225846f01aa 0x244014842d1916 0x9c436d8bba8753 0x18b460d86b305a6))) (q (q (w 0x10b44a984bf05e2 0x2dbc02683c9068a 0xee61bc835b06ba 0x378a1dfc3451cdd) (w 0x308c2b783c58b36 0x379c5d08d6c8843 0x254c1dc84bf05e2 0xde41ae83c9068a)) (q (w 0x12d440283be897f 0xefe1ae804d0792 0x12d614781ff0bd1 0x43c41f83190636) (w 0x254c1dc84bf01ee 0xe3c6da8391077e 0x11141a2829906ba 0x10b4237804d0792))))) (q (q (q (q (w 0xee601480911126 0xbca1dfc58b1489 0xa2a25fc6d10de2 0x1b1c1698271030e) (w 0xee45c98c1b0d66 0x13422283450052 0x36d41ad835d1126 0x244216846f0532)) (q (w 0x1cac64787448773 0x29c534811f00de 0xefc07f86b302de 0xd6c1bc848d0772) (w 0x187c232844306ba 0x3fc1d48445068a 0x10b4237804d06e6 0x19921dcc0911126))) (q (q (w 0x20ac72843bf949e 0xdcc1bc8e8b0962 0xd6c216846f1b6a 0xee41e4834506ba) (w 0xee614c80910752 0x224a26bc6cb0e1d 0x11246a080911d0a 0xee601483b9085a)) (q (w 0x61a2c4c9690891 0xa2c144858b83f6 0x2e4c13886c70ddb 0x36d41ae835b16ea) (w 0xea422284b1085a 0x24423787c30532 0xee4014842d0f96 0x13437b80290b12)))) (q (q (w 0xee4449842d08de 0x14cc43840298122 0x16142c1819f035a 0xa6670d88668123) (w 0x2441d4c26d0549 0x161421685870c1e 0x150a014c0290fa2 0x33c3c443b9949a)) (w 0xf9c3f240cf8f52 0x1bde05e895c8b13 0x162605e84d10b11 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,14563614787),(4,4685909894469454929945),(5,548888),(6,1805979735667294212),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,80273342496796),(20,66527433515093),(22,62871669684270893737582734),(40,118761685328007),(66,105565264355392),(72,92919940604008),(73,131401304367238),(89,1548469),(92,14161494171),(99,104466289696937),(103,1116976278525354005),(148,959369536913703059),(153,9372026980363983503529),(156,12839352759550854438940),(187,4685909891720273322016),(188,161631296610310),(189,114905475432480),(190,213861857525859),(194,1315079681447600132),(195,1315106069726666756),(199,1067410293070250020),(204,810742502202318997),(208,1085494518957523113),(209,161635054706694),(211,9445602263832808652953),(226,810717758291107892),(237,17114710209),(239,140204444623079),(240,32038895677780574146494492),(243,468429892288667684),(245,119989023840511190087385094),(246,122060220833945),(247,12483674284),(254,1153027620231037088),(280,1482927),(281,14899601568),(285,131957436235919),(304,106115355779217),(313,14351972260597132320786),(316,15369412777),(326,4169432579004164341805),(332,8412201745202163761237),(345,495453140528185407),(354,124258908332187),(355,311992929939422362203222278210),(356,864744461010903104),(366,1031430430090764457),(369,9445759892569350504464),(379,15089819494548301324294),(380,12953575596),(381,140200686117036),(389,17114325164),(390,1153061707238981804),(392,1153061707843117231),(399,132506654916777),(401,860223266982592544),(404,436895897461628957),(407,6124886547604452458596),(409,436884902009765913),(417,80273342496835),(422,108311694327940),(423,109411205955716),(424,116008275722372),(425,124804368744580),(432,3837377684775725842509),(433,490925348289396781),(434,11953940565911115702276),(439,116561924366468),(440,125358017388676),(449,12027736550504854511622),(453,117661570228358),(454,126457663250566),(466,125906229469332),(467,508963938873499696),(468,1359923),(469,15053020595190753755202),(471,112709740839044),(473,1012666085185398941849200246788),(474,113809252466820),(476,628946084066479763372562038950),(477,120406322233476),(478,4868370109736605151514842136461454),(479,2576121063724932449364843182899244),(482,1130536013192274116),(499,12148088980),(501,468430992672694351),(502,594283460661206683534526627986),(504,69826572378191),(506,9445818439365111021737),(507,10810269458237556883522),(517,1085494518219399313),(520,972895730300952708),(528,9445818459158333653161),(539,13503584177088541343790),(551,17114734823),(552,454910297111961625),(572,55531176370196),(588,92364681191445),(595,1144036915261587611),(596,8191327264457878454404),(602,279805883901555219397194653716),(606,17114243241),(607,3910998008641085620268),(619,10884056434532395089986),(620,454899300049502253),(621,4169256928723025002513),(629,1017933926738911410),(640,15503704236),(642,15436906723),(653,9445858993754607419589),(703,103915996053532),(708,6235571506299145715733),(709,1315106070867517444),(710,8707854098071546609758),(711,8854932610720404930640),(715,1639371844329504812),(716,1639370194458083372),(725,1080994217999302828),(734,13503521126143398363182),(735,13503584176538181550126),(736,56631627538470),(747,1080995317645164718),(748,1144046262788145326),(749,1144045712428351662),(752,4021795576570601553969),(759,140203907358910),(784,2292182188181463838263381710028846),(792,140202632085568),(797,140204578291884),(841,1751936540138848260),(842,508960090381066265),(843,1769950938648330244),(844,1787965337157812228),(845,414377898519330836),(846,1751958533056086060),(847,1823994134176776196),(848,3318039),(849,1842008532686258180),(850,117110136324243),(853,3350797),(856,9445602264933595349041),(857,2435078316766309433348),(858,3252503),(860,140753327587507),(861,815244451487989784),(863,3350811),(865,3252517),(867,3350821),(869,3252519),(871,3350823),(872,1769972931565568044),(873,14352044320389790793794),(874,1783483730447679532),(875,14499618272979467206722),(876,1819512527466643500),(877,1842030525603495980),(882,3350833),(883,14794766178158820032578),(885,17114734767),(886,10773348928149528936452),(890,3350847),(891,1482773),(893,3252549),(894,3318085),(896,3187015),(898,3252551),(899,3318087),(901,14942340130748496445506),(902,2150158273189152981948456065581074),(903,14610298737421724516418),(904,125906699329705),(905,1153054010456604885),(906,3219805),(908,981901280825409620),(909,17114800344),(911,122603130593312),(914,121502545084448),(915,80273342496875),(916,92368775725188),(917,1026900988382969956),(918,954843394345042004),(920,864771401797632064),(925,1143994578694602878),(926,1080944183911415920),(929,963850593599782998),(930,1035908187637710950),(931,684627416702812184),(932,80273342496864),(938,815235655193903188),(939,657604719426961424),(950,140203102052525),(954,140203907670206),(955,810728206269186100),(962,34156213156227836361039905),(966,544992186539229222),(971,54429382639636),(978,436899746557763616),(982,544996034964398118),(983,544992186538844167),(984,140204444410069),(985,2150098844208105591415719610859524),(986,1153040266158547149),(987,15053034108739421585474),(988,633902075796053850299794063534),(989,8707908163813708038348),(990,572019281996062790),(994,1117012568181407864),(1001,8449424029661579591814),(1007,1044962122311188649),(1014,292763115253374996),(1019,633898146344346174195219464361),(1031,1153058959466922157),(1033,9445858997602831007948),(1035,17114218668),(1036,1040453574210543748),(1037,292763116058705949),(1039,959359089875525766),(1041,454899300049461268),(1043,77380661380311127192035504),(1045,2150168177918503742550628370685956),(1047,1116972980930379896),(1049,8855473082259450224692),(1063,9445881516148374618281),(1070,684616416888258584),(1076,17114341554),(1081,572019282063188062),(1086,16845807788),(1088,1044962122311188615),(1090,138000655704158),(1094,56631157776466),(1095,1116958682648125493),(1096,1556661),(1098,69825297276990),(1099,382838957635182617),(1100,247607957346947703477347958790),(1101,1071984270166614182),(1102,38387564232378275183910982),(1103,127558852591785),(1104,17593863946257),(1105,51682885394454),(1106,140754603049180),(1108,373834506756661273),(1109,14631198875),(1110,140204444582108),(1111,1067452075250319412),(1112,141303955062848),(1113,118760209064072),(1114,495453140528439366),(1115,7969804171897219842100),(1116,140202498072764),(1117,141295700869184),(1118,9445818454207041093732),(1119,8117432152837407408192),(1120,9445723850024745304164),(1121,954816452954169377),(1122,140754602918076),(1123,1153061708514205865),(1124,1728702),(1125,4464621033075656753200),(1126,972861641279144000),(1127,2089126),(1128,12953469100),(1129,2089138),(1130,1085495068914892996),(1131,572017632124526662),(1132,47834460618772),(1133,140754603049148),(1134,2089141),(1136,1026887242541228128),(1137,689132662241525788),(1138,106115355779241),(1139,619026843325644613372061548576),(1140,96113661366432238636785710),(1141,756688860037677108),(1142,1153054011127726268),(1143,9371635122109512581172),(1144,262470492037476332793191841836),(1145,1148550412171223229),(1146,11946762375),(1147,1458239),(1148,1153061705292841113),(1149,140754266333245),(1150,990910679707459732),(1151,572008835561603134),(1152,12752068743),(1153,12953395335),(1154,1556627),(1155,891805644482478215),(1156,468429891147554852),(1157,1153042463503818926),(1158,140202229817554),(1159,572019281996005438),(1160,12617949332),(1161,105015844151461),(1162,1071984270166769833),(1163,12752117929),(1164,17114800360),(1165,1581234),(1166,118761685827763),(1167,69825498669118),(1168,1728678),(1169,999920078253867162),(1170,46733808001044),(1171,1144045712428294318),(1172,9445818460806795600041),(1173,1044962118485704840),(1174,9482747982699304042580),(1175,1121523314164293729),(1176,45633759518740),(1177,172882053839387668386208036979474164097087),(1178,108308875313222),(1179,8855301899841662320665),(1180,140754603065566),(1181,262468981064678267941168398340),(1182,959366238378991749),(1183,12685058222),(1184,959382182505381981),(1185,8560320698775009263749),(1186,140203706269886),(1187,508967238281003105),(1188,572010484829143110),(1189,55531511914578),(1190,8560081976655388745861),(1191,684600474036609048),(1192,5608247094306171781144),(1194,1044961022799618212),(1195,508962288934977606),(1196,3984965149814021595204),(1197,1564844),(1198,1482900),(1199,137454121795771),(1200,1031427681311695017),(1201,1062977070778040389),(1202,71335183677961888196108370),(1203,137997232881726),(1205,124259512500402),(1206,436895898602479645),(1207,140204511707358),(1208,1067415241073754160),(1209,62128917299232),(1210,83568588398613),(1211,1026926273861558336),(1212,544994935452770340),(1213,62128917282848),(1214,508960090381361177),(1215,572019281391763503),(1216,1153058409375523029),(1217,97311141625888),(1218,508960090515308561),(1219,55531511914516),(1220,98966247743509),(1221,114905475416096),(1222,1026919676791791668),(1223,2576168110887181895000463889670188),(1224,8892402627796626964589),(1225,4686022469615054348320),(1227,8855464075059792781364),(1228,12617949348),(1229,1017928977325973682),(1230,1040433780048076967),(1231,105011884277870),(1232,810701262730567705),(1233,4169428084752600719385),(1234,125906699329709),(1235,131952670416977),(1236,53332488224785),(1237,1044961022798503973),(1238,67623992074260),(1239,71335183677927803335647252),(1240,508963939007643716),(1241,238708374114467845),(1242,554002134774620228),(1243,436899746758762521),(1244,132504104681649),(1245,1143983581094977621),(1246,75318694191124),(1247,436895897662758932),(1248,103366241173637),(1249,92365487054933),(1250,508960090515578905),(1251,454914145603788825),(1252,436895897662758937),(1253,508960089911328797),(1254,508942496181755921),(1255,99517749108884),(1256,382835108740366361),(1257,16712081639),(1258,16712007873),(1259,1080947480969519125),(1260,105559626096665),(1261,92368640614409),(1262,1044961022799356068),(1263,69825297104947),(1264,436895898602676292),(1265,436895898602283028),(1266,436900846605959197),(1267,436900847075696665),(1269,2088999),(1270,869299194305052817),(1271,127006479278144),(1272,436900845532217353),(1273,57180980633668),(1274,140754603065534),(1275,141303955652672),(1276,136904768676053),(1277,105007723020320),(1278,508942496047562769),(1279,572019281593335895),(1280,1556531),(1281,122058744004750),(1282,1144031964371361887),(1283,137454121820307),(1284,126458334470291),(1285,136904768659609),(1286,508960089911599133),(1287,436896998315434013),(1288,72845455238512379174199438),(1289,136904768675993),(1290,76774759259628858072088592),(1291,122060287959253),(1292,17114710238),(1293,1031423831812808851),(1294,810701263603138593),(1295,292766964148117536),(1296,1144002826306830352),(1297,88518270132316),(1298,436900847075696657),(1299,1153058409375506585),(1300,15503515744),(1301,1153061705292939433),(1302,1067415241476603952),(1303,972895731307806868),(1304,486445941139071012),(1305,495453140528291910),(1306,4058752127208035762198),(1307,53332622442513),(1308,77380476876837741833658546),(1309,140749636509869),(1310,7674633757517434462344),(1311,572024230469492830),(1312,12617949317),(1313,118761685827731),(1315,495453140528439334),(1316,1026924081684324520),(1317,13356122247),(1318,1144046262788087982),(1319,314470321470415540720478142508),(1320,468430992404308006),(1321,1071984270167023791),(1322,126457998540934),(1323,972869339471618183),(1324,554003234286264390),(1325,77378189246340885367267396),(1326,16174817440),(1327,8412525992279229759508),(1328,8412525993378942713876),(1329,1071983720075149383),(1330,8597223188624259563698),(1331,1458215),(1332,118757994471557),(1333,136904701681880),(1334,15503605935),(1335,1153027620096704657),(1336,56631157776406),(1337,67103316034376717568852006),(1338,140200686010534),(1339,544758000333760900843413717028),(1340,1153058959735431356),(1341,8855473099851636269140),(1342,56630687973398),(1343,9445759892569351061664),(1344,968391031027835033),(1345,124807187701924),(1346,508963937061052424),(1347,124806717800596),(1348,130303671771268),(1349,140204444328124),(1350,15503605895),(1351,1031423832416747653),(1352,891803995416363143),(1353,869278300898754584),(1354,8117540287059636330629),(1355,69825297096763),(1356,4685981960860727042096),(1357,1148555358832672879),(1358,35737148104736),(1359,140750441799840),(1360,17114243244),(1361,32946918338680239438708780),(1362,468430992874070054),(1363,120958896529517),(1364,1148550411634352305),(1365,140199679328422),(1366,8338788611661828890771),(1367,12953559214),(1368,1144039658134380649),(1369,572013784035156050),(1370,1071984270167023814),(1371,7969952822021810364549),(1372,1581222),(1373,9445881516150320775340),(1374,9445795941160196800676),(1375,959372835650085017),(1376,140750441906321),(1377,1026937271394050132),(1378,8855464092651978825812),(1379,1080990362527146085),(1380,116009819324548),(1381,5192915901098764279178310517956818),(1382,1026919679208005684),(1383,69826370871355),(1384,1148550411634647209),(1385,1153027620163887264),(1386,1153027619224289425),(1387,990909030103941189),(1388,508963939007627272),(1389,17114734814),(1390,1080994217999302821),(1391,382843355748802580),(1392,140754200223957),(1393,140754602934462),(1394,9445759907413227905192),(1395,123314603042287727034376258),(1396,4685972948162437439538),(1397,129757137567923),(1398,4169459613798752714829),(1399,138003206561990),(1400,144131132672245765),(1401,4685972947612547407904),(1402,62129588469808),(1403,968371786755506323),(1404,3173137230899041058820),(1405,1148550409084117161),(1406,1581237),(1407,15503605929),(1408,53332421550148),(1409,572010485097168925),(1410,572010485097603104),(1411,4501460462632102674469),(1412,77078171589914098054824056),(1413,140752253845691),(1414,7674777876553801015436),(1415,999898081778991156),(1416,17114521793),(1417,887268507200036900),(1418,7969961829219655696446),(1419,1153058959466799292),(1420,1117015317564457080),(1421,572019282063188035),(1422,1026939476591943827),(1423,981897982156210240),(1424,34155991781788153232621605),(1425,172882219891452808143690563322378241556524),(1426,1144034165945630846),(1427,121501739794452),(1428,1067415241476603984),(1429,9445881489759759892640),(1430,508960089911697440),(1431,62129588469840),(1432,17114579137),(1433,4685981960860727042145),(1434,118761685901510),(1435,69827176046639),(1436,1153058958325751982),(1437,69825296998447),(1438,77380144817425069285744660),(1439,81915763957768),(1440,33853944744784538091667500),(1441,468429892288651341),(1442,33853944681723146380099628),(1443,140203907727582),(1444,17181958366),(1445,58830852235300),(1446,140203907596478),(1447,131404324577447),(1448,11252991316006586122306),(1449,1004420927289540672),(1450,468430992672219143),(1451,468430992873758767),(1452,106115020202153),(1453,468430992672809039),(1454,12953493652),(1455,17181958359),(1456,3837377684772437008389),(1457,486445941273698372),(1458,119687567288490562035482690),(1459,12953493668),(1460,468429892825489444),(1461,17614157431096058850378155918396276740),(1462,8523702366),(1463,69825297129531),(1464,141304357847104),(1465,141295700803648),(1467,1153061708446941353),(1468,468430992873545735),(1469,990910129817288852),(1470,103908211408928),(1471,77380476295803015118168132),(1472,572024229395554336),(1473,108312969494662),(1474,468427692124020744),(1475,68916630846242718391238756),(1476,227806962269875428960164167684),(1477,1026940575633997924),(1478,990910129816895557),(1479,141303418191936),(1480,118761685827679),(1481,123314344747336099095494722),(1482,118761684983879),(1483,69826370846779),(1484,5719867316400044381368080398434316),(1485,1153061708514164909),(1486,981897982156251301),(1487,140203907580092),(1489,1085495069049110703),(1490,140203907260589),(1491,981902380337037398),(1492,140750441906352),(1493,140203907596469),(1494,122060220833990),(1495,21103644601263457654040081686669410348),(1496,1148550411030372524),(1497,468429891281420293),(1498,9445818439365111021713),(1499,67103352950386161726840870),(1500,8412688192243149996164),(1502,1153054011127464123),(1503,53332488609824),(1504,67792919959790646135736381902550482992),(1505,108308875231240),(1506,65289853518002668291276808),(1507,454892702778163205),(1508,68916815471344631917691028),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1511,1121517267924459668),(1512,140204444582076),(1513,121502545199136),(1514,131955422757063),(1515,122060220809287),(1516,959366236432547868),(1517,959376134184804486),(1518,972895731106570438),(1519,846779546430898324),(1520,122602056712224),(1521,65289927305006450450497568),(1522,77380661420845722727334094),(1523,55531511930965),(1524,887308094182588581),(1525,1153061708514369741),(1526,7674638264415596716172),(1527,1153061709118578863),(1528,468427692124086289),(1529,468427692862636064),(1530,8191336257911895769230),(1531,31435871794158843363450912),(1532,584377824689863841435209760933),(1533,130307430326404),(1534,71335183677961894706446504),(1535,10847153946333888954374),(1536,3837386691975785865248),(1537,468430991464718404),(1538,8560081976655523119113),(1539,109408386940996),(1540,364829505115856916),(1541,14462814868921438027822),(1542,1324114920060862503),(1543,7674638256168252850309),(1544,1148515773259808937),(1545,88255422209552704338296836),(1546,131407277514886),(1547,140754200223897),(1548,10847153946334090280966),(1550,53332622385169),(1551,436900846606229533),(1552,508960090515578897),(1553,1153058959735431388),(1554,468429892288561160),(1555,92364681420821),(1556,140204444418241),(1557,1080989266169765993),(1558,17114341536),(1559,131404995559591),(1560,140203706032318),(1561,16711876801),(1562,16712081624),(1563,118757524570145),(1564,8486475169637500248198),(1565,1035946675981140102),(1566,1035946675980624006),(1567,118757524643976),(1568,118757524643975),(1569,62129319985231),(1570,126455112474729),(1571,88520953921552),(1572,1126025815689494701),(1573,3837386689776091447359),(1574,8892375604550803300525),(1575,131952670613609),(1576,140754200436967),(1577,9187550532977523703905),(1578,1062977070912282788),(1579,572013784035156053),(1580,140754200436965),(1581,140754200207513),(1582,56631157776469),(1583,1121526065091354820),(1584,118761685950662),(1585,16712081637),(1586,508966138500882480),(1587,136903627808961),(1588,33853944744784538091667493),(1589,9445881489759894208685),(1590,990910679573217349),(1591,468430991934488584),(1592,468429893161099300),(1593,869299194305134737),(1594,9408965514402811355326),(1595,55531042127892),(1596,508966138433806372),(1597,436899747497435168),(1598,52232909922324),(1599,1126026915805282482),(1600,990910679573217413),(1601,436865108451442708),(1602,508960090381361181),(1603,4685909891720541642781),(1604,810701265482457140),(1605,5704802357),(1606,66528037576771),(1607,127008962560169),(1608,117110941851801),(1609,140754602672239),(1610,1031427680908943508),(1611,9445881521099398504670),(1612,69825498636355),(1613,140202162692249),(1614,31435650401713008331137047),(1615,292763116192899092),(1616,382841706011574301),(1617,75323526398020),(1618,70126147164355531113824388),(1619,136904567357609),(1621,468430991934488644),(1622,1153061708312993982),(1623,1153061708514320574),(1624,136905372467264),(1625,292768064196575261),(1626,436884902144081949),(1627,17593863929873),(1628,572024230469156911),(1629,118761685926095),(1630,136904097587413),(1631,32946918338680238968946732),(1632,92919001415825),(1633,140204444467390),(1634,972894631594926228),(1635,544996034964373574),(1636,436884902009765905),(1637,118760477499525),(1638,999917878962151559),(1639,119859250946183),(1640,98410317651988),(1641,6308945987),(1642,8560081976655523029127),(1643,999917328870793351),(1644,1360019),(1645,869298093988085913),(1646,77380144848956864553558185),(1647,981897982155882520),(1648,77380144857966262831538351),(1649,1040457421158686884),(1650,468422195505823751),(1651,14227628085),(1652,140751247286460),(1653,508967238012248081),(1654,122060489294039),(1655,1482918),(1656,140754200436905),(1657,16712081577),(1658,77380144848956864620781744),(1659,131956831363177),(1660,8560329674634894049415),(1661,140754603065516),(1662,990910129817165977),(1663,14698610903),(1664,87971198992405),(1665,140203907653852),(1666,13503584177088541343783),(1667,104457631604756),(1668,1153058958325833902),(1669,32039855016569794759639046),(1670,8560068465856640852101),(1671,1031423832416788613),(1672,121510263562405),(1673,292749920375586836),(1674,1433769),(1675,77078245444430635421286422),(1676,9224434989726633181252),(1677,972895727750684807),(1678,1044961022799421613),(1679,1148540514217754688),(1680,436895898468458528),(1681,9223881000793783410705),(1682,75566682310035130728202418),(1683,121502545199184),(1684,130306356584580),(1685,9408911456363406213310),(1686,130618134431408136),(1687,140200685936793),(1688,1076422440597127248),(1689,47833453633555),(1690,56630687506451),(1691,8560081978854747611269),(1692,12752216230),(1693,128106796458149),(1694,495453140528414807),(1695,495453140528439383),(1697,1148550409084190909),(1698,544757998046166471821327204422),(1699,140202900865202),(1700,1153054010523426989),(1701,54432000286740),(1702,161631296610313),(1703,423386199231766547),(1704,1044928033289609351),(1705,116560313360519),(1706,508963939276185677),(1707,122060489285830),(1709,436899746758762513),(1710,131956697145449),(1711,131951059804241),(1712,140204444598494),(1713,53332421533776),(1714,508963937866604583),(1715,2292184663457042605729569818902594),(1716,999917878961578119),(1717,9371977422622113644646),(1718,69826371084375),(1719,544991085618315332),(1720,1022438075987951764),(1721,53332622811168),(1722,136905372795096),(1723,977398225181523992),(1724,1044931881915850887),(1725,1121524411662123108),(1726,147019596890410258641206522568857549652012),(1727,1121515609998917656),(1728,9187559531922454118424),(1729,12876304794493026664514),(1730,2150165702038314504837535380291612),(1731,262463237744553761983627837444),(1732,2435177404754204606468),(1733,172882053839365383047538598449724981919748),(1734,136904701575337),(1735,130857454854310),(1736,130857387729065),(1737,75566055071195379098886291),(1738,5152328797761643523430703074508974),(1739,906210194089666828644727259214),(1740,8892402627796626940069),(1741,1319590975911280644),(1742,3910970977696532979718),(1743,508967238012510256),(1744,119860593524832),(1745,262470492037476332790507159556),(1746,468427693399597124),(1747,122060287959187),(1748,1153051261207675068),(1749,1044931881915957381),(1750,140753327849651),(1751,954809304047886357),(1752,116551789518869),(1753,71939646596761015184359593),(1754,69824827506767),(1755,105565801316527),(1756,9445881516149179850921),(1757,77380661380311127124451497),(1758,8560329705974398263431),(1759,1148543264204030016),(1760,119687567288493311217205314),(1761,13503521126143398363185),(1762,12752093353),(1763,1148555359906676908),(1764,468425493705179204),(1765,8154032891064450818073),(1766,141295700672576),(1767,14462715784781162397702),(1769,18777495598732707710884520403124232236),(1770,117661570228361),(1771,959370086871089305),(1772,103908211408944),(1773,1040453574143393927),(1774,1044931881915957285),(1775,14905541226988472623148),(1776,38387564232378275183771710),(1777,1130533264413204676),(1778,270245117116522521),(1779,15089828501747556081668),(1780,71335183677961894102401192),(1781,572019281593294880),(1782,1085497268072390852),(1783,7231934386406568001588),(1784,108099036849946628),(1785,12752044083),(1786,106113677393944),(1787,2271793298505211346584496205070345),(1788,981897982156111924),(1789,1040457421158785193),(1790,1328598175166021636),(1791,122060287959206),(1792,752161617890566214),(1793,257522661627091300586346299396),(1794,51683154124870),(1795,436884902143983641),(1796,15089914069593136472110),(1797,572013783833829438),(1798,140754267504701),(1799,116004651442196),(1800,91267988701267),(1801,972895731106242695),(1802,126457663250599),(1803,90713736257556),(1804,572019281996062807),(1806,855744409320087622),(1807,495453140528382039),(1808,126457663250575),(1809,896286152419237989),(1810,454910295635566612),(1811,572024229798355023),(1812,69825901322327),(1813,25994340330651076257693700),(1814,4021845109568224796722),(1815,468427692728123400),(1816,468430992672546863),(1817,15503704233),(1818,3837377684776531107872),(1820,508967238012370989),(1821,108307734503444),(1822,468429891953074246),(1823,1000293939306819641490637570097),(1824,995357646565941273),(1825,67103315894799764206452839),(1826,270245118056210477),(1827,995365344221339735),(1828,1035947774888738918),(1829,554003234286264358),(1830,4685981958661636603942),(1831,116561924366473),(1833,7084198304779726364736),(1834,140200685936800),(1835,1085493419445690537),(1836,1085493417432424617),(1837,1144013269855019029),(1838,17114169513),(1839,574468258824014910867908100249),(1840,119860593524904),(1841,9445881521099398430892),(1842,1153061708514443436),(1843,10847153946333888954391),(1844,140202699489376),(1845,14905446628856040955950),(1846,12148080766),(1848,1085493417432391844),(1849,468430992873914404),(1850,132503634845865),(1851,756658069416976437),(1853,17614096554156082120668584884350394414),(1855,52782262820885),(1857,119860593524764),(1859,8449626707038779547815),(1860,8486312973522206081076),(1862,1409190),(1863,15503630505),(1864,105015508582569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510461,get4 s2510461 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510461 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179a38bca4b0a89 0xef2390c249083e 0x185413e867b0126 0x7946608683035a) (w 0x2d2415382a3122e 0x26241898e5d1202 0x162437b87f10fe6 0x24e01480bd0992)) (q (w 0x1f921dec0f90d3d 0x1bdc2c4c791183e 0x123c61940938126 0x330451287508d07) (w 0x7143f284b9017a 0x71637b87911312 0x273c1728aa11015 0x1bde05e8275052e))) (q (q (w 0x23943f78a23067d 0x12e4434827b19e2 0xc0434287910fca 0x1bdc3f887f30fb6) (w 0x24e0148093038a 0xebc1da8c871b41 0x3a4071801b0776 0x2dc43e861c838b)) (q (w 0x1c4407981890a0a 0x71449f8a411332 0x8c415281ab12ba 0x3ce13a84431d1e) (w 0x1cea0e2c93f052d 0x141472e81ef155a 0x29044cc87110312 0xa940d581c50166)))) (q (q (q (w 0x3cc74788910462 0x62446840b384ea 0x2cc04282e51332 0x19f446240b384ea) (w 0x7166ea81d481e7 0x293420181ef04be 0x15ac44d87df0472 0xa9413d8619054e)) (q (w 0x29842b889188def 0x1f92391c0290fe2 0x1c8c3f94763990e 0x24c05987910ec6) (w 0x18942b88a5e8e47 0xa43f8842d0d16 0x24c05987230fb6 0x2ce2b586248127))) (q (q (w 0x150a391c18d13b9 0x5ac4d447638b8e 0x20962e685fc900b 0x252a41fc4e10f89) (w 0x12e43d448938972 0x231605e8c76914f 0x149246fc5af14b1 0x7ba4a9c59b0ade)) (q (w 0x24fc4b08a8313ba 0x25860e981d70456 0x1cea4b4c4c91119 0x1a14171499580de) (w 0xb8e0b181610ffe 0x273e6bd8cf910c9 0x27a654585ab17a1 0x24fc26483151985))))) (q (q (q (q (w 0x21bc17189e909ee 0x33cc25c886b13fe 0xb8e0c488570f3e 0xa7454386490a49) (w 0x25860c889609447 0x34a2512c5731ae9 0x29062938525007a 0x24fc5a7822f039d)) (q (w 0x2916543829d18a6 0xa7413b818903dd 0xc1c63a4a59852e 0x2dfc2234a5f8992) (w 0x2a1e678885e94c3 0xd4a556c5710c49 0x25844a9807300de 0x2d3e0c88a1b0ade))) (q (q (w 0x21dc28185651481 0x140c4a94b7586f2 0x20fe274883e96ff 0x2a0e64a8a831481) (w 0x183c22582850a29 0x100c73a81c49743 0x2bfc18f827b1136 0x1840854bbb835a)) (q (w 0x6b437b4c1b81f2 0x54c11d867a98eb 0x364433482a69953 0x256c6e24cf9835a) (w 0xa9c334889a9a53 0xd3a334c1ad15fe 0x15ac3344d419496 0xe7402385348cd3)))) (q (q (q (w 0x35d650787a89ab3 0x2dde72e81e316ed 0xaa24fec16513f9 0x35ee0d68133061e) (w 0x37462b9856b10e9 0x1eaa6eac6cb1b81 0x6b42ba4e1b92da 0x39460b58a369c6f)) (q (w 0x22762d783791139 0x3a340c6825d0399 0x35d44304e6f80ea 0x39e604980291aeb) (w 0x61a73ec6110e45 0x3a06144828b05a6 0x3a1612e825103dd 0x3a2e45d84d110c1))) (q (q (w 0x27d2749c69f1bbd 0x69a74ac5d1062a 0x236a0d3c16f15a6 0x18644a94ad38b4e) (w 0x39745bb88d3031a 0x9ec3b181ee9d2f 0x3a664ad82a90c32 0x222a74dc023051d)) (q (w 0x3a7626484d11692 0x3a7e15681fb03c1 0x3a862d182f90671 0x227442c4ea384ce) (w 0x217c431846518ea 0x3a9673c867d0d12 0x19f4753ca0f0f55 0x39e4752809309a2)))))) (q (q (q (q (q (w 0x3aae20d839e9d53 0x3ab663a888d1001 0x19f42328c750f41 0x3aa4216888d1cf2) (w 0x11947568ea5190e 0x39e433e868b085a 0x3a9c7524ea99d52 0x39e433e8ea90126)) (q (w 0x3a9e05988589d4b 0x39fe2688e7f0125 0x39e4216888d1d4d 0x189273fce7f1d4a) (w 0x1e826e8cc5d1ba2 0x3a9473c80b318ae 0x315e73f809301b6 0x2a1e7528a871cf1))) (q (q (w 0x39e475284d11ba1 0x22747534a87950e 0x227673c8ea5150e 0x2cc5568c7710c9) (w 0x2acc62b8ea51cf2 0x298244ec42d113a 0xd6c27f8ba10c56 0x2ddc43c4a61885a)) (q (w 0x189a543ccf30166 0x2ddc4374ba1891e 0x2a1c5308aad19e6 0x22747528e790126) (w 0x2a1e0598878913b 0x1ffa47dc8fb0511 0x3a945568a61034e 0x69c4004c578126)))) (q (q (q (w 0x315e75280b318ae 0x123c6148ab30f15 0x110c62b87730f02 0x3a94059842d08ca) (w 0x2984556877e98af 0x3a9405987810126 0x1ff475281a694c3 0x2e82530cc5714c2)) (q (w 0x11947528a6101fe 0x1db417d4a618886 0x19cc2f58be48edb 0x22e426383b7093e) (w 0x189431988db1516 0x2e864b6878e8bd7 0x298462bc42d0f96 0x19d42038ae29ba3))) (q (q (w 0xb943df4e7f8c66 0x296e1ad8a5a9d4b 0x1ae2754c7bf0f9a 0x147614e82970a3a) (w 0x3ab63f48ab30fc9 0x10b475485630a3a 0x14744374ea98c4a 0x189475487f314b6)) (q (w 0x28ec17c451d9d4a 0x29fe53f87be94b7 0x7bc31b82771471 0x3ab43f942779476) (w 0x8b453f856304ee 0x1894216833b0682 0x1dbc61981111d4a 0x9de6e88a610a3a))))) (q (q (q (q (w 0x44424f829d161d 0x82c1088341098e 0x17ac2b181df13d2 0x195446d8a8b1172) (w 0x44622189191866 0x297c33a85d11d11 0xb9c1728aaf05f6 0x1954319885d0222)) (q (w 0x1f046e8842d04ee 0x44653089f714c2 0x3fc23284430d05 0xb7c13041118222) (w 0xbfc0b88a6f067e 0x7f654f81fc84ef 0xc5449f8ad30619 0x4443e0451d95c6))) (q (q (w 0x8d42eb411194c2 0x1a0e2d182fa8bd7 0x2176088854b13a9 0x21744eaca0f0f25) (w 0x140c5208a4493d3 0x1f043ff88010322 0x32c4403855b0aaa 0x27a43ed4a398a96)) (q (w 0x217408884431472 0x1dd42d1830a90bb 0x2174458862493d3 0x672088c1110a96) (w 0x3a84326485d85ce 0xdbc1738ce89473 0x148c292803f17d2 0x297e281859b0ac2)))) (q (q (q (w 0xb9419d8a5b0681 0x258e2c8896294b7 0x4440148e790fad 0x1e240d387d694c3) (w 0x1a0c2fc4a6f8222 0x1a0e55485c30eea 0x296a53fc1111ae9 0x33a41b74a5b82de)) (q (w 0x290254fc1971517 0x21b42818c950322 0x2aa62a5855b0fae 0x2aa4443868d14b5) (w 0x21dc53f87f105ca 0x298408884430f12 0x29fe17382f894b7 0x150a554c5d11861))) (q (q (w 0x6445bf4ad38ba2 0x23944ce81ce96ff 0x140c16e81910e46 0x148c1728a9e85bb) (w 0x140c2cd8a5f0a4a 0x152c62287d50f9a 0x64c545852294bf 0x2a2e28189530b36)) (q (w 0x110c54581a70efd 0x69c3c34a9f8a96 0x2ac254fca9f17d3 0x1a0e2a586831516) (w 0x5cc1e883fd0851 0x23b41a086010bf2 0x1e0443282670b36 0x297c2a58a9f19ee))))))) (q (q (q (q (q (q (w 0x2a7e221855f0aba 0xfe43bf8cd50715 0x17fc2fc8db30b36 0x26741338aaf0b8e) (w 0x11945f482df05ce 0x2fa40d3878097d3 0x157c2ae8a5f153e 0x296c530854b0886)) (q (w 0x1fbc50787a6953f 0x35743ea885f05ba 0x2a7c346855f19ee 0xb76530854b14b6) (w 0x29e4257861112c9 0x21824b2c59b11da 0x10b453788bb1566 0xa2507c2dd0222))) (q (q (w 0xb7616e8a0f0aae 0x1512507c22f14a5 0xbe415043b98772 0x296e13a81ad16b2) (w 0x2abc17382fb1551 0x29be5ac82f894c3 0x23641aa8b270841 0xbe448b4a9f885a)) (q (w 0x2c9e17f8e329553 0x2fa6435855310c9 0x1fc259ec4af1679 0x33560888c959aea) (w 0x2a2c2fc85c7155d 0x1fbc3f488af04ce 0x21922e3c54b159a 0x152c2328bbb153e)))) (q (q (q (w 0x1c8c5544a8b8052 0x33dc6ae85030266 0x297c2ab86551516 0xa42af855d0a96) (w 0x297c2e380d50886 0xa42af855d0aae 0x2a2e16e844319aa 0x6b450785d30389)) (q (w 0x140c3ef81331b22 0x33dc6ae854b0faa 0x1a3466a80290abe 0x71632a84651516) (w 0x2a0a2e9cbbd1371 0x296c43b4a0f8322 0x152c507886d0aa2 0xb9422187d71cf2))) (q (q (w 0x2192541c111038a 0x110c52f8a0f14b6 0x152c2ae855f05ca 0x1f5252dc0290aae) (w 0x296c3468d5d141e 0x2a0c014855f0a96 0x71622181c505ca 0x350c43b8555110d)) (q (w 0x39e4515830114c2 0x44445d888b0fae 0x28ac43c4a5b838a 0x28ac44446838d06) (w 0x157452f85570d06 0xa42af81c516e6 0x3772341c44314b6 0x2abc472828f034a))))) (q (q (q (q (w 0x35434182cb05be 0x155c2a582dd0b8e 0x7145b9855d14be 0x110c52d80290abe) (w 0x21bc57d886a85bb 0x297c16e82e5141e 0x157c2ae854b16e6 0x110c0e28a5b0052)) (q (w 0xf3c1eb87f6838b 0x254c291819306de 0x1ffc400859b0a06 0x157c2ae8557100e) (w 0x36ea16ec7c10a96 0x267456945c78b46 0x110c16e468383de 0x4440e288090052))) (q (q (w 0x1fde2d0860085bb 0x2024472c55d0051 0x2002507c111038a 0x14942818a5b8aae) (w 0x1ffc2cd87c10322 0x2024014854b141e 0xb7616e8111038a 0xb74507c55f100d)) (q (w 0x4440e288090052 0xb744ea8b8e85bb 0xa450781c50fb6 0xb7608881c51012) (w 0x155c3ff8b7f1001 0x44440480290aba 0x283c0e287c105ba 0x4440e288090052)))) (q (q (q (w 0x170c2e28b248223 0xb762d181ee838b 0x184431b8ba30ca6 0x8ac2fc49d58c9e) (w 0x20fc5a4422b846a 0x297e0ad879c941f 0x2a0e6f482070a49 0x184431b8ba303dd)) (q (w 0x2a7e4ad81529517 0x27d2569c56118a9 0x13245a44afb8bae 0x2ef64ad850096ff) (w 0x398262ace691691 0x18446f44cd589c2 0x23a41434db38c96 0x37463038b809b77))) (q (q (w 0x2bea6eec26f11e1 0xaf41754afb9cfe 0x32961b78ca49cd3 0x39aa744c4d11389) (w 0x321c3c74ea18486 0x315e62b87be9d4b 0x32a2754c5d114a5 0x13746ab4ca98626)) (q (w 0x24f613a893c9aaf 0x3552687c2751a1d 0xd2449d4d558ab6 0x2eae2738baa9277) (w 0x2a625a2c1f91689 0x2c3594a998aa6 0x36e633f8db88d67 0x3a8a310c5810c41)))))) (q (q (q (q (q (w 0x18544424ea38d1a 0x28ae3408a2a910b 0x263a5ddc5691775 0xd145e0498f96da) (w 0x2f062a88d3e868b 0xd12522c56b1489 0x158c48c434595ea 0x1f6423c87cd15eb)) (q (w 0x2234264851c9a7f 0x19f43e784790f9a 0x315c2168d3f0fb2 0x34fe64387a08a3b) (w 0x1e9a756c19f14a1 0x1932643c85f190e 0x307c3c74eaf8422 0x44475287ca9d63))) (q (q (w 0x3ace4ad82a09d4b 0x14726cdcd9b0309 0x152c44e451d9d4a 0x194c31b82dc9d4b) (w 0x6444a942dd8c9e 0x123c75286289d6b 0x227275bc4650886 0x218a75cc8890ab6)) (q (w 0x10b448c87f31c36 0x32da70dc51d1d4a 0x31d4432416582ca 0x119442b84d1111a) (w 0x318c6434ebb8caa 0x34fc0884ebd8222 0x1554232865518ea 0x3af42aa8c7510b2)))) (q (q (q (w 0x10b423c84651d76 0x1caa69fc89d0caa 0x34fc70d49cf939e 0x33cc75c4d3f8a3a) (w 0x18a4089848e9c37 0x25840c88aad1446 0x386e70d886e9447 0x3a40718113139d)) (q (w 0x21946c682e3148a 0x10b423c8eba8227 0x110c2328a231c36 0x147469f8ea51232) (w 0x147630a82a885c7 0xaa24e7c2e31929 0x1942522c88f19a2 0x34fe25783551bc6))) (q (q (w 0x6441d28b751291 0x10b4221847910da 0x1f5c4e782e31116 0x1f5a23cc2e310c2) (w 0x25547274b7585c6 0x140c0c88dfb12c2 0x18cc41f8e6292ab 0x1f5c6dc8ba50cfe)) (q (w 0xb8c4e78479110e 0x2c5e58b88da974b 0x290434182e117bd 0x21dc0c8850313ba) (w 0x152c2ad855510da 0x110c5d28b751cf2 0xb8e23c89cf05c6 0x1554436895510ed))))) (q (q (q (q (w 0x1daa23cc54b0ab6 0x315a4aac16302d2 0x273e17180bd12ba 0x2922449c8930f1d) (w 0x12643b74a4985c2 0x1fa406d87a08933 0x318c2aa888896eb 0x2a1e5438e1b113a)) (q (w 0x2a1e5438ea51231 0xb8c543867d1cb5 0x3a943124a87939e 0x119463a4ba5939e) (w 0x2dd45438655139e 0x15543d34a8785c6 0x1a2417180db150e 0x22764e7889d174a))) (q (q (w 0x1fbc2aa8c750fd1 0x24c2a5891919e6 0x22764e78465113a 0x24a543ceb7139d) (w 0x1e843cf8ba58aa2 0x215a5efc4d1183e 0x274c5ef8ea7174a 0x119451182810d12)) (q (w 0x386c6438ba58886 0x246422184651446 0x156c0494bdf8222 0xa040898bdf0127) (w 0x2a1c22184651446 0x10b455989cf113a 0x110c2328a231c36 0x44e4e7889d1232)))) (q (q (q (w 0x44c42f809310ad 0x24645118e1b174a 0x2274140844308ca 0x273c7528111139e) (w 0x91c12186da8127 0x227649f8a588227 0x33a511c0931ae9 0x229c5f3886d169e)) (q (w 0x273c1718a230fe2 0x3252067c09310c2 0x33c44384790126 0x24c4e78e790886) (w 0x236469f84488127 0x24c014854b085a 0xb8e2ae87cc819f 0x26b223cc0930052))) (q (q (w 0xfbc4c749ad8632 0x10b426889490b1a 0x273e328862b0222 0xa3a511c59b1a31) (w 0x36c16a88d91356 0x1f6246cc0290a96 0xa42a58a83104e 0x11e4281859b0126)) (q (w 0x24fc5458a22904f 0x166c29183551a3a 0x209a4d5c5031746 0x1d8a413c7d90cfe) (w 0x140c4b2893f0456 0x19fc3ec422b8b36 0x152c21688270456 0x311423c80930052)))))))) (q (q (q (q (q (q (q (w 0x1f2a115c0930052 0x17740f8820d139e 0x111c2578ad30a5a 0x166c281852306aa) (w 0x10b4014854b08f2 0x11e2115c0930456 0x24c014854b1356 0x140c1158de9085a)) (q (w 0x166c04980290a96 0x1864151422b88f2 0xa41158c4488f3 0x2fe4569422b8126) (w 0x8ac62748278a06 0xc2a115c0930052 0x171e33f87750b8e 0x21e24b2c12d0959))) (q (q (w 0x24a4d5c86f0a9e 0x155c43248e591ca 0x2162472c8e5139f 0xbb433248e191c2) (w 0x151c30c85ad0552 0x13444a483730a8a 0x29662328bba9447 0xa44728a878456)) (q (w 0x340c3d548e58126 0x8fc4c58600974b 0x5fc738498b864e 0x112c1658355051e) (w 0x166c115842d019e 0x2f7e2ab87e8819f 0xa4067855716e9 0x2f7c54388e50126)))) (q (q (q (w 0x33e0498029150e 0x33c115827911c9 0x24fc58581ee819f 0x23962ae89ce84f3) (w 0x5c00c801306a5 0x2a1e5638be8939f 0xa2563c6110c9d 0x2c2e06780931aba)) (q (w 0x1fba5bac2390265 0x33c3d34be78abe 0x444585850311b2 0x24c014855f0126) (w 0x24c067802917ce 0x24c067802919ee 0x44471d8dfa8223 0x275a46cc22b1616))) (q (q (w 0x24c014855f019e 0x1bc1a648d991b2 0x236450d896100e6 0x24c014854b1bf6) (w 0x33dc0888b0b0456 0x24e04980cf0052 0x24ca067c6890fad 0x44644a865f1702)) (q (w 0xa2a115c0930f8d 0x25fc36c48d984e2 0x60c3d949339bbe 0xc824b0c823051e) (w 0x2dfc27c497f9bbe 0x131473049d78cfa 0xc0473f4a1b8986 0x13242688b0e9617))))) (q (q (q (q (w 0x56413b875c97d3 0x13245988a0482b3 0x19c13b874e97f3 0x2cc43c54c57821e) (w 0x22e263ac4c909a2 0xec2314c8794c2 0x242a64ac36d1286 0x211212ac33d04aa)) (q (w 0x221219ec841089e 0x2dfc3ec4d1989a2 0x34fe00484f71a3b 0x203e319880f1149) (w 0x346432782150c95 0x34fc257880f0fb2 0x10cc4a44d3f977a 0x19420783951056))) (q (q (w 0x12bc64387d91aeb 0x43c27b8d7309f2 0x1f0c3e887c117f2 0x1e3a69fcd3f08ca) (w 0x34fe69f8db982ba 0x132418985cf0cf5 0x3a0c00484f70f56 0x32cc3f94de38f26)) (q (w 0x37ee17683131016 0xc8414482ed1401 0x1e3c71dc2d51c37 0x13e2727c7bf0f82) (w 0x25cc3ea4e5b82ee 0x393c3468bf91cc7 0x2fe66dc8d3f08ca 0x34fe26184c519bd)))) (q (q (q (w 0x218a5fccbf90edd 0x3a841924e4f8cfe 0x39e66ef8e718642 0x54a5fccbf90f95) (w 0xfec0514ea1811a 0x14a2752c08d02a6 0x17a2753c5a506ce 0x339275bc1ff03e6)) (q (w 0xbb46f94eb986aa 0x2cc74e84f69be7 0x6b433486f69d3b 0xa246f983209d77) (w 0x3aec404888f1be7 0x12bc2328e9d035a 0x185457f488f93b2 0x8440ce4e9d8c9e))) (q (q (w 0x3aea0cec1cf1b56 0x29144044ebd88ca 0x168c4b38650948b 0x256c445869109a2) (w 0x6b452282ed0626 0x223c74e8ebd1d3a 0x27ec154488f97f2 0x20240b48df292cf)) (q (w 0x7ba522c1ad0166 0x6b46f9422d845a 0x291475d880902d2 0x2fe4232888f0596) (w 0x15ac48c86f6911f 0x6b4232888f10c2 0x37ac3f946f797f2 0x33cc0b489190fde)))))) (q (q (q (q (q (w 0x1fc43ed87e50ad6 0x293237bcbf90dee 0x18542a187df14da 0x2ca447c64f158e) (w 0x2c9c37b4a458d16 0xbc473d46f797f2 0x10cc44a82891702 0x2dbc6b9860d0c0a)) (q (w 0x13da5c0c4d11446 0xa94264826d11f6 0x2e0442286331692 0x1f8441b87f902d2) (w 0x23ee049880d107a 0x37ce26184c51d05 0x12bc3ce80090f55 0xb5473dc9d50013))) (q (q (w 0x372c4ea4e9d8b8e 0x259a6e5c7e50fe6 0x9b473d896782b6 0x6b46e58e9d0512) (w 0x276427b4dcb8b8e 0x202c4ea84d1095e 0x27562e38dcb0ffa 0xc9c087823f1809)) (q (w 0x30140b4879c980b 0xa3c136817f12ce 0x39ee0d68dcb8512 0x13e420689291d31) (w 0x1f943f9816909a2 0x24a62e381ad1cf6 0x1ff440589311445 0xb2c4948e7b8fb6)))) (q (q (q (w 0x24a60d685c713aa 0x223e0d68009111d 0x27563ce89d91bc5 0x193c1ee84af0986) (w 0xb54447863311b6 0x6b46e581ad11f6 0x223c1658dca911f 0x91c6ef488f835a)) (q (w 0x7bc13d82a49b97 0x13846fc84c5101e 0x1fcc5a48e9509d2 0x223c3f287ef1d12) (w 0x223e49481ad11f6 0x150c5738d27158d 0x7ec2d685b70db6 0x1814219828b0cbe))) (q (q (w 0x13445118a970c1a 0x200c3fa880b1cf6 0x39fa563c7db0ffa 0x2c7c3c989d91bf6) (w 0x193c1ee84c31a4f 0x2b1c32a863311b6 0x349a563c7fd11f6 0x349e32a84c3098a)) (q (w 0x9b4693880f1555 0x2b1c1658e7b0512 0x223c3ed87fd100e 0x223e0d688fb1252) (w 0x2db451183491701 0xb543d548fb89a2 0x6b40b488fb1253 0x2b1e70b8c0491f7))))) (q (q (q (q (w 0x1e740d6816911f6 0xb54668896691f7 0x259c33f88fa92cf 0x10cc08848fb835a) (w 0x13446b98a230c0a 0x1f743f287f302d2 0x177433f88fb0fd6 0x1d62088c1ad0a5a)) (q (w 0x744562825d1a46 0xa2c341817f0e46 0xa94136861904f6 0x18cc32a81ad067a) (w 0x82c6f98650867b 0x1a0c2e7817f03a2 0x186413d889b0516 0xa9431981ad04da))) (q (q (w 0xb2c56348fb835a 0x43c02e833d11f6 0x1e740d6896702d2 0xcf60d6809312ce) (w 0x12445e484c30ca1 0x97407881d10422 0x348c02e87511a1a 0x173c3918997021e)) (q (w 0x9ec13e889b0d06 0x187c23286190c36 0x24c3f08633035a 0x23ee3f281690fde) (w 0x2b1628181931285 0x9740e8820d11f5 0x43c691805d0ea2 0x9ec3418723132e)))) (q (q (q (w 0x1fbc0b482a50c32 0x1a44319833d0fca 0x223c0d6861f0222 0xaa2088cbf90dee) (w 0x197c17685ad1136 0x13445118605112a 0x97472988e6867b 0x36fc0e88559047e)) (q (w 0x1a0c333817f0e46 0x186413d889b0516 0x43c02e82a504da 0xcf4405863316e6) (w 0xa222acc9d9035a 0x1ff42ac82cb0752 0x1bdc44781110fb6 0x1f7a088cbf9035a))) (q (q (w 0x36421d4c353069e 0xd646e0455996ea 0x11b403286990736 0x42408780f701f2) (w 0x1a0e0b4841912e6 0x20f441b88391082 0x27645be47df901a 0x32041b88ce90f3a)) (q (w 0xbb4684861308b6 0x36b2447c2a914da 0x223c30a861b1596 0x223e30f80090d22) (w 0x12bc26184c513a9 0x32045fd865091f7 0xa2416588fb08b6 0x18cc152826d0c36))))))) (q (q (q (q (q (q (w 0x1f9a447c1ad111e 0x1f743f287ef0d06 0x259c44746838fd6 0x119424887df0d06) (w 0x1a0e0d6861f0126 0x8a23efce6b12c1 0x2582114c2430b6e 0x23ee178888f8632)) (q (w 0xc6408480f70779 0x1b621dec289178e 0xc9a167c2cf05ae 0x1a0a4cbc3211b96) (w 0x152c5fc85650ad2 0x1b62341c6f70222 0x242237bc2d105b2 0x27560c18bc706be))) (q (q (w 0x368a511c3cf06e1 0x3e426784cb0976 0x2b1e4b9897b01ee 0x1ff43c989d90212) (w 0x200c40387ff13aa 0x159434187f50fb6 0x2fe4088854b0ad2 0x1a0e5308a2a8223)) (q (w 0x4465fc8b270221 0x39aa515c0250a29 0x76673c899703b2 0x2a42530c2d50ed5) (w 0xc2c69c4acb80da 0x2df6137828896eb 0xa941368a610511 0x1dc45fc8773035a)))) (q (q (q (w 0x298c23741118222 0x298633288950b5a 0x2fe40d68ab90221 0x2e0675d80b28223) (w 0x287e1698a1f051d 0xc1c6438e7f1a7d 0x173c69f8d08978f 0x13246618d61062a)) (q (w 0x19f431980930ef2 0x2fe62af85e29793 0x444602c0cd0f39 0x85469c82ea99a3) (w 0x33a628e864f0c96 0x36441b985ad11ad 0x3343c748d7991e 0x5c00c834c9a4f))) (q (q (w 0x24da69cc36d06ce 0x6b419e493789a2 0x24dc69fc569067b 0x24de6688111019a) (w 0x1e3a6e5c1690641 0x24de08880cd126e 0x36ba6f1c36d0699 0xbc46c54daf8126)) (q (w 0x20ac2198d6d123e 0x349a6c5c4d1081e 0x24de0888937164e 0x1fba6fdc3c30739) (w 0x34fc3df4e179d12 0x24dc3ed87e51c2e 0xc5c5f487e49c2f 0x2fa44b987e497d3))))) (q (q (q (q (w 0x2fa40ae87e497d3 0x1e4449b87ef1c2e 0x29643df4be9926e 0x1e7249bc93717d2) (w 0x362c27c4be9867a 0x362e2688b6d1c5e 0x28b256bcad70739 0x1edc6cb4a2d844e)) (q (w 0x24dc3d54d978e6e 0x365a70bc111019a 0x10ac67286970d46 0x133c231845d06aa) (w 0x10644be89730922 0x2764672c4650abe 0x2f42968c870f26 0x1e9c3ca80c101a2))) (q (q (w 0x25ba6cbc0cd0f52 0x131474185cf09d2 0x18cc0668d970986 0x385c088893719a2) (w 0x1eaa668c1111b5e 0x113c0888d97819a 0xc32668c93719a2 0x3582186c80f17c2)) (q (w 0xc325f0c5cf09d2 0x10646f98c8713b2 0x1e7474a80cd0f4e 0x36be5f080cd0cfa) (w 0x36bc3ba8df31a11 0x18cc0668e9517c2 0x33440888e170cfa 0x44406680930f32)))) (q (q (q (w 0x36be2d6896e99a3 0x14b46438ce50fb5 0x32c05f87dd017a 0x1fcc3f2815d0222) (w 0x1fc404987e1126e 0x2c3a672ccd10fde 0x13146fc84e912fa 0x1fbc67284af0986)) (q (w 0x1f8449b87f30fca 0x37e2672ccd10126 0x13842748e17898a 0x1dd464b8bef1a12) (w 0x1e425f7c6330cfe 0x24c3f08bef19ca 0x339666889370fe6 0xc3620c830d0fe5))) (q (q (w 0xc3470bc4c31c2d 0x3a543f7879102ba 0x1fcc33e8be117de 0x33443f08ce50fca) (w 0x272186c093126e 0x1df201cc0390066 0x1abc0704937861a 0x2a4010800b0d26)) (q (w 0x10ac1aa847115b2 0x351422e846306f6 0x12444ff84af026a 0x11942af841912e6) (w 0x13443c48779017a 0x4443c589370f0e 0x2d92070c30d0126 0xdee6b984f91606)))))) (q (q (q (q (q (w 0x3841868d3f0edd 0x386186878b126e 0x1dbc3be856b0679 0x38618680e10f16) (w 0x118c351842b1d71 0x12bc25d83ab08ba 0x25cc27d84cf0996 0x1dac06b80c502c6)) (q (w 0x2c05e86830ee6 0x157c04987790f06 0x1194248876f0832 0x1e243be80e10222) (w 0x2f1a088c30d0ee2 0x4443c3433d8d02 0x446070844f061a 0x1de2227c4bb11e1))) (q (q (w 0x13e2341c093067a 0x2f243b5893782c6 0x3843be87870832 0x1dca5b2c30d0222) (w 0xc340708b650d06 0x2bfa088c11113a6 0xb543e5828904da 0x2732186c0bd0f3a)) (q (w 0x3304153875d05da 0x217c3ce87cb035a 0x1d22186c30d0222 0x2ae2341c0e501d6) (w 0x1f9418687fd1452 0x276044809c861b 0x1e724e6c2d512c1 0x2eec3e54a2985aa)))) (q (q (q (w 0xbe42804b6588ca 0xc365b2830c978f 0x2d96261843b08b5 0x2bea5e4c0e50e79) (w 0x1f545f7c307122e 0x3346414cd1900e 0x22e447986789907 0x2fac7308a1b09c2)) (q (w 0x19da33cc307195e 0x23ce3198beb1a3e 0x2972672c40d1955 0x15844134d1f82de) (w 0x186c1504d458b36 0xb9c5548aae9ca7 0x39e61338ba91553 0x19e273dc41b0ec1))) (q (q (w 0x105471e48c7918e 0x10ac3048a769d3b 0x534253815294ef 0xa52253c08b1d4a) (w 0x28e417c86150312 0xa56172826707ea 0x270451d85d30335 0xa545b382751752)) (q (w 0x122c619419b85ca 0xb9c17d8d4287eb 0x28ee13d8d469383 0x17f25d4c2bf0c39) (w 0x350e1fd85a30412 0x2ea2752caad0f7d 0x4c00b81ef06a2 0x32bc27085050032))))) (q (q (q (q (w 0x1bac3198cc30eea 0x340c407864f1a12 0x1bae3758beb0c66 0x130c5f58caf1cc1) (w 0x1bae1898cf10dd6 0x2ea631983151a11 0x1dbc066815d18ad 0x193262bc3f50f1e)) (q (w 0x6740e78dab10ba 0x21762458a24833b 0x308c21086351a71 0x3ae622a852a9987) (w 0x28e256ecadd0c99 0x26e422b82970c2a 0xb943138a4915ca 0x2b7251cccb118c6))) (q (q (w 0x115c14b829d0c2a 0x189c1728ae5098a 0x2b7660d87b29493 0x118260dc4070bf9) (w 0x20920ccc5290332 0x209616f8aaf1372 0x24e24dccbeb18a9 0x32c62e48cfb1a86)) (q (w 0x22f267dc4230eb9 0x2abc16e48bd8a0e 0x299e53385c085bb 0x36824dcc9b910c5) (w 0x330c6a1c4c3098a 0x6044ea8adc9d77 0x2f044004add851e 0x3afe48087309d7b)))) (q (q (q (w 0x218c6438bef0f95 0x5640874c878ffa 0x146c5b24159819a 0x15543e7451b8c6a) (w 0x352413c4ec18faa 0x3b1612b8aae9d87 0x324e1898c931781 0x2d2427484e11715)) (q (w 0x33525c5cbeb1926 0x1f3c64b8c9389d2 0x2e2e5c58beb0c66 0x297264bc5ad1781) (w 0x105436b4cd582e6 0x16e43b786c9193a 0x2f0468f8e670866 0x28141bc8a71111a))) (q (q (w 0x1f0c3e887d90f82 0x327627f854f08ca 0x1f3c3e08d1f01c1 0x2e2c3e58c9d0502) (w 0x13646ce4c9d8f9a 0x2de4764c60d1d8f 0x2f04538888d0b76 0x2dbc5b6854f0b82)) (q (w 0x23a25bcc7d909a2 0x1bcc39b84d90b7a 0x103c37386d711e2 0x35cc58183211676) (w 0x58c16a881b09f2 0x17743c78b6f16da 0x2de43ec8c9909a2 0x1f343e58c9d1716))))))))) (q (q (q (q (q (q (q (q (w 0x78c12c802c96f3 0x1e840ae878084b3 0x1efc0cd87c0993b 0x12ec27d419b96f2) (w 0x2522766c4151d97 0x145c289838f0c12 0xb3c1938b4503e6 0x352413c821b11e2)) (q (w 0x13dc20784af0e16 0x58c5818ecd09f2 0x1f64502878f16de 0x177423287c30fa2) (w 0x2de40cd87bf0aba 0x66e3e687cb1716 0x19e63e086790fb1 0x13a45bccb490f55))) (q (q (w 0x25e25c5cdf30f56 0xc9c4b08b45050a 0x35260b1878e850b 0x33944124ecf89ee) (w 0x1f3c1aa8d390a96 0xb946a281991b66 0x1844309863505ce 0x6662cd8c2311da)) (q (w 0x12bc27b815714b9 0x1f0433c84d10332 0x84c01641998336 0xb946f446798142) (w 0x308c476861105ce 0x67c28e48258b36 0x1f3c3318a5105da 0x18ac23288c1140a)))) (q (q (q (w 0x17741408d45188a 0x23b46118d030a0e 0x2af414984609183 0x8fc0bd85fc8527) (w 0x34e40b185cd064e 0x1efc76182930f1e 0x308c31a86130b36 0x22f426888ed0596)) (q (w 0x27ec657417b9182 0x1f6450d878f02c6 0x1f62149c17b0596 0xa4e2cd829311b6) (w 0x12bc14984d11d9d 0x1f2c0cd819902f6 0x1f6438f863082f7 0x9845f641998faa))) (q (q (w 0x2abc3c781610e9e 0x66e0ab87c105be 0x16ac1f083d30332 0x5c40504293842a) (w 0x2abc3a782610116 0x1f543e0898505be 0x16ac1f083d309a2 0xf840cd8293042a)) (q (w 0x28610a85ab07a6 0x150c2a081b50715 0x28fc55787cf0afa 0x16b423287d50f82) (w 0x18ac3ec84d10cbe 0x284452864b0c22 0xb943e040a18c3e 0x2860bd80a08337))))) (q (q (q (q (w 0x98404781730059 0x261427c874f081a 0x15f42a041b5875a 0x984047802d07f2) (w 0x6d40ab81610e9e 0x2abc3e7878f01c2 0x1f543e08a3f05ce 0x197c2d684d1075a)) (q (w 0x184430f87d909a2 0x204c31986370c56 0x5ec050819b075a 0xc142ea8cac8143) (w 0x984047802c8337 0x55c0b0840d0e9e 0x66c50284f709ea 0x1e3c16f82e7155e))) (q (q (w 0x12bc23287c11436 0x23e050802d898a 0x2c32050c1571655 0x103420f874f02e2) (w 0x82c10b80a109f6 0xf742578a1b0b56 0x2863ea88db1172 0x1e3a0dac17304a9)) (q (w 0x6d43a7898502c2 0x2b9407041b58faa 0x28fc17687cf036a 0x1f54327862b0cc6) (w 0x11940508a050fb2 0x1f0405087d91c8e 0x5843a540a18faa 0x23c05041b58ed6)))) (q (q (q (w 0x132433b408f82f6 0xbb43ec8e630c66 0x5ec04782cb0642 0x1c2a050c08f1a92) (w 0xc9c4cb85df1ada 0x13e46b981770faa 0x35242688b6d1932 0x5ec04782cb0142)) (q (w 0x286c2748b488143 0x25ca12ac6330c9e 0x95450282939a92 0x179212ac4650faa) (w 0x28412a4305844e 0x662047c17b011e 0x109c33c40a182f6 0xb445285a50336))) (q (q (w 0x5843a782610116 0x1f6416f8aaf0f1e 0x55c047817b0f82 0x39fc50d402d8142) (w 0x1f043ec876d1172 0x1d3a016c08f005a 0x37ac0ab816115aa 0x1f543e08aaf0f1e)) (q (w 0x28fc15c82f28143 0x6cc1534199921e 0x28fc302888c8337 0xb40bd80a084ab) (w 0xbce2688e628143 0x1e1a1e9c02d02f6 0x1ac21f0c7ef1922 0x16442d385e905f2)))))) (q (q (q (q (q (w 0x10644ff84af0ca6 0x5ec3ea81570abe 0xf4c050802d011e 0x5ec3ea402d8f82) (w 0x28659488a4811f 0x37ac0478d1d12e5 0xb60168d49011e 0x2572047cc850f1d)) (q (w 0xb43e5417b81da 0xcb40cd8aae805b 0xa2417f8a008337 0x13d427c8137026a) (w 0x119450287c10832 0x1f0434687d50d02 0x1644589432d805a 0x186c0bf865108c2))) (q (q (w 0x23ac6eb829d0c2a 0xf4e3e087bf05ca 0xf4a179c15d05e5 0xcb4179876f1c8e) (w 0x1a043ec87cd0126 0x1f0434687d51856 0x25ca179c78f005a 0xf3c213432d82c6)) (q (w 0xd5456c805d014a 0x2e410987d508c2 0x1644155865105d6 0x106476685e311e2) (w 0x5442e78089103e 0x16b40b68ca902a6 0x132426784cb0cf6 0x90c12382ed065a)))) (q (q (q (w 0xb5440d8321047e 0xc5c3e887c30f7e 0x1f54691874f02c6 0x39b4319802d0cfe) (w 0xb43ec867f1856 0x28c426c42ab85e6 0x87c5a28ddf0302 0xf4e16a881b0642)) (q (w 0xf4a2e6c17b0f7d 0x5dc38585cd0aba 0x2dbc6b984f90bba 0x19542688b030d22) (w 0x1f0c016861f0556 0x58c18b87cd0fa2 0x19fc4d342ab85e6 0x12bc27b84fb140a))) (q (q (w 0xb423282ab0b9b 0x20aa155c2f302c6 0x13e40bb8d7515e2 0x28140bbcb031ae6) (w 0x1f0c232867f0fb2 0x19422eac1630fa2 0x381c16582cf145a 0xa222efc163064e)) (q (w 0x7c09d45e59a4e 0x1f5200fc0cb021e 0x105c4734611865a 0xc9c2ef82cb0e16) (w 0x28042f2463182c6 0x58c19082ed0ede 0x12453b84728bcb 0x344c08680bd16d6))))) (q (q (q (q (w 0xadc00f8de7030a 0x37041d588f10d86 0x132c26781630976 0x50400f807a88e7) (w 0x23c4355807b856e 0x11cc27d841715ce 0x1f443e183210bca 0x133c3ea876f02c6)) (q (w 0x105c76545e58996 0x91c16785e48cf3 0x1c2c69186310486 0x1f5433c87c3099e) (w 0x18cc30884cb02c6 0x175430f83170d22 0x17963e8876f005a 0x291c4b785cf0f9d))) (q (q (w 0x381c16782270446 0x173e0b187d1064e 0x23c4167807b0641 0x286c2e78243048e) (w 0xeac35585e5095e 0x132426784cb0e16 0x18cc69186790c22 0x17543488c2b0faa)) (q (w 0x187c0b182ab0ede 0x1f343e887c3005a 0x1362155c2f3062e 0xe3c4c781811212) (w 0xaae155878e85e7 0x31ca2e7cd830981 0xbfc0cd82a304f6 0x17963a887e90337)))) (q (q (q (w 0x1eaa308c1e518e5 0x12ec27a46318d02 0xdfc45a46ab882e 0x2db444146b18b62) (w 0x20ae46e87ee8e97 0x66245ec4d11cb5 0x666726890f0446 0x11943408a0512e5)) (q (w 0xb43e0868d0faa 0x16342d685fa9183 0x15842818d451506 0x89c2de48e78b36) (w 0x181444a85bd8cbe 0x200c340888291d7 0x5840cd874e9213 0x1f6412a87cf1182))) (q (q (w 0x1a04502868d0faa 0x1e3c232802d0f82 0xbfc30885008337 0x10ac636839c8c23) (w 0x1f52460c88d06f2 0x1dba4c2c7c10d1a 0x340c3ea49fb82ba 0x11d2500c9730556)) (q (w 0x22341bc86091cce 0x1f3c0bd88e6945b 0x1c2c36687d9145a 0x103c50086910e96) (w 0x13dc27c84b3081a 0xc5c155802d0c3e 0x3b3407f800b0336 0x239e6d78d6682f7))))))) (q (q (q (q (q (q (w 0x2c28387d50832 0xaac681863301fe 0x132c26784c91d9a 0x11940bd8a0502f6) (w 0x5ee01684650b9a 0x173626584b309ed 0xb5c1678aa30609 0x5ee0bd878e860b)) (q (w 0xb43ea85d50edd 0x2daa500c19b02f6 0x344c08684750092 0x372c15b801f1bce) (w 0x90c12382cf11e2 0x1dbc573870b0bbe 0x334c33c85cd0fa2 0x13e420984f7095e))) (q (q (w 0x1f0c31988e6856f 0x1ec6e545df8cf2 0x90c12382cf11e2 0x19e436986a90e16) (w 0xc9c1828e0680f7 0x1c2c2ef84ed00f6 0x19e43e187d10ede 0x133c26486331a46)) (q (w 0x17743488633056e 0xb430f85cd1402 0x66c18b82ab0a0e 0x66c6a4878f02f6) (w 0xa44536893e80f7 0x5ee2cd8ad3104e 0x171412c8d9903dd 0x18d469c808d0846)))) (q (q (q (w 0x5b40bd86510c6e 0x140c291836715a6 0x12bc20d874f0b36 0x152c62284f709f2) (w 0x1e3c0b182ab00f6 0xe4c702417b8336 0x13dc27c8d731b0a 0x5ec6274259917a)) (q (w 0x17543c7417b80f6 0xb40bd819b0ede 0x66e00b835082f7 0x5ee03d817b189d) (w 0x5ec627867f1409 0xb6016846500f6 0x184203dcc910fd1 0x5843a88bbd05ce))) (q (q (w 0xaae34688c682f7 0xb215bc68d034d 0x12cc5734305834e 0x27521c9c4f909ee) (w 0x34fc43245d581ae 0x184615b802c8bbf 0xc5c182897316e5 0x1aa65578336860b)) (q (w 0x1da41538265034a 0x1a04318816105fe 0xb41828157034e 0x8de11b8aae860b) (w 0x240c318c0eb1791 0x1d9403a8173022e 0x209e27c89730836 0x99403a84a70d51))))) (q (q (q (q (w 0x1e9c0b0876505fe 0x183423744a782ae 0x11bc02680fa90cb 0x183413888a30d6e) (w 0x4d425982890dce 0x231e00586ab026e 0xfc44638b270f41 0x2db407f89ff04aa)) (q (w 0xb42328827094e 0xfc630883050caa 0x21cc03d817b12e5 0xc141f883e10f22) (w 0x3fc0168abf0c22 0x5ee0b187aa80f7 0x3b466043059016 0x1b3435080fa87c3))) (q (q (w 0x28b4538804b086a 0x20041f8ca51111a 0x3fc016880b0b8e 0x1c5409c461180f6) (w 0x223451684330d92 0x1a864078e5c8273 0x1b2c5dd8a2d10f1 0x1734350874b0e1e)) (q (w 0x3fc005802d08ca 0x12bc27c840f1ae6 0x1dd43d0471589ee 0x193c165832105da) (w 0x1c5409c87ab0c66 0x12bc27c86110126 0x39439d471589ee 0x2844660808901d6)))) (q (q (q (w 0x1c5433f876902da 0xb427c840d0836 0x19fc5c586a08e2b 0x1c540b183050d43) (w 0xc16308807b005a 0x18463b488ef1981 0x2944446819f1c21 0x177a38acd3f1002)) (q (w 0x1c2c36583d3145a 0x2db42ee8b0306f6 0xf4e6b98e5b16de 0x18b42ef82f308dd) (w 0xf4c6c281390866 0x396c27c84f71ae6 0x1c3a179cb6d0bba 0x181421986cb1c4e))) (q (q (w 0xf4e5b6888d145a 0x6043058b611be1 0x263c02684d91046 0x10cc316847108de) (w 0x198c5a089b48eeb 0x3ec05488fb1046 0x11c4237804d071e 0x1adc27a873711d6)) (q (w 0x1dd437385cf0dae 0x3ee0b18b6d0016 0xd7c21a80450d65 0x36946da8475073e) (w 0x177c07d840f06ea 0x2c17985dd07a6 0x604301898e81f7 0xde42ef8b690a22)))))) (q (q (q (q (q (w 0x13d41e683c90736 0x1c5407d83a3082a 0xb3a07dc5dd01fe 0xf843b042f39676) (w 0x106c1e98d3f0fd2 0x3fc00584f91ae6 0x330469f87608747 0x58c0b588e307e2)) (q (w 0xc1407d87150746 0x1ec07f802d0126 0x1a4410b8dac81f7 0x9741898aff014a) (w 0x6b474682a702da 0x1c3c3658a2d10ea 0x1d9403a87a70b9a 0x25cc207841b10f6))) (q (q (w 0x3fc005802d0c3e 0x10346b980fb00f6 0xc1627b84af09f2 0x231c144837510c9) (w 0x4d409b80ed0fb6 0x106403a84f5022e 0x58440188070ea6 0xe8e0ab80ff02c6)) (q (w 0x5ac1f0ccc10e99 0x23fc3d543f1805a 0x2b2c46782ed06e6 0x6c3a681ab1202) (w 0x5ac1f880eb01ca 0x1ec01683a30f26 0x337203dc30501f6 0x2342ed40fb8d1a)))) (q (q (q (w 0x5b403a8a11147a 0x19fc2ff43058bf6 0x1eac21185c904d2 0x15bc5d28df30e9a) (w 0x22fc46b88008747 0x2eec3f443f18a0e 0x9344748e448bbf 0x206c190821f1b86)) (q (w 0x28b41f885df05aa 0x1bd436786e50e6e 0x340c3a583ab0dae 0x106c25784b301f6) (w 0x13dc6b9840d081e 0x3fc005846509f2 0x17745a7859b0ade 0x47c22b88be87e3))) (q (q (w 0x1d4c03a87151982 0x55c0b18161056e 0x141c01685dd07e2 0x397444443f180f6) (w 0x140c2b288d70e46 0xeac3678a2d10ea 0x25cc20784b310f6 0x2c27c84f71ae6)) (q (w 0x30b425346b381fe 0x231a253c157100e 0x11bc1ba8d670b06 0x1aac00582890c1a) (w 0x13d42598137026a 0x9542f241358832 0x2afc6978611034e 0xe9209bc02d0126))))) (q (q (q (q (w 0x4d409b87db01da 0x1acc0b18161094e 0x3fc016846507e2 0x22fa09ac07b0a0e) (w 0x21e209bc5dd0e2a 0x260c2fd43759776 0x35b44c785ad05a6 0x173c24d813706ea)) (q (w 0x3ec2ef8d030e96 0x10342078139095e 0x119427c84f71ae6 0x141c07f800b0126) (w 0x17745a7859b0ade 0x4d415b8792826f 0x3ab43d043a5805a 0x15bc3a68be91cde))) (q (q (w 0x4dc1d2816b0746 0x4de09a807b005a 0x1e9a1d1c9730f4d 0x1e821d2c137026a) (w 0x30b43d5825511ae 0x55c03d83a50f26 0xb409a81370746 0x3940d5801a874b)) (q (w 0x1d341f08e6f01d6 0x4dc1d183a502d6 0x1ee03d802d026a 0x23ca09ac2690609) (w 0x21c209bc67f1752 0x163a1d1c5831782 0x302a1d2c5810b06 0x2f042e086d7044a)))) (q (q (q (w 0xb2c4c543e18746 0x19fc1f8ca79095e 0x126e2cd86331a06 0xe7c1cd802506c9) (w 0x163e2648ada894f 0xa9c2d689ef1d79 0x36fc697831312de 0x170443c45df8c66)) (q (w 0xbfc153819f035a 0xb42ef880b10de 0x177e03d84d10992 0xe7c71a8dd51a99) (w 0x2f042e084ff0b66 0x21d22d9c41906f2 0xa9c2d681ad1782 0x1796435831312de))) (q (q (w 0x16cc3b0816d1951 0x132407f800b0746 0x35bc233860e8747 0x9bc143850f0a16) (w 0x16fc47885e30572 0xb5412182470642 0x1b5c2e787371036 0x164c6d785e28a17)) (q (w 0x16cc28584190c66 0x132407f800b0126 0x1ec26584cf09a2 0x142e20c8b2f09f6) (w 0x5b415381ad1951 0x348c285875f0626 0x13240168adb0bca 0x142e31985df00f6)))))))) (q (q (q (q (q (q (w 0x16b40d68ceb0745 0x1f9c189896f054e 0x177c46e882b0992 0x13242858adb0c66) (w 0x38d21d1c02d00f6 0x2eec1ba83e109fe 0x3fc00584650bba 0x78c30a8d088a17)) (q (w 0x6b45de8aff054e 0x16cc27d8879095e 0x142c44486910832 0xc5c1d1888310de) (w 0x2c016861f0bbe 0x132c26784d101fe 0x1bec6e043a380f6 0x142e1cd83c9094e))) (q (q (w 0x11e42948a071bc5 0xc4c0c685a71202 0xb41d186331cba 0x142e28584fa8b7f) (w 0x103420d81350ed1 0x2eec1ba83790a16 0x2c049856f0b36 0x1344441850701fe)) (q (w 0xde46b5413588ca 0x1064444437586e6 0x2c04981350a16 0xdd4441850701fe) (w 0xb41d185bf09a2 0x38f41f0413580f6 0x33e45a443a386f2 0xb42ef858f1952)))) (q (q (q (w 0x4d40ab807b0992 0x14b465445bf8c66 0xc4c71945e58992 0x134435085e50f42) (w 0x16fc0b1863302ae 0x16fe09a807b005a 0x11e419b83551d0d 0xbfc55c8aaf0736)) (q (w 0x13c42ef880b06ea 0x13442df84c90466 0x4d40ab802d00f6 0x1ec26885bf02f6) (w 0xaac09b407b826a 0x178c1e685ce826b 0x1a3414a413789f6 0x202c5b98e7882f7))) (q (q (w 0x2fba1bac02d052b 0xcf4155c6810556 0x1e1a19ec773005a 0x35cc1e945bf90e6) (w 0xa0407087810bbf 0x1e2c3b98c750016 0x1d1a2f2c07b067a 0x29bc49e80e71202)) (q (w 0xb43b987711526 0x29742df461180f6 0x179407081570f02 0xcf43c586110502) (w 0x38603d877318ea 0x39a466f84e115c5 0x2fac5cf880f1962 0x25cc3c3433d8cfe))))) (q (q (q (q (w 0x1ec1408317067a 0xcf607084f7095e 0x35cc19e83d30f15 0x2c14081110f02) (w 0x2b246a3433d80f6 0x18cc0168505140e 0xba4608893e8b7f 0x6b455545e584ea)) (q (w 0x1c444cc85bf0312 0x9d4016893d0bca 0xf4c25d84f68b7f 0x227407387468c23) (w 0x24f415389170356 0x1dac00586108d43 0xcf43b885bf0f16 0x34fc3c0461180f6))) (q (q (w 0x1e2c01687870c22 0x1ec19e87710b7e 0x184412a86ba8c23 0xcf43b885bf0f16) (w 0x142a19ec07b005a 0x16ce20c83790b66 0x16fe30484670a61 0x24c08885b30f01)) (q (w 0x19fc3c387830016 0x13443c584c91692 0xc4c350807b067a 0xb419e84d10f16) (w 0x1ec070894f00f6 0x2dc409a8cd081c3 0x30b43c941358222 0x12bc4b98134867b)))) (q (q (q (w 0xa5209ac07b09ee 0x35cc669802d07a6 0xf4c4444295826a 0x334c09a8d73052a) (w 0x1bc46b686d6852b 0xcda0ccc1990b5e 0x1da413281711552 0x66440582ff07a7)) (q (w 0x35cc14a8413083e 0xb4669874b09f2 0x1f742ef4135826a 0xaac01641998fe6) (w 0xbf448b42959002 0xb4400868d05ba 0x1ec08884f7095e 0x25cc43a42ab826a))) (q (q (w 0x44409a82ab0827 0x4c0cd413580f6 0xafc270861d0337 0x19d473f85cb03de) (w 0x372c50382ed15c6 0x340c40782cb0a0a 0x44433f8beb173e 0xaae31980e100f6)) (q (w 0x24c44688a90271 0x4d409cc4f709f2 0x25cc3f742bf81c2 0x13dc25782bf0556) (w 0x60c51542bf826a 0x4e407046119366 0x4e609a82bf0332 0x13dc25782ab0825)))))) (q (q (q (q (q (w 0x1ec0888139026a 0x26cc0608d8a8333 0x13e46698d75021e 0x66443c8e891ae6) (w 0x4d409c88710fd2 0x4d603d811101c2 0x399a09ccb7116fd 0x11b46f380230f2e)) (q (w 0x3340ccc109021e 0x37041d585cf0d96 0x19e4155c4cb099e 0x132c26784fb026e) (w 0x6663678198857f 0x66406880c10765 0x132c57382be8333 0x200a15fc5bf0332))) (q (q (w 0xd2c29843b39662 0x16b41d982bf068e 0x132404981391432 0xdd4444413981c2) (w 0xaac33c87aa857f 0x20c4441809309f6 0x107c1e9437589a2 0x202c17f82bf06ea)) (q (w 0x3840168b0f0272 0x4e609a84d10992 0x12ec3d3858f0269 0x38409a80930556) (w 0x16fc68285348557 0x1cdc0cc860908ce 0x10540ccc6d70756 0x133c26882ab09f6)))) (q (q (q (w 0xaae07081350996 0x20a215fcadb10f5 0x132415f82ab15b6 0xe8c28542ab826a) (w 0x132c26784d106f2 0x220c03d81110126 0x105409a84d11062 0xaac44188310332)) (q (w 0x4d426584cf09a2 0x24c09a85b301c2 0x160c2c28d3c8333 0x18cc54d41998332) (w 0xd2c41883130a62 0x11cc6e542ab868e 0x90c3858d67059e 0x232c2578679048e))) (q (q (w 0x132c26784fb026e 0x19fc2d687ef0832 0xc4c5a486330cf6 0xaac0cc87f30fd6) (w 0x132407080930272 0xa2209cc13509a2 0x91c12181999bba 0x179c16a80cd0cf2)) (q (w 0x16b443a8419026e 0x18cc14a867b0cfe 0x207443c83131692 0x132c09c88710fd2) (w 0x4d426484d1099e 0x38403d80930222 0x2e7a09bc8dd026b 0xdcc29b41398bca))))) (q (q (q (w 0x4d40bd8084852b 0x63c3284085805a 0x5fc43584ff10fa 0xb945ac8b670e22) (w 0x13dc2578085100e 0x2164b98135005a 0xb2c6e582ed018d 0x6ac388872a818f)) (q (w 0x17d42fb897903aa 0x194402e86910b22 0x62443e810f0c9e 0x266405e80e702fe) (w 0x187c49e80c71222 0x13dc257818f862e 0x3840168137010a 0x39c75f4085826a))) (q (q (w 0x2cc449e83e70626 0x240c073873a8557 0xaac405893d07ce 0x256c48042ab8992) (w 0x39c0c483b506eb 0x13144888999164a 0x24f40c780c70986 0x21426882ab026e)) (w 0x21609a80e1005a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(3,14563614787),(4,9371941332795219214361),(5,548888),(6,1805979735667294212),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,80273342496796),(15,2213753419977885687813),(20,66527433515093),(22,959359087727616087),(28,7674732831760427630725),(40,118761685328007),(61,7859002092670690271319),(66,64379764474975833870229536),(71,756666866315526209),(72,92919940604008),(73,712789),(78,7674566190327542120583),(80,77380661285667906863824976),(89,140754200354985),(92,14161494171),(99,6973684504310007210009),(103,141303418781816),(112,7858857968136295735320),(121,140204444451004),(125,8892393620597372362921),(136,127005673848919),(137,15089945617330784911409),(148,959369536913703059),(153,9372026980363983503529),(154,64381941267338275018432544),(156,1148550410896056489),(172,77378373330923422300184584),(178,35735805788177),(187,2576128492272010149849648022659097),(188,161631296610310),(189,132504104640681),(190,213861857525859),(194,1315079681447600132),(195,1315106069726666756),(204,17614096554156082120646062487361650708),(205,981900731069595794),(206,5192915898680580440907745521377446),(208,1085494518957523113),(209,161635054706694),(211,140750441750681),(218,684626314707345432),(226,8892407130847169839230),(236,122106193763037305243082784),(237,17114710209),(239,140204444623079),(240,32038895677780574146494492),(243,468429892288667684),(245,119989023840511190087385094),(246,122060220833945),(247,12483674284),(254,140750441922720),(276,38387564029693198449557518),(277,14228455511),(278,105015844151468),(280,1482927),(281,14899601568),(283,106115691421839),(285,131957436235919),(298,572019281996005463),(300,21103644628500254728848133185784250396),(304,106115355779217),(313,14351972260597132320786),(315,17181450385),(316,1153042463034032300),(322,741811659812578283924042834254078155781995517342023680006),(326,4169432579004164341805),(329,756666866315542593),(330,896276805966422054),(332,8412201745202163761237),(345,495453140528185407),(347,132504104542361),(351,140202631626859),(354,124258908332187),(355,311992929939422362203222278210),(356,864744461010903104),(359,14905446628856040898589),(366,1153054010523525294),(369,125355600846953),(377,1000293939048493144324409008157),(379,15089819494548301324294),(380,12953575596),(381,140200686117036),(386,42207877511263383743944303093233164433),(389,17114325164),(390,127005673390167),(392,1153061707843117231),(399,132506654916777),(401,860223266982592544),(404,436895897461628957),(406,508960090515578909),(407,6124886547604452458596),(409,436884902009765913),(414,140198470483996),(417,80273342496835),(418,1010193228048634083570570797104),(422,108311694327940),(423,109411205955716),(424,116008275722372),(425,124804368744580),(432,3837377684775725842509),(433,490925348289396781),(434,11953940565911115702276),(439,116561924366468),(440,125358017388676),(442,11544109191),(445,980486898419940586668159139869),(449,12027736550504854511622),(453,117661570228358),(454,126457663250566),(457,1010193228122421062063626649629),(466,131948576833616),(467,508963938873499696),(468,8560329674633686073476),(469,15053020595190753755202),(471,112709740839044),(474,113809252466820),(476,76775645027646455489609894),(477,120406322233476),(478,67294216025402851394508345812082434068),(479,2576121063724932449364843182899244),(482,1130536013192274116),(496,38217860739756093822885803305158148162),(499,12148088980),(501,468430992672694351),(502,594283460661206683534526627986),(504,42540367064276654969759064382922825760),(506,136903493427353),(507,10810269458237556883522),(517,1085494518219399313),(520,972895730300952708),(528,9445818459158333653161),(539,13503584177088541343790),(551,17614238568165740544017971682778382365),(552,454910297111961625),(572,1859774),(588,92369177976853),(589,77077913376037152032825376),(595,97926828761958442332684358),(596,8191327264457878454404),(602,279805883901555219397194653716),(606,17114243241),(607,3910998008641085620268),(619,10884056434532395089986),(620,454899300049502253),(621,4169256928723025002513),(629,1017933926738911410),(640,15503704236),(642,15436906723),(653,77379849669519891477758165),(654,16845881510),(684,9372026980363983642793),(703,103915996053532),(708,810699615677980724),(709,1315106070867517444),(710,8707854098071546609758),(715,1639371844329504812),(716,1639370194458083372),(725,1080994217999302828),(734,906210496653181138927253831743),(735,4058752127208572772435),(736,56631627538470),(739,140203907670185),(742,436899197472735261),(743,262471399174598936929398964252),(745,9445818459156521648305),(746,468429890140741637),(747,1080995317645164718),(748,1144046262788145326),(749,1144045712428351662),(751,314468205850262750213828001824),(752,4021795576570601553969),(757,1080995317645164711),(759,140203907358910),(776,31435797993665150559920133),(784,279807395833728110513388732462),(792,8855396506223854534768),(797,140204578291884),(820,1157565308678758569),(828,508960089374457885),(833,959350843269759072),(841,1751936540138848260),(842,508960090381066265),(843,1769950938648330244),(844,1787965337157812228),(845,414377898519330836),(846,1751958533056086060),(847,1823994134176776196),(849,1842008532686258180),(850,117110136324243),(852,869299193499730080),(856,4169432591651232735311),(858,3252503),(860,140753327587507),(863,3350811),(865,3252517),(867,3350821),(869,3252519),(871,3350823),(872,1769972931565568044),(873,14352044320389790793794),(874,1783483730447679532),(875,14499618272979467206722),(876,1819512527466643500),(877,1842030525603495980),(882,3350833),(883,14794766178158820032578),(885,1153061709051470037),(886,10773348928149528936452),(890,3350847),(891,14905446626656480772125),(893,3252549),(894,3318085),(896,3187015),(898,3252551),(899,3318087),(901,14942340130748496445506),(902,2150158273189152981948456065581074),(903,14610298737421724516418),(904,125906699329705),(905,1153054010456604885),(907,8560329705971915210887),(908,981901280825409620),(909,17114800344),(911,122603130593312),(912,4169459613798484156433),(913,1044961022799356073),(914,121502545084448),(915,80273342496875),(916,92368775725188),(917,1026900988382969956),(918,954843394345042004),(920,864771401797632064),(925,1143994578694602878),(926,1080944183911415920),(929,963850593599782998),(930,1035908187637710950),(931,684627416702812184),(932,80273342496864),(933,17046528094),(938,815235655193903188),(939,657604719426961424),(945,8892375605650314879142),(950,140203102052543),(955,810728206269186100),(962,34156213156227836361039905),(966,544992186539229222),(978,436899746557763616),(982,544996034964398118),(983,544992186538844167),(984,140204444410069),(985,2150098844208105591415719610859524),(986,1153040266158547149),(987,15053034108739421585474),(988,633902075796053850299794063534),(989,8707908163813708038348),(990,572019281996062790),(994,1117012568181407864),(1001,8449424029661579591814),(1007,8194355953691415560143200380420102),(1014,292763115253374996),(1019,9445818460806795862192),(1026,53332488495121),(1031,140754602918061),(1033,9445858997602831007948),(1035,17114218668),(1036,1040453574210543748),(1037,292763116058705949),(1039,959359089875525766),(1041,454899300049461268),(1042,77380144830940817581940904),(1047,1116972980930379896),(1049,8855473082259450224692),(1055,1148554259388268664),(1063,9445881516148374618281),(1070,1121528812661973145),(1076,17114341554),(1081,572019282063188062),(1088,1044962122311188615),(1090,16845365342),(1095,17614319630947836689455665590504161286),(1096,1556661),(1097,756660269245702226),(1098,69825297276990),(1099,382838957635182617),(1100,247607957346947703477347958790),(1101,1071984270166614182),(1102,99517480640660),(1103,127558852591785),(1104,17593863946257),(1105,51682885394454),(1106,140754603049180),(1107,1116958684795871317),(1109,14631198875),(1110,140204444582108),(1111,1067452075250319412),(1112,141303955062848),(1113,118760209064072),(1114,495453140528439366),(1115,7969804171897219842100),(1116,140202498072764),(1117,141295700869184),(1118,572010484829118496),(1120,544758907138607917323722088456),(1121,954816452954169377),(1122,81920394960978),(1124,1728702),(1125,4464621033075656753200),(1126,972861641279144000),(1127,2089126),(1128,12953469100),(1129,2089138),(1130,1085495068914892996),(1132,29139474219027),(1133,140754603049148),(1134,2089141),(1135,4686026999605779816518),(1136,1035953266741813344),(1137,689132662241525788),(1138,126459139006569),(1142,1153054011127726268),(1143,9371635122109512581172),(1144,262470492037476332793191841836),(1146,11946762375),(1147,1458239),(1148,1153061705292841113),(1149,21103644618587364169443817899631476742),(1150,990910679707459732),(1152,12752068743),(1153,12953395335),(1154,1556627),(1155,891805644482478215),(1156,141295700762688),(1157,1153042463503818926),(1158,140202229817554),(1159,572019281996005438),(1160,12617949332),(1161,105015844151461),(1162,1071984270166769833),(1163,12752117929),(1164,17114800360),(1165,1581234),(1166,118761685827763),(1167,69825498669118),(1168,1728678),(1169,999920078253867162),(1170,46733808001044),(1171,1144045712428294318),(1172,1143983578947231797),(1173,1044962118485704840),(1174,9482747982699304042580),(1175,1121523314164293729),(1176,45633759518740),(1177,1000293939306801620495058288684),(1178,108308875313222),(1179,436900846270685213),(1180,140754603065566),(1181,32039670540121858879045636),(1182,117110136447109),(1183,12685058222),(1184,959382182505381981),(1185,8560320698775009263749),(1186,140203706269886),(1187,508967238281003105),(1188,572010484829143110),(1189,55531511914578),(1190,8560081976655388745861),(1192,5608247094306171781144),(1193,1085493419445657764),(1194,83569393803297),(1195,508962288934977606),(1196,3984965149814021595204),(1197,1564844),(1198,1482900),(1199,137454121795771),(1200,2150185501824687082370019671310342),(1201,1044961022798831685),(1202,9224371956933029675195),(1203,6124611795586354716692),(1204,122602459422802),(1205,124259512500402),(1206,436895898602479645),(1207,140204511707358),(1208,1067415241073754160),(1209,62128917299232),(1210,83568588398613),(1211,1026926273861558336),(1212,544994935452770340),(1213,62128917282848),(1214,508960090381361177),(1215,122106193731489567527501856),(1216,1153058409375523029),(1218,141298519375936),(1219,55531511914516),(1220,98966247743509),(1222,1026919676791791668),(1224,8892402627796626964589),(1225,4686022469615054348320),(1226,76773025234156882953797758),(1227,122106193763037305243140128),(1228,12617949348),(1229,1017928977325973682),(1230,1040433780048076967),(1231,105011884277870),(1232,810701262730567705),(1233,4169428084752600719385),(1234,125906699329709),(1235,131952670416977),(1236,53332488224785),(1237,9371981942711529709673),(1238,4538191810746502094868),(1239,71335183677927803335647252),(1240,508963939007643716),(1243,436899746758762521),(1244,1153054010053214304),(1245,1143983581094977621),(1246,75318694191124),(1247,436895897662758932),(1248,140203907358909),(1249,92365487054933),(1250,508960090515578905),(1251,454914145603788825),(1252,436895897662758937),(1253,508960089911328797),(1254,2150185501824687050840972848168966),(1255,124809201172684),(1256,382835108740366361),(1257,16712081639),(1259,1148554800687349792),(1260,105559626096665),(1261,92368640614409),(1262,1044961022799356068),(1263,69825297104947),(1264,436895898602676292),(1265,436895898602283028),(1266,436900846605959197),(1267,436900847075696665),(1268,140203907719399),(1269,2088999),(1270,869299194305052817),(1272,436900845532217353),(1273,57180980633668),(1274,140754603065534),(1275,141303955652672),(1276,136904768676053),(1277,756688306791784477),(1278,508942496047505425),(1281,122058744004750),(1282,1144031964371361887),(1283,137454121820307),(1284,126458334470291),(1285,136904768659609),(1286,508960089911599133),(1287,1153061708984057976),(1289,136904768675993),(1290,76774759259628858072088592),(1291,122060287959253),(1293,121510330745000),(1294,810701263603138593),(1295,292763115857379348),(1296,1144002826306830352),(1297,125358352932996),(1298,136905372663977),(1299,1153058409375506585),(1300,52780920709173),(1303,972895731307806868),(1305,495453140528291910),(1306,4058752127208035762198),(1307,53332622442513),(1308,77380440019369594870628416),(1309,140202900865211),(1310,7674633757517434462344),(1311,572024230469492830),(1312,8560320698774942154901),(1313,118761685827731),(1314,136904701386921),(1315,495453140528439334),(1316,633900564601849804621044162728),(1317,13356122247),(1318,1144046262788087982),(1319,314470321470415540720478142508),(1320,468430992404308006),(1321,1071984270167023791),(1322,126457998540934),(1323,972869339471618183),(1324,132506654679127),(1325,1035933475532513344),(1326,16174817440),(1327,52780920479769),(1328,69823804758733514997424190),(1329,1071983720075149383),(1330,8597223188624259563698),(1331,97863447912535),(1332,118757994471557),(1333,136904701681880),(1336,56631157776406),(1337,67103316034376717568852006),(1338,140200686010534),(1340,1153058959735431356),(1341,8855473099851636269140),(1342,56630687973398),(1343,12953575613),(1344,968391031027835033),(1346,508963937061052424),(1347,1080990369707925609),(1348,130303671771268),(1349,1130536013192290476),(1350,15503605895),(1351,1031423832416747653),(1352,891803995416363143),(1354,8117540287059636330629),(1355,69825297096763),(1356,4686017992406793510960),(1358,35737148104736),(1359,122057334718606),(1360,17114243244),(1361,32946918338680239438708780),(1362,468430992874070054),(1363,120958896529517),(1366,140754200338601),(1367,12953559214),(1368,1144039658134380649),(1369,572013784035156050),(1370,1071984270167023814),(1371,7969952822021810364549),(1372,1581222),(1373,9445881516150320775340),(1375,959372835650085017),(1376,140750441906321),(1377,1026937271394050132),(1378,8560329707623531487365),(1379,18777495616066587974885953512409325572),(1382,1026919679208005684),(1383,69826370871355),(1384,1148550411634647209),(1385,1085497268072390820),(1387,66498779337617297465982984),(1388,508963939007627272),(1389,17114734814),(1390,17614380564839099597163430624469655572),(1391,382843355748802580),(1392,140754200223957),(1393,140754602934462),(1396,4685972948162437439538),(1397,129757137567923),(1398,4169459613798752714829),(1399,138003206561990),(1401,4685972947612547407904),(1402,140204444541157),(1403,968371786755506323),(1404,3173137230899041058820),(1405,9445881515601101832366),(1406,1581237),(1407,15503605929),(1408,53332421550148),(1409,572010485097168925),(1410,572010485097603104),(1411,4501460462632102674469),(1412,77078171589914098054824056),(1413,140754602811585),(1416,17114521793),(1418,7969961829219655696446),(1419,1153061709118283964),(1420,1117015317564457080),(1421,572019282063188035),(1422,1026939476591943827),(1423,981897982156210240),(1424,34155991781788153232621605),(1425,172882219891452808143690563322378241556524),(1426,1144034165945630846),(1427,15503728809),(1430,508960089911697440),(1431,62129588469840),(1432,17114579137),(1433,4685981960860727042145),(1434,118761685901510),(1435,69827176046639),(1436,1153058958325751982),(1437,69825296998447),(1438,77380144817411868233998356),(1439,81915763957768),(1440,33853944744784538091667500),(1441,468429892288651341),(1443,140203907727582),(1444,17181958366),(1445,58830852235300),(1446,140203907596478),(1448,11252991316006586122306),(1449,1004420927289540672),(1450,468430992672219143),(1451,468430992873758767),(1453,468430992672809039),(1454,12953493652),(1455,17181958359),(1457,486445941273698372),(1458,120411020501188),(1459,12953493668),(1461,17614157431096058850378155918396276740),(1462,8523702366),(1463,69825297129531),(1465,141295700803648),(1466,140200283308198),(1467,140754603081897),(1468,140752387555356),(1469,990910129817288852),(1470,32989308690452),(1472,136904701558953),(1473,108312969494662),(1474,468427692124020744),(1475,68916630846242718391238756),(1476,227806962269875428960164167684),(1478,990910129816895557),(1479,141303418191936),(1480,118761685827679),(1481,123314344747336099095494722),(1482,118761684983879),(1483,69826370846779),(1484,5719867316400044381368080398434316),(1485,1153061708514164909),(1486,981897982156251301),(1487,140203907580092),(1488,756658069417115701),(1489,1085495069049110703),(1491,981902380337037398),(1492,140754602918079),(1493,140203907539125),(1494,122060220833990),(1495,21103644601263457654040081686669410348),(1496,1148550411030372524),(1497,468429891281420293),(1498,9445818439365111021713),(1499,67103352950386161726840870),(1500,8412688192243149996164),(1501,132506655047849),(1502,1892524),(1503,53332488609824),(1504,60480052568151),(1505,108308875231240),(1506,65289853518002668291276808),(1507,15503728812),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1511,1121517267924459668),(1512,140204444582076),(1513,121502545199136),(1514,131955422757063),(1515,122060220809287),(1516,959366236432547868),(1517,959376134184804486),(1518,972895731106570438),(1519,1035926878462746676),(1520,140204444541135),(1521,65289927305006450450497568),(1522,77380661420845722727334094),(1523,1080962874736451636),(1525,1153061708514369741),(1528,468427692124086289),(1529,468427692862636064),(1530,8191336257911895769230),(1531,31435871794158843363450912),(1532,544997684701659216),(1533,130307430326404),(1534,71335183677961894706446504),(1535,10847153946333888954374),(1536,3837386691975785865248),(1537,468430991464718404),(1538,52780115107861),(1539,109408386940996),(1540,364829505115856916),(1542,1324114920060862503),(1543,7674638256168252850309),(1545,88255422209552704338296836),(1546,131407277514886),(1547,140754200223897),(1548,10847153946334090280966),(1549,77380144848951916751347888),(1550,53332622385169),(1551,436900846606229533),(1552,508960090515578897),(1554,468429892288561160),(1555,92364681420821),(1556,140204444418241),(1557,1080989266169765993),(1558,17114341536),(1559,131404995559591),(1560,140203706032318),(1561,16711876801),(1562,16712081624),(1563,118757524570145),(1564,8486475169637500248198),(1565,1035946675981140102),(1566,1035946675980624006),(1567,118757524643976),(1568,118757524643975),(1569,62129319985231),(1570,126455112474729),(1571,88520953921552),(1572,1126025815689494701),(1573,3837386689776091447359),(1574,8892375604550803300525),(1575,131952670613609),(1576,140754200436967),(1577,9187550532977523703905),(1578,140754602786912),(1579,77380439893257809314979893),(1580,140754200436965),(1581,140754200207513),(1582,56631157776469),(1583,1121526065091354820),(1584,118761685950662),(1585,16712081637),(1586,508966138500882480),(1587,136903627808961),(1588,33853944744784538091667493),(1589,9445881489759894208685),(1591,468430991934488584),(1592,468429893161099300),(1595,55531042127892),(1596,508966138433806372),(1597,436899747497435168),(1598,52232909922324),(1599,1126026915805282482),(1600,990910679573217413),(1601,436878302859436054),(1603,9445813950604594905152),(1604,810701265482457140),(1605,5704802357),(1606,66528037576771),(1607,127008962560169),(1609,140202699489448),(1610,70126147164368727669645445),(1611,131398552559703),(1612,69825498636355),(1613,140202162692249),(1614,1035911484024823841),(1615,292763116192899092),(1616,382841706011574301),(1617,75323526398020),(1618,574473397570472581673432449156),(1619,136904567357609),(1620,9408965509455546138784),(1621,468430991934488644),(1624,1153061708514320573),(1625,292768064196575261),(1626,436884902144081949),(1627,17593863929873),(1628,572024230469156911),(1629,118761685926095),(1630,136904097587413),(1631,32946918338680238968946732),(1632,92919001415825),(1633,77380144817425070427848873),(1634,972894631594926228),(1635,544996034964373574),(1636,436884902009765905),(1637,118760477499525),(1638,999917878962151559),(1639,119859250946183),(1642,132504104411281),(1643,999917328870793351),(1644,1360019),(1645,869298093988085913),(1647,981897982155882520),(1648,77380144857966262831538351),(1649,1040457421158686884),(1651,14227628085),(1652,9445723863223180361894),(1653,508967238012248081),(1654,122060489294039),(1655,1482918),(1656,140754200436905),(1657,16712081577),(1658,77380144848956864620781744),(1659,131956831363177),(1661,1085482423053713424),(1662,990910129817165977),(1663,14698610903),(1664,87971198992405),(1665,140203907653852),(1667,104457631604756),(1668,1153058958325833902),(1669,32039855016569794759639046),(1670,8560068465856640852101),(1671,125906229338245),(1672,121510263562405),(1673,292749920375586836),(1674,1433769),(1675,77078245444430635421286422),(1676,137997232906327),(1677,972895727750684807),(1679,16174817433),(1680,436895898468458528),(1681,9223881000793783410705),(1682,75566682310035130728202418),(1684,1409193),(1685,9408911456363406213310),(1686,130618134431408136),(1688,1076422440597127248),(1689,47833453633555),(1690,56630687506451),(1691,8560081978854747611269),(1692,1031444175731146949),(1693,128106796458149),(1694,495453140528414807),(1696,109413353537668),(1697,121510330744928),(1699,140202900865202),(1700,92365486825505),(1701,54432000286740),(1703,423386199231766547),(1704,1044928033289609351),(1705,116560313360519),(1706,62129185644621),(1707,140202431144134),(1708,3837386691973973835783),(1709,436899746758762513),(1710,131956697145449),(1711,131951059804241),(1712,140204444598494),(1713,53332421533776),(1714,508963937866604583),(1715,2292184663457042605729569818902594),(1716,999917878961578119),(1718,69826371084375),(1719,544991085618315332),(1720,1022438075987951764),(1721,53332622811168),(1723,977398225181523992),(1724,1044931881915850887),(1725,9372026980363983536297),(1726,147019596890410258641206522568857549652012),(1727,1121515609998917656),(1728,9187559531922454118424),(1730,2150165702038314504837535380291612),(1731,262463237744553761983627837444),(1732,2435177404754204606468),(1734,136904701575337),(1735,130857454854310),(1736,130857387729065),(1737,75566055071195379098886291),(1738,5152328797761643523430703074508974),(1739,1143983578141630485),(1741,19949194683203772953444356),(1742,3910970977696532979718),(1743,508967238012510256),(1744,119860593524832),(1745,262470492037476332790507159556),(1747,122060287959187),(1748,1153051261207675068),(1749,1044931881915957381),(1750,140753327849651),(1751,140204511576175),(1752,116551789518869),(1755,105565801316527),(1756,92365486563353),(1757,787363113913812902760973451300),(1758,8560329705974398263431),(1759,1148543264204030016),(1760,119687567288493311217205314),(1762,12752093353),(1763,1148555359906676908),(1764,468425493705179204),(1765,436884902144081945),(1766,141295700672576),(1767,14462715784781162397702),(1768,572010484292018208),(1769,18777495598732707710884520403124232236),(1772,103908211408944),(1773,1040453574143393927),(1775,14905541226988472623148),(1776,38387564232378275183771710),(1778,270245117116522521),(1779,15089828501747556081668),(1780,71335183677961894102401192),(1781,572019281593294880),(1782,1085497268072390852),(1783,7231934386406568001588),(1785,121510330744860),(1786,106113677393944),(1787,2271793298505211346584496205070345),(1788,981897982156111924),(1789,468418896635412488),(1790,1328598175166021636),(1791,122060287959206),(1792,752161617890566214),(1793,257522661627091300586346299396),(1795,436884902143983641),(1796,15089914069593136472110),(1797,572013783833829438),(1798,140754267504701),(1799,116004651442196),(1801,972895731106242695),(1802,126457663250599),(1803,995412629463138356),(1804,572019281996062807),(1805,292766964684947476),(1806,855744409320087622),(1807,495453140528382039),(1808,126457663250575),(1809,896286152419237989),(1810,454910295635566612),(1811,572024229798355023),(1812,69825901322327),(1813,25994340330651076257693700),(1814,4021845109568224796722),(1815,468427692728123400),(1816,468430992672546863),(1817,15503704233),(1818,3837377684776531107872),(1819,9150666052578913362087),(1820,508967238012370989),(1821,292763114984939540),(1823,1000293939306819641490637570097),(1824,995357646565941273),(1825,67103315894799764206452839),(1828,1035947774888738918),(1829,554003234286264358),(1830,4685981958661636603942),(1831,141303418437728),(1832,53332622712849),(1833,14161526950),(1834,140200685936800),(1835,1085493419445690537),(1836,1085493417432424617),(1838,17114169513),(1839,574468258824014910867908100249),(1840,119860593524904),(1842,1153061708514443436),(1843,10847153946333888954391),(1844,864796144500637868),(1845,14905446628856040955950),(1847,1031417234541715601),(1848,122105677222655503794348064),(1849,468430992873914404),(1850,132503634845865),(1851,756658069416976437),(1853,1035907085978312785),(1854,1130531065188163753),(1855,140754602811582),(1856,88255274473445787856699396),(1857,119860593524764),(1858,102266461036689),(1860,4685981954812271927321),(1861,9482743412571371135040),(1862,1409190),(1863,15503630505),(1864,105015508582569),(1865,2576128482901765028581510140182532),(1866,140754603008175),(1867,140754602991785),(1868,1085495069048668326),(1869,270245116042616837),(1870,468429893093924934),(1871,32038895686789422668619804),(1872,999912929481719953),(1873,1085497815277732009),(1874,1153058409173909556),(1875,1031448573777649828),(1876,1148545463832322223),(1877,468427692258238472),(1879,1153058956178202789),(1880,756658070021120065),(1881,11946786982),(1882,1085493419445756073),(1883,508963937866588197),(1884,71335183677959147806695588),(1885,77380144817421221667086432),(1888,131956831748201),(1890,132504104706225),(1891,2150185501522197341522483785031686),(1892,2150185506962621806724994409226246),(1894,53331481591837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510461 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d7407389030e89 0x4d4042893d1002 0x4d40168e8f005a 0x63e7478874826f) (w 0x3a3c3d0817710f1 0x12bc0c781390e96 0x3464327413989ee 0x1a4474780c710f2)) (q (w 0x12bc09c85dd097a 0x187c09b831709ee 0xb409a808501c2 0x12f47478878818f) (w 0x4d401680c709a2 0x3a3c40e40c7810a 0xb409a8085018e 0x31e0ab833c810b))) (q (q (w 0x384042815d02d2 0x55c52e87a6826b 0x2140ae81690f26 0x21cc3d5413781c2) (w 0x2140ae8135026e 0x31c3d5413581c2 0x4d464e40c789a2 0x5a403d8111018e)) (q (w 0x1ee070808502ba 0x24444ec890317b1 0x5a40ae807b0afe 0x1ee01680e1010a) (w 0x2222042c1110f01 0x15743ff40c78abe 0x166c1f88d0281c3 0x33dc03d41358c66)))) (q (q (q (w 0x4e66ae807a826f 0x1e820bbc8e500f5 0x15743cf418f8aae 0xcf62af87a68557) (w 0xff466184c50851 0x1a3407d8cd50bf2 0x296c1d1c59b04ce 0x1ec2a5802d02ee)) (q (w 0x5c1a985228767 0xff400c8d390026 0x3ec2fc87130f6a 0x296c2cd82670d1a) (w 0x5dc2a5861f0922 0x1ec01684650766 0x259a1d9c02d14b2 0x2e1c44e43d3819a))) (q (q (w 0xfc649e81a50356 0x21e2209c67f1d2d 0xc1473d44298aae 0xc9c11f84f9081a) (w 0x58c26887e905aa 0xc16214854b0aae 0x1ea12cc4d104b1 0x104c2cd8305031e)) (q (w 0x1ec01683b302ee 0x104e0b18e82860b 0x126c5f587131962 0x11b62cd867f11b6) (w 0x17ec0f985ad1b75 0x8fc59d8ddf0dea 0xc841d5870b081a 0x22f427c8d73064e))))) (q (q (q (q (w 0x32640b182d50b9a 0x962239c4d116da 0x9662688b6d1932 0x5a425ec5570f01) (w 0x11b4214847304b2 0x11945ef83050922 0x1ec2a5861f0126 0x9660bb859b0766)) (q (w 0x24fc73a81a5039d 0x9640c8871105c2 0x1ec2a5802d02ee 0x5de01684651776) (w 0x1b0434988210d39 0x9bc13880f9030e 0x42450f828f043e 0x33419383210512))) (q (q (w 0x3a6c087425985aa 0xb540668259060b 0x4de0bb813684b3 0x156209cc1770271) (w 0x1c8c1c589010616 0x364464785030806 0x152c0bb81370272 0xb6232802d00f6)) (q (w 0x379c37f407b8f96 0x4e6477878a826f 0xb43fe8b8f034d 0xcc42d588da82ef) (w 0x3954262819d04b6 0x37344318c870c66 0x15d42e08e19033e 0x215c3fe807b0c3e)))) (q (q (q (w 0x2afc0bb802d10be 0x1ec01687fd0efa 0x3674030815882ef 0x33456e82d105b2) (w 0x1704112885b102a 0x5ec3f284ff1a7a 0x238442b87fd0f3a 0xb45c7817700f6)) (q (w 0x321c5858d4282b3 0x1ef40bbcdcd10c6 0xb442b885f06f2 0x2f0432e8a70833b) (w 0x1b2413886968767 0x38c432d81790c1e 0x5660ac819c88db 0x5660ac802d0ff9))) (q (q (w 0x3a342d18dad0549 0x33ea0cec5c1033e 0x97c19085fd02be 0xa9c74682ed0b46) (w 0x2f042e085ad033e 0x6746a1879d05aa 0x67c746415f805a 0x3b444e81e30b82)) (q (w 0x215c016815f0fca 0xf1c5a0415f805a 0x4920cecb630736 0xc8415d80050262) (w 0x1afc137828902f2 0xeac52786cd1cd6 0x195c0ce83590e16 0xbb40f88e0b09aa)))))) (q (q (q (q (q (w 0x16e40cf82a71d1a 0xde45e085c1044a 0x57c72785dd10b6 0xf9a092c02d10ae) (w 0xb409287e501da 0x2ddc70c8862824b 0x2c3be812510be 0x238442b807b02b2)) (q (w 0x27ac2e04131805a 0x4c4348802d10ae 0x1df409283170c3e 0x564005802d11c2) (w 0x399c1d9412580f6 0x2652098c4ff06f2 0x91c54c415f81ca 0x35b41c08d9d0c42))) (q (q (w 0x16bc3de86b1148e 0x26e215dc2f105de 0x1a5a1e3c02d1c9e 0x1ebc36488c100ca) (w 0x2f041d981310cba 0x187c23284911a6a 0x3b1a1f3c81501fe 0x22d432f83810c0e)) (q (w 0x11ce17882ef148e 0x11d423787af1d91 0x344411450b8a5e 0x16fc1c0846d1b3a) (w 0x13fc32e8a47116a 0x2272297c2f105de 0x24043a4891701ce 0x3344e6457f927a)))) (q (q (q (w 0x14d41c083e70012 0x1f9429784730a16 0xbb417782f10afe 0x195427f885b102a) (w 0x7c44ad43e7805a 0x186c1aa82a9033a 0x2b720cec45d08c6 0x67c0ce80bd1452)) (q (w 0x17042dd85b909aa 0x12441bc8bc11c16 0x205407f861f08ca 0x56c659419d90b6) (w 0xb42ee819c88c7 0xc3c748419d87ce 0x67226ac57f0923 0x13543f284630012))) (q (q (w 0x215c1e3865507ce 0x13647494009805a 0x67623888a3086a 0x14544bc83cb0509) (w 0x39ac3ef81810202 0x11ac34f860f1bbe 0x14d41c0819d01ee 0x2db423986590a16)) (q (w 0x67617882ef09fe 0x430880d111f5 0x1ebc6fe419d833a 0x4c669a83b30262) (w 0x4c4142c0651765 0x2403d413186f2 0x264728159024a 0xece21a80f71a2d))))) (q (q (q (q (w 0x291c45a83811b11 0xae415a860e878f 0x1bcc38782f50866 0x11d2006c00d0d32) (w 0x3215cc0f90702 0x13841d98da10782 0x216c40a866709d2 0x353a006c86305da)) (q (w 0x36bc1e342f5886a 0x38c44318815001a 0x344447400d89fe 0xbd400683b38c22) (w 0x13fc71886b10572 0xef2006c81510b6 0xf1a17ac2710182 0x5e436682f50766))) (q (q (w 0x38c452388b50702 0x132400642f589fe 0xbd42d689f50cf6 0x218c319885b102a) (w 0x6ac3a4400d85da 0x9d449e8a070542 0x18cc176800d0fca 0x380a006c02d10c6)) (q (w 0x1e72150c3791a6a 0x1f9217ac02d08c6 0x3417a83b389aa 0x141403d802d10be) (w 0x245438159024a 0x340168856801b 0x21ec297819c801b 0x119c236419d89fe)))) (q (q (q (w 0x2d2c5b683810306 0x16bc15d87bd148e 0x20a20c1c4ff033a 0x118c3d3419d9636) (w 0x60e70c819d0306 0x1cf2098c19d0261 0x2664073818906ea 0x56c19082cb1222)) (q (w 0x38643f7893d0f4e 0x962098c1830262 0x4c43cf818382b6 0x4940048a87001a) (w 0xa9a12cc07b02b2 0x9643f383f10922 0x24543800d0262 0x2603d8159024a))) (q (q (w 0x281c294836d0e91 0x397423c818d0b4e 0x218c18989010c66 0x3603d8009005a) (w 0x2ae2092c56f0745 0x16bc098c537033e 0xb41bc812510be 0x1ec01687fd0efa)) (q (w 0x4a2092c00d0012 0x148c0f78b8304f6 0x245c34189530e46 0x166c2b7890108f2) (w 0xd5465181d68253 0x256c73a8e59031a 0xde42b781290612 0x67c7374129805a))))))) (q (q (q (q (q (q (w 0x16bc67585370eba 0x1df41bc812910be 0x34004807b005a 0x3aea006c557024a) (w 0x2e3c13380fb19ea 0x4963fe856f0b36 0x4a601681770ff9 0x4a42d783790261)) (q (w 0xb4092885f0ffa 0x141c0c1879c824b 0xb41d98125005a 0xd8c54c41258aae) (w 0x32094c24705a6 0x2603d8009024a 0x36004802d10b1 0x32092c26513d9))) (q (q (w 0x1ea006c02d061a 0x36006802d09aa 0x14a2016c64917f9 0x187203dc19706da) (w 0x1a3440441318c8a 0x95440341598d12 0x60e00687d682ef 0x21dc4438e8b04a9)) (q (w 0x200212cc1591176 0x1a2c0bbc4d102ee 0x56445d82591162 0x3451387d684b3) (w 0x1f5412a87d88577 0x11943e587cf140a 0x1f5c33e868905eb 0x316a15dc00d0576)))) (q (q (q (w 0x15e42bb830d8d12 0x315c3e042bb8576 0x3412c87cb0fae 0x1bac2bb42598f7e) (w 0x1b721b1c1831232 0x177a1bac24d0d3a 0x28143ec855102d2 0x1f3c3e687c30ede)) (q (w 0x9641b187cb08ca 0x3406742598576 0x1f5c33e82f4819f 0x33e12c800d019e) (w 0x33c3e6827514cd 0x1a2462880cf8f9e 0x2f8450d42598306 0x203c74a82788577))) (q (q (w 0x60c08887d90576 0x5ac3a64279819e 0x316c0c142bb82c6 0xa4c3ea427984f2) (w 0x1f2c13c84d104b2 0x3104318811a84f3 0x281449b429382da 0x1e3c3ea841908ca)) (q (w 0x9e412c87cb0cfa 0x27dc0c142598306 0x29243e0427984b2 0x60c13c82590222) (w 0xfd43e04279819e 0x9e612c818304f2 0x28e42b38a270221 0x60c12c82790d12))))) (q (q (q (q (w 0x157c43d40cf819e 0x96456887d084b3 0x21ec20c83a484b3 0x15ac334862484f3) (w 0xd8e342833e85eb 0x216c20c81df0749 0x219c0ef887b0ab6 0x216a0efc88315ea)) (q (w 0x6b41978b2f0832 0x21fc43382590fa2 0x966441887103be 0x1f4442d85c704f1) (w 0x21fa197c8711106 0x96443881df0aba 0x385415341df865e 0x654174899884b3))) (q (q (w 0x17bc2f542e99542 0xc046188b0b054e 0xcbe44188031212 0x152c2a9849b10f5) (w 0x67c1e987a28703 0xcbc0b483810a66 0x16142c182e90fd6 0x233a174c8830a5a)) (q (w 0x219c2a787d10122 0x220c0ef885b05d2 0x24642b882988123 0x20f43e885850b02) (w 0x246214cc8830f62 0x21fc44182990a96 0x2463c1884d0122 0xa6643d855304f1)))) (q (q (q (w 0x139c14c85dd057d 0x122438d42999106 0xafc14c887e857f 0x77c048885b1106) (w 0x6b43e84091909a 0x10145fa41df854e 0x77c70a8299876e 0x186c15384c90906)) (q (w 0x1d2c151827b04fa 0x160c2c3899f0caa 0xbb4264866483bf 0x242174c2a71bfe) (w 0x120a048c84d03be 0x171455a41df870a 0xe061c68482865f 0x331a1d1c42b0905))) (q (q (w 0x11221d2c5850b06 0x33bc6a943b39262 0x136c42043bd8356 0xb5441b816319e6) (w 0x11fc272838c878f 0x29ec523883887cf 0x18a42a585730ae2 0x363441d82a7033e)) (q (w 0xfc417683c687e3 0x5b43ac88b30ff2 0xef43aa87e10f32 0x21121dec11f023a) (w 0x18a21dec3bd0e36 0x1cb413e82a50386 0xef61de807300de 0xf1e1ad855116c5)))))) (q (q (q (q (q (w 0xfc63fc800d0ff5 0x38aa1facbd7073d 0x43c144804500ca 0x118e06684358212) (w 0x194a233c0590551 0x1f8a235c5a305ce 0x1f1a236c7e10126 0x11ce0498471801a)) (q (w 0x11d600680930e59 0x2d8a248c4730f91 0x100c2fe449b86b6 0x136604987c889ab) (w 0x1f1a270c2d9030d 0x24c38c450b89b2 0x5c1c6452f974e 0x16d4332455b87f2))) (q (q (w 0x1554655456789a6 0x43401081088af3 0x47c0a48dfe8aff 0x11dc0e5c2a70396) (w 0x244c0378d5100b6 0xa9c152827b0296 0x72c039892a80b7 0x11dc200838d069e)) (q (w 0x9ec153891304fa 0xb1a02dc05b054a 0x18cc348414b892e 0x7420e5c6530ca2) (w 0x16160c985270066 0xcfc2c3ca7f1581 0x2c522c7c26b0d1a 0x24ea2d9c6130c56)))) (q (q (q (w 0x11342248045004a 0x14d22dfc109021e 0x1ebc08680470092 0x173601487fa8b8f) (w 0x1cd42cc45df87e2 0x105c57645998db6 0x17962b587c6882f 0x290212ac4d104a9)) (q (w 0x179431445ef8076 0x17942448b808bcb 0x8e46c745e58f8e 0x17d60f181b30a02) (w 0x21121dec3bd0f8d 0x24b426484d11692 0x34dc39645f789a2 0xa8c6e2827d04be))) (q (q (w 0x1cb2308c5731202 0xa7c73a8d791b56 0x29214fc27d04f6 0x1d40eb820f02da) (w 0x83e206841b0eb2 0x15cc10785f709f1 0x34a4461825f0f8e 0x246c3fc420f8f8e)) (q (w 0x15cc308829f041e 0xef2107c8370f8e 0x83e07f820f1afe 0x21143e3867d16ed) (w 0x179441d8d7f04aa 0x20dc107884101fe 0xf3c6ca420f877a 0x334689429f875a))))) (q (q (q (q (w 0x24c0068836877b 0x1f8c006846c8bcb 0x184633e8afa8bef 0xdc2318c59b15a5) (w 0x125c23746459a72 0xf246e446498866 0x10e41f381ec8caf 0xfac60143e7890e)) (q (w 0x19662d2852887d7 0x196e319867f14f1 0x54c20284091a55 0x7ae06481ea8813) (w 0x28da334c37d0d31 0xfe41c646a182c2 0x11d623a882e8d57 0xd44358c34f0905))) (q (q (w 0xeec2098da08d67 0x2602209c3af076a 0x1c7c24146b78cfa 0x351a35dc351069e) (w 0x15ac1d446bf84ea 0x1bc626484828dd7 0xed41dd86bb1b41 0x1a7a209c413075e)) (q (w 0x1762061c0c301a6 0x1bce2a28541046a 0x1ca237ac48508bd 0x245c39446ff835a) (w 0x1bfc2a485d905da 0xed432a8353069e 0x2ae458f46ff8bba 0xebc1dd83b50826)))) (q (q (q (w 0x1acc2648e4d033e 0x1c5637f87450aa6 0x204a38cc68b1559 0x18ac3458c67098e) (w 0x17743948719147e 0x1c543e286ff0e8a 0xebc1da8413163e 0xd441a786f10776)) (q (w 0x14040f88b228dff 0xbfc20c87450b6e 0x120c264890f0cca 0xd441a783430e4e) (w 0x368437f8413163e 0x14061dd83af076a 0xd441a7848708fd 0x1aec0ae8e828dff))) (q (q (w 0xebc1dd83b51b42 0x140439686ff0e8e 0x1404588873a8a03 0xeec1da8413163e) (w 0x351c39d4413875e 0x1bac3a2835304aa 0xed42098ba706a2 0x368413a83bb075e)) (q (w 0x1ca41dd83af076a 0x104c0498ba68a03 0x1aee1dd83af076a 0x1bae088856b1415) (w 0x18cc33e896917c9 0x17746d08ab30e76 0x1aec39686eb0e8a 0xed42098ba70a02)))))))) (q (q (q (q (q (q (q (w 0xd8a38ac3bb075e 0x1d5c58f8265060e 0xc1e0ab816702d2 0xc1c538846909f1) (w 0x316c5f287470992 0x95439d86330cfa 0x1d1438a85dd0832 0x140435d872d0dd6)) (q (w 0xebc1da8413174e 0xed41dd8da10776 0x15f2183c729075e 0xd8e2a48541035a) (w 0x104c5d3830708e9 0xc1e1dd83b5075e 0xe1430e84ab0031 0x3740c344698a06))) (q (q (w 0xb3413782870512 0x38c074874281bb 0x328406d892488eb 0x15f606086968a03) (w 0x2fda35dc4ff0b8e 0x117a38ac4ff1c62 0x111a38cccc51a76 0x18415041e783ce)) (q (w 0x5743d542a180ca 0x1fcc0c48d288e47 0xcbe1c2832e8e6b 0x78c10382110f71) (w 0x1cd639a87d88e8b 0x81c3a281c50bf1 0x1a3c62c41c58422 0x1d562ce8522840f)))) (q (q (q (w 0x57e08f815f0235 0x55c20d872508b9 0x57c3b4843d01ca 0x1bc01880750e76) (w 0xc8c15347578916 0x1da4405824905aa 0x1eac62088b302ae 0x394075873b02be)) (q (w 0x15cc0df8889023a 0x218c3ab848b1416 0x31ba191c7d91116 0x215427f84190542) (w 0x21bc2a5888910c6 0x18946788ae110f2 0x1e2c41880b3155a 0x1d5e4bd88888167))) (q (q (w 0x1f6419188bb0165 0x10e437a40b39116 0x365c494828e8deb 0xc8c059878b02fe) (w 0x34e2059c8450e6a 0x9ec0f7432389ca 0xa923bac8d10e6b 0x130c30a81c5037e)) (q (w 0x3a8c16e864d098a 0xb2c19c82f905fa 0x2f43f641c584ce 0x140c6de87d88c9b) (w 0x1cea3cbc54b0852 0x1e5e3cb87d90326 0x6b40f782c30551 0x1ebe5d1827d140e))))) (q (q (q (q (w 0x23423dac1910fb1 0xb5440587d9031a 0xa2c147826d0f56 0x2f40bf87b50fe6) (w 0x1ee6459880a8f6b 0x55c27d841b1441 0x121c22e84af0232 0x218c42287b50872)) (q (w 0x1d45c287688fbf 0x121c22f83550fb2 0x218c42287b50872 0x34e23efc7df00ba) (w 0x206423f849f0802 0xfc3ef84291007 0x2cc243845f08ba 0x1f7e3da88450872))) (q (q (w 0x10a4401c4391005 0x101c23d4813807e 0x25cc44448218a82 0x209e13487d89047) (w 0x222424084030bf6 0x13dc4bd840d0992 0x34e43d5815d09f6 0x2fc43b484af0986)) (q (w 0x101c240482b86aa 0x20ac3c548658806 0x1c6440985210fbe 0x10e422f845d0166) (w 0x1c6643188450f6a 0x18403280a70d31 0x12540538da29027 0x184032840f082a)))) (q (q (q (w 0xe741cd8b9d0e76 0x120c1b983850712 0xfc1aa88311106 0xd545eb839c9057) (w 0x135a433c8450872 0x2e7410d8179092a 0x16b420189270a6e 0x105444482690bf6)) (q (w 0xe6c206840f0832 0x20c4441848306e6 0x1843ec887906aa 0x2fc43b4852110ce) (w 0x218c1b3882b06aa 0x211421c87df0f16 0x1fcc6f287aa89af 0x1fca415c2cb05ca))) (q (q (w 0x18741368291050e 0x8fc20686010c82 0x5a4193882309f2 0x5fc165882b1016) (w 0x194431a83228c83 0x1f7c3c584390c82 0x1154290851910c6 0x135c38c84c9108a)) (q (w 0x2ee30a80ba8647 0x1e5c3ec818d0f5d 0x14641918429018e 0x1eba191c8450166) (w 0x140c6f687d90422 0x31e21480c70f2e 0x12e030804b0219 0x10dc3a086cf17fe)))))) (q (q (q (q (q (w 0xdcc29a8531044a 0x13dc2648b5b0906 0x177425784390e46 0x148c6f684fd10f2) (w 0x1ed45bd80c70b36 0x1f7c3c588630646 0x13ea063c8450166 0x31c44484190e46)) (q (w 0x1ed41918b7b095e 0x211443187df0f16 0x1f7c391878a818f 0x15bc3ab432390c6) (w 0x2dec25788630fb2 0x1ed442280c70a3e 0x10e45dc40c78646 0x26ac7394323807e))) (q (q (w 0x14fc0ea44d790f2 0x22242b488270bf6 0xe741cd805d0832 0x1e2c5f8876906e6) (w 0x27c0a380a48a33 0x71c13486f2828f 0x7240de8544838f 0x146424181c7028e)) (q (w 0x13f427f876910f2 0x10e40bf851517e2 0xf3c431878b06aa 0x2fec1d681bd87b6) (w 0xc8c2438ab106e2 0x1ee20e3c03f10de 0x1cec3d5806f0c9a 0x5fc3c5813901ca)))) (q (q (q (w 0x211406381c708b2 0x4e605987d9007e 0x6f20e4c4d710dd 0x2ac41b88bfb09ca) (w 0x4e407f81c91032 0xfc1aa886f02fe 0x31c3ec81c708b2 0x1e2a01fc8450166)) (q (w 0x13ec0ab815d02be 0x218c25784190f56 0x10e422f803b08b6 0x5ec3f941399112) (w 0x57c0e2828e82bf 0x1f6405e817f0d1a 0x333439d415f908a 0x1fcc27b8b1d0992))) (q (q (w 0x57c40587ed02c6 0x12bc26287ab164a 0x116c43180bd0076 0x10e40bf8b6508be) (w 0x31c3ec803f0272 0xf4c3d54139908a 0xe3c27d415f9016 0x2dec36484af17fe)) (q (w 0x1fcc14580bd0d76 0xd7c418826d04ea 0x165a0dec4ff0b8e 0x120c39984c912e6) (w 0x14d405383730d3e 0x23440cf873b03e2 0x171c0de82a511ea 0x25e427f84391062))))) (q (q (q (q (w 0x5fc391835f06b2 0x7ba0decab110de 0x234417c827b122e 0x21e40e481bd0316) (w 0x121c3c5817f164e 0x1b3c3db41bd90c6 0xe4427d84f917fe 0x2be20e2cc01072e)) (q (w 0x714087810d0152 0x13fc4bc85c706be 0x21bc41888790392 0x57c3f941c582d2) (w 0x202c0e281ad1d1e 0x1e2c232817f037a 0x2ac409c8863090e 0x2cc06387d9007e))) (q (q (w 0x7e4193403f908a 0x3442a40c78406 0xfe0598845007e 0x2cf2059c3c306c9) (w 0x4e6225844906aa 0xa3a0dec4df1a71 0xd3a0e2c1f503e6 0x1f8a0e3c03b016a)) (q (w 0x1fc43f4811113f2 0x7262a5855f0aaa 0x127c1fd83d11bf1 0x203c6e280ce8647) (w 0x1f8c33e8e7f1c2e 0x325c6b0435f8f62 0x1fa45d48e1709d2 0x1f8c33e848b0222)))) (q (q (q (w 0x1c6c1af87e70f62 0x3a921afc67d1d4a 0x8e40f7438f8cfa 0xfee4e487908787) (w 0x1f844c682bf0ee2 0x1f941af846d071e 0xdcc48e82a886bf 0xe3e2998531033e)) (q (w 0x1fa408885631415 0x1fcc63187ef04aa 0x135e232846d06be 0x1bac3f782550fd1) (w 0x1fcc26b80cf19e6 0x11b6232846d06be 0x1fcc48784c91979 0x121451287ef06be))) (q (q (w 0x30ea26bc46d0fc6 0x10e426b82ed1202 0x14b423687e3090a 0x5a44e5879089af) (w 0x30ec24485198ee2 0x24043f782a30c36 0x11b43f182ed19e6 0x147e26b87e10a5a)) (q (w 0x2f2c2aa8e3f1b3d 0x1f742d78665096e 0xd7c3f9851f0fd6 0x147e4bd84d70fc2) (w 0x27241aa84211319 0x1e443f083ad098e 0x148621287f68843 0x9a429084211bf1))))))) (q (q (q (q (q (q (w 0x19064e388ae8843 0x36a42fc8db70bb5 0x9a42908421076e 0x5943a844218a5a) (w 0x262425c86410842 0x15cc60b87710f22 0x287428f87ef0d12 0x11b43f1835f062e)) (q (w 0xfea1afc4d70fc2 0x305c5568771131a 0x1f841af87db0d16 0xd7e23687e309ae) (w 0x29143ed8a1d1395 0xfee3c8835f0fd2 0x116c70b838517b9 0x2f8a210c439090a))) (q (q (w 0x7242108355180e 0xfec3f084850872 0x29143ed8a1d01fe 0x11b43f1835f0fd2) (w 0x12246c641c98832 0xfec0e4877087f7 0x11b43f1835f0fd2 0x29346c741c98fde)) (q (w 0xd546f744218bea 0x1e4425c89c9138e 0x177434489810fc2 0x15ac1fd87710392) (w 0x11b43f1835f0fd2 0xd7e00780f08393 0x7263f281c90f7d 0x18042ff82150785)))) (q (q (q (w 0x9944a643c3857a 0x11b60b8833e87f7 0x1fc226bc38918c1 0x2abc2e9451f8392) (w 0x129430e425784ae 0x117a05ac0b508fa 0x10e405a845d1006 0x16746f640b58a06)) (q (w 0xcbc6fc84a59a72 0x36f45628777016a 0x157c28187bf0fde 0x1486566854b17be) (w 0x137c09580bb0959 0x10e422c84551a72 0x157422acdef0177 0x2b143bb832f0aae))) (q (q (w 0x1fbc3df854b1b7a 0x2b345ef85030abe 0x4405a44598a42 0xec67187be8a43) (w 0x135c3bb836d08be 0x11fa26bc4390a42 0x16763bb85218712 0x148c2e9c5650f7d)) (q (w 0x37e469c845b07ba 0x135e281843909ae 0x135c1c285d31041 0x176226bc5030872) (w 0x15040d4840709ce 0x159428184770a8a 0xf042758df88ba7 0x1be44ce84a704fe))))) (q (q (q (q (w 0x1842d686930a86 0x1f741cf8bf900ca 0x106428384590886 0x6341b980a70fde) (w 0x2ec291859119c6 0x174c21c8483070a 0x1ddc24387710fca 0x140c26b8dbd158a)) (q (w 0x115205dc7bf0aca 0xcbc2ee852d0a0e 0x15846de8ac50eee 0x37ba13fc5030176) (w 0x141c13f80b51a72 0x1ddc19785dd0a5a 0x2ec2b08dbd158a 0x35e205ac7bf0a06))) (q (q (w 0x10441f38e1300b6 0x1efc243843903da 0x120a02dc0b506da 0x9a421185fb0806) (w 0x10e43f28bf10ea2 0x16c3b884e506aa 0x1a6205dc4590ade 0x2e213fc06500c2)) (q (w 0x53c0a984830582 0x2e61ff83f90646 0x2e2160c9a10ee1 0x12bc20684fb02ae) (w 0x36a205cc7e50bee 0x2abc213868d0b46 0x53c0a8808b05f2 0x5840b187510fb6)))) (q (q (q (w 0x12bc20684fb02ae 0x37e43c884a30646 0x2e43f28e1707a2 0x16bc6f040b98a3e) (w 0x19442f6864e829f 0x137c2728df88647 0x95e346825687ff 0x3672208c61b0905)) (q (w 0x139c3f94423809e 0x128e1ff848088ab 0x135e2e484e3168d 0x27821dfcb6f077d) (w 0x158419744eb86ae 0x103c64484f4865f 0x17743ee8b4109a6 0x9c0248d9a8ba7))) (q (q (w 0x10c422683a10736 0x174c1b084b71686 0x1f74638851103fe 0x7243f8855d1602) (w 0x16f62de866286c3 0x141c1839b09da 0x1abc382873701be 0x37e369870f0dae)) (q (w 0x103c32f83ef0735 0xe0c1ce43ef89a6 0x37c38280010042 0x31dc25c83ef0e1e) (w 0x182427f84eb1296 0x263458083610c06 0x17dc23287eb0fba 0x1fc43f3855d0bba)))))) (q (q (q (q (q (w 0x1ac04e40df8392 0x2c0c0ab81610ea2 0xfac28a81ff1682 0xf6c3f484ff16c6) (w 0x16743bb83c1079e 0x394471835506e2 0x385c22e845b1902 0x37c3f08439090e)) (q (w 0x17dc3f3855d0fba 0x7243f880ff0bba 0x34245a6406b8fca 0x19fc3198b470b96) (w 0x1fcc2fb84e7013b 0xd860e487f100d6 0x1fc43f984e70bed 0x2e6c5d845158392))) (q (q (w 0x19fc3ed859d9382 0x2c0463445d38fe6 0xfa420a895903ce 0x58c1f4c4f709f6) (w 0x263428a87910ba6 0xd842578e170fc2 0x15743ee806b0fca 0x17740e487f10fce)) (q (w 0xe84024838280d7 0x103c27a43618736 0x2a7428b451589a6 0x174e3ed8169018e) (w 0x176e28185651b79 0x17b6069893b088d 0x2ae24e80ab0e19 0x2ea24ec68d0b39)))) (q (q (q (w 0x13e205dc7ef115e 0x1a3416e459d9342 0x2ada320c4af0bff 0x3ac54a464d81d6) (w 0x1ddc0728bc48cc7 0x13942518d6906e6 0x10e470b84c50c9a 0x128e243845900ba)) (q (w 0x14c3a88b910d41 0x238c07287771882 0x1f94251866311fa 0x1912251c4870886) (w 0x2f3c37a8cc5093e 0x32ec029877701ca 0x1fc465e864d08fe 0x128e24384390946))) (q (q (w 0x116c3df856f00b5 0x19164d4875080b7 0x10e470b805b00d5 0x121c21c8cbb090e) (w 0x128c24388b680b7 0xdcc49a845a80d7 0x25cc27d8b91095e 0x121c21c81630832)) (q (w 0x1e4402d87ef08b2 0x16e28f87e500d6 0x17ea035c9e70f21 0x106405d44a38ade) (w 0x1dc470b8791136e 0x1efc28384af00b6 0x2ee3f281c90fe2 0x5c45b185d31681))))) (q (q (q (q (w 0x23420580390fd2 0x2c0c20a84190fde 0x385c3c889b702ba 0x2fc428a83710ea2) (w 0x12bc05c80bb0fce 0x1dc43f284590fba 0xd540e487f100b6 0x10e422f843908ba)) (q (w 0x51a01cc439198a 0x25cc3f78269137a 0x5425487bf0992 0x1d443c880f102ba) (w 0xd541e783db17e2 0x10e43f2845b1902 0x1fc422c805b0ee2 0xeb401c80bd0392))) (q (q (w 0x16c1604039898a 0x51e00a835e8177 0xe601c83ff142d 0x10e4160cbd70735) (w 0xe424287f108b2 0xfec2c78e3686bf 0x242a1e7c1711572 0x265c51e80a50596)) (q (w 0x1fac3f7869117aa 0x7421fdc7db0caa 0x1aac205c569035a 0xfee1fd8269014a) (w 0x3a1404f840b17a9 0x37e4491812d028a 0xfec60c87e9070a 0x3c401a803b079e)))) (q (q (q (w 0x141c2418b7b028e 0x1a643a88365014e 0xe4425786cb0df6 0x2f2c02e806700ca) (w 0x13e43df8045179a 0x424766810f09f6 0x110c3f587dd02ba 0x16c3b884590872)) (q (w 0xe43f284850fe2 0xee3c8835f06aa 0x1ddc1c680370815 0x2940518089011a) (w 0x343474c403784d2 0xe341afc1ad0ad2 0xf3e044808d0eee 0xfee6ef8b3b0649))) (q (q (w 0x4ec27682d7059e 0xf3c04f8079027a 0x120c01b81710fb6 0x9a434c80a7015a) (w 0x1efc022805d00ca 0x424087870f0e16 0x1f743c8815d1606 0x16c3b884390fd6)) (q (w 0x1fbc2078415081a 0xec20d87510832 0xa641c640378fca 0x246c0d6827b04fa) (w 0xee55c82ff1206 0x228203cc1f50649 0x2f341bd413b82ce 0x2fc76686990533))))))))) (q (q (q (q (q (q (q (q (w 0x15fc08680610f22 0x1dc43f587dd1342 0xf3e3f2803700b6 0x102e13e812b15ed) (w 0x102c3bb835f0f7d 0x1e343f483851bf2 0x120c20c80b30fde 0x12c026839f073a)) (q (w 0x2f3437d86990086 0x10e422187eb0fba 0x40c71780a9017a 0x16c3b883cf0202) (w 0x1fc422c87e5006e 0x2dea025c039090a 0x12bc34c804d1786 0x1fac3ee84f706f6))) (q (q (w 0x12143f887e508b2 0x134755440b8072 0x2f3402586990ea2 0x1fac3ee80cb0816) (w 0x40c71780a9017a 0x16c3b883cf0202 0x1fc422c87e5006e 0xde3c88039090a)) (q (w 0xe741aa84c516f5 0x1a64030810d009a 0x57405f80cb0532 0x1fac3ee80bd0f22) (w 0x1f9422c805b0ee2 0xf0401c84850fe2 0x43c3b8404b806e 0x2f3413f80a980b6)))) (q (q (q (w 0x16c3b887eb0fba 0xf3e01b83c10fca 0xf3c205c27f06f5 0x57405487eb0fba) (w 0x12c02d87710fca 0x1fac3ee8298879f 0x1f940ae80370782 0x2dea14cc05b0ee2)) (q (w 0x2d41b3838d028e 0xeb424287f100b6 0x1fa460c87e7098a 0xe424287f108b2) (w 0x21c11440b586e6 0x33a435682cf05da 0x2f2c25786d7132e 0x1a444b9897b09a6))) (q (q (w 0x68c3bb835f0fde 0x2d42968389035a 0x2c0c241803b0fb6 0xf3c05382990d96) (w 0x5743df80a900c2 0x1dc421c87eb0fba 0x12143f2865500b6 0x25401b83c10072)) (q (w 0x2fc201bc7910096 0x2f427d84af171a 0x59c033841b0152 0x16c3b880370ea2) (w 0x12143f887e508b2 0xbf432040378072 0xe5c59f8b7a8097 0x1c2c179408786aa))))) (q (q (q (q (w 0x247c1928dcb1b0a 0x11e4291409589e6 0x174a054c56f1a72 0x168405487e7010e) (w 0x139426f8baf0f7e 0x106427984af0fde 0x103c04a82f105da 0xdc26483ff0782)) (q (w 0x12143f887e508b2 0x110c02d87710072 0xe63ed87dd0fd6 0x1472043cb030f21) (w 0xb742fe864b046a 0x9ac025868d0b42 0x12bc27980870072 0x13243b88c1d0ea2))) (q (q (w 0x103401b83ff00b6 0x1ac3f284190fde 0x13243f2805b0ee2 0xdc264859d006e) (w 0xde02d87710fca 0x16c3b889a10fc9 0xbec38f8ae28073 0x1a044e082e70fde)) (q (w 0xe401b87f31172 0xdb45bd4039895e 0xe601c87e48097 0x2faa035c03708a9) (w 0x8e449c40878cfe 0x25631986771a12 0xb2c32885a90615 0x18cc25782ed1b96)))) (q (q (q (w 0x14fc0e381d08153 0x51c2eb8c151a4a 0xd545bd84831b6e 0x8fc0e5814b13e6) (w 0x16b42f185e70b22 0x1743df80a90cf6 0x1f7420c897307ea 0x12bc21c84650fd6)) (q (w 0xf041d6806b0fb6 0x1fcc04387ef0c66 0x16c3b88039006e 0x5a40e487f108b2) (w 0x1f6c02d87710fca 0x119416340a98072 0x27c0a280a4816b 0x4b40e582eb0426))) (q (q (w 0x178c11f84ad0b22 0xfcc1d38df9084e 0x1d4402e80b507ca 0x10644b98d2307ea) (w 0x12ec319809d0fde 0x1fac3ee87e50966 0x116401b87f30872 0x12bc0358cbd0fe2)) (q (w 0x1dc43c8815b0152 0x1ae01c87db00b6 0x1762054cd7708b9 0x171c6c340b58472) (w 0x15f2096c4ff16ae 0x824116414b81a2 0x3343cd41a3857a 0x14b41f041c78ef6)))))) (q (q (q (q (q (w 0xdcc70082a88453 0x8b623e84810c36 0x1fe1b4807f07c5 0xaa214cc00d1019) (w 0xb760d98a530472 0x224413a82bd052d 0xb0c44840b7816e 0x9d428180b70c3a)) (q (w 0xa6c0738a40816f 0x7bc0ca8525042a 0x2dc13a85030366 0x85414d40b799de) (w 0x2a3a10ac1950a4a 0x85214bc1971482 0x9d428181951482 0x140c0db8716857b))) (q (q (w 0xea439442f384ea 0x140c14b80b705e6 0x1d5400b429784ea 0xb0c30e843b1a72) (w 0x9d429f838b0552 0x140c5d18c4d03de 0xd32161c5c5052e 0x1ca2179c5271286)) (q (w 0x6dc1798197191e 0x140c05b82c30a8a 0x65c17942c3852e 0x150c2a081b7069e) (w 0xbee14b80b70a06 0x65c17ec3070e79 0x114c293435f85e6 0xc2c30e8195042a)))) (q (q (q (w 0xb741548a4d0cde 0x140c1af81b70a8a 0xbec14b80b704ea 0x1f4a10ac2fb0586) (w 0x140c05b82f30322 0xa5e1c488808323 0xf45c182e10535 0x1f4c293403d869a)) (q (w 0x6cc15e81ef007a 0x2dc13a8545191e 0x140c10a82970322 0x4c21f8130807b) (w 0x1494520836b0536 0x9d41a781970a4e 0x140c14b8191016e 0xf610a803d070a))) (q (q (w 0xf42b085650fa9 0x4c621f896a816f 0x65c009836b0cb1 0x64466c84128323) (w 0x14ec13a85030262 0x2dc1c28389007a 0xf42b287c6816f 0x85601487c8832f)) (q (w 0xa6e2b285630fad 0xf42b2854b042a 0xf205bc197016e 0x65475941978536) (w 0x158c0c1419584ea 0x1f2405b803d0aca 0x4a0c1c03d0aca 0x12c03d84a107ba))))) (q (q (q (q (w 0x16940ca8528842b 0xd3c352846906ce 0x10e45ed861d042a 0x2dc0c18389070a) (w 0xf413a85030a76 0xd9c2628460816f 0x139400c41838872 0x1a9424184ab0306)) (q (w 0x9d421c861d016e 0x104c39e41838a06 0x12c321807a832b 0x101c33680b480f7) (w 0x6dc24185490552 0x1ee077807a842b 0x1ec0ca80e70305 0x140c21c861d042a))) (q (q (w 0x2dc01e856104ea 0x159400687c880f7 0x1ee0cb803d00f6 0x224417c82e51349) (w 0x343c54682fc81cf 0x38c01e856104ea 0x24c3bd40ef92ba 0x124c52141838ef2)) (q (w 0x2dc03d80ef0a16 0x65601e85630aca 0x6dc2a480b50551 0x142c098819105fa) (w 0x15842b280b700f6 0x6542818275007a 0x6cc2638b38832f 0x124c57788650a92)))) (q (q (q (w 0x4c40cb83ad0d22 0x1ec07380ef0a16 0x15842b18565016e 0x39e2818275007a) (w 0x6dc2a486710551 0x4c4271819105fa 0x159405b807b0a16 0x140c13a803d0ac2)) (q (w 0x1202073c0e7032a 0x142c07381918926 0x159405b807b01de 0x148a01ec03d0ac6) (w 0x313c3eb407b9a72 0x1fc401487e2816f 0x24c42940e78fc2 0xd6c4ac40ef9086))) (q (q (w 0x39407583b4832b 0x6ce13d8912832f 0x18c210ac0cd1a59 0xa6e2cd8ded1a22) (w 0x1a4c061843118ed 0x18403286c10d8a 0xb0e2f6844c857b 0x298a16ec1790a6d)) (q (w 0x1a0458542e189fa 0x26296800885e7 0x146a17dc68b182d 0x1574612435f8986) (w 0xe2e274840886d7 0x20821d4c5810b31 0x68c1e143cf870a 0xf7634688248787))))))) (q (q (q (q (q (q (w 0x79a14fc3d9053d 0x30446c41e786b6 0xf8e26486b287c3 0x4b21ffc54f0b8d) (w 0x397c72c412d8a9e 0x155c7244409831a 0x114e00982fc8827 0x11fa22ac03d0f7d)) (q (w 0x189222cc34f06a2 0x20e222fc5730d1e 0x105469044698126 0x7a42eb8dc68943) (w 0x541c041e583ca 0x1fe404987fa8953 0x24c006883a8957 0xea61d485e2895b))) (q (q (w 0x186413d8e5703dd 0x131426184128a37 0x1a342fc83fd1986 0x23942a5859b01f6) (w 0x3ee67b8c4504ce 0x14da004c0090f31 0xe72209c223044e 0x2952059c39f0166)) (q (w 0x37041c9451f9496 0x13446258e0a8727 0x38c6a0452786f2 0x342a294c27501d2) (w 0x1134224842f0862 0x153e2a78b628afb 0x24ea2bfc2e718d5 0xd6c2268c77079a)))) (q (q (q (w 0x163e3c687e68b03 0x10643f784e70939 0xdc3f9803909f6 0x11942fb40398176) (w 0x9fc6fd839e8177 0x10dc39b87390dae 0x12762aa839e886f 0x1dda2ccc0ff0221)) (q (w 0x35ec117827d0b0a 0x364409985650bb6 0x2712099c1ad0a06 0x3fc3f284931722) (w 0x301a117c1c9006e 0x26343f2822f0832 0x2f9c55c87db0266 0x1f8c01b87e10fde))) (q (q (w 0x7243f887f30b32 0x26442884133835a 0x3a6412f8d6f081a 0xdcc0d6854309fa) (w 0x26340e487f1159a 0x1f842838569122a 0xe2418f422f806e 0x99c66c8dab0eee)) (q (w 0x11fa18fc569035a 0xdcc2a286170926 0x1f840e487f106d6 0x31dc0618dde8a8b) (w 0x30e30186090cc2 0x30c566898d1825 0x15140328061057a 0x8bc2d68e9903e2))))) (q (q (q (q (w 0x3fc3ee87eb0a0e 0x15a40d680370fc2 0x7243f8831f0fb6 0x9f44cd82a88187) (w 0x6343bb81ef0882 0x176c3b186310326 0x15a406187e70a06 0x16643f181ad0266)) (q (w 0x146a061c7bf0fe6 0x1fcc2b480df0bea 0x17dc57f805b0fc2 0x30c3b881c90fe2) (w 0x101c05a41338f7e 0x255c1b983630906 0x1fbc2ac84190fce 0xa9c49086190266))) (q (q (w 0x17dc02d87e115fe 0x30c3b881c90fe2 0x233c3f287bf035a 0x18ec4af40c3835a) (w 0x14fc33d413383de 0x30c3df422f8906 0xc7e20784f88187 0x14fe3f984af0139)) (q (w 0x7243f885531c39 0x30c2ee88330fd2 0x156646484828a8b 0x1fc42a984c910e5) (w 0x16160e480c30fd2 0x7c46cf84eb1ba5 0xbb44ad891f0ace 0x1f743f585590746)))) (q (q (q (w 0x110c2a980e70fca 0x1fa42ee8833159e 0x16140e487f10186 0x53c17685448747) (w 0x1fc42a983a306e6 0xe8e0e480c30fd2 0x5b42d68ceb0ea1 0x139c3198ca912de)) (q (w 0x154c07383a30fe6 0x1fa40e487f10bba 0x19121d1c4430186 0x234a275c15702da) (w 0x17241c684830c36 0xe34695454589ce 0x1d4404485450716 0x14fc2758153100a))) (q (q (w 0x139c18983a30fde 0xe2e3f280c30fe6 0x102206fc0df0fc9 0x37c2b78e59053e) (w 0x110c184895b1cea 0x30c68a865501fe 0x67c28d858e81bf 0xdcc06f82a3054e)) (q (w 0x72406187e90fe2 0x263422340df9a2a 0x256c3c88e570972 0x186c21586170546) (w 0x110c07380df0906 0x1fbc3df81c90fca 0x110c073838b0746 0x13242c440df8392)))))) (q (q (q (q (q (w 0x7243f88bdf01be 0x30c5ef40df8186 0x2b6a184c1c90fe2 0x39c3f9838b89ce) (w 0xe8e0e484430612 0x304a204c59f0945 0x13fc142836b057a 0x1f7420487e7131a)) (q (w 0x147a15ec1c90fe2 0x13241df44098c36 0x1f7424984a108fa 0x1dc40b48b050886) (w 0xaf420444a38392 0x2e4405c8373124e 0x12842d983bf0ca2 0xb2c2d184930946))) (q (q (w 0x381c6e581f1047e 0x1f74176830f12b6 0x1954221830901ce 0x1fa43f28169160a) (w 0x72406f87710186 0x32ec12c40b98746 0x124c464847f04b3 0x110c18480e70186)) (q (w 0x2e605c80df0392 0x2e43f780df0a31 0xdc2fb40b98fca 0x2e40e487f10fc2) (w 0x1f8402d85f6806f 0x1dc40e487f10172 0x13dc03585f680b7 0x1fca06fc1c90fe2)))) (q (q (q (w 0x37c264803715b6 0x1f8c035897d0fde 0x16c0b480b90fc2 0x7243f880bb0fca) (w 0x8741108536806f 0x1ae209832500b7 0x13ec01c84b90fc1 0x1d443c8841b0bee)) (q (w 0xdc3ed815702e2 0x6e205cc1c90fe2 0x8cc24180550076 0xbfc0a988c9054e) (w 0xee01b87db0186 0x13d420c8a5d0fdd 0xdc3ed803b0992 0x7243f885f70172))) (q (q (w 0xe464487e08077 0xec2fb80370fb6 0xde3f281c90fe2 0x2a2201cce7d0ca1) (w 0x24ec225403b842e 0x2e62028e2080ab 0x16f205dc2e5006d 0x3423440c38c5a)) (q (w 0x39e003882c81bf 0xaa20e4c4e31611 0x129458f421784fa 0xaf629082fc8467) (w 0x11b2172c8df147d 0x24c420426184c2 0x13746764309801a 0x215404988448747))))) (q (q (q (q (w 0x1e6c0498798877f 0x212c049883a8813 0x11b657e803688d3 0x15842cd82570c01) (w 0x383c23e42578d1a 0x12b6256884a8947 0x2122275c5e5108d 0x146c57f451981be)) (q (w 0x146e28185631746 0x2262107c20f0ef1 0x232228fc2890182 0x140c75481330616) (w 0xff421345378ac6 0x323c17a842087fb 0x1082213c563035a 0x27745de4421985e))) (q (q (w 0x29ac24782971706 0x109c01e8ca50022 0x2ef2008c5030ac6 0xeb40088c5f0b4e) (w 0x140c62984210de6 0x2f42008c4270ac6 0x14dc4ee85a7041a 0x462b185030022)) (q (w 0x18a424484270a15 0x1f22008c5630022 0x325417e4421884e 0x37a431f8647140e) (w 0x10e41e785d903c6 0x109c2428981052e 0xf3e2818563007a 0x108601e81110841)))) (q (q (q (w 0x282c21086b7079d 0x158c2818c530022 0x211a008c7cb18c6 0x146c21343cf8126) (w 0x293444f40118022 0x38cc2b582f50472 0x8e62b581ad1b1e 0x12dc17acbcb03b1)) (q (w 0x13e40b4835b089a 0xff2210c1690832 0x39422c43d587aa 0x1bd21fec4391772) (w 0x14841fe8ccb01d6 0xff621c848b0022 0x109e15e827d14c9 0x109c6408cbb1435))) (q (q (w 0x146e242843913f2 0x1f1c1ad89c90f1d 0x11fa28dc7cd0a36 0xa8c153861b125e) (w 0x52453445378912 0x224a213c47d084e 0x284c29b84270856 0x1dbc1fe820f0912)) (q (w 0x8e400887cd0a36 0xff6180857e841f 0x83c3e480cf0a15 0x8e43e582390022) (w 0x17141c285468023 0x464e98010841f 0x116a088c2810221 0x332211cc439090a)))))))) (q (q (q (q (q (q (w 0xf3c41b44278492 0x146e65a878e879f 0x10ec63f82910ca1 0x1f1a148c6350986) (w 0x125c2e7453786b6 0x19f404a453f89f2 0x151e00983508a8b 0x1f1a229c01708a5)) (q (w 0x6422945639386 0x10ec31a8c7e88a7 0x15fe4ec897a8ad7 0x25f44204585900e) (w 0x163e6aa893a8b13 0x166626184c508a5 0x16762ca818118f1 0x16ce3a789db1d55))) (q (q (w 0x171e21f84df12c9 0x39822e9cbab006d 0x12e44e345d989ba 0x1f222edc76f0f8e) (w 0x17b628380cf18ce 0x142c60b85db0f1d 0x142e3e5868f0bda 0x142e2858c630f99)) (q (w 0x1e3a2edcb370bcd 0x1f543e585ed8d2a 0x12243b785f58a16 0x1f3c3e582550f92) (w 0x270c28587d50022 0x9543e484850f8e 0x1f5400887cf0f96 0x166405045f78a16)))) (q (q (q (w 0x1db433a8e7f0b5a 0x1f643428633019e 0x1f240088ec10bee 0x1f543e58419090a) (w 0x28604987c70a16 0x1f242fb8b110fb1 0x442bb40a18142 0x1a2c05086230a16)) (q (w 0x166469c82388aef 0x17dc2728cbc8bef 0x17d21afc62306be 0x15dc1af87c71386) (w 0x28434582fb0ede 0x30a217dc50b0f96 0x9543ec40a18142 0x1f5400887cf0142))) (q (q (w 0xbec3e487cb0a16 0xbee23887c88143 0x2843eb8b110921 0x1e942df435f8fb2) (w 0x1e3c24c89c90972 0xcea248c76f0fa2 0x35f219dc33f1d8a 0xdc48f81810c42)) (q (w 0x1f443e18b670f96 0x5fc1af85b50b6e 0x179a0c0c35f0cba 0x207a19fc5b71676) (w 0x180c330450b9a36 0x16fe264847c8aef 0x13d4257850b08b9 0x121c21c84190b7e))))) (q (q (q (q (w 0x6042f1450b82de 0xa2c168850d0a1e 0xe6c2538271086a 0xdc1b9827f019a) (w 0x1bec57e848307ea 0x1f0c0ae8679179a 0x177462784430fa2 0x132405087d70832)) (q (w 0x1954502843909a2 0xcbc171418186be 0x16c167432f988a 0x4ba253ccb5064a) (w 0x1e340f480b31026 0x67c0dc8123003e 0xbc41538155059e 0x1c3c37c84a705da))) (q (q (w 0x3b3458186d30e16 0x1f443e187c102d2 0x1e3c3e783e5076e 0x7c0b88a02803f) (w 0xe141c384050b66 0x110c272848306e6 0x303c03b41b98872 0xe1c1fc81710146)) (q (w 0x1de13580b901fe 0x28c26f84250ab5 0xe34029817102a6 0x2e42d9826b00ee) (w 0x12443e3407786e6 0x3fc172818109a6 0x11c2135c78f02ba 0x156e3e484058052)))) (q (q (q (w 0x1f5c2ad82ff00ed 0xdcc13540778142 0xd7c3e780770faa 0x9ae6dc897280ef) (w 0x24ec17b89e30f1d 0x9ac26684d30756 0xe7c1ab835d00c2 0x1f0c3e884190736)) (q (w 0xa6c1ee426b86be 0x1f5422187cd0ac2 0x105427682c28537 0xd6c1b5839b00c2) (w 0xd7c3e884d30536 0x31da14dc0a10fae 0x105449d82c316d6 0x2c041cd8061081e))) (q (q (w 0xa161ad828506d6 0x270c27a840d04ad 0x1f5414d82850f9a 0x1dc3e887c304d6) (w 0x95e05087d706e6 0x17fc135c3030675 0x286c2f687d5130a 0x5c423887c9070a)) (q (w 0xdcc03b85b3062e 0x95c3e380a10fae 0x17fc0b8826a80ef 0x16cc18b87d5130a) (w 0x60427c426b895e 0x10643c7818182ba 0x95c3e3837304d6 0x1cdc2de407780ee)))))) (q (q (q (q (w 0x95e20784ed0dae 0xdc135c2d50869 0x304a142c0bd17b6 0x180c02587cd04d6) (w 0x1f6405385bd0e52 0x27436386a30e6e 0x13b41d586d716d6 0x1940308419134e)) (q (w 0x11dc1ce839b17e6 0xa145bd845d06aa 0x14b40b487d10f86 0x1f041b98657095e) (w 0x10e41c4846500ee 0x156c2b1878f0966 0x118a025c0110fae 0x145c3e6426b85aa))) (q (q (w 0xf41aa85e103e6 0x2dec2668bcb1bbe 0x372c5d58a1b0fb2 0x5a43e887c3064e) (w 0x2e0c409839c8537 0x1f645bd8bcd06aa 0xb2c14e8bab1436 0x13dc1b987d10f86)) (q (w 0xe1420a897d0faa 0x103c24887c70712 0x1f040b4804b09f6 0xa1414d80ff00ee) (w 0xe141c4826b006e 0x1f5427b87c308ca 0x1f1c3c7841512fa 0x12c27d840f0922)))) (w 0x3fc03b87c102d2 0x103c07f849105f6 0x1f040b4804b09f6 0x12e00887d700ee)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(3,14563614787),(4,544992185599819804),(5,548888),(6,14295179351),(8,2040039),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,80273342496796),(15,172126713455693586748039123369880395754513811922010137),(20,66527433515093),(22,77682044230938697873653928),(27,1474612),(28,71335183677958596104396969),(29,15905955972),(30,15504023733),(31,139649050722388),(37,8523292070745616424985),(40,118761685328007),(42,262468980880201815603684622340),(45,468430990793383983),(53,3837386676580475330592),(59,7342673428430440898585),(60,292768064733552672),(61,71335183677961896652873934),(63,71334740884036637108084869),(66,810731502656217112),(67,140203907522765),(71,756666866315526209),(72,876630),(73,712789),(74,140754602934492),(78,140203907596508),(80,16711688360),(84,66498779337617298539855896),(85,2150170652589545835751205056823317),(89,97926828761958441661038596),(90,1144046262788145343),(91,136355549347945),(92,15436669071),(93,12953559092),(97,110621398472192531379216462),(99,59927746158624),(103,125358621130839),(110,88255274563524378078126124),(111,125352446558295),(112,1026926276277772352),(115,16644776003),(119,136353804877944),(121,140204444451004),(125,1035945025236574313),(136,127003794268213),(137,15089945617330784911409),(146,869299194304995473),(148,314473344153957999514575323181),(150,1349339381350536310497796526711815125044707332),(152,124259512541362),(153,1148542163887702188),(154,633902378027490737900384428064),(155,11990775497364351410180),(156,77380144817350844600459284),(157,53327991848977),(163,98966248267911),(165,14499438108649850052614),(167,4685981958661636407358),(172,141303418388544),(175,9371810771840828612633),(178,35735805788177),(187,72544035543912610829885504),(188,161631296610310),(189,132504104640681),(190,213861857525859),(192,527420793604983371820691595289),(193,117661972496408),(194,1315079681447600132),(195,1315106069726666756),(199,126451958226972),(200,9150584977888942538904),(202,486445941139406933),(203,959380530352267398),(204,17614096554156082120646062487361650708),(205,981900731069595794),(206,1080933736537448515),(208,1085494518957523113),(209,12819341489),(211,140750441750681),(217,105015374389413),(218,684626314707345432),(220,4361245489809954556235272363450393),(222,8449613206687674122437),(226,29140346839060),(227,963853888912793621),(228,9408956492909435781240),(229,9150666054227644121276),(236,122106193763037305243082784),(237,17114710209),(239,1040453574143393999),(240,32038895677780574146494492),(242,77078245453459833969295547),(243,468429892758446116),(245,14647097636781151133702),(246,122060220833945),(247,12483674284),(254,140750441922720),(259,136905372770497),(263,8892375605649576943782),(266,238706724847099912),(267,12752044179),(276,2555860939762476901350322098241602),(277,14228455511),(278,67103352950430142594613351),(279,631424986422665533904655990951),(280,1482927),(281,596756922851226724925772922944),(283,106115691421839),(284,1121517267924459716),(285,131957436235919),(298,572019281996030039),(299,172883715394664809134959159140970698211394),(300,8486475169637500248254),(304,1153027620231135377),(309,25994340384695371901935641),(313,14351972260597132320786),(315,17181450385),(316,131948576833633),(319,1787965337627672585),(326,4169432579004164341805),(328,71335146784469900607266981),(329,8855410050008354005104),(330,896276805966422054),(331,1044962122311327879),(332,66526292639811),(335,628946386297930151885222052014),(336,31435871780660139377500169),(341,125352446599196),(345,495453140528185407),(347,132504104542361),(348,463922444504342535),(349,79171347292193),(350,72544072545535535401287812),(351,140204444410009),(352,8191322758102626467908),(354,124258908332187),(355,311992929939422362203222278210),(356,864744461010903104),(359,14905446628856040898589),(366,88860106493802451235618822),(368,1071983716048068679),(369,125355600846953),(370,4685981958661636603974),(372,972895728153124974),(377,17114456257),(378,21103786607843360405955800022187941920),(380,12953575596),(382,131951194325124),(386,2213847997219260760069),(387,80273342496881),(388,131949516423255),(389,17114325164),(390,136905372639385),(392,1153061707843117231),(399,53332622827552),(401,1126032414034591932),(404,436895897461628957),(406,508960090515578909),(407,8892299031258617290857),(409,436884902009765913),(413,1153054008711561376),(414,131949516365852),(415,4685981958661032509487),(417,80273342496835),(418,1010193228048634083570570797104),(422,108311694327940),(423,109411205955716),(424,116008275722372),(425,124804368744580),(431,12953387134),(432,98531291680774055686422596),(433,74962256325246109626417350),(434,11953940565911115702276),(439,116561924366468),(440,125358017388676),(442,33853833920188962826453008),(445,980486898419940586668159139869),(448,8486502191235264528518),(449,12027736550504854511622),(453,17114734807),(454,126457663250566),(455,65289927214886079861416034),(457,67798659899040244571357978239244173341),(465,140202431152343),(466,66527634972742),(467,508963938873499696),(468,2292184663457042560691373179519020),(469,15053020595190753755202),(471,112709740839044),(473,414377898989232148),(474,113809252466820),(476,76775645027646455489609894),(477,120406322233476),(478,292763114783580182),(479,139652339761278),(481,9445818460806795747517),(482,1130536013192274116),(483,59380540940373),(487,14363033696),(489,747633275828412441),(490,131957436063885),(494,8892375604550400745640),(496,29139474259987),(497,968354193227153503),(499,1035946126090641542),(500,2271887397666114474576857002426400),(501,468430992672677956),(502,594283460661206683534526627986),(503,4686022491057880162372),(504,963875881494413376),(506,8191322758102626467848),(507,10810269458237556883522),(509,1000293939048493144323469443104),(510,140754602696877),(511,36573806527539157284364295),(514,92367097757783),(516,14363033628),(517,21103644608692306372651941468955623433),(520,122060220711091),(521,468430990793498671),(523,4169459613798752854093),(528,172882219891462712570699148024604172427284),(529,3911029531088892821543),(531,508960088569380881),(532,1144040757646008425),(538,25994340362177373765050388),(539,1405099412452998472800808536914027672087240722),(551,17614238568165740544017971682778382365),(552,454910297111961625),(553,131956026753228),(554,127008962314292),(556,972895726811005060),(559,136905372475561),(563,109414159106183),(564,126458200227942),(565,1153054010523525293),(566,1581108),(569,11275280471),(570,7896021699202881994838),(572,1859774),(588,92369177976853),(589,486445941273698389),(590,508963388110979080),(592,53332018831392),(593,8191327264450227642388),(594,72846304058987637320040653),(595,67128163980078900248905006844918104093),(596,8486502191235264528531),(597,117661972824128),(598,126458199482470),(602,279805883901555219397194653716),(606,1035911485299957784),(607,3910998008641085620268),(618,77380144848943670346965168),(619,140203907539151),(620,14362673237),(621,4169256928723025002513),(624,88255274455431388474875908),(629,14362288224),(640,382843356084346909),(642,15436906723),(645,64987621986548815737266273),(650,69825498677327),(652,125358687854692),(653,756658068074774588),(654,16845881510),(655,247607957346947703477348016134),(656,1040450275608510599),(659,572014334193705047),(660,109413554921621),(663,981902380739707084),(667,116559507660869),(671,17614238568163927229129579126329704476),(674,140204444467420),(675,8043730788922128744582),(679,544994935452770372),(684,122060220711102),(691,572019281593229374),(693,1040457422702551218),(699,69826371149886),(700,508963388580823108),(702,3911124121526621863942),(703,864753257372418073),(704,269902968825057839341090422788),(706,8855301899841528397849),(707,140750441930897),(708,72543371033264750359748633),(709,1315106070867517444),(710,8707854098071546609758),(711,279806489139340884292954800132),(715,1639371844329504812),(716,131956228137166),(718,508963389520125997),(725,1080994217999302828),(734,110621398517234025747955790),(736,56631627538470),(739,1126020867820282043),(742,7896071221203576725568),(743,262471399174598936929398964252),(745,140203907538996),(746,468429890140741637),(747,1080995317645164718),(748,9408843898520101028008),(749,38387896287285699439886383),(751,963875881494577216),(754,8120959063),(757,1080995317645164711),(759,8560320698774942032005),(767,132505916678318),(776,9408961005855918506158),(792,132506655170724),(804,51133398310982),(811,57180846399558),(813,140203907653820),(820,14647178704324095262724),(828,508960089374457885),(833,959350843269759072),(841,1751936540138848260),(843,1769950938648330244),(844,1787965337157812228),(845,414377898519330836),(846,1751958533056086060),(847,1823994134176776196),(849,1842008532686258180),(852,869299193499730080),(853,126457864577158),(856,8191322758105445482628),(857,999917324575228036),(858,3252503),(860,140753327587507),(863,140202900865205),(865,3252517),(867,3350821),(871,3350823),(872,1769972931565568044),(874,1783483730447679532),(875,14499618272979467206722),(876,1819512527466643500),(877,1842030525603495980),(882,3350833),(883,14794766178158820032578),(886,10773348928149528936452),(888,118211594469471),(890,1121514519011033236),(891,14905446626656480772125),(893,3252549),(894,3318085),(895,7933059302538175627396),(896,3187015),(898,3252551),(899,3318087),(901,14942340130748496445506),(903,14610298737421724516418),(904,125906699329705),(905,1153054010456604885),(906,3837386693622905561120),(909,17114800344),(911,122603130593312),(912,4169459613798484156433),(914,121502545084448),(915,80273342496875),(916,92368775725188),(917,1026900988382969956),(918,954843394345042004),(920,864771401797632064),(922,12013912236),(925,1143994578694602878),(929,963850593599782998),(930,77380624486820780614983845),(931,684627416702812184),(932,80273342496864),(933,17046528094),(954,12953436332),(962,34156213156227836361039905),(982,544996034964398118),(985,2150098844208105591415719610859524),(987,15053034108739421585474),(989,8707908163813708038348),(990,572019281996062790),(994,1117012568181407864),(1026,53332488495121),(1031,140754602918061),(1035,17114218668),(1037,292763116058705949),(1039,959359089875525766),(1047,1116972980930379896),(1055,1148554259388268664),(1063,9445881516148374618281),(1070,1121528812661973145),(1076,17114341554),(1081,572019282063188062),(1090,16845365342),(1096,1556661),(1098,69825297276990),(1099,382838957635182617),(1101,1071984270166614182),(1106,140754603049180),(1107,1116958684795871317),(1109,14631198875),(1110,140204444582108),(1113,118760209064072),(1114,495453140528439366),(1117,141295700869184),(1121,954816452954169377),(1122,81920394960978),(1125,4464621033075656753200),(1126,972861641279144000),(1127,2089126),(1129,2089138),(1130,1085495068914892996),(1133,140754603049148),(1134,2089141),(1138,126459139006569),(1142,1153054011127726268),(1144,262470492037476332793191841836),(1146,11946762375),(1147,1458239),(1148,1153061705292841113),(1152,12752068743),(1154,1556627),(1155,891805644482478215),(1157,1153042463503818926),(1158,140202229817554),(1159,572019281996005438),(1163,12752117929),(1165,1581234),(1167,69825498669118),(1168,1728678),(1169,999920078253867162),(1177,1000293939306801620495058288684),(1181,32039670540121858879045636),(1183,12685058222),(1184,959382182505381981),(1185,8560320698775009263749),(1186,140203706269886),(1187,508967238281003105),(1188,572010484829143110),(1189,55531511914578),(1192,5608247094306171781144),(1194,83569393803297),(1195,508962288934977606),(1196,3984965149814021595204),(1197,1564844),(1198,1482900),(1199,137454121795771),(1200,2150185501824687082370019671310342),(1201,1044961022798831685),(1206,436895898602479645),(1207,140204511707358),(1208,1067415241073754160),(1209,62128917299232),(1210,83568588398613),(1211,1026926273861558336),(1212,544994935452770340),(1213,62128917282848),(1214,508960090381361177),(1215,122106193731489567527501856),(1216,1153058409375523029),(1218,141298519375936),(1219,55531511914516),(1225,4686022469615054348320),(1228,12617949348),(1233,4169428084752600719385),(1235,131952670416977),(1238,4538191810746502094868),(1239,71335183677927803335647252),(1240,508963939007643716),(1243,436899746758762521),(1245,1143983581094977621),(1246,75318694191124),(1247,436895897662758932),(1248,140203907358909),(1249,92365487054933),(1250,508960090515578905),(1252,436895897662758937),(1255,124809201172684),(1256,382835108740366361),(1259,1148554800687349792),(1260,105559626096665),(1261,92368640614409),(1263,69825297104947),(1265,436895898602283028),(1266,436900846605959197),(1268,140203907719399),(1272,436900845532217353),(1273,57180980633668),(1274,140754603065534),(1277,756688306791784477),(1278,508942496047505425),(1284,126458334470291),(1285,136904768659609),(1286,508960089911599133),(1287,1153061708984057976),(1289,136904768675993),(1290,76774759259628858072088592),(1293,121510330745000),(1295,292763115857379348),(1297,125358352932996),(1300,52780920709173),(1303,972895731307806868),(1305,495453140528291910),(1306,4058752127208035762198),(1307,53332622442513),(1309,140202900865211),(1311,572024230469492830),(1313,118761685827731),(1315,495453140528439334),(1319,314470321470415540720478142508),(1320,468430992404308006),(1321,1071984270167023791),(1322,126457998540934),(1323,972869339471618183),(1325,1035933475532513344),(1326,16174817440),(1327,52780920479769),(1328,69823804758733514997424190),(1336,56631157776406),(1337,67103316034376717568852006),(1338,140200686010534),(1340,1153058959735431356),(1341,8855473099851636269140),(1342,56630687973398),(1344,968391031027835033),(1346,508963937061052424),(1349,1130536013192290476),(1350,15503605895),(1352,891803995416363143),(1355,69825297096763),(1359,122057334718606),(1361,32946918338680239438708780),(1362,468430992874070054),(1363,120958896529517),(1367,12953559214),(1372,1581222),(1373,9445881516150320775340),(1376,140750441906321),(1377,1026937271394050132),(1379,18777495616066587974885953512409325572),(1383,69826370871355),(1387,66498779337617297465982984),(1388,508963939007627272),(1391,382843355748802580),(1393,140754602934462),(1396,4685972948162437439538),(1397,129757137567923),(1401,4685972947612547407904),(1404,3173137230899041058820),(1405,9445881515601101832366),(1408,53332421550148),(1409,572010485097168925),(1410,572010485097603104),(1411,4501460462632102674469),(1416,17114521793),(1419,1153061709118283964),(1420,1117015317564457080),(1423,981897982156210240),(1424,34155991781788153232621605),(1430,508960089911697440),(1432,17114579137),(1433,4685981960860727042145),(1434,118761685901510),(1435,69827176046639),(1440,33853944744784538091667500),(1441,468429892288651341),(1444,17181958366),(1446,140203907596478),(1448,11252991316006586122306),(1449,1004420927289540672),(1450,468430992672219143),(1455,17181958359),(1463,69825297129531),(1465,141295700803648),(1466,140200283308198),(1468,140752387555356),(1469,990910129817288852),(1470,32989308690452),(1473,108312969494662),(1476,227806962269875428960164167684),(1479,141303418191936),(1481,123314344747336099095494722),(1482,118761684983879),(1483,69826370846779),(1484,5719867316400044381368080398434316),(1487,140203907580092),(1488,756658069417115701),(1489,1085495069049110703),(1491,981902380337037398),(1493,140203907539125),(1494,122060220833990),(1495,21103644601263457654040081686669410348),(1498,9445818439365111021713),(1499,67103352950386161726840870),(1502,1892524),(1503,53332488609824),(1507,15503728812),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1511,1121517267924459668),(1513,121502545199136),(1514,131955422757063),(1517,959376134184804486),(1522,77380661420845722727334094),(1529,468427692862636064),(1532,544997684701659216),(1533,130307430326404),(1535,10847153946333888954374),(1536,3837386691975785865248),(1538,52780115107861),(1539,109408386940996),(1540,364829505115856916),(1542,1324114920060862503),(1545,88255422209552704338296836),(1546,131407277514886),(1549,77380144848951916751347888),(1550,53332622385169),(1551,436900846606229533),(1552,508960090515578897),(1555,92364681420821),(1557,1080989266169765993),(1558,17114341536),(1561,16711876801),(1562,16712081624),(1563,118757524570145),(1564,8486475169637500248198),(1565,1035946675981140102),(1566,1035946675980624006),(1567,118757524643976),(1568,118757524643975),(1569,62129319985231),(1570,126455112474729),(1571,88520953921552),(1572,1126025815689494701),(1575,131952670613609),(1578,140754602786912),(1581,140754200207513),(1582,56631157776469),(1584,118761685950662),(1585,16712081637),(1586,508966138500882480),(1587,136903627808961),(1588,33853944744784538091667493),(1597,436899747497435168),(1598,52232909922324),(1600,990910679573217413),(1601,436878302859436054),(1605,5704802357),(1606,66528037576771),(1609,140202699489448),(1613,140202162692249),(1614,1035911484024823841),(1615,292763116192899092),(1616,382841706011574301),(1617,75323526398020),(1619,136904567357609),(1620,9408965509455546138784),(1626,436884902144081949),(1627,17593863929873),(1628,572024230469156911),(1629,118761685926095),(1630,136904097587413),(1631,32946918338680238968946732),(1632,92919001415825),(1634,972894631594926228),(1638,999917878962151559),(1639,119859250946183),(1643,999917328870793351),(1644,1360019),(1645,869298093988085913),(1647,981897982155882520),(1648,77380144857966262831538351),(1651,14227628085),(1652,9445723863223180361894),(1654,122060489294039),(1655,1482918),(1657,16712081577),(1659,131956831363177),(1662,990910129817165977),(1663,14698610903),(1664,87971198992405),(1665,140203907653852),(1667,104457631604756),(1668,1153058958325833902),(1673,292749920375586836),(1677,972895727750684807),(1679,16174817433),(1681,9223881000793783410705),(1682,75566682310035130728202418),(1684,1409193),(1688,1076422440597127248),(1689,47833453633555),(1690,56630687506451),(1692,1031444175731146949),(1696,109413353537668),(1697,121510330744928),(1699,140202900865202),(1700,92365486825505),(1701,54432000286740),(1705,116560313360519),(1706,62129185644621),(1707,140202431144134),(1708,3837386691973973835783),(1709,436899746758762513),(1710,131956697145449),(1711,131951059804241),(1712,140204444598494),(1713,53332421533776),(1714,508963937866604583),(1715,2292184663457042605729569818902594),(1720,1022438075987951764),(1721,53332622811168),(1723,977398225181523992),(1727,1121515609998917656),(1728,9187559531922454118424),(1736,130857387729065),(1737,75566055071195379098886291),(1739,1143983578141630485),(1742,3910970977696532979718),(1743,508967238012510256),(1744,119860593524832),(1747,122060287959187),(1748,1153051261207675068),(1750,140753327849651),(1752,116551789518869),(1755,105565801316527),(1759,1148543264204030016),(1760,119687567288493311217205314),(1765,436884902144081945),(1767,14462715784781162397702),(1768,572010484292018208),(1772,103908211408944),(1773,1040453574143393927),(1775,14905541226988472623148),(1779,15089828501747556081668),(1781,572019281593294880),(1782,1085497268072390852),(1785,121510330744860),(1786,106113677393944),(1787,2271793298505211346584496205070345),(1791,122060287959206),(1795,436884902143983641),(1796,15089914069593136472110),(1797,572013783833829438),(1798,140754267504701),(1802,126457663250599),(1804,572019281996062807),(1805,292766964684947476),(1807,495453140528382039),(1809,896286152419237989),(1810,454910295635566612),(1811,572024229798355023),(1812,69825901322327),(1814,4021845109568224796722),(1815,468427692728123400),(1818,3837377684776531107872),(1820,508967238012370989),(1821,292763114984939540),(1824,995357646565941273),(1825,67103315894799764206452839),(1828,1035947774888738918),(1829,554003234286264358),(1830,4685981958661636603942),(1832,53332622712849),(1833,14161526950),(1835,1085493419445690537),(1840,119860593524904),(1842,1153061708514443436),(1844,864796144500637868),(1845,14905446628856040955950),(1848,122105677222655503794348064),(1849,468430992873914404),(1851,756658069416976437),(1855,140754602811582),(1856,88255274473445787856699396),(1860,4685981954812271927321),(1863,15503630505),(1868,1085495069048668326),(1870,468429893093924934),(1871,32038895686789422668619804),(1872,999912929481719953),(1875,1031448573777649828),(1876,1148545463832322223),(1879,1153058956178202789),(1880,756658070021120065),(1882,1085493419445756073),(1883,508963937866588197),(1884,71335183677959147806695588),(1888,131956831748201),(1894,53331481591837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510461 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c04e80870bb1 0xb1c32e84a6850b 0x13ea14dcecd0e16 0x12e424c89c91812) (w 0x129a14ec78f01fe 0xc4c17687d91796 0x2dec5ed8059054e 0x1f441cb84fb095e)) (q (w 0x3b341b9804b0f9e 0x1f0c3c7826b006e 0x1f040b4829d0f8e 0xd5420287c900ee) (w 0x1f641c3801e8587 0x1f545bd8bab1436 0xe7c0878419017a 0x2e41b983550586))) (q (q (w 0xdc26487c90096 0x1f0c202878f04d6 0x1f040b4829d0f8e 0x1ac16e401f80ee) (w 0x13345e5829b0d9a 0x1844d38bab0fb2 0x7c1ce839b17e6 0x1e3c766826b006e)) (q (w 0x1f3c0b487d10f86 0xdcc03b87c10096 0x385200fc4050f92 0x1f6417682a70372) (w 0x1f1c3858285094e 0x1f443e189e50966 0x1f2402587cf06e6 0x25cc3ea8d73080a)))) (q (q (q (w 0x13e420784f7095e 0x1dc3e08169003e 0x443eb401f8f1e 0x338433a404b8f9e) (w 0x16452a406b8b96 0x16623e8dff0902 0xda03bc4cf063d 0x1394730426b9122)) (q (w 0x87c50f81988537 0x9fa0ccc321064e 0x16dc2ed429d9a6a 0xb76346846a8587) (w 0xbde0ad80cd143d 0xda17dc9d90211 0x3b401b41898312 0x3c614080f081db))) (q (q (w 0xda07ac28101e9 0x3a401b40e381c6 0x9d613a803681d3 0xda175c28105d5) (w 0x257401b43039332 0xe1e46e803686d7 0xda202ca81006d 0x8c401b4463927e)) (q (w 0x11ae67e80368463 0x36da238c2811aa5 0x33bc01b44918502 0x145e74780368933) (w 0xda2adc711006d 0xa0467445639d6a 0x16fe1408e688b67 0xda042c2810109))))) (q (q (q (q (w 0xa04016417b82f6 0x176635f8036805b 0xda0a3c281028d 0x14a401b403d807a) (w 0x11d623a80368503 0x274201bc291006d 0x8c148c44b0c1a 0x19c10a4023804a)) (q (w 0x15b41e28a78842b 0x112e10a875a878b 0x69a294ce731071 0x137433941a78d16) (w 0x35cc38745db8c72 0x40606881010d32 0x132422d83d90b19 0x33fc23e8d431b42))) (q (q (w 0xf6621c8aaf1976 0x1f2c20e81250eb9 0x1d722c6c55f0bce 0x1a345da879d042a) (w 0x121c3be858d10be 0x20dc557826b07b2 0xf662f288470ffa 0x37d40b78975196d)) (q (w 0x1d7412d833702ae 0x2abc13581250eea 0xa8a092c3d90f96 0x1ff21ecc1ef04f6) (w 0xbc410f8227024a 0x201a092c2ed0436 0x15742af87ff0466 0xff2113c0111012)))) (q (q (q (w 0x1a3419d42338d02 0x163605e898687fb 0x1c843ad8075187d 0x1c6c42a85af108e) (w 0x212c42e88510aaa 0x17863fd88530022 0xd6c3cd80db137d 0x329c42485e1106a)) (q (w 0x21422f0c853108e 0x35fc3cd8a0d19e6 0x211c3fd85e101fe 0x23d423a45e190a6) (w 0x11d62f0836b04ea 0x1f2423a81a710a5 0x27d40d185f888eb 0x114649d84508347))) (q (q (w 0x1a1c180884f0f91 0x1ea2f0c8510ff6 0x66a03dc9cf0b36 0x11ba0cdc43d0876) (w 0x133c2d8837f1466 0xcbc2528e6086ff 0x1a8a197cc4505c6 0xcbc627443b8092)) (q (w 0xa6e26f829a865f 0x1f22237cc9b0fb1 0x1f52197c473065e 0x602252c17114ba) (w 0x12943a741818832 0x1e3c0c0846d042a 0x135c50d41818f96 0x57421a4285850a)))))) (q (q (q (q (q (w 0x16c616a84a5819a 0x1f2c3c784730f86 0x2eb22f6c1810f82 0x313c4b9801f0992) (w 0x11cc3e482850faa 0xa163e5878f02ba 0x157c4b9801f0de1 0x13241bd45f582ba)) (q (w 0x7c086848304fe 0x17de0ae87c30fa2 0xcbc2cd80370c61 0x1f542f682e3188a) (w 0x1f2421c878f0bea 0x2b5a2fcc7cb08e6 0x17dc0818af9009a 0x286c05e80cb017e))) (q (q (w 0x1f2421c878f0372 0xa143ec85f908e6 0x7ba05fc7c30f96 0x19446ef863703e2) (w 0x6c43e78463094e 0x1c2c3948a91036e 0x29c207839500fe 0x2be427c84250b42)) (q (w 0x276c03084c90536 0x120c17d805d00ca 0x286c05f810f1d9a 0x17e400f81b91606) (w 0xa143ec85f50faa 0x5740c087c10bda 0x1f2421c87c30fa2 0x2fe3c787cb08e6)))) (q (q (q (w 0x11ac1eb829b03d9 0x1f2405f876f080a 0x37440cc40cb88e6 0xb540b18b03193e) (w 0x2f4662829a8303 0x1f44065818108fa 0x1dbc24384390f86 0x3b3423987c9017e)) (q (w 0x11bc3e5878f02c6 0x2fc3b784730f92 0x194401680368197 0x140c26186350e26) (w 0x3114197859b0c62 0x121c2a582e3189e 0x11cc3e480bf0ede 0x5bc17c814c805b))) (q (q (w 0x394097847f00ae 0x17fc22e81e9103e 0x2614389843905ba 0x1f0428587d5090e) (w 0x1f2c05f876f0196 0x328a01bc4730f92 0x5bc59a811906e6 0x33340cb8a2f06aa)) (q (w 0x1f0401b8a1b09ca 0x1dbc243802d0196 0xb623987c9017e 0xb43eb848518c1) (w 0x443de87ce806f 0x15c61a87d480af 0x286c22d8d390f9a 0x139c26f84e50fb2))))) (q (q (q (q (w 0xdc1b984850872 0x10e423e802d0fae 0xde01687d7090a 0x15e016871b0fad) (w 0x15c245897d0edd 0x12bc50d85c90faa 0x1f0433e8d61012a 0xb43eb87cb0142)) (q (w 0x2fe63187d480af 0x443e780cf04aa 0x1f6401687d70f92 0x15e3e5803700ae) (w 0x32e02b84c51925 0x1f243ec82550f95 0x1f5c00887cf006e 0x16946494119805a))) (q (q (w 0x1f5c08c80cb115a 0x1f240678057005a 0xb43eb80bf006e 0xb601b87c9019e) (w 0x2ea01bc5531665 0xdc2c886511742 0x28fc31586050f96 0xb43e380a10fae)) (q (w 0x36740948274806f 0x181c176804f0552 0x1994172819f0446 0x154c7268b6f147e) (w 0x1dba027c5af0fa2 0xe3c24487cb138a 0x28fc301804f0fae 0x1f242d7866505da)))) (q (q (q (w 0x13e01687c70126 0x1f0202bc2cd16f9 0x17747608037009e 0x3ac43e340378a5a) (w 0x1f52027c7cb005a 0x13da05fc7c11a3e 0x270c05f878f13f6 0x1f1c01b804f0f96)) (q (w 0x3ac43e04037805a 0xb43e3803706be 0x3ac43e540378f96 0x13e01687c70f82) (w 0x2f1c44282e71891 0xdc3e7804f06be 0x16441e087ba806f 0x2dc20c8bf91ace))) (q (q (w 0xf7426684d30faa 0xdc28387c306be 0x2fe2027c02d0fae 0x39dc22a40bf8832) (w 0x13c3e0802d0f8e 0x13e2d685030022 0x12e422680db0079 0x140c29183550f1e)) (q (w 0x7ba065c02d0f8e 0x398431a85c714a6 0xe1406585a70b4a 0x1f2c281804f0a82) (w 0xd540bf8290809f 0x32e06a85230a4a 0x1f1c3e08e770f95 0x156201ec03d005a))))))) (q (q (q (q (q (q (w 0x132417f82a70a76 0xf60278037007a 0x367a027c70306c1 0x122402c4119848e) (w 0x1b6c5c9897c80b3 0xb43e387c30fa2 0x1dbc08c80a10f82 0x155405087c100b2)) (q (w 0x1a202cc7cf0b5e 0x41c010809706fa 0x1a9c2268ad90736 0x1b4425b83570942) (w 0x2fc6cf81f91ace 0x133426980590fae 0x1f1c3e187d10832 0x16bc2aa84c9005a))) (q (q (w 0x141c01b87cb0f9e 0x309c1444059807a 0x1f0415682b508da 0xb43e38acf172e) (w 0x25e3e785af00d3 0x4661618d651c95 0x1f3c2d785550832 0x4662d781188253)) (q (w 0x25c02c81290f95 0x17fc3ea4059807a 0x376204bc21b00b2 0x392c2cd8651043a) (w 0x1f0417886610c56 0x16ec02c87d5012e 0x146a04bc03d0f9e 0x18ac094c6510596)))) (q (q (q (w 0x12e40a0412f8cc2 0x5b40a8878f0246 0x23c40fb82450e9e 0x1f0c3e8831b0942) (w 0x48e176802d0f8e 0xb2c0918d49064d 0x120c0cf82948247 0x48c32886130a3a)) (q (w 0x4bc176822d0926 0x1f3c3eb855700d2 0x10541cd4069805a 0x1e4190412386ae) (w 0x48c4788d4900f3 0x1f0c3e8848306e6 0x1f1c3e785570992 0x197426984cd005a))) (q (q (w 0x124c00f847a825f 0x184c3eb802d0ede 0x1f5c309812e803f 0x374140836a825f) (w 0x2f2c362812f03ba 0x7c24183730246 0x13243e187d10c26 0x1f1c3e787d70aae)) (q (w 0x1a432e8129005a 0x7e26984cd0992 0xb2c05d80db0765 0x261447689c30f1e) (w 0xdc283801f0f82 0x155c04b802d0f8e 0xf43e78c630fae 0x7e02c87d50b36))))) (q (q (q (q (w 0x36c650860d0271 0x7e00f87ca80b3 0x1a659b821d1c95 0x25e25884b7058d) (w 0x340c047c08f0fa9 0x7c3ec835f0f82 0xdc3e187d1012e 0xb43e3801f08ca)) (q (w 0x178c27e8962812f 0x3b042bd8c4313e6 0x132468185450faa 0x7c3ec803d0f9e) (w 0x25c207803707e6 0xb43e384d90f96 0xde016822a803f 0xfda01ec4410905))) (q (q (w 0xac0c3842f06ae 0x166c0358462812f 0x10643ea867f14f2 0x1e3c0b184fb081a) (w 0x18cc3e5801f095e 0x37632a835f0f82 0x36c094c2d50765 0xd7c3e0802d0f8e)) (q (w 0x12bc06e878f0caa 0x7ac2be40dd803e 0x113428a8096825f 0x1a6c1d981fb12da) (w 0x1f0c3e8878f01b6 0x1f2c00f84af0a0e 0x3743ec802d0f8e 0x377c4c982ce812f)))) (q (q (q (w 0x1f4423687c102c6 0x1f5405b8c648273 0x4f40ab80b794ba 0xb5c10181270f82) (w 0x4e40ee81f50402 0x1c2c2188605012e 0x11341ab86e70d7a 0x14543e889e3085e)) (q (w 0x1f1c3e5801f095e 0x1f0c06e87d9005a 0x7dc05b87c08273 0x50c0ab8163040a) (w 0x2de0ee8127027e 0x1f04093cddf1969 0x1af409c80b708da 0x10bc1ab86e70e16))) (q (q (w 0x1f444f1844d0862 0x12bc28a80970f86 0x3743ec87cb003e 0xdaa05bc02d0f8e) (w 0x25c3c780b7017a 0x12bc631808e812f 0x2843e087cb003e 0x87c4b0401f812e)) (q (w 0x23e0b48dcb064e 0x1f34615854d0095 0x13a04bc7d5003e 0x354210404f8dae) (w 0xe8402486928143 0x6145a181230d82 0x252c01384311682 0x2c044ac8515089a)))))) (q (q (q (q (q (w 0xfbc12b804e816f 0x14440ca8603096e 0x12a06ecb010936 0x7c3e682e30aa2) (w 0x1f0c29b83e90097 0x1f1c25c801f0f9a 0x1f2c3c78163005a 0x36c05b41398bba)) (q (w 0x3740f3898703fe 0x1f041af85370096 0x1f443e584b90272 0x1f3401687c70f86) (w 0x177401b878f003e 0xb450687c6806f 0x1f2c01b87d50f1e 0x1f5420c87ca8097))) (q (q (w 0x3642c740b7806e 0x12e428a8987088e 0xe6c1d080490f96 0x25c01687c7016e) (w 0xd7c3e8801f0f9a 0xdc3ea804b0f82 0x7c3e685370f1e 0xb6127801f805a)) (q (w 0xde6d889750ef1 0x193a025ccc1003d 0x25e3198afb0922 0x7a05bc18d003d) (w 0x9543c340d999e6 0x140c72b801e81bb 0x4f62b7801e8273 0x7a0a0c55b003d)))) (q (q (q (w 0x8421d4143835a 0x356a010c3a10736 0x1d400f414d883e 0x1d64049875a80eb) (w 0x6060268af882a3 0x6161d683b7098d 0x18cc33a8235119d 0x19f406c80110c22)) (q (w 0x8c423141958626 0x6244ad826a832f 0x65e0cb801f0606 0x67c2b88a471091) (w 0x15542d781cd03ae 0x9744de80111096 0x5a44fe875b1a52 0x11d43bd80cd0596))) (q (q (w 0x2144694820d0c3e 0x215400f80d90f36 0x9820d6c197032a 0x1a2c10a875b05f2) (w 0x1e6c0cb82df05ce 0x11d43bd81ad0ff6 0x143c2f141ad8c3e 0x6b60d688468363)) (q (w 0x1dec560844b0f35 0x6b40cb861f08ea 0x329c42441b78d16 0x1dec22180a1091e) (w 0x2134408861f08ea 0xe62d380388143 0xe20dccd29003d 0x6e42d3818d1d72))))) (q (q (q (q (w 0x20d40d68571194e 0x65c0db87fb0142 0x214400f819510aa 0x2a9c51f403981b2) (w 0xbd2050c5af0bc6 0x155405089470b26 0x212472085af0832 0x204442681690072)) (q (w 0x364428819510aa 0x1fec0d680111096 0x11d43bd8197036e 0x7a01cc8470c3e) (w 0x15a400f40a19b22 0x6560b68ea0831b 0x7a0d6c1d7003d 0x1bc00f41898312))) (q (q (w 0x6de2b8801e80df 0x7a0dcc16f1a35 0x5bc08b41af835e 0x210453d8d9e83af) (w 0x229c42141dd908a 0x7360e6801e83cf 0x7a0d4c1a9003d 0x10a401441e9994e)) (q (w 0x4450441eb9116 0x69c00f41f98912 0x74e0e9801e834f 0x7fe26284c3002d) (w 0x862100c2ad172d 0x49465c420384c6 0xbdc10f87b2824b 0x42419380450642)))) (q (q (q (w 0x81606682d5021e 0x86e24f84c5174d 0x8762aa855f10ed 0x87e4aa8a5f0ef9) (w 0x2260448907003d 0x7a115c075022d 0x6ac00f422d922e 0x8c6480801e8357)) (q (w 0x8d62a380130d61 0x2c5a127c00d077d 0x138c22942578c66 0xd6c1d4426189ba) (w 0xe9c5f983f30486 0x10d417a82c7059a 0x10640b484f9143e 0x90e2af80d50052))) (q (q (w 0x7a131c56f11a9 0x2dbc34e41d183a2 0x165c5a0872f099a 0xa062b9801e84d7) (w 0x9aa142c581078d 0x132411a426b818e 0x3c423084af09ee 0xeec1da8351069a)) (q (w 0x6c0ae80ff075e 0x8d40bd801e846b 0x343a1874905fa 0x8d622f80ce82f7) (w 0xbf437a8743040e 0xeec0bd87c5069a 0x1d0a103c3af076a 0x2ec1e28c67046a)))))))) (q (q (q (q (q (q (q (w 0x5ec3e2820701e2 0xeec1da834d01fe 0x5ee17e868d075e 0x20bc00686ff0e85) (w 0xed40bd8cdf034e 0x1f120bdc3af0776 0x1bfc3a1800d061a 0xebc1dd83b505fa)) (q (w 0x8d667982fc840f 0x8d4067856d00f5 0xed41dd800d0f8a 0x260203dc2fd075e) (w 0x3922067c6890502 0x1b1c60984ff0a2e 0x12cc20783970756 0x1acc26484f709f2))) (q (q (w 0x157408780651d9a 0x1c9c00f85630e56 0xeec1da834306a6 0x33c4178169075e) (w 0x1d2417e82070e8e 0x1d0c00d817b0e62 0xf8c27b423580f6 0x5ec398874902d2)) (q (w 0x1ec3a182070e8e 0x8d405e8461095e 0x7a11ac34d06a2 0xd341a982fd04c6) (w 0x3346f9846084c7 0x2f2c4f84291817a 0x38d41358e6b0a9e 0x157427f87151802)))) (q (q (q (w 0x9ac0d08e4884d7 0xb546f98b9f0e76 0x7c022808f0596 0x98c395810f0212) (w 0xd0c1a98727060e 0x5a41d783bb069e 0x1d2417e80cf105e 0x5ec398807b0e86)) (q (w 0x81c3a382350522 0x1ee1a68351076a 0xebc1dd84590a5d 0x1ec07f8493076a) (w 0xca400d408f8c3e 0x1cc200dc07b0e5a 0x337c17e801b056e 0xed41d783bb011e))) (q (q (w 0x56c21a401b803e 0x6c3a4408f85aa 0x6c06c87c48037 0xed41d783bb05fa) (w 0x33e04982988037 0x18420bdc63d0b8d 0x24c00441a18022 0x81e0088be48013)) (q (w 0xd8a11ac4410951 0xd2405542638022 0x1a611080688157 0x8a0d1c67f0345) (w 0x13fc1ff402381a6 0x88612d801e81a7 0x7a12dc25d003d 0x62c00f425d84be))))) (q (q (q (q (w 0x97e132801e8317 0x7a132c267003d 0x9a400f42678aca 0x6ee0dd801e84d3) (w 0x7a129c253003d 0x70400f425184a2 0x1ce039801e8383 0x7a038c071003d)) (q (w 0x70c00f406d80da 0x6960d2801e8387 0x7a0c9c193003d 0x73c00f41bf837e) (w 0x7e0ea801e839f 0x14ba0eac583086d 0x1ec1da83bb0d62 0x221203dc351075e))) (q (q (w 0x9d430e807b0992 0xd441a985d90e76 0x99400f401b8036 0x9ae0a182a680f7) (w 0x74214acb3706e9 0x9a414cc143031a 0x97405b81d08537 0x73a15bce99056b)) (q (w 0xb3e1328bc7016e 0xc416bccd90035 0xb7e03982d68063 0x292142c3770509) (w 0x1f603e825b00e2 0x33416a83050409 0xb8e0d5801a840b 0x17ea0adc15b0409)))) (q (q (q (w 0x3541d942e5827a 0x13e42698b9285cf 0x94c0f742f789f6 0x70c16b425384ba) (w 0x29d20e1c07300de 0x343bc42d78286 0x444006846885f7 0x1864530430588ca)) (q (w 0x50c15382a505da 0x10e412c8c60860f 0xc3603a811e84b3 0x126024804d0215) (w 0x318218dc1b71425 0x64c4a1432f9872 0x2eda1a1c2670a06 0x21cc17484c9033e))) (q (q (w 0x1a0c09043498b5e 0x7c13d82528243 0x327c3ce434d854a 0x243c5ca814e869f) (w 0xd3e05e834e86a3 0x486620816d0241 0x31821a9c4011c29 0x10e4197435f9c46)) (q (w 0xd8e0298c60865f 0x2a921bac14305bd 0x1d2413e82a5033e 0x21642a8806f00e6) (w 0x231408e43778022 0x7a442b8377085a 0x48426d875c871f 0x1e7415382d505da)))))) (q (q (q (q (q (w 0x1a0c07681570356 0x69c3fe811d023e 0x217c0f4885706ee 0xe3c41b8a0b0502) (w 0x486049883681db 0xa9c15281b3003d 0xa9c0d281ee8367 0xdde40b830b04f6)) (q (w 0x234c467827d05c5 0x3b42458120871f 0x16bc159814e81db 0x53e0a18ab88243) (w 0x3b607685e510c1 0x7e0a1818d003d 0x203a159c27d10d1 0x1c6c33e837708ae))) (q (q (w 0x217c2aa812110c6 0x11941e7837901b2 0x11821d0c01110b2 0x13141b481a51ca6) (w 0x19f41898c550342 0x191c6b841a181b2 0x250c1b686250a56 0x6841e741b7836e)) (q (w 0x6da0d0c3a108ca 0x218c70c88570326 0x4442c83a10342 0x11941e780d910be) (w 0xde42aa81208327 0x64e0c9838e8243 0x217c0c9812110c5 0x486008885901b2)))) (q (q (q (w 0xae20c9c1b303a5 0x13746d041a189a2 0x74e1fc84d4836f 0xbe215ccc1b0905) (w 0x6fc3a241898312 0x50c1f38da8837f 0x1ae41ef82a50356 0xbe416e85a30406)) (q (w 0xce2101c2650672 0x1aa1b6c30104ca 0x95c325846307a2 0x252035c6330b42) (w 0x135c0438d43036e 0x1e741ad8500836f 0x6dc41b825790ae 0x1e721d0c7fd09d6))) (q (q (w 0x20dc3fe83a100b2 0x176a02cc4eb036e 0x1ac2318b1f0b96 0x26ba0dbc9c109ae) (w 0x36c10683a1827a 0x130c57187f90b7e 0x1e4c257859b09ba 0x196c0db89c11a06)) (q (w 0x6ec5ba8252841b 0x4f41d08601016e 0x21c1e887f901b6 0x12bc2cd820d163e) (w 0x270426b8d030f26 0x7420dbc65b036e 0x2eb40c841bb8316 0xfac6344191871a))))) (q (q (q (q (w 0x74627f83c71ce6 0xdd2106c0cd1a0d 0x994129c01f00de 0x290c1a98da68743) (w 0x1cc08a82df0036 0x6fc101411580de 0x6fe0d28aaf0eea 0x185417c832b1d5d)) (q (w 0x6fc15282a7039a 0x6fe1328a5d022a 0x74c15c42038742 0x5c00c801a83a7) (w 0x97430040138026 0x399400bc13d0b3e 0xce40c483028033 0x26a0c4c2650176))) (q (q (w 0x232c11f80a307aa 0x32a204dc5ad0476 0x67c539423b89ce 0x13f423c82a50cd6) (w 0x149215cc6190c2e 0x351a16fc5a7016e 0x6a181c27d0882 0x6b2037c06f00e6)) (q (w 0x8ea105c20b0422 0x305420842118c66 0xc4c469896f0462 0xb8a1a9c63309ce) (w 0x1c920d9c1b30316 0x82412d86511abe 0x18cc18181b3035a 0x33dc15c83770416)))) (q (q (q (w 0x20dc12b87fc8367 0xae41a982df0366 0x4540ab837719ee 0x13ec25c87a0822b) (w 0x216443a883b0832 0x4561088157022a 0x1ba0d9c1c3023d 0x70e469811f04fa)) (q (w 0x5441948d231081 0x12340e1816d0812 0x33dc08a84eb0bbe 0xdaa08ac61f0c66) (w 0x3a417140e381c6 0x454071836b0932 0x3a647b832081c7 0x64208acc7d0485))) (q (q (w 0x120430d840308ce 0x139c189847d12de 0x38c30f84930c66 0x2cb406a81148387) (w 0x2144408883512e6 0x195c2e7411582d2 0x8141bc84cb0413 0x33c1bf897312fa)) (q (w 0x5a408a80930612 0x177c0c184ad04f2 0x38c67b81c309d6 0xbb473840e3870e) (w 0x233c0d28afa822b 0x1fe2071c0e30626 0x3b442341838b9a 0x44e08983aa8387))))))) (q (q (q (q (q (q (w 0x32606484450041 0x7420fac1f50519 0x2f4c6d642119602 0x19fc5a682a30992) (w 0xbb470683208487 0x18cc1bb85a30486 0x1d6a121c0e30cfe 0x187c1c5848d061a)) (q (w 0x90c0b5c16b02ae 0x62121c0e30052 0x307c27d84c9081a 0x19fc68184af031e) (w 0x24c0b5401991ca 0x6607182430032 0x4d633f813d0269 0x10220b5c35b0421))) (q (q (w 0x84607183290716 0x135c1d1806b0025 0x5ac28c406b8cfe 0x20440b481350942) (w 0x844035877b1096 0x187c24980e30bba 0x2aea035c0190052 0x5c1e18c1f0992)) (q (w 0x135c00983d1031e 0x152c33f8d030cb6 0x212a00bc3a311ca 0x124c04980170aae) (w 0x38c00c806b0c3e 0x661c580e2802f 0x38d4114864918f5 0x4d403b80df09fe)))) (q (q (q (w 0x155c1bc85dd0caa 0x6441a880d1186 0x5e00b883b01c6 0x48c58f83731aad) (w 0x1ffc58081d10782 0x19fc26b81b712ee 0x60c3fa80e30bba 0x5c3fc88010aae)) (q (w 0x174c33f8058802f 0x21642ab8029108e 0x5e0718017106e 0x18c54240199622) (w 0xacc03788b280b3 0x9dc10a815080c7 0x18c3bd86810812 0x6467b8029002e))) (q (q (w 0x18e00c861f091a 0x18c2ee80930bc1 0x18e00c8017062e 0x10641cf805d1165) (w 0x1ae2ab8379106e 0x25ec12581070389 0x37041a283c900b6 0x18426586a30dc2)) (q (w 0x268c6998067053a 0xe7c012806b0ef2 0xc5c20c837f0af2 0xde441b880d107a) (w 0x8343cc40258aae 0x1de417f836d0596 0x2104132868711f2 0x18c41d8835004a))))) (q (q (q (q (w 0x6400b861f091a 0x291c2d681da804b 0x29d40a0819f1092 0x212c01482750176) (w 0x9400c8cf70052 0x1a1c0c4405b802e 0x16e00b802500b6 0x5040cf85c11071)) (q (w 0x20d413a80bb14ea 0x9400c805b1076 0xf2c5a04017802e 0x20344bc8529018e) (w 0x960e1877c8033 0xa5c0a183750325 0x233a02dc2670a06 0x4ca031c0170286))) (q (q (w 0x140c16f830b1ca6 0x1ae0a182671d52 0x19fc4f481a311b5 0x8cc09940778b86) (w 0xb5c1888e530c32 0x2ee34083010286 0x2a42063c55f0f0d 0x37e1c481af00da)) (q (w 0x195c71a85ad05c1 0x143c1f040e3882e 0x22c128823c8247 0x4d62e881a9062a) (w 0x8ba0a0cb5515f1 0x234c30a88cf0c36 0x60e0338df682d7 0x626036807105f9)))) (q (q (q (w 0x1dac33c82d50331 0x2c2328091017a 0xb020d1c1ed0f0e 0x10e40d18b7b06aa) (w 0x13ec2578973092e 0x68e0f687870832 0xd545bd81470321 0x12bc0d183e517e6)) (q (w 0x1e1c20c861f09f6 0x33dc1c3806303da 0x6a60ab823a8347 0x9620d1c6330346) (w 0x139c0d141af890e 0x15d405b8ea68347 0xddc6a081930c32 0x3c63083630356))) (q (q (w 0x187c1f38487002a 0x18c0f6826100c6 0x540d1877c802b 0x2dec1aa89b08347) (w 0x16640dbc191028e 0x120c4b783730806 0x18cc67b84390c3e 0x1e9a0e2c38700c6)) (q (w 0x83641481d1840a 0x11940488387038a 0x139c0d18169002a 0x716102879c802b) (w 0xe1c40a84650122 0x540d186330352 0xdcc20181b6802b 0x25ec257848312de)))))) (q (q (q (q (q (w 0x1ff440384390c3e 0x68e67b806303da 0xe1c0d181571951 0x545a980150c66) (w 0x130c00940158caa 0x68e04384d7013a 0x54a00acb110029 0x59c65b41538172)) (q (w 0xe2413e801a8353 0x6de0a184830552 0xb1c1368e2d13e5 0x25142d685e3054a) (w 0xb5465a849705da 0x1dac33c897309f6 0x1954035877f043e 0x2c23280910286))) (q (q (w 0x1df400a87870832 0x84603181ed0ee6 0x16a45bd8d9308a5 0x6c16581cb17f6) (w 0xbb418583891b96 0x10e430f81b70906 0x166400a806b0c66 0x48c349422980c6)) (q (w 0x16b438e89f30bc6 0x1844b784c1058e 0x25cc1fa80e3092e 0x39c3cf841912fa) (w 0xf4c114801d1902 0x110c32a861f02d2 0x119404881430872 0x5403586330422)))) (q (q (q (w 0x6da071c0630b32 0xf82091c4390626 0xb1c57c83f30362 0x18424183730736) (w 0x25cc1fa81090966 0x2764066867912f6 0x1064091801d0f26 0x195407187f51b7e)) (q (w 0x84423280910872 0x76031801500d6 0x1ae3fe83d30f39 0x84400a8143003a) (w 0x201c1e987a6803b 0x84400a8143003a 0x38e29f84fa803b 0x5421c81df0039))) (q (q (w 0xc040b5401d80c6 0x349200ec015003a 0x150c00d866f04fa 0xd0c28181b7052e) (w 0x50c00e854b1aba 0x7603180150872 0x1f603e8145013d 0x5400e81430931)) (q (w 0xe346678154802b 0x68c00a401d8172 0x3ac00d401580c6 0x51613581ae8247) (w 0x520b5cd3916f5 0x241400d401589ce 0x6c65e589728347 0x202c42283290f55))))) (q (q (q (q (w 0x12e417a879283bf 0x2b3c22742118942 0x29ec3cc8069048e 0x8440ee87f91076) (w 0x25cc13c81df09a6 0x2112114c41909f6 0xdf4142422f9376 0x92c1ad87bd00b2)) (q (w 0x4646cf8e391ace 0x1e8437280c90b5e 0x106425084b91726 0x1ef46068a4680b3) (w 0x12ec3db8aa30d9e 0x1e6403480bf1c72 0x1640ee883b14f6 0x8a418b822f09a6))) (q (q (w 0x9e420c897309f6 0x1324021838080b3 0x36c4f285150afa 0x210444487a70972) (w 0x5413c843f076e 0x10e24a801500b2 0x77600a822f09f5 0x75c13385030bdd)) (q (w 0x12e410889570f3e 0x1fe20ebc9730832 0x75c17a8229829e 0x1bc1f183730cae) (w 0x9e46ed812b0906 0x13ec26484af1246 0x10fc20c81dd12e6 0x16c435412b8086)))) (q (q (q (w 0x1e9c25c80db130e 0x10e021812b1082 0x1de43c3841912a1 0xf2021c00b0086) (w 0x174037839f06e6 0x120c2038548807b 0x50c15289210c32 0x1a4704412b870a)) (q (w 0x287c6ef8321064a 0x2224117897a83af 0x162119c01503bb 0x25cc27d84970256) (w 0x8ee00580150832 0x234403825f0145 0x357c64f807502da 0x25b427d860d081a))) (q (q (w 0x1e1c3d384b901b6 0x10c009823b1082 0x11440c383e08087 0x8c03081f504fe) (w 0x43c21a8bcd0d8e 0x106406a8b2d05ee 0x2364b984d3191a 0x1b0c13f858b07c1)) (q (w 0x8c2698bcd08a2 0xe5c02a402380c2 0x114a02ac4f9081e 0x164240838519da) (w 0x25ec4b984c9092e 0x10d211dc015191a 0x1e9c25089e50046 0x77411d88411052))))))))) (q (q (q (q (q (q (q (q (w 0x124c13c8db1021e 0x119430f804301fe 0xbfc1184043802a 0x2c0a782108477) (w 0x8a44b9841909f6 0x25cc17a84cd00b2 0x336a108c00b002a 0x28c040808b155e)) (q (w 0x5b4403825f014a 0x10346af8c9f00ea 0x36c4b684fb0c1a 0x21043c387a70972) (w 0xf0411982790422 0x50c17440818086 0x10d402c86f70b6e 0x2345e584cd0f32))) (q (q (w 0xf042328c8d12e6 0x187c07f84930086 0x2040ee82791b62 0x12e45c44043802a) (w 0x10c42088290f4e 0x424087806500c2 0x10e23280811b62 0x50c1a68cd900dd)) (q (w 0x181c14a4059831a 0xd6c19282411d02 0x377c1668e6b06ba 0x75c50f819906c2) (w 0x128458283ab0192 0x61c34d408189f6 0x2eba045c987143e 0x3562064c70b07f6)))) (q (q (q (w 0x181c30585bd06fa 0xc22281f3050e 0x3241698a1f064e 0x1c2c39f83ab09ee) (w 0x128458284f9081e 0x10d404880228007 0x43c2508c8b08ca 0x1d2c02a402381aa)) (q (w 0x1a3410140238046 0x15600a878b03be 0x12e43c98d1f0ed5 0x1b142ee84fb0102) (w 0x1c1426684d30e16 0x206250800b179a 0x1d3462380bd0455 0x1b14194808b0ed6))) (q (q (w 0x4bc00084cd0e16 0x2c26984a1179a 0x1a6c27083b28117 0x1e4a0ebc0db130e) (w 0x7760eb8c4714ba 0x22c0ee81d70ed5 0x106c276812f0002 0x1c2c5e686c50102)) (q (w 0x134c250800b08ca 0x2440218055099a 0x8dc1a0400188ca 0x5cc34680a307fa) (w 0x1e4c03a82690103 0x103420d876b0e9a 0x1d2c27c89e50006 0x5400580550002))))) (q (q (q (q (w 0x15f2000c0430bba 0x8c441822f177e 0x43c03280610942 0x600a80011b62) (w 0x7c28380191075 0x840f98365007a 0x8fc6ef80c501ae 0xb5440d83210332)) (q (w 0x1bec5e584c90bba 0x203426983ab179a 0x1e647668b03107a 0x2e62001c015108a) (w 0xbbc6ef80c503ee 0xc190819909da 0x347c3fc82d51036 0x2f2c26986e70d7a))) (q (q (w 0x2c0c766880d107a 0xe3cc8015108a 0x32450f816d1a01 0x1e64581880d107a) (w 0x6603a8015108a 0x9a400c80810ff1 0x106c207875900ea 0x3b3400184f9081a)) (q (w 0x1a3413b40038f32 0x23c10a87f90eb2 0x1e6400187791b62 0x10c2328001101a) (w 0xc744b886528003 0x12d449940038596 0xe38580030226 0x6b200cc03d022d)))) (q (q (q (w 0x6945574023816e 0x97c1538337007b 0x202c3b4804385fe 0x543d5816302c2) (w 0x293c3d0405582ae 0x18141ab805b0cc2 0x1e7c18c81fb059a 0xecc224844d0d36)) (q (w 0x322c27784cd130e 0x1d408b80bd02c6 0x20610f81570576 0xc2b385b50f09) (w 0xc5c30f86910f4e 0x1992001cb6f02c6 0x341a045c65f135a 0x28e0f882d312b6))) (q (q (w 0xc3d08269003d 0x13cc25884b7149e 0x1d40b18c8b095e 0x22c5b7821f0576) (w 0x112418c88948007 0x20405180030766 0xaec03a8117017a 0x2440ab8015043e)) (q (w 0x2002001c05508ca 0xe32040c97700b6 0x53c17f8761032a 0x17c02385350102) (w 0x10ac2418373073e 0x352c224844d0afa 0x6600c80bd08e2 0x6424989750945)))))) (q (q (q (q (q (w 0x134c26481570c3e 0x15400184ef09e2 0x6623280910002 0x1e9c439814f0f41) (w 0x11e25c879314ba 0x3d444a827d11ed 0x29405e80350892 0x1e1a01ac075022e)) (q (w 0x9a401a405f94ba 0x1aa201ac753100e 0x9ec0d281ef0442 0x20617f891b054e) (w 0x106420d840d006a 0x640ab804709ea 0xd600080550006 0x106401a805f0ee5))) (q (q (w 0x55c001804709ea 0xe00c800100aa 0xa9c30d81431875 0x124c17f891b0476) (w 0x187c00180ff13b2 0x10c3ac40038002 0x1e640b181610ff2 0x600081570006)) (q (w 0xe070805b14b5 0x50c00f8031039d 0x31c25e823104ca 0xadc403401985fe) (w 0x38452d855f0286 0x994011401f8a96 0x6944728cf70eea 0x17400f81930286)))) (q (q (q (w 0x8e06a854b021e 0x37c40380310c61 0x1d4c2af8143003e 0x8c0b380e114b6) (w 0xd60a78cf6803f 0xaac0c7805b0ed5 0x140c06540438652 0xcf4155818f0b36)) (q (w 0x10c4ec8c8b040a 0x1194048854b062e 0xe00187728087 0x11e67b805b1ab9) (w 0x5402ac68d037d 0x11c1328253008e 0x10c2a580030032 0x50c16740038002))) (q (q (w 0x57401a82ab031e 0x10c001801f0046 0x3a62001c0010a96 0x20ec0a1850305be) (w 0x2b0c2af85571082 0x6000854b0006 0xa2a001c17f07c1 0x13e200cc2891d3e)) (q (w 0x72200fc41905ea 0x1d9a011c09d010e 0x11dc15e4035946e 0xaa430c827d0a92) (w 0x10e0a181b70cce 0x3a2023c5550f01 0x1b4044405f84fa 0x1ea416a805e80db))))) (q (q (q (q (w 0x109403f806d0036 0x2c6423b80350b42 0x17e3d481630992 0xb140f781a50551) (w 0x377c0aa81f11156 0xb54282832105da 0x1c2c1db87a902c6 0x1b643f882d07ca)) (q (w 0x9a412e8175153d 0x1b42cd82e48113 0x2e41c686ab0806 0x5d40a9406d8906) (w 0xf6c190809f05da 0xb5418b8a2306e2 0x22e05c87a902c6 0x18d40bd82eb0ca1))) (q (q (w 0x4f42cd816b056a 0x6ac0298b7b0116 0x1b4007814719ae 0xc5c24180b90112) (w 0x14e011888b0872 0x1fc17682170035 0x1b601a8321084a 0x1f203fcbcb12fd)) (q (w 0x6c2f9821300e2 0x248c13e889b15d6 0xbb43e285b30552 0x1fc01a832100da) (w 0x3a640f8825d0b46 0x6340a18ddb070a 0x121c02f848300a6 0x58c16a882d10fe)))) (q (q (q (w 0x8c44583170872 0x52408f40238f52 0x1bc23e8145006b 0x1b2029c43901ca) (w 0x132458c81430b42 0x51c0788da7065e 0x8c640845d00a6 0x1ea421c816305aa)) (q (w 0xec42d581ca8047 0x79400e81e30922 0x25bc20183130bae 0x96c0dd405f8c66) (w 0x14e429e813300e2 0x17c0a181350086 0xc5c241831312de 0xb544fe87670c66))) (q (q (w 0x1ea444384e7012a 0xec5ea809e80bf 0x62400781cb0762 0x6442488251003a) (w 0x2e42eb81e5046a 0x18cc4b784030626 0x3c1a18042801f 0x25402f84830626)) (q (w 0x121c4fe876709ce 0xb5418b84651aee 0x221c44584390f52 0x10e4445890d0046) (w 0x7617a832c801f 0x3c0b1882d10fe 0x210c3d48023110e 0x1ea425c84bb0966))))))) (q (q (q (q (q (q (w 0x311c08f400f895e 0x377c1a840239842 0x167403780231796 0xafc2a6822f03f2) (w 0x12dc244831b0f3e 0x443d087a30f2a 0x8e06c84b90f4e 0x98404b85a90b7d)) (q (w 0x22b42a280f30cfa 0x87c00f403b8022 0x1e543d187a70046 0xec11784b9096e) (w 0x7e257831701b2 0x21040b184bb0039 0x7c3cc883d101a 0x12bc06c803b045e))) (q (q (w 0xcba00ec00f062e 0x5240d7401f828e 0x7c072806f023e 0x7465e8485179e) (w 0x3e257800f0022 0x6f200ec95b07b1 0x166c065402389ca 0x2f3a01dc5030ac2)) (q (w 0x7e0088485003e 0x20da021c54d0691 0x69400e401f803e 0x17e23c82a705be) (w 0x25d43ce821f1c75 0x7e00784af003e 0x1224008835f10b1 0xa0442f831b10ae)))) (q (q (q (w 0x326c431406d9416 0x215a036c83700da 0x36c16a831b1c4a 0x3c00f806d0f3a) (w 0x3182007c00f10c2 0x1ff41aa8419180e 0x200401187ff0a9a 0x8e465e8011100e)) (q (w 0x12146198485095e 0x1ff200fc0d9001e 0x193a011c7f90592 0xbfc30a82a7007a) (w 0x8c257868b1236 0x19d200fc00f003e 0xa8c15386150bd6 0x7bc5578c488047))) (q (q (w 0xa9c30a827b034a 0x2024036c2ff1236 0x2dea038c4af001e 0x2bac105802f0066) (w 0x6942ba8aaf003a 0x8ec15381a30286 0x12bc00ec2ff1236 0x7c038800f1012)) (q (w 0xb7417c822c805f 0x2024257802f0bfe 0x21840f3800f003e 0x5744bd800f803e) (w 0x21843c487a9110e 0x76036801c803f 0xce2017c98710d9 0xbfc019c2a7007a))))) (q (q (q (q (w 0x99418b8159007b 0x2b409f401f803e 0x20b4007846515f2 0x344c087804500ca) (w 0x1ea406682d502d2 0x21843c4801f1012 0x7c0b78080803f 0x394037406d9012)) (q (w 0x58c00784fa80e3 0x1ea444388610832 0x6e41f3406d80da 0x7fc02980a880fb) (w 0x7c07f8d770872 0x3fc6bb8cbb08ca 0x7c1f3843908ca 0x1cc14f836e80a7))) (q (q (w 0x97405b81ad0a56 0x4f402f830f12b6 0x210c017807f8b36 0x14c1c5884301b6) (w 0x3c00f87a900da 0x7e036801f00b2 0xbfc01e81c1054d 0x1dca017c68b0c4a)) (q (w 0xbe01787fd0b0a 0xb9a029c5890ef1 0x25ec3c387a705aa 0x4a43ce405380a6) (w 0x87c01b8053106e 0x7c242800f005e 0xde33e8b5e805f 0x14e0178c33003d)))) (q (q (q (w 0x1b6029800f0afd 0x20a423285b10f4d 0x14e029806d100e 0x1e2c023802f0691) (w 0x4402987810f0e 0xdc00f4047803e 0x4442c4037808e 0x218c0218856808f)) (q (w 0xbc01b81e9008e 0x7c42f871b003e 0x7b2017c037005e 0x1bc00881af006a) (w 0x7c017848903f2 0x122461b84fa806b 0x3c20c81f900de 0x47201bc01f005e))) (q (q (w 0xdc420886b0b1a 0xc6c244800f006a 0x7c01781f900de 0x218c2aa8348801f) (w 0x44007885910be 0x1c6c00f802f0912 0x364017801f0912 0x78c5e3400f803e)) (q (w 0x140c13381430772 0x21dc12a8860803f 0x221c00788530222 0x34c40ed402f9116) (w 0x106425788a50b22 0x21840ae897b10c2 0x22ec088821d0f52 0xbc32a888710a6)))))) (q (q (q (q (q (w 0xbe3c4800f1012 0x21dc007811110a5 0x9fc6f38392806b 0x12ec07b810f00ca) (w 0xde0b480cd077a 0x13e426584cf0411 0x5a443f882d006e 0x1064296821d0886)) (q (w 0x25f4007885306f2 0x24c4214043910e 0x3c42980350086 0xbe430802f0f12) (w 0xbc13281590065 0x43a01ac80905fe 0x3340b484d10816 0x283a021c3bd01ee))) (q (q (w 0x10c445867f010e 0xbc43f882d01de 0x3c4298789006a 0x3a62017c8610f52) (w 0xcc448540358286 0x21da016c335005a 0x13444438255060e 0x11e00788531116)) (q (w 0x382a029c0e50245 0x21b2036c88b09a2 0x29442e0854b00be 0x1b417682a7033e) (w 0x222c268805910ee 0xbc023800f10a6 0x9742f881ac808f 0xddc5a4896f07da)))) (q (q (q (w 0xa8c13e827b0c2a 0x233c0d281430626 0x3ac1b4804080bf 0x20fc62e80831086) (w 0x62c43b805f0992 0xe3c1bb814300e6 0x214c023802f119e 0x295c0e6402f801e)) (q (w 0x106072805300de 0x2182023c071023d 0x9543d5402f805e 0x1d7202fc7a70f42) (w 0x1d943b0876904aa 0xb4019406d8eb6 0x1a2c0ab872505fe 0x1272016cd5f005e))) (q (q (w 0x211c033841d06f2 0xb4012885f10b2 0xbc008806d02ea 0x357c27c4025801e) (w 0x1c606e8780805b 0x1ce008832d10e9 0x954414887b0085 0x5dc03884d100e6)) (q (w 0xdc27d40718022 0x220c444880b0832 0x5c4038878b1062 0x940ab801100be) (w 0x484017800f0072 0x96017800f0072 0xde405803712f9 0x122c6c082551075))))) (q (q (q (q (w 0x1b2038c0ff0022 0x5dc268816d1ca2 0x9423a80ed034e 0x1ce0178011001e) (w 0x3b40b6842700d9 0x44444800f08ea 0xbc0d3880b05aa 0x4423a80ed00be)) (q (w 0xbc012800f00e6 0x1a2c17f81fc804b 0x3c6f5803880db 0x1b44034073805e) (w 0x20a443d87870086 0xbc007803900e6 0x57406e8c9c8087 0xe402f80250086))) (q (q (w 0x10e0178011001e 0x220c444806d006d 0x17c021878b1062 0x3c01c80250022) (w 0x48401c4037805e 0x7f2021c02f001e 0xdc021406d8b0e 0x11a40d98a0a806f)) (q (w 0x11d4017801104aa 0xa4c0164043801e 0x134403880431082 0x3c23a8093005e) (w 0x9240208a14805b 0x69c405881b047e 0x22241df803f0916 0xbc008805f005a)))) (q (q (q (w 0xb600784750126 0xb2020c1771015 0x17c0d3804102c6 0xbc008800f08ea) (w 0x9401b847501da 0x39fc2cc4025801e 0x275a016c313012e 0xde012802f0832)) (q (w 0x4418082f30045 0x166404b40238cfa 0x8c016404189d2 0x19f400880371082) (w 0xbc01c8093004a 0x1b43b9402d801e 0x55c0ae8163036a 0x94017867d005a))) (q (q (w 0x2de41898040805b 0x102433e86550046 0xb4017800f0022 0x316c3fc4011804a) (w 0xe40d380930cfa 0x612011c02f001e 0x19f42a2820718b6 0x1324196402d8c66)) (q (w 0x440128023005a 0x36043134023805e 0x24c012867d0046 0x3c01c801101fe) (w 0x316c2044023805e 0x9433e80110046 0xe4090802f001e 0x1892007c02f001e)))))))) (q (q (q (q (q (q (w 0x1a24017800f0502 0x14d2007c02f001e 0x3b340d84011844a 0xe7c02480fc8047) (w 0x277c13f84d10216 0x1064646828904e2 0xd12012c6b5001e 0x2b640b3802d8496)) (q (w 0x94060827f1c5e 0x1b7448f85670e16 0x1b6436d869d097e 0x960078c8d0daa) (w 0x143c09d824b0bd1 0x1b7c20c836115f2 0x3a017c6970e06 0xbc28f4037860a))) (q (q (w 0x3041438027191a 0x9ca01cc00f0512 0x1b040be860f1ac6 0x358c5a84041830e) (w 0x14342f4860f0496 0x13409d83590a1e 0xe40308ad9073e 0x9c0608041191a)) (q (w 0x9bc44b82870512 0x3c20c80250c5e 0x16d4269865e8073 0x10c01b80388087) (w 0xeaa01cc0250c5e 0x9c351851f082e 0x9e14480c1050e 0x18456c850f197d)))) (q (q (q (w 0x134c3038287004e 0xcfc16180bf099a 0x3c64680390b6e 0x2843cf40398832) (w 0x7c42440438f42 0x10a026c7fb1096 0x16542894043819a 0xa1c147860b0086)) (q (w 0xe471c85ad1d6e 0x57401140398832 0x17e64686d903c2 0x61c1c187010d81) (w 0x25ec07180650cae 0x1b620c8c8d021e 0xae032802b15b1 0x1b840b3802d06c1))) (q (q (w 0x1b1c361806d0e02 0x1040c380050d82 0x106402680010886 0xa2c01585b50b6e) (w 0x1b943844005801e 0x3a742f483830496 0x23465b80e30b26 0x16dc20c800f191a)) (q (w 0x2bc583402d8b6a 0xd82020c10b15b2 0x1b8c382824b1642 0x2c46aa870b0e1e) (w 0xb40b38041020a 0x16dc20c8c8d005e 0x3c145802b0b6a 0x184024839e805b))))) (q (q (q (q (w 0x247c0168004805f 0xab416882af0562 0x7d401b805f0c5e 0x3c20c802f0072) (w 0x1c041b040058b6e 0x2a8c0c383cb0d82 0x105c287804e805b 0x181c145802b005a)) (q (w 0xcfc16184cd09a6 0x7d4646803700be 0x3c10080bf0832 0x92a002c039000a) (w 0x19c13f85e90dc2 0x25ec0718e2f079a 0x17a2015c419191a 0x1b8c307824b0a12))) (q (q (w 0x2b641ac870b0156 0xac08381670086 0x18bc1568a97123e 0x7d4646803700be) (w 0x33406a800f0832 0xe400282830182 0xae2da85b70b5a 0x2f2c38083cb06c1)) (q (w 0xcfc37486ef09a6 0x323401b805f05b6 0x804007841903ea 0x14066802b017e) (w 0x201a002c00f0072 0x160028875029e 0x33dc6ae801f100d 0x9e4002401f8abe)))) (q (q (q (w 0xd82002c00f003e 0xbd426987070792 0x3a244b981d9003f 0x3c646841912fa) (w 0x13241fa402b82d2 0xac106402d983a 0x742015c16904f2 0xac2af882910f6)) (q (w 0x16007800502d2 0x57c002814f10f1 0x1600288790286 0xae1be8061073d) (w 0x28fc71384cd004d 0x464012862f04de 0x106401585af1c72 0x17a012c00f0aae))) (q (q (w 0x46471c80250402 0x3c2ab84190b5e 0x12bc4db87a6804b 0x3c000861f003a) (w 0x14c42098576804f 0xb641ca86f7149e 0x1294087870b05a2 0x1e9c066815d1606)) (q (w 0x21440138415081e 0x9e401288070a4e 0x960078557033a 0x25cc05f83cd05e9) (w 0x5a400785af12fa 0x940b482050f4e 0x3c2ab8279033a 0x25ec257801c804b)))))) (q (q (q (w 0x4444861f02ba 0x215200ec7ab001e 0x76007801d049e 0x202c0b482050f55) (w 0x9e40128831003a 0x1600780050aae 0x140a1814f00d5 0x390a00ec00510b2)) (q (w 0x246c43982a70992 0x13ac012c5af05fe 0x1ff442f800f0abe 0x216c40a81c5004f) (w 0x218c00e8027043e 0x53c3b94005800a 0x134400f401d800a 0x10644b981d909f6))) (w 0x2c3c0801d12aa 0x31c3be87830f0e 0x7600780050f16 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,968390476238168117),(1,90713266266131),(2,1144046256948420633),(3,14563614787),(4,66527366406172),(5,548888),(6,14295179351),(7,983093),(8,4095645615356193062959),(9,14631420108),(10,17114521721),(11,140203169316985),(12,262462633466142923903941705748),(13,9798992004),(14,1144046256948822069),(16,123616502338688522714783762),(17,1002769819385372382694190874653),(18,7932969216249762218087),(20,66527433515093),(22,532377689335602946715880136712),(24,91270539190406),(25,140750441922736),(26,132506722295980),(29,8892371100941712531481),(30,17181450416),(31,139649050722388),(35,972894628239057045),(37,10268868753),(40,118761685328007),(41,117108257235078),(42,9372031483412915691673),(43,35738087759892),(44,16175128729),(45,127008962699417),(49,17114497145),(52,572014334193311791),(55,10268852361),(58,10268844169),(59,140203907678439),(60,35738289020960),(61,1085495066498482312),(62,8486475169637701525657),(63,9372031483413855371417),(66,684603224292237336),(67,140203907522765),(71,25994340384695371700576276),(72,876630),(77,39881687938943529390573384275183067216),(80,15973802213),(81,35737685041172),(89,97926828761958441661038596),(90,1144046262788145343),(93,17114652865),(97,110621398472192531379216462),(99,1080947481573662744),(103,8120885315),(105,4464575992126815543303),(112,1026926276277772352),(113,2150175603745092470993302069706780),(115,16644776003),(125,1035945025236574313),(128,1182071540700742911100902374766373612128714758),(138,122108554946278740065689632),(140,4685981958661636489263),(146,4686022500404802879535),(147,1000293939048506655123223969821),(149,15503909071),(150,1349339381350536310497796526711815125044707332),(152,124259512541362),(155,11990775497364351410180),(156,132506655170733),(160,257522661627163358180719869956),(161,1892519),(165,14499438108649850052614),(166,508960090381066257),(167,1892545),(168,117661972430864),(173,3911007016939516305433),(175,9371810771840828612633),(178,35735805788177),(181,69219120722232883017269396),(188,161631296610310),(192,3173159772537013551108),(193,277318517883936931956115259401),(195,1315106069726666756),(197,11611185285),(198,16175145191),(203,52),(205,117112150016204),(208,4685936918815997894663),(210,1433767),(212,53327991832593),(213,1368199),(215,1035946126090944665),(217,128107601461401),(225,14362550368),(227,963853888912793621),(230,96768164659336),(231,127555161342116),(233,633898146602578074329601925296),(234,171520924371698959144977180292695021789202),(245,9372063008604333727829),(246,122060220833945),(247,12483674284),(258,32038969482768517775466521),(263,8892375605649576943782),(269,8228243270054148948054),(272,12953460909),(275,69823509822540955417124928),(298,572019281996030039),(302,16174686381),(303,12953460881),(305,8855509139100794634438),(306,16174817457),(316,131948576833633),(319,1787965337627672585),(328,64383048454839240499601429),(331,1044962122311327879),(332,1085494515601801352),(333,1085494514796339336),(336,31435871780660139377500169),(341,125352446599196),(366,132505916678317),(373,864795044787617845),(380,12953575596),(381,684613669652955160),(386,684613670659612725),(399,53332622827552),(401,1126032414034591932),(404,436895897461628957),(409,436884902009765913),(413,1153054008711561376),(417,127008962683013),(423,671089125398847538),(432,98531291680774055686422596),(434,11953940565911115702276),(442,127003861786758),(445,980486898419940586668159139869),(447,4169432591650964299855),(466,66527634972742),(476,76775645027646455489609894),(489,747633275828412441),(496,29139474259987),(504,963875881494413376),(516,14363033628),(529,3911029531088892821543),(538,25994340362177373765050388),(597,117661972824128),(598,126458199482470),(629,14362288224),(642,15436906723),(656,1040450275608510599),(659,572014334193705047),(679,544994935452770372),(693,1040457422702551218),(746,468429890140741637),(752,1148535560240545856),(754,8120959063),(792,132506655170724),(811,57180846399558),(820,14647178704324095262724),(847,1823994134176776196),(865,3252517),(872,1769972931565568044),(874,1783483730447679532),(876,1819512527466643500),(886,10773348928149528936452),(894,3318085),(901,14942340130748496445506),(903,14610298737421724516418),(911,122603130593312),(922,12013912236),(982,544996034964398118),(985,2150098844208105591415719610859524),(1026,53332488495121),(1031,140754602918061),(1037,292763116058705949),(1114,495453140528439366),(1126,972861641279144000),(1127,2089126),(1184,959382182505381981),(1188,572010484829143110),(1194,83569393803297),(1197,1564844),(1199,137454121795771),(1209,62128917299232),(1213,62128917282848),(1260,105559626096665),(1274,140754603065534),(1295,292763115857379348),(1300,52780920709173),(1306,4058752127208035762198),(1309,140202900865211),(1319,314470321470415540720478142508),(1320,468430992404308006),(1326,16174817440),(1336,56631157776406),(1342,56630687973398),(1349,1130536013192290476),(1350,15503605895),(1367,12953559214),(1372,1581222),(1379,18777495616066587974885953512409325572),(1383,69826370871355),(1388,508963939007627272),(1391,382843355748802580),(1393,140754602934462),(1396,4685972948162437439538),(1401,4685972947612547407904),(1404,3173137230899041058820),(1409,572010485097168925),(1432,17114579137),(1440,33853944744784538091667500),(1463,69825297129531),(1465,141295700803648),(1473,108312969494662),(1479,141303418191936),(1489,1085495069049110703),(1502,1892524),(1507,15503728812),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1529,468427692862636064),(1535,10847153946333888954374),(1536,3837386691975785865248),(1538,52780115107861),(1558,17114341536),(1566,1035946675980624006),(1601,436878302859436054),(1605,5704802357),(1606,66528037576771),(1616,382841706011574301),(1626,436884902144081949),(1644,1360019),(1651,14227628085),(1665,140203907653852),(1668,1153058958325833902),(1679,16174817433),(1681,9223881000793783410705),(1690,56630687506451),(1739,1143983578141630485),(1742,3910970977696532979718),(1765,436884902144081945),(1767,14462715784781162397702),(1775,14905541226988472623148),(1782,1085497268072390852),(1785,121510330744860),(1795,436884902143983641),(1797,572013783833829438),(1805,292766964684947476),(1807,495453140528382039),(1811,572024229798355023),(1812,69825901322327),(1815,468427692728123400),(1820,508967238012370989),(1845,14905446628856040955950),(1855,140754602811582),(1856,88255274473445787856699396),(1894,53331481591837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2510461 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1daa00fc0250ee5 0x2b3c36c89550046 0x4643bd8e39003e 0x106400e82550b5e) (w 0x1e1c3c1877d0f16 0x3c002800b018e 0xd840108708800b 0x1fec1e9879a803b)) (q (w 0x3425681430176 0x7e0078063002a 0x320c0878065158d 0x860078c8d019a) (w 0x1e6a00fc01f0009 0x195c0714023801a 0x155c1bc837f0042 0x3c4bd8419191a))) (q (q (w 0x1fec10280228043 0x25cc26480211662 0x1400a80630886 0x7c2ab8c8d04f2) (w 0x574011401f801e 0x1400a8063003e 0x34428401f801e 0x1400a8063003e)) (q (w 0x54275401f801e 0x7e00f8005001e 0x110c00f82fb0ef5 0x3c0028063002a) (w 0x7e1e98794800b 0x43c03080650f65 0x14c421185328043 0x40c09b80b2804f)))) (q (q (q (w 0x182c09280268057 0xb2013c5af0c0e 0x1ff43fd84390836 0x4425402d80ce) (w 0x20d2017c00f10b2 0xde00788370002 0xe643c80151095 0x8a020c5e110a9)) (q (w 0x442a402382b6 0x10e007806310c6 0x126132868d0079 0x136400815b0f41) (w 0x2a32027c81d0092 0x73c01882970c32 0x50c0c6826500f6 0x2be4001829a8063))) (q (q (w 0x1754087804500ba 0x1e4c3ff80cd1906 0x1d4c01a813913b2 0xc40c687fd005a) (w 0xa6412e80348007 0x19457c83e102fe 0x43c084805d00c2 0x6041ce402d831a)) (q (w 0x2f340614045821a 0x11413f87390e1e 0xd545f9801d082a 0xb406880c10522) (w 0x56c3ce85dd02d2 0x50c10784390006 0x1fd2001c04f031a 0xc40a18003003e))))) (q (q (q (q (w 0x1e72001c005009e 0xc406a87fd011e 0x339c01780370002 0xe00780050006) (w 0x1740ab81c7021d 0x8c3fd807b14ba 0x140c68811001e 0x29743fd401d8286)) (q (w 0x354016815702d2 0x2044256801d006e 0x3c0028003108e 0x54018815e8007) (w 0x215200ec143001e 0xe40c6801d00ee 0x2440028003001e 0xbc07d804c8007))) (q (q (w 0x37b200ec81d001e 0x18c413e82971706 0x3842b585030b36 0x1d7a00fc54b044e) (w 0x6c0bf83430536 0xe2457c80a707c2 0x132423e8483000e 0x184032839909f2)) (q (w 0x5a4087810900ba 0x3c0b284390aba 0x2e8c39a8130800f 0x83c281813902d6) (w 0x1c05e82ab0286 0x7c1e98df30f3a 0x152c0a18031041e 0x14001801d001e)))) (q (q (q (w 0x7bc0cd895e800f 0x2845d18a8b0b8a 0x166c09c8ded06ce 0x152c00388490a06) (w 0xc00e800f0aba 0xec42b4007800a 0x401d8848803f 0x15740038037003e)) (q (w 0x14001801d001e 0xe00783050122 0x1e40580150ff5 0x218a00ec0150f55) (w 0x1200fc847002a 0x2d042a740238092 0x13fc45a8c010722 0x2f2c1bd402d8aae))) (q (q (w 0xb40c386c50d86 0xb4457c8a4f07c2 0x10d4030806505b2 0x320c7668b03021e) (w 0x1fd43c989d9019a 0xc00285dd0046 0x99401e4023801e 0x140118b8f0ffa)) (q (w 0xbe401940238122 0x2640e98012805b 0xb7410c84c50986 0xb452e832b0b46) (w 0xfc0d487690066 0x218c22184391b2e 0x2dcc13280150086 0x177401180070082)))))) (q (q (q (q (q (w 0x381a009c00f000a 0x93427f87ad15d2 0x367436186df1d02 0x8e00786d50da2) (w 0xb603482f11c0d 0xb3413880af0045 0x594048802115f2 0x1940308a1f0212)) (q (w 0x155c0168169021e 0x13245b74021801e 0x14d421c847d1b3a 0x39c6458811101a) (w 0xb401083470696 0x5a40878a1f00c2 0x3c04885570c3e 0x142ee879d0043))) (q (q (w 0x4c001809102b6 0x142ee8021102a 0xd92010c0130006 0x38bc022812d0dfa) (w 0x372c0c182ef1bbe 0x30406880d50666 0x2442ab802d02d2 0x34c0594023801e)) (q (w 0x1bf434f827f06fa 0x8c1668e6b0daa 0x30406880d50122 0x3c2ab802d02d2) (w 0x14cc1ca8af28047 0x52c364817917fe 0xce007855700c2 0x182c01981410219)))) (q (q (q (w 0x1e419981f3050e 0x304068802305a6 0x3c2ab802d02d2 0x8460280cd0f2a) (w 0x142ee80030026 0x213400a88828043 0x7600e879a8047 0x4c010802302b6)) (q (w 0x544184013801e 0x3c01080131022 0x640ae810e8027 0x183430482230542) (w 0x13444a48a511c16 0x3c1bc83a50aae 0x40200cc00f0bca 0x68470f8a710b72))) (q (q (w 0xe9469a855709a2 0x860078e2906f2 0x84011c5e5001d 0x56c00440198032) (w 0x3c1bc83a50032 0x13fc36286ec8013 0x194150869f0c16 0x155c084810f01f2)) (q (w 0xcea00cc00f1a6a 0x3c5b983f105fe 0x155c01484650bba 0x640ab8009001e) (w 0x66011801902d2 0x10cc1f9801103a9 0x29c453e8a350c12 0x3c69a83790aae))))) (q (q (q (q (w 0xac0a58dce8023 0x64068801101f2 0xa41bc85dd0012 0x4c067800f0aae) (w 0xe0078003000a 0x2c0c5e5831f0e15 0xc43b940099d9a 0xc3bd8781000a)) (q (w 0x260b180088023 0x1dac009c2d5024e 0x1e2c3c1800b0efa 0xc3bd8019802a) (w 0xd2008c00f0022 0x1400881f1031a 0xc04280030f02 0xc02487728023))) (q (q (w 0x640074005800a 0x14001877b0006 0x1c3c33485348033 0x182c1548e27033e) (w 0x7cc143826d0c0e 0x3b3458180c501ae 0xb4c0b18a1f1036 0x7c44ad800f0aae)) (q (w 0x1e0c005877d0ed6 0x1e2c00280110032 0xc3bd800f002a 0x1401482fa800b) (w 0xc00780110aae 0x214400a88888007 0xc02c8858800b 0x70c001401190be)))) (q (q (q (w 0x55c51483208033 0x1bc176834f022e 0xa9466c82a704da 0x8642c80030286) (w 0x7341c4818b0035 0x2d4037822104c6 0xa9c66c8bc70c32 0x540a1812b054a)) (q (w 0x843fe8003001e 0x442ee801910b2 0x70c02d88588023 0x3a008c0030022) (w 0x11c08d400d801a 0x454428401b8006 0x164153800902c6 0x3fc00581430f36))) (q (q (w 0x472004c0910006 0x10e4290805306ea 0xc0048021890e 0x50c46788548013) (w 0x4400180090042 0x532004c00d0a5a 0x10f43ad83551282 0x174037807515b2)) (q (w 0x8e007855f0006 0x340a780210ff5 0x542004c0030012 0x12bc0d9880502da) (w 0x185430c8d090772 0xa9c15281e30d22 0x12ac0a18bbd00b2 0x18c001861f091a))))))) (q (q (q (q (q (w 0x3c004852d0022 0x440048001029e 0x28ea004c00f0a5a 0x340c40782eb0a0a) (w 0x39fc10d83230336 0x32d41768ae313ea 0x21c33f879b05aa 0x26a010c6330ff6)) (q (w 0xbb4264867b02da 0x58c16a8cb512e6 0x348c3ad80750f36 0xc01080050832) (w 0x3c00480390aae 0x3442a87fb0c66 0x1c7a002c00d108e 0x21546168b3102ae))) (q (q (w 0x1418b8041108e 0x12c3ad4005801a 0x206c50f8245017a 0x2c3cd81630026) (w 0xc426800501fe 0x160068847001a 0x21440298023022d 0x347c0b7879b0356)) (q (w 0x211c3fd80031572 0x2112002c00d000a 0x1400b861f03d6 0x149a005c00f0012) (w 0x24256800b0aae 0x2e00784eb001e 0x2c41a83290811 0x542006c019000a)))) (q (q (q (w 0x8fc12f85e7083e 0x214455785af066e 0x347c17f816f034a 0x212c00b88551572) (w 0x2400184ab108e 0x3c002800b001a 0x3c005884b0aae 0x155c00840058012)) (q (w 0x6bc0a481ec8017 0x2400084870036 0x360028003001e 0x4740ab80bd1c35) (w 0x1ba009c003023e 0x4c00bc051187a 0x243fe879d05aa 0x6600680050006))) (q (q (w 0x215c013807f10bd 0x28c1ad80570512 0x20dc16a80db15be 0x6424387fd0f3a) (w 0x2400a800d0022 0x11940488003001e 0x121c0094011800a 0x9f4650806f108a)) (q (w 0x1400a800304da 0x7a009c2d5001e 0x4c15182ed196a 0x44003801d05aa) (w 0x1e002800f08ca 0x2e007800d0015 0x1f40004007800e 0x140048003001e))))) (q (q (w 0xc5c466400d800e 0x3400b80070006 0x3600280030012 0x5400480550005) (w 0x46003800f000a 0x10c008802510bd 0x1c0048465005e 0x3400784870002)) (w 0x65c0058003000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h75 h78 h79 h81 h91 h92 h100 h112 h122 h123 h126 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1084 21),(R u101 Z1995 101),Z2911⟩,⟨⟨Z289,Z4157,Z289,Z289⟩,Z1288,(R (R Z2221 u75 75) u123 123),(R u126 Z3294 126)⟩,⟨Z566,(R u91 Z1586 91),Z2511,Z3642⟩,⟨Z901,Z1785,(R u37 (R u21 Z2710 21) 37),Z3933⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4091,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),Z2035,Z3095⟩,⟨Z403,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2310 101),Z3326⟩,⟨(R Z617 u92 92),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2586,Z3746⟩,⟨(R (R Z957 u20 20) u27 27),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u126 Z2793 126),(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z87,Z4120,Z87,Z87⟩,Z1190,(R u121 Z2106 121),(R u126 Z3188 126)⟩,⟨Z462,(R u85 Z1487 85),(R Z2354 u62 62),Z3488⟩,⟨(R Z695 u142 142),(R Z1658 u92 92),(R Z2641 u123 123),Z3825⟩,⟨Z1022,Z1905,Z2832,(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4138 u112 112),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1222,(R Z2168 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z481,(R u126 Z1533 126),(R u79 Z2424 79),Z3547⟩,⟨Z792,Z1729,Z2674,Z3911⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),Z2875,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4076,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1104 85),(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z331 79),Z4164,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2259,(R u126 Z3301 126)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u91 (R u79 Z1591 79) 91),Z2547,Z3651⟩,⟨Z920,Z1811,(R u101 (R u85 Z2736 85) 101),Z3937⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1154 u151 151),(R (R Z2059 u100 100) u112 112),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u1 Z408 1),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u101 Z2320 101),Z3372⟩,⟨(R u79 Z656 79),Z1634,(R Z2592 u122 122),Z3765⟩,⟨Z969,(R u37 Z1879 37),(R u126 Z2799 126),(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1202,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 Z3199 126)⟩,⟨Z469,Z1496,Z2382,Z3500⟩,⟨(R u79 Z760 79),(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123),Z3871⟩,⟨Z1031,(R u37 Z1910 37),Z2840,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4143,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1227,Z2183,Z3246⟩,⟨Z499,(R u126 Z1544 126),(R u79 Z2428 79),Z3598⟩,⟨Z796,Z1756,Z2680,Z3917⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R (R Z2885 u64 64) u184 184),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u36 Z2017 36),(R u121 Z2939 121)⟩,⟨(R u79 Z343 79),Z1319,(R (R Z2274 u100 100) u112 112),(R Z3315 u112 112)⟩,⟨Z604,(R u91 Z1597 91),(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨Z924,(R u36 Z1822 36),Z2753,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4101,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R Z3129 u62 62)⟩,⟨(R Z429 u137 137),(R u21 Z1455 21),Z2330,Z3415⟩,⟨Z672,Z1646,(R (R Z2615 u59 59) u179 179),Z3811⟩,⟨(R u91 Z979 91),(R u101 Z1891 101),Z2812,Z3987⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4129,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,Z2147,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z473,Z1506,Z2388,Z3517⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 (R u65 Z1703 65) 101),(R u36 Z2650 36),Z3901⟩,⟨Z1038,(R u101 Z1933 101),Z2850,(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z179,Z4148,Z179,Z179⟩,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3257⟩,⟨(R Z506 u78 78),Z1562,Z2444,Z3608⟩,⟨(R u79 Z811 79),(R Z1761 u100 100),Z2688,Z3923⟩,⟨Z1076,(R u37 Z1971 37),Z2890,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,(R u36 Z2028 36),(R u121 Z2943 121)⟩,⟨Z394,(R (R Z1338 u92 92) u122 122),(R u37 Z2281 37),Z3321⟩,⟨(R Z613 u75 75),Z1609,Z2577,Z3697⟩,⟨(R Z930 u81 81),(R u36 Z1837 36),(R Z2778 u62 62),(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z3143 121)⟩,⟨(R u65 Z450 65),(R u21 Z1462 21),Z2342,Z3428⟩,⟨Z690,(R Z1654 u92 92),Z2626,Z3821⟩,⟨(R Z985 u81 81),(R u101 Z1896 101),Z2823,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4134 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,Z2158,Z3226⟩,⟨Z477,Z1517,(R Z2406 u15 15),Z3524⟩,⟨Z788,(R u36 Z1724 36),Z2658,Z3907⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),Z2856,(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,(R u121 Z1271 121),Z2207,(R Z3262 u123 123)⟩,⟨Z521,(R u79 Z1582 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1773 36),(R Z2697 u100 100),Z3929⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),Z2907,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4073,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z292,Z4160,Z292,Z292⟩,Z1294,(R (R Z2222 u75 75) u123 123),Z3295⟩,⟨Z567,(R u79 Z1587 79),(R u121 Z2516 121),Z3644⟩,⟨Z903,Z1791,(R u37 (R u21 Z2716 21) 37),Z3934⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),Z2047,(R (R Z3099 u122 122) u123 123)⟩,⟨Z404,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u101 Z2311 101),Z3327⟩,⟨Z618,(R (R Z1630 u64 64) u160 160),(R Z2588 u122 122),Z3749⟩,⟨(R (R Z960 u20 20) u27 27),(R u37 Z1873 37),(R u126 Z2794 126),(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z88,Z4121,Z88,Z88⟩,Z1191,Z2117,(R u126 Z3192 126)⟩,⟨Z463,(R u85 Z1488 85),(R u126 Z2361 126),Z3491⟩,⟨(R Z696 u142 142),Z1659,(R Z2642 u123 123),Z3854⟩,⟨Z1025,(R u37 Z1906 37),Z2837,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4140 u112 112),(R u36 Z154 36),(R u36 Z154 36)⟩,Z1223,(R Z2169 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z488,Z1537,Z2425,Z3550⟩,⟨Z793,Z1732,Z2675,Z3913⟩,⟨(R u85 Z1060 85),Z1957,(R (R Z2880 u64 64) u184 184),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4078,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1106 85),Z2009,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z334 79),Z4166,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2265,(R u126 Z3303 126)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 Z1592 91),Z2548,Z3661⟩,⟨Z921,(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101),Z3939⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),Z2064,Z3105⟩,⟨(R u1 Z415 1),Z1447,(R u101 Z2322 101),Z3380⟩,⟨(R u79 Z657 79),Z1635,(R Z2593 u122 122),Z3773⟩,⟨(R u91 Z970 91),(R u37 (R Z1888 u5 5) 37),Z2802,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1203 u20 20),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 (R Z3205 u122 122) 126)⟩,⟨Z470,Z1500,Z2383,Z3501⟩,⟨(R u79 Z770 79),(R u37 (R u1 Z1678 1) 37),Z2647,Z3895⟩,⟨Z1034,(R u37 Z1911 37),Z2841,(R (R Z4025 u20 20) u112 112)⟩⟩,⟨⟨⟨Z172,Z4144,Z172,Z172⟩,Z1228,Z2185,Z3247⟩,⟨Z500,(R Z1547 u78 78),(R Z2429 u112 112),Z3601⟩,⟨Z797,Z1757,Z2682,(R Z3918 u78 78)⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),Z2886,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),Z2019,(R u121 Z2940 121)⟩,⟨(R Z349 u69 69),Z1331,(R (R Z2275 u100 100) u112 112),Z3317⟩,⟨Z606,(R u91 (R u79 Z1598 79) 91),(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨Z925,(R u36 Z1824 36),Z2765,(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u65 Z437 65),(R u21 Z1456 21),Z2333,Z3424⟩,⟨Z683,Z1647,(R (R Z2616 u59 59) u179 179),Z3816⟩,⟨(R u91 Z980 91),(R u101 Z1892 101),Z2813,Z3990⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,Z2152,(R u126 (R Z3210 u122 122) 126)⟩,⟨Z474,Z1511,Z2390,Z3519⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 (R u65 Z1704 65) 101),Z2652,Z3903⟩,⟨(R Z1039 u92 92),(R u101 Z1934 101),Z2851,(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z181,Z4149,Z181,Z181⟩,(R Z1256 u27 27),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3258 u123 123)⟩,⟨(R Z507 u78 78),(R (R Z1574 u15 15) u27 27),Z2450,Z3610⟩,⟨Z820,Z1765,Z2691,Z3925⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),Z2893,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4088,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1129,(R u36 Z2029 36),(R u121 Z2944 121)⟩,⟨Z400,(R Z1339 u122 122),(R u37 Z2284 37),Z3322⟩,⟨(R (R Z614 u75 75) u92 92),Z1614,Z2579,Z3703⟩,⟨(R Z932 u81 81),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u126 Z2790 126),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨(R Z455 u75 75),(R Z1470 u157 157),Z2344,Z3430⟩,⟨(R Z692 u142 142),(R Z1655 u92 92),Z2630,Z3822⟩,⟨Z1016,(R u101 Z1898 101),Z2824,Z4006⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4135 u112 112),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1219,(R Z2164 u122 122),Z3227⟩,⟨Z478,(R Z1524 u62 62),(R Z2408 u15 15),Z3525⟩,⟨Z789,(R u36 Z1726 36),(R u36 Z2659 36),Z3908⟩,⟨(R u21 Z1045 21),(R u101 Z1938 101),Z2858,Z4035⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4154,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨(R (R Z533 u15 15) u27 27),Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1774 36),(R Z2698 u100 100),Z3930⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),Z2908,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1086 21),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4161,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1296,Z2252,Z3297⟩,⟨Z570,Z1588,(R Z2537 u81 81),Z3645⟩,⟨(R Z904 u20 20),Z1808,(R u37 (R u21 Z2719 21) 37),Z3935⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4093,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z2053,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z405,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u101 Z2316 101),Z3328⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3752⟩,⟨(R u91 Z967 91),(R u37 Z1874 37),(R u126 Z2796 126),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4123,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1196,Z2135,(R u126 Z3193 126)⟩,⟨Z465,(R u85 Z1490 85),(R u126 Z2372 126),Z3495⟩,⟨(R u79 Z752 79),(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123),Z3866⟩,⟨Z1027,(R u37 Z1907 37),Z2838,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4141,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1225,Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z489,(R u126 Z1539 126),(R u79 Z2426 79),Z3551⟩,⟨Z794,Z1737,Z2677,Z3914⟩,⟨(R u85 Z1062 85),Z1958,(R (R Z2881 u64 64) u184 184),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4081,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),Z2011,(R u57 Z2928 57)⟩,⟨(R u79 Z335 79),(R (R Z1313 u58 58) u154 154),(R (R Z2270 u100 100) u112 112),(R u126 Z3305 126)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2551,Z3663⟩,⟨Z922,(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4097,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),Z2325,Z3384⟩,⟨(R u79 Z660 79),Z1636,Z2594,Z3774⟩,⟨(R u91 Z971 91),(R u101 Z1889 101),Z2806,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1205 u20 20),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 (R Z3206 u122 122) 126)⟩,⟨Z471,Z1501,Z2385,Z3505⟩,⟨(R u79 (R Z771 u75 75) 79),(R u101 (R u65 Z1692 65) 101),Z2648,(R Z3896 u78 78)⟩,⟨(R Z1036 u92 92),(R u37 Z1913 37),Z2842,(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z173,Z4145,Z173,Z173⟩,Z1235,Z2188,Z3251⟩,⟨Z501,Z1553,Z2437,Z3602⟩,⟨(R u79 Z808 79),Z1758,Z2684,Z3920⟩,⟨(R u85 Z1073 85),(R u37 Z1969 37),Z2887,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4085 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u36 Z2022 36),(R u121 Z2941 121)⟩,⟨Z353,(R (R Z1336 u92 92) u122 122),Z2276,Z3318⟩,⟨Z609,(R u79 Z1599 79),(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨Z927,(R u36 Z1825 36),Z2766,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u65 Z440 65),(R u21 Z1458 21),Z2336,Z3425⟩,⟨Z684,Z1652,(R (R Z2618 u59 59) u179 179),Z3817⟩,⟨Z981,(R u101 Z1894 101),Z2814,Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1216,Z2154,Z3211⟩,⟨Z475,Z1512,Z2394,Z3521⟩,⟨(R u79 (R Z776 u75 75) 79),Z1712,(R u36 Z2653 36),Z3904⟩,⟨(R Z1040 u92 92),(R u101 Z1935 101),Z2852,(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z184,Z4150,Z184,Z184⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u123 123)⟩,⟨(R Z510 u78 78),(R (R Z1579 u15 15) u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩,⟨(R (R Z829 u78 78) u112 112),(R u36 Z1770 36),(R Z2694 u100 100),Z3926⟩,⟨(R u21 Z1078 21),(R u37 Z1974 37),Z2896,Z4065⟩⟩⟩,⟨⟨⟨⟨Z35,Z4089,Z35,Z35⟩,(R u21 Z1130 21),(R u36 Z2030 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z401,(R (R Z1340 u92 92) u122 122),(R u37 Z2287 37),Z3323⟩,⟨(R (R Z615 u75 75) u92 92),Z1620,Z2580,Z3742⟩,⟨(R Z934 u81 81),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2791,(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨Z459,(R u85 Z1475 85),Z2347,Z3446⟩,⟨(R Z693 u142 142),Z1656,Z2632,Z3823⟩,⟨Z1018,(R u101 Z1901 101),Z2829,Z4015⟩⟩,⟨⟨⟨Z141,(R Z4136 u112 112),Z141,Z141⟩,Z1220,(R Z2166 u122 122),Z3231⟩,⟨Z479,Z1527,Z2420,Z3545⟩,⟨Z790,(R u36 Z1727 36),(R u36 Z2661 36),(R Z3909 u112 112)⟩,⟨(R u21 Z1046 21),(R u101 Z1939 101),Z2859,Z4036⟩⟩,⟨⟨⟨Z285,Z4155,Z285,Z285⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2219 u75 75) u123 123),(R u126 Z3291 126)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1584 91),Z2488,Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1775 36),(R Z2699 u100 100),(R Z3931 u112 112)⟩,⟨(R u21 Z1082 21),(R u101 Z1987 101),Z2909,(R Z4070 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4075,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4162,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2253,Z3299⟩,⟨Z576,(R u79 Z1589 79),Z2541,Z3649⟩,⟨(R Z906 u20 20),Z1809,(R u37 (R u21 Z2720 21) 37),Z3936⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R (R Z2058 u100 100) u112 112),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z406,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u101 Z2317 101),Z3352⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3756⟩,⟨Z968,(R u37 Z1878 37),(R u126 Z2797 126),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4124 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1197,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 Z3198 126)⟩,⟨Z466,(R u85 Z1493 85),(R (R Z2377 u78 78) u112 112),Z3496⟩,⟨(R u79 Z759 79),(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3868⟩,⟨Z1028,(R u37 Z1908 37),Z2839,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4142,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1226,Z2181,Z3245⟩,⟨Z495,(R u126 Z1541 126),(R u79 Z2427 79),Z3560⟩,⟨Z795,Z1755,Z2678,Z3915⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),(R (R Z2884 u64 64) u184 184),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u36 Z2016 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z336,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2271 u100 100) u112 112),Z3308⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u91 (R u79 Z1596 79) 91),Z2560,Z3665⟩,⟨Z923,(R u36 Z1819 36),(R u101 (R u85 Z2746 85) 101),(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),Z2329,Z3412⟩,⟨(R (R Z669 u69 69) u78 78),Z1641,Z2613,Z3810⟩,⟨Z972,(R u101 Z1890 101),Z2811,Z3983⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1213,Z2144,(R u126 (R Z3207 u122 122) 126)⟩,⟨Z472,Z1503,Z2387,Z3506⟩,⟨(R u79 (R Z772 u75 75) 79),(R u101 (R u65 Z1698 65) 101),Z2649,(R Z3900 u20 20)⟩,⟨(R Z1037 u92 92),(R u101 Z1932 101),Z2849,(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z175,Z4147,Z175,Z175⟩,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3252⟩,⟨Z505,Z1557,Z2439,Z3603⟩,⟨(R u79 Z809 79),(R Z1760 u100 100),Z2686,(R Z3922 u20 20)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1970 37),Z2889,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4086 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),Z2025,(R u121 Z2942 121)⟩,⟨Z370,(R (R Z1337 u92 92) u122 122),(R u37 Z2278 37),Z3319⟩,⟨(R (R Z612 u75 75) u92 92),Z1606,(R (R Z2567 u58 58) u178 178),Z3690⟩,⟨Z929,(R u36 Z1831 36),(R Z2777 u62 62),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4115 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2086,(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u65 Z441 65),(R u21 Z1461 21),Z2340,Z3427⟩,⟨Z687,(R Z1653 u92 92),(R (R Z2619 u59 59) u179 179),Z3820⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),Z2815,Z3997⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4133 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1217,Z2156,Z3225⟩,⟨Z476,Z1514,Z2399,Z3522⟩,⟨Z777,(R u36 Z1723 36),(R u36 Z2655 36),Z3905⟩,⟨(R Z1041 u92 92),(R u101 Z1936 101),Z2855,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4151,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u121 Z1268 121),Z2201,(R Z3260 u123 123)⟩,⟨Z516,(R u91 Z1580 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1771 36),(R Z2696 u100 100),Z3927⟩,⟨(R u21 Z1079 21),(R Z1983 u167 167),Z2900,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4090,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1131 21),Z2031,Z3052⟩,⟨Z402,(R u91 Z1378 91),(R u101 Z2304 101),Z3325⟩,⟨(R (R Z616 u75 75) u92 92),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2583,Z3743⟩,⟨Z936,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2792,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u121 Z2102 121),(R u126 Z3186 126)⟩,⟨Z460,(R u85 Z1478 85),(R Z2353 u62 62),Z3449⟩,⟨(R Z694 u142 142),(R Z1657 u92 92),Z2639,Z3824⟩,⟨Z1019,(R u101 (R Z1904 u69 69) 101),Z2830,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4137 u112 112),(R u36 Z148 36),(R u36 Z148 36)⟩,Z1221,(R Z2167 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z480,(R u126 Z1530 126),(R u79 Z2421 79),Z3546⟩,⟨Z791,(R u36 Z1728 36),(R u36 Z2664 36),Z3910⟩,⟨(R u21 Z1053 21),(R u101 Z1940 101),Z2869,Z4037⟩⟩,⟨⟨⟨Z286,Z4156,Z286,Z286⟩,(R u121 Z1280 121),(R (R Z2220 u75 75) u123 123),(R u126 Z3292 126)⟩,⟨Z565,(R u91 (R u79 Z1585 79) 91),(R u57 Z2490 57),Z3641⟩,⟨Z883,Z1782,Z2700,Z3932⟩,⟨(R u21 Z1083 21),(R u101 Z1988 101),Z2910,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
