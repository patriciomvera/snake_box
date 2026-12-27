import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2596257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654889193596) (lf 57349) (lf 57349)) (lf 1433763) (lf 16040714383) (lf 140754200477928)) (node (lf 110512261111941) (lf 33538661720085) (lf 14967087323) (lf 3326211)) (node (lf 1677910035) (lf 1040447) (lf 53332690051153) (lf 92368640737296)) (node (lf 303139) (lf 1646665) (lf 1925347) (lf 15771959336))) (node (node (lf 4630585349) (lf 15906250925) (lf 114912858284177) (lf 9372081034554964132026)) (node (lf 113261375774854) (lf 12416622761) (lf 53332555767885) (lf 3326247)) (node (lf 17593863929864) (lf 17248526521) (lf 9445746397716005126304) (lf 11274616856)) (node (lf 12148088997) (lf 1044945627757707400) (lf 8523735119) (lf 14227767363))) (node (node (lf 2617434119) (lf 11879702671) (lf 14698586323) (lf 69827243532351)) (node (lf 10403111059) (lf 1548349) (lf 121510733455517) (lf 3227973)) (node (lf 3394471143134332141588) (lf 1630403) (lf 61029808365607) (lf 10469531676)) (node (lf 127004935774343) (lf 1679437) (lf 7382859856) (lf 126457259802696))) (node (node (lf 40133852209159) (lf 11879702673) (lf 990909030104334484) (lf 17249067261)) (node (lf 46732801187861) (lf 12685058221) (lf 1826911) (lf 3277149)) (node (lf 423372451980984342) (lf 1630279) (lf 16712016103) (lf 14228414548)) (node (lf 128104984289445) (lf 5436465223) (lf 2056419) (lf 136354475212896)))) (node (node (node (lf 1204357) (lf 1925307) (lf 5436465225) (lf 140754200363192)) (node (lf 15944059559941) (lf 32988905898004) (lf 16846151899) (lf 3244301)) (node (lf 188435) (lf 139650796044462) (lf 53332622934096) (lf 109960827043856)) (node (lf 1351843) (lf 43985364631620) (lf 8389500973) (lf 12080144436))) (node (node (lf 10000343173) (lf 15906218125) (lf 123709085556881) (lf 68726792364093)) (node (lf 7674566190327676371080) (lf 136351858458792) (lf 53332555702301) (lf 3260715)) (node (lf 102265051635858) (lf 17248493729) (lf 13060772241828601151522) (lf 13422362648)) (node (lf 6641602578041397330052) (lf 876623) (lf 110621361574202983892762670) (lf 15435874371))) (node (node (lf 10134560903) (lf 16040452263) (lf 14698569875) (lf 69827176415294)) (node (lf 1220629) (lf 33538661785629) (lf 123709890928797) (lf 3227975)) (node (lf 6936696433977169445004) (lf 46734412161093) (lf 56631426072614) (lf 123155772080156)) (node (lf 26940786663461) (lf 6241755205) (lf 7248412720) (lf 138551887888456))) (node (node (lf 40134925950981) (lf 797232803100295312) (lf 122059885166742) (lf 141304224751841)) (node (lf 83418980840616371454885892) (lf 16980091053) (lf 6510338127) (lf 3309923)) (node (lf 6509830173) (lf 12027628456416746422278) (lf 128108608430249) (lf 1925283)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 1859763) (lf 15772467302)))) (node (node (node (lf 1335431) (lf 4094042157) (lf 5436448841) (lf 8389615675)) (node (lf 95118293082253) (lf 828761849185206420) (lf 9224371956933029675162) (lf 3178789)) (node (lf 13745439023113) (lf 12819308721) (lf 53332488618016) (lf 9664552976)) (node (lf 1351717) (lf 114912455614661) (lf 16980484269) (lf 123157382692916))) (node (node (lf 13221601413) (lf 4228243495) (lf 1008921229322190992) (lf 68726725247036)) (node (lf 1204243) (lf 4228341811) (lf 68725718556701) (lf 3211569)) (node (lf 119859250946194) (lf 1153025970560958624) (lf 15637979301) (lf 876568)) (node (lf 2751782919) (lf 1794253) (lf 140203773255855) (lf 16643981379))) (node (node (lf 11208351879) (lf 8781505959783715618958) (lf 50583239802948) (lf 9445881521099734106334)) (node (lf 29139004465171) (lf 11658617006051033448476) (lf 139103053717709) (lf 3244363)) (node (lf 8117414157133615890572) (lf 117111747322053) (lf 127008828350631) (lf 136349911810076)) (node (lf 26391030841380) (lf 14832771277) (lf 811091) (lf 14227955796))) (node (node (lf 40134926082057) (lf 3557187603) (lf 1108007568218308758) (lf 1157564759124410592)) (node (lf 99516339626117) (lf 139100905971869) (lf 15101321435) (lf 3244399)) (node (lf 18143888220177) (lf 113812943986823) (lf 1117020816129196200) (lf 98967321215016)) (node (lf 483373) (lf 14966989007) (lf 16712130791) (lf 16643981419)))) (node (node (node (lf 873787397950718084) (lf 7315365933) (lf 5436416017) (lf 16980599003)) (node (lf 918828891648401540) (lf 4161159206) (lf 53332555816989) (lf 3162407)) (node (lf 144128933447761928) (lf 17248542897) (lf 123709890896033) (lf 139647641436176)) (node (lf 10773132750418740527108) (lf 128107132035269) (lf 1957999) (lf 138550545711156))) (node (node (lf 1105927) (lf 7449600047) (lf 6107603027) (lf 1139548160517701820)) (node (lf 10134659219) (lf 12819325083) (lf 123709890978005) (lf 3277117)) (node (lf 51131384602653) (lf 581699) (lf 127558517031076) (lf 17046683672)) (node (lf 6912598055) (lf 1925327) (lf 7449976913) (lf 17046683715))) (node (node (lf 13356032135) (lf 3288703017) (lf 121510330671253) (lf 9445881518900173848766)) (node (lf 46731190542357) (lf 16980091067) (lf 9298167940976811344076) (lf 3178833)) (node (lf 4228128791) (lf 13490495621) (lf 8781695141208057757862) (lf 12080930868)) (node (lf 101716168335525) (lf 15906480325) (lf 2056439) (lf 139652204838996))) (node (node (lf 110510650499207) (lf 12148170899) (lf 8255152219) (lf 3227907)) (node (lf 810733704834072708) (lf 8523341883) (lf 140202833862863) (lf 3219847)) (node (lf 10805813393) (lf 15503843527) (lf 876643) (lf 116559507521576)) (node (lf 1433773) (lf 16040714439) (lf 2023655) (lf 17046683755))))) (node (node (node (node (lf 548869) (lf 1532079) (lf 8781650092566125265038) (lf 1153058410315186360)) (node (lf 110512261177481) (lf 32988906012708) (lf 14832853203) (lf 3350935)) (node (lf 1677910023) (lf 8523341871) (lf 53332690051105) (lf 98965710602256)) (node (lf 319523) (lf 40136939708425) (lf 2056427) (lf 136350717116456))) (node (node (lf 2483200005) (lf 12684992677) (lf 123709085573265) (lf 2072701)) (node (lf 1187857) (lf 16711622837) (lf 68725987057749) (lf 3162411)) (node (lf 1269787) (lf 17248526513) (lf 1153045214564843680) (lf 12080021528)) (node (lf 11342749829) (lf 1044949476249747592) (lf 8523735087) (lf 14228676692))) (node (node (lf 4764917767) (lf 16040468655) (lf 14295916691) (lf 69826438225983)) (node (lf 12013723795) (lf 33539064504349) (lf 139103053766813) (lf 3293509)) (node (lf 3394471143134332092428) (lf 1728707) (lf 61029808136231) (lf 13087506460)) (node (lf 127005338427527) (lf 5436448837) (lf 7382859824) (lf 13422649416))) (node (node (lf 40134925950983) (lf 11879686313) (lf 120960574849172) (lf 141304358969569)) (node (lf 46732801122309) (lf 12685058205) (lf 69825498701915) (lf 3318163)) (node (lf 1318945) (lf 56630151028807) (lf 15638257865) (lf 15033720928)) (node (lf 128105521225897) (lf 6376005711) (lf 2056403) (lf 138553498501216)))) (node (node (node (lf 1335429) (lf 1053944579064430754) (lf 6510223439) (lf 2056315)) (node (lf 42333143965709) (lf 101716973740181) (lf 14967070875) (lf 3178773)) (node (lf 188423) (lf 12819341497) (lf 53332622934048) (lf 116557896908816)) (node (lf 1368227) (lf 40136872591368) (lf 7315497005) (lf 13087703092))) (node (node (lf 11074084997) (lf 3288719399) (lf 123709085524113) (lf 68727664902236)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 68725987057693) (lf 3309867)) (node (lf 119857237680274) (lf 855787295642878112) (lf 1892579) (lf 14227767320)) (node (lf 1368103) (lf 12175328519692063703106) (lf 140203773452495) (lf 15436636262))) (node (node (lf 11208302727) (lf 12819226767) (lf 1744981) (lf 69826371108926)) (node (lf 15944596496403) (lf 68723570810925) (lf 139103322218701) (lf 3342663)) (node (lf 8117288054694580748428) (lf 46734143692805) (lf 60480052314150) (lf 126454307012636)) (node (lf 22542605918217) (lf 7315497029) (lf 1007715) (lf 139651399532616))) (node (node (lf 22541666230281) (lf 1466419) (lf 135254830104726) (lf 17249050873)) (node (lf 99516339626131) (lf 16980091037) (lf 8523620447) (lf 3342691)) (node (lf 2214797329) (lf 12027736546106338197510) (lf 16712016073) (lf 16644333688)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 1728691) (lf 136354877866086)))) (node (node (node (lf 1597575) (lf 7315267629) (lf 6510223437) (lf 8523833435)) (node (lf 112710479126669) (lf 846776247694688404) (lf 1810525) (lf 3227941)) (node (lf 18143619768329) (lf 12819308705) (lf 123710025212065) (lf 15771762704)) (node (lf 29140078370853) (lf 128106595147973) (lf 15906480301) (lf 126455917625396))) (node (node (lf 11074183301) (lf 3154436111) (lf 1008921229322158224) (lf 1153060609606910172)) (node (lf 1543675923) (lf 12819341499) (lf 105180088500219139439820828) (lf 3326257)) (node (lf 1286173) (lf 1153024871049330848) (lf 15906414757) (lf 1925144)) (node (lf 6912548903) (lf 1925325) (lf 1144045712696983758) (lf 16644595832))) (node (node (lf 13355835527) (lf 1450033) (lf 50583239802900) (lf 9445881521099734106302)) (node (lf 46732801122323) (lf 11658900734477227884572) (lf 121510330736797) (lf 3260747)) (node (lf 2214813719) (lf 13758963909) (lf 131407143297191) (lf 138548935098396)) (node (lf 22542538801160) (lf 15906513101) (lf 811059) (lf 15772319828))) (node (node (lf 79791760533807327459983364) (lf 483379) (lf 1794139) (lf 3162371)) (node (lf 117108525670533) (lf 139100905906333) (lf 140202833862875) (lf 3285391)) (node (lf 53328528777241) (lf 15503794375) (lf 1925227) (lf 11274838056)) (node (lf 876589) (lf 16040730831) (lf 2040055) (lf 16644923512)))) (node (node (node (lf 1089541) (lf 7315234829) (lf 6510223377) (lf 16980598971)) (node (lf 96216999387271) (lf 4161159190) (lf 68725718605909) (lf 3211559)) (node (lf 17593863946260) (lf 17248542881) (lf 1153045214564942032) (lf 10469212184)) (node (lf 99517413531813) (lf 1044949476249747652) (lf 8523735143) (lf 139650057355316))) (node (node (lf 1543577607) (lf 4058562945784431820814) (lf 5704933395) (lf 1153060608667254972)) (node (lf 10403094675) (lf 12550824091) (lf 139103322218715) (lf 3309885)) (node (lf 51131384569877) (lf 680003) (lf 129757540286628) (lf 10940022812)) (node (lf 6912532487) (lf 1794243) (lf 7449976881) (lf 17047249022))) (node (node (lf 7305658333200028598407) (lf 3288670225) (lf 120960574963908) (lf 9408965512754617893054)) (node (lf 29138736029701) (lf 103916399665309) (lf 8265136760400524181660) (lf 3211601)) (node (lf 6375612439) (lf 14295867589) (lf 9076843046387410583718) (lf 1335363)) (node (lf 128104984289447) (lf 15906611405) (lf 2023651) (lf 126458870415456))) (node (node (lf 110512261111943) (lf 837768498751226002) (lf 6376087635) (lf 3252619)) (node (lf 954848892909928580) (lf 8523341883) (lf 17114587355) (lf 9663873040)) (node (lf 123705863938193) (lf 13893165191) (lf 1007723) (lf 123156577386536)) (node (lf 1417379) (lf 13893165199) (lf 2039929) (lf 17047576702))))) (node (node (node (node (lf 9518817198302440767492) (lf 1925295) (lf 1712209) (lf 140754200477880)) (node (lf 756683911430455428) (lf 32988906012692) (lf 16846135515) (lf 3178761)) (node (lf 204823) (lf 17114325179) (lf 53332689952801) (lf 9664225296)) (node (lf 417827) (lf 44535120453641) (lf 1941613) (lf 138549740404776))) (node (node (lf 4630683653) (lf 15906218149) (lf 123709085556937) (lf 68727732019261)) (node (lf 44531361882121) (lf 136901614280873) (lf 53332555767837) (lf 3195179)) (node (lf 120407060603027) (lf 12416589985) (lf 1153045214430625952) (lf 548888)) (node (lf 12148121765) (lf 1044949476249731208) (lf 69826438291535) (lf 15033172035))) (node (node (lf 4765048839) (lf 12819226791) (lf 1794259) (lf 69827176546398)) (node (lf 12013756563) (lf 68723570860085) (lf 123709890928845) (lf 3342661)) (node (lf 103914654638235) (lf 1859779) (lf 60480052543558) (lf 109961632350236)) (node (lf 783718705347707014) (lf 6241787981) (lf 60480387940400) (lf 15772221512))) (node (node (lf 22541666164741) (lf 11879686289) (lf 14966907031) (lf 17249067257)) (node (lf 83417800140907063963435012) (lf 16980091061) (lf 6510338139) (lf 3195235)) (node (lf 2214830105) (lf 56629748359175) (lf 15638257833) (lf 15436374118)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 2056371) (lf 139653010145376)))) (node (node (node (lf 1597573) (lf 1417261) (lf 5436465169) (lf 8523849851)) (node (lf 9887797121270329483268) (lf 846777897163571364) (lf 14698569883) (lf 3277077)) (node (lf 10134634630) (lf 12819341489) (lf 436900847076114464) (lf 123154966773776)) (node (lf 1466531) (lf 43985364631560) (lf 13429788191944845393964) (lf 109963242962996))) (node (node (lf 13221568645) (lf 4228259887) (lf 1008921229322191048) (lf 68727664902204)) (node (lf 7674638256168252850312) (lf 4094124083) (lf 68725718556749) (lf 3326251)) (node (lf 119859250954395) (lf 1153025970829459616) (lf 15906709701) (lf 15033171992)) (node (lf 3154452519) (lf 1695949) (lf 140203773452463) (lf 1925187))) (node (node (lf 13355786375) (lf 16040583343) (lf 51132995624981) (lf 141304358887647)) (node (lf 29138736029715) (lf 68723570810909) (lf 123709890863261) (lf 3162443)) (node (lf 8117414157133615939732) (lf 11953832472922519257092) (lf 131407277777095) (lf 10469859356)) (node (lf 26940786663433) (lf 7315628109) (lf 1007699) (lf 123159530176596))) (node (node (lf 40133852274697) (lf 434227) (lf 135254024700054) (lf 17249050849)) (node (lf 117108525670547) (lf 103915996946589) (lf 8523604059) (lf 3309933)) (node (lf 6509830169) (lf 13893181639) (lf 16712016041) (lf 16912769148)) (node (lf 8560118009301034107016) (lf 4058707078566841466894) (lf 1126035161941164210) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 4094009381) (lf 6510223433) (lf 8523833403)) (node (lf 95118293049477) (lf 846777897163456660) (lf 53332555817045) (lf 3309861)) (node (lf 18143619751945) (lf 17248542905) (lf 141302345490593) (lf 136349106503696)) (node (lf 29139809902597) (lf 110514274869385) (lf 139104127393965) (lf 12080472116))) (node (node (lf 13221666949) (lf 7449468967) (lf 1008921229187940496) (lf 1153060609606910140)) (node (lf 3422724115) (lf 12685107355) (lf 105181121531399715726917660) (lf 3178813)) (node (lf 33537319477269) (lf 1597507) (lf 129757943185604) (lf 16643981336)) (node (lf 56627600613383) (lf 1695939) (lf 1076488969238724782) (lf 16912449603))) (node (node (lf 11208417415) (lf 3288719401) (lf 46734747664404) (lf 9445881521099733975230)) (node (lf 15944596496389) (lf 12685107381) (lf 139103053717661) (lf 3293515)) (node (lf 4228128795) (lf 14295834821) (lf 9076870068535266394310) (lf 139648446742556)) (node (lf 26391030841352) (lf 14027432077) (lf 679987) (lf 136353669906516))) (node (node (lf 79791760605864921497911300) (lf 417811) (lf 6376104027) (lf 3187075)) (node (lf 117110136348821) (lf 1564735) (lf 15101321423) (lf 3252619)) (node (lf 53328528777233) (lf 13490512007) (lf 893035) (lf 13087604776)) (node (lf 876591) (lf 14027448463) (lf 17114783975) (lf 16912449643)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 101553310987325458780586000) (lf 17114816731)) (node (lf 113809185431687) (lf 3355754518) (lf 51133398294557) (lf 3227943)) (node (lf 13745371906056) (lf 12685090993) (lf 1013431976714698912) (lf 286744)) (node (lf 11611218085) (lf 936859236700815496) (lf 7449927759) (lf 13422362691))) (node (node (lf 2617319431) (lf 11879702695) (lf 12470404363979179180050) (lf 2089087)) (node (lf 12013707411) (lf 16845856923) (lf 123709890977949) (lf 3350935)) (node (lf 2213753419977885646860) (lf 811075) (lf 129757942939812) (lf 92369446043676)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 7449747505) (lf 116561655005256))) (node (node (lf 1122313) (lf 11215841098488869093392) (lf 120960574963860) (lf 141304359002361)) (node (lf 46730922074117) (lf 139100906021045) (lf 9298167940976811278492) (lf 3277139)) (node (lf 6375858209) (lf 14295801989) (lf 9076870068535266164902) (lf 1597603)) (node (lf 101716168335497) (lf 8707854109071898083468) (lf 2023635) (lf 15033262176))) (node (node (lf 92918464454789) (lf 1482805) (lf 6376087579) (lf 3260675)) (node (lf 1237015) (lf 516143) (lf 17114587343) (lf 85771570872336)) (node (lf 15100813469) (lf 15503777927) (lf 1941739) (lf 126455112319016)) (node (lf 1532077) (lf 16040845519) (lf 136905775456441) (lf 138555109113976))))) (node (node (node (node (lf 1106053) (lf 1532067) (lf 53331750412361) (lf 136905708339384)) (node (lf 900812293645844612) (lf 29140413874196) (lf 14832853147) (lf 3326217)) (node (lf 1677910023) (lf 17114325167) (lf 53332555735073) (lf 13087408144)) (node (lf 811043) (lf 44535120437257) (lf 8389501005) (lf 139649252048936))) (node (node (lf 4630814725) (lf 15906349229) (lf 114912724066449) (lf 68727731888189)) (node (lf 6493974569610265067656) (lf 16711622825) (lf 68725987057741) (lf 3244331)) (node (lf 120409073885339) (lf 17248493745) (lf 1859683) (lf 1597464)) (node (lf 12148056197) (lf 630851) (lf 69826438291503) (lf 15033983072))) (node (node (lf 9597689991) (lf 11745419407) (lf 1728659) (lf 69827176546366)) (node (lf 14161240211) (lf 68723570860061) (lf 139103322218709) (lf 3211591)) (node (lf 121506572230805) (lf 1613893) (lf 60480052543526) (lf 116558702215196)) (node (lf 1384489) (lf 7315529805) (lf 7382630448) (lf 136352864600136))) (node (node (lf 40133852209157) (lf 11879653521) (lf 135254830104774) (lf 17249067233)) (node (lf 83418980732527781374738436) (lf 12684992669) (lf 69825498701903) (lf 3228003)) (node (lf 2214830097) (lf 56630151012359) (lf 136904835915977) (lf 1335403)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 1859795) (lf 15435915366)))) (node (node (node (lf 1204359) (lf 3288703013) (lf 53331750395977) (lf 8389615707)) (node (lf 86321394720901) (lf 846777897163571348) (lf 16846119067) (lf 3326229)) (node (lf 18143619768341) (lf 17248542909) (lf 53332622835744) (lf 126453501706256)) (node (lf 1859747) (lf 43985364615176) (lf 16980484301) (lf 116560312827956))) (node (node (lf 11074117765) (lf 7449485359) (lf 941365585509941392) (lf 68727664771132)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 51132995575837) (lf 3178801)) (node (lf 981886983818403986) (lf 1153025970829394080) (lf 15906709669) (lf 15435874328)) (node (lf 56628003282983) (lf 1679555) (lf 131407143362735) (lf 1925315))) (node (node (lf 10134610055) (lf 16040452239) (lf 51132995510293) (lf 141304358756543)) (node (lf 46730922074131) (lf 68723570745373) (lf 139103322218653) (lf 3195211)) (node (lf 8117414157133615939724) (lf 11953868503918561476612) (lf 128108608413863) (lf 15771861020)) (node (lf 26940786647049) (lf 14027432133) (lf 1007667) (lf 126458065109076))) (node (node (lf 40134926016521) (lf 3959857203) (lf 135254830006422) (lf 17249018081)) (node (lf 117110136283283) (lf 139100905971885) (lf 8523604047) (lf 3211631)) (node (lf 6509830161) (lf 127007486189767) (lf 15638012073) (lf 17046986878)) (node (lf 385069) (lf 14027448519) (lf 17114800375) (lf 139653412798566)))) (node (node (node (lf 1597587) (lf 7315234853) (lf 53331750363153) (lf 17114833147)) (node (lf 774704907479523460) (lf 4228177943) (lf 68725987057755) (lf 3326245)) (node (lf 144128933447761928) (lf 12819243169) (lf 141302345474257) (lf 138548129792016)) (node (lf 10773096719422698307588) (lf 128107132035271) (lf 1135037413930401964) (lf 15772057652))) (node (node (lf 13221798021) (lf 4228243471) (lf 1728595) (lf 1153060609606779068)) (node (lf 3025491222364862709779) (lf 16845873339) (lf 105181121517887267174711324) (lf 3244349)) (node (lf 51129505521685) (lf 565315) (lf 129757943185572) (lf 16912449560)) (node (lf 3154436103) (lf 1794255) (lf 1144045712696787118) (lf 16913031292))) (node (node (lf 13355901063) (lf 3288719377) (lf 50583239688212) (lf 9445881521099197104318)) (node (lf 29139004497941) (lf 12685107357) (lf 139103053652125) (lf 3342667)) (node (lf 2214780943) (lf 117111478853765) (lf 9076870068535266394278) (lf 11275624488)) (node (lf 26391030824968) (lf 14832738501) (lf 67076786634802) (lf 138552693194836))) (node (node (lf 92918464454791) (lf 12550840499) (lf 6241869907) (lf 3195139)) (node (lf 117110136283269) (lf 516155) (lf 17114603743) (lf 3187075)) (node (lf 53328528744465) (lf 127007083520135) (lf 909419) (lf 109962437656616)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 2089207) (lf 16913358972)))) (node (node (node (lf 2483101701) (lf 11879686285) (lf 123709085573321) (lf 17114816699)) (node (lf 113811198713999) (lf 4161060886) (lf 68725718605853) (lf 3309863)) (node (lf 17593863946248) (lf 12685090977) (lf 1153045214564941984) (lf 1335320)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 7449927727) (lf 13423370312))) (node (node (lf 4764803079) (lf 12819243183) (lf 1745107) (lf 69827243663455)) (node (lf 14161191059) (lf 9224227824150620029082) (lf 139103053766869) (lf 3178821)) (node (lf 3394345040695296950284) (lf 1614019) (lf 1892455) (lf 98966515908636)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 7315529777) (lf 123158724870216))) (node (node (lf 22541666164743) (lf 11879702697) (lf 117112082825364) (lf 141304359002337)) (node (lf 46732801155093) (lf 139100906021021) (lf 9298154428528259072156) (lf 3178845)) (node (lf 6375858199) (lf 7822338331541218279556) (lf 9076870067985174806694) (lf 13423108168)) (node (lf 101716705222821) (lf 1695823) (lf 2023603) (lf 15772418144))) (node (node (lf 110510650499205) (lf 33538661834789) (lf 4501428942933745877018) (lf 3293443)) (node (lf 1677910035) (lf 8523341871) (lf 1843297) (lf 10939924496)) (node (lf 15100813457) (lf 8486430125394151096454) (lf 1958123) (lf 11275165736)) (node (lf 1925293) (lf 14966972559) (lf 141303956185273) (lf 139654620758136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1922401c0df0235 0x201e18088058c1a 0x202631585cd08a1 0xc1618283070415) (w 0x1492405c5cd0c91 0x37c142480d8cce 0x13f4233480f84da 0x174c14e48118bee)) (q (w 0x13ac40348138a92 0xbfc0d68298902b 0x1a44353819703ee 0x19cc33c86750cf6) (w 0x178c3284817800a 0xad409848198bba 0x47a40dc14b02a2 0x173c14d481d80da))) (q (q (w 0x62410c649103f 0x116c22e803501da 0x2096136829a9047 0x11aa413c6170c65) (w 0x17e41bf48298bee 0x18ba415c46908d6 0x1774237482d8c1a 0x13d41b6846988d2)) (q (w 0x3dc1ab845e88df 0x20c606b8284905f 0x1f8a419c65d104d 0x7a241ac66b0cde) (w 0x198431b48378342 0x19ac40048398c2e 0x185c31b483b8cca 0x20fe1728838907b)))) (q (q (q (w 0x20ec3fe86610ffd 0x210e1b9855a9083 0x1cd2422c37308d9 0x1c82423c721054e) (w 0xd4422d48498542 0x213630b86349097 0x13dc427c37508d1 0x20f632f883c90a3)) (q (w 0xa62429c2630415 0xa1a119c2370466 0x161431c423784da 0x1b8c36a48558926) (w 0x215e0fb83ab0d56 0xa3a42cc5f30c09 0x2176077885b84f2 0x18da42fc3750031))) (q (q (w 0xb0431b486185ca 0x4f609f813d0926 0x4fe0fb86830d59 0x18da356c43f08b9) (w 0x186c105486385e2 0x219e26a845c90cb 0x21a626084d3077d 0x21ae1d083cf0745)) (q (w 0x1ece3b587b30031 0xd4426980ed08c5 0x21be251873690db 0x18da42fc34110bd) (w 0x62c0f445158a2a 0x13c442748718312 0x21d6309864890e7 0x115243bc6190921))))) (q (q (q (q (w 0x1aac0fb48798baa 0x21ee2f786048d57 0x218a43ec59b0c95 0xf5c1df487f899e) (w 0x49424848818902 0x80c13d48838892 0x62c15382a3038a 0x30c1ae8018910b)) (q (w 0xf5c1df84850bda 0x1f140c5845d08be 0xd40198538910f 0x20ac44380b90032) (w 0x18ba443c43f0316 0x208a444c4ab059a 0xf5c29a482390d2 0x1f1424083bf07b6))) (q (q (w 0x12241ad83be90d3 0xd400c80bd0bda 0x221c434845d08b6 0xd043e287bd087e) (w 0x153c02c818b0be2 0x12142f648698aa2 0x222e1aa845e910f 0x2236202805d0749)) (q (w 0x1172447c35d08bd 0x1f62440c45f1102 0x220441548918cca 0x22061ec85969057) (w 0x181a449c3550a71 0x175414248958546 0x22663358600912f 0x11ac01a80b90031)))) (q (q (q (w 0x1214244845b08ba 0x2f4415489b887e 0x20ae21f88850186 0x71433282030c41) (w 0x10fc41148858316 0x227602c818b0682 0x194244fc3470711 0x1bc37d48a18c2e)) (q (w 0x229637a86789147 0x712453c0050d4e 0x165a454c18b038e 0x22ae29a8539044a) (w 0x165c110822503d9 0xb74177820a915b 0x1445286d085bb 0xd7445542ef8756))) (q (q (w 0x22be1368282914b 0x14da458c58f0a69 0x9b414c48b38b1e 0x22de0d2828c916b) (w 0xb7e16f82f30415 0x1a02123c2470141 0x88444042f38d06 0x68429b81ed0a72)) (q (w 0xa9c4564681854a 0x22062c2862a8d07 0x16445cc18b0389 0x199440a87389177) (w 0xd3245ec66b0e6e 0x1b3435fc6750d7e 0x3ac42d48bf8756 0x2306306862a90b7)))))) (q (q (q (q (q (w 0xa62461c6190bd9 0xa1a462c26d0602 0x17c430048c78322 0x22f4465c54f1193) (w 0x233620a8510917b 0x47a467c61f0415 0x36439f48d181fa 0x19ec33c800491a7)) (q (w 0x19ee0c8853c8cf3 0x235614385d508a5 0x8f6122823d065d 0x18aa46bc06b023d) (w 0x32422b48d98796 0x237620a838c91b7 0x37c11b48df80e2 0x229e45381f691c3))) (q (q (w 0x14e401683d906bd 0x1a060d086810a6e 0x19943e588df0f0d 0x238c153860691c7) (w 0x153c2f88361102a 0x238e4658373117a 0x7da472c4150711 0x174c14c46a78d4e)) (q (w 0x114c2e6862a91cf 0x23ae038838a91d3 0x82a368c6d10755 0x173431748ed85aa) (w 0x14da478c45111df 0xf6434145938b26 0x7640ee85370a72 0x21e414341d98c0e)))) (q (q (q (w 0x1a0e06c874483bb 0xa1a479c223051d 0x41440148f581be 0x19ac153860291ef) (w 0x234e06f88d291f3 0x23da47dc0c504f5 0x106c38448fd82da 0x153c47c48ff882a)) (q (w 0x237c3b848f98be2 0x1c403687009203 0xa8c47e89009207 0x17c41b0866b0c06) (w 0x23e647c88bd0a9e 0x180c15188fd0f19 0x164429b49018cd6 0x241e082829e920b))) (q (q (w 0x153c2f888f91201 0x192247cc8bd06e6 0x19cc00249018b9e 0xd0434046758cea) (w 0x1e62340c7f70896 0x1544340816d11ee 0x241a340c54f06e6 0x237c3c249098602)) (q (w 0x1f241b086811217 0x22f447188f906e6 0x238e25284528d03 0x19ca47cc2e30ea5) (w 0x142a339c0050d7e 0x160c46746bf894a 0x2436082829c919f 0x22562a785f11129))))) (q (q (q (q (w 0x46a487c107023d 0x244e07e89118192 0xa7a48ac6170ca5 0x173c322491785ea) (w 0x246e03381209233 0x117248ec26d0539 0x232a48fc0c90926 0xd7429c48cb8cd6)) (q (w 0x248e06d81209243 0x22f43de836111bd 0x762492c68106e6 0x17c449287790fa6) (w 0x232c34085510a9e 0x208c46f873c83b3 0xd0415381c5040a 0x208e02c818b06c2))) (q (q (w 0x208c44482a71215 0x226c442482386c2 0x2216153882b0bda 0x20aa411c43f1045) (w 0x182c30685ed0fee 0x10fc43486071046 0x17c41a0837306f2 0x22f42a8854f00b2)) (q (w 0x1a060ec88cb0d02 0x18ba411c0910155 0x21a6142882b8b9e 0x35c44dc2cd0509) (w 0x2272492c26d1217 0x22f4492875506f2 0x199441d87fb03b2 0xd7423146818d02)))) (q (q (q (w 0x22f61aa845a913b 0x181c34087971109 0x15441a0818b087e 0xde430088951196) (w 0x17c402c854f03b2 0xf5421641d986e6 0xa122a7c0ad014e 0x142a2a8c2cd01c2)) (q (w 0x10fc235468182d2 0xaf415d85ec910b 0x1624165862c912b 0x23b617088ec9197) (w 0x14da493c5a30c89 0x24ae29c892987b2 0x117a496c02b0749 0x12c4317492f887e))) (q (q (w 0x752499c2cd1263 0x984476493580e2 0xc1249bc331065a 0x24e6196833304ca) (w 0x114a49dc5e90a75 0x166c322493d8962 0x1584295855a927f 0x16b410549418be2)) (q (w 0x251633788589287 0x119a4a3c4f508cd 0x19524a4c44509e2 0x1ac384494b89ee) (w 0x1fdc476494d80e2 0xb9c105494f85ca 0xd1c29d42d785ae 0x254e06c893c92a3))))))) (q (q (q (q (q (q (w 0x16da4aac4df0a35 0x169c42b495787f2 0x6cc2a545a58b4a 0x132c212852492b3) (w 0x25762b587ca92b7 0x147a4afc60d0c89 0x117a4b0c4f1097a 0xd842af45318a62)) (q (w 0x17c42b0860692c7 0x259e20c838e92cb 0x161429d496980de 0x91402a81c492d7) (w 0x9162cd87ce838b 0x156a43fc66d10fd 0x166c4af496d809a 0x25c62f4828c92df))) (q (q (w 0xd1c1c749738a6e 0x25de2fc855e92eb 0x11a2179c2f30009 0x1bc1c7497989ee) (w 0xb0417a832c92f7 0x25fe1bb83a292fb 0x20a2479c8f30521 0x166c2e1498189ee)) (q (w 0x161430586389307 0x261e12d86fa930b 0x29a4c4c25b0e2d 0x3ea4c5c04b00a2) (w 0x1bea4c6c00f000e 0x131c22e498f8832 0xba416c820a9323 0x26562cc855e9327)))) (q (q (q (w 0x19524cbc60d0c8d 0x173c305829b05ea 0x266e2c388be9333 0x18cc4cec5e10a75) (w 0x195c2ec8658933f 0x91e02882468caf 0x9ea0e2c18b0389 0x160c310427b831a)) (q (w 0x16ce2bf85b28c43 0xdfa2dac57f0b69 0xcfc1af437f8682 0x16de2bf85b686bf) (w 0x6a22cbc57d0b2d 0x17cc30041a98312 0xaee15d88fa8cb3 0x255a47dc5f30c0d))) (q (q (w 0x15d42c649578afe 0x6f60c181bc8b1b 0xd3a21ec33b0879 0xcdc1a6434f866e) (w 0xda619c8368869b 0x16a21b5c33906d5 0x15e429445a98aee 0x65e0c081968a53)) (q (w 0x22b20ccc1810331 0x15d44cd48ad8afa 0x16962bb85a49337 0x120c0c181102d) (w 0x19dc002467f8cfe 0x1633e80048cef 0x7da33ec6a303ed 0x1aa40fb46a38d4a))))) (q (q (q (q (w 0x1a9636683aa83ef 0xeaa354c6cf0755 0x1b541d546cd8da6 0xeae36b83aa8d9f) (w 0x14a221ec6dd0879 0x1bac29446d38dce 0x1b5e37285288dab 0x1a62294c6e90a51)) (q (w 0x1bdc33e46998dee 0x1a9637b86a48cfb 0x1a8a33bc6f90ced 0x1be435446a38df2) (w 0x1b5e37c86d68d53 0x1a72349c6f50d25 0x1bd4360469d8dea 0x1b2637a86c88d83))) (q (q (w 0x12369c6f50da5 0x1bcc0fb40058de6 0x1b3637986cc83ef 0x19fa361c6e30d85) (w 0x1b8c367467f8dc6 0x1a5e35e86968d9f 0x1a1a350c6bd0d41 0x1af434746878d7a)) (q (w 0x1ace35e86b28d1f 0x6235ec7af0031 0xd0c00c43b5876a 0xcfe19f80188687) (w 0x6219ac3350031 0xd1400c43418682 0xebe1d78018868b 0x621ddc3bb0031)))) (q (q (q (w 0x1e7c00c46dd8eea 0x1b963d180188dc7 0x62373c7b70031 0x1eac00c46e98f76) (w 0x1bce39380188dd7 0x6237ac7a70031 0x1c1c00c46f78f16 0x663a180188df3)) (q (w 0xefa00bc017077d 0x341df47078eba 0x4e00983be801b 0x1af21dfc7690e0d) (w 0x63415d46bd8ed2 0xcd63ad83348577 0x1b521a2c18f0689 0x61c29446d5830e))) (q (q (w 0x1b5e0c386d68a53 0x1b720c3c1870da5 0x1d7c37146d38eae 0x1b8e3b086e48dbb) (w 0x1ba2372c76d0dcd 0x1d9437546e78ede 0x1bae38f86f28dd3 0x1bda379c7630de9)) (q (w 0x1bfc37c46f58eb2 0x6639d80188def 0x18c237cc3371335 0x9bc45346ff92d6) (w 0xa140ca870784e2 0x5c3d947278512 0x1d0e3f9800d0026 0x1d7627984f90025)))))) (q (q (q (q (q (w 0x1e4a3bac26d0509 0x10642e4478b8b36 0x96c03581d68f3f 0x157c2cc86468f47) (w 0x2ba3d3c5e10c16 0xcc14647ab880a 0x10ec21c82ee8f5f 0x1ede20a838e85df)) (q (w 0x21923ddc8790509 0x205e31d86370442 0x82a432c6170ca9 0x19e2453c26504c2) (w 0xbd4195499b8202 0x21d627188749343 0x268e20584130755 0x4824d2c5e308d9))) (q (q (w 0x21542e449a781aa 0x139428548558a22 0x20824d5c4991353 0x170a4d6c301020a) (w 0x1c524d7c5750aee 0x26c63b587f3114e 0x26ce08280d90235 0x163636786ed0b19)) (q (w 0x1bb608082750535 0x142a4dac0c908a9 0x26e624a89b789c6 0x115a4ddc5f710c9) (w 0x12544d449bd804e 0x33c07f811a937f 0x270e082811a9383 0x1a324e2c61b0c6d)))) (q (q (q (w 0x12644db468d800a 0x271e0d98548936f 0x272618084eb0c95 0x272e07780f70669) (w 0x11721b8c3710739 0xdb440849cd81ea 0x2746268884a939f 0x19124e9c0cb0cfd)) (q (w 0x27562e08985930a 0x1fec00680130dcd 0x2766330886493af 0x15124edc5850b81) (w 0x24405349dd8b36 0x2786209851093bf 0x243a4f1c2fb0c91 0x15dc2e049e580be))) (q (q (w 0x41c4cd49e78aea 0x27a6038811e9337 0xa6a4f5c59b0b81 0x4c40a749ed820a) (w 0x27c6251851093df 0x19f44f9c6b505a1 0x1a944f942af855e 0x27de064845c93eb)) (q (w 0x18c4315857b055d 0x27e617a832e855f 0x18ba4fdc57b0c55 0x27fe16389fd8c22) (w 0x191a500c5f70cb5 0x1142501c22d045e 0x2132502c33b066e 0x3240904a078cc2))))) (q (q (q (q (w 0x1b6635286d89413 0x282e2fc837308cd 0xa7a506c5d30a91 0x27ea507c22d0456) (w 0x84431849fb8aea 0x3a634680e89423 0x482346c0430a91 0x23e2509c06501ba)) (q (w 0x10434648f985ca 0x285617a82988d1b 0x1b8406780cb096d 0x285e36886cd0cf2) (w 0xb9414985e50c6d 0x15ec2bb86449433 0x28761b985549437 0xe3250fc43f08c1))) (q (q (w 0x8443164a2180e2 0x273621f89cc9447 0xcfa512c0b301d1 0x1c40904a27806e) (w 0x28ae01181d29453 0x2112508c2131421 0x1db44a74a2d887e 0x3d4230494f85ca)) (q (w 0x3240a64a2f887e 0x289e0c48a269463 0x11c2519c0fd08d1 0x13842344a3580b2) (w 0x28da51cc0fd146f 0x28ee07e8a3786c2 0x137251ec6150c8d 0xd0251fc45f07ae)))) (q (q (q (w 0xf1c4044a41802e 0x3bc4454a438786 0x291e1a8839c948b 0x74a524c43f08e1) (w 0x10e42284a4b8356 0x292e0c88a4a949b 0xda2505c43f1415 0xd842344a4f8d96)) (q (w 0x294e082811e94a3 0x43252ac3730745 0x19e252bc46700ae 0x29664f289c11426) (w 0x296e27384e30d9d 0x297627384e30da1 0x275e3fd801713ad 0x10b252fc5a90b85))) (q (q (w 0x128c2854a6187de 0x160c32887fa94c7 0x6340c4828c94cb 0x29962bf8a6494cf) (w 0x195a534c5e50521 0xd842384a6b8b5a 0x156a537c0fd14db 0x62538c4710bce)) (q (w 0x2902539c0f501ee 0x1442520c36d06ea 0x3bc1a04a759346 0x20be21f882e94ef) (w 0xefa539c0ef14e5 0xd141a0818d1186 0x155412488b894f3 0xb41cd48b98ab6)))))))) (q (q (q (q (q (q (q (w 0x3bc22f4a7b8746 0x1ebe3d7828e94fb 0x16d253fc1b303a1 0x26ec4508a81849a) (w 0x2a16024839c9507 0x542543c4470685 0xfcc2db4a898126 0xe241f3850e9517)) (q (w 0x28143d04a8d880e 0x2a461b08466951f 0xa72549c04506d1 0x19fc4cd8a958376) (w 0x151254bc6ab0d4e 0x1e7254cc3e507c2 0x2a6e19c83370712 0x119a54ec4e90a1d))) (q (q (w 0xfe41bf4a9f89f6 0xd022a6c54d1543 0x131425c80b9001a 0x2a8e02b845b08be) (w 0x143a552c4150a11 0x148a553c177082e 0x19a43024aa9883e 0x145628985148c0b)) (q (w 0x25b2334c4c708c5 0x199443d496d8096 0x2aae330891490f7 0x181a556c4150a1d) (w 0xfdc1bf4aaf8ad6 0xd8c2a24ab188d6 0x176c29c4ab38b3a 0x18e42998460956b)))) (q (q (q (w 0x14ce14785e50bd6 0x7662aa81d90aad 0x14d255bc52b0a6d 0x11b255cc5610a56) (w 0x3bc3694abb887e 0x135441c4abd81ee 0x94c2e14abf85d6 0x158429581d89583)) (q (w 0x19ac42c41d98be2 0x2b1634986d09587 0x22da563c43f08b5 0x1b44b348b785c2) (w 0x107c542846e92cf 0x12e422c84c50026 0x11ec2294ac986ea 0x37c22a4acb88ea))) (q (q (w 0x1ed2566c3370676 0x199c33687b90c1a 0x17b2568c51f159f 0x4342354ad38a56) (w 0x2b5e337851e95ab 0x2b6622d803508b9 0x144256dc0c10219 0x128c5024add82e6)) (q (w 0xa3c13c8a2695bf 0x35c08d4a27852a 0x1182571c17315c3 0x2b9607a82e3144e) (w 0x2b9e06c84a508ad 0x2392574c56b0c01 0x2182575c3370672 0x2b442eb4aed8cd6))))) (q (q (q (q (w 0xa4a568c33d0676 0xbc01885971276 0x21fc19a8151012a 0x1d0409282e302fa) (w 0xcec22a80c901b2 0x121c24783b1066e 0x1e844e5845c8063 0x121c2468031012b)) (q (w 0x2ec01a80f88063 0x121c246845d08b6 0x1d040828ae09277 0x9b4568816302fa) (w 0x3cc1ab846295df 0xc4577878895e3 0xc639284870916 0x49419a80f308b9))) (q (q (w 0x49649d8487091a 0x24ee2fb81051331 0x1e82577caeb0f39 0x1c9413e8acd024a) (w 0x183449d87b8824b 0x123456f80949277 0x13ac0b04095890e 0x1ee4082830115e7)) (q (w 0x1e2404a87b5107e 0x5b42438123024a 0xc639280310f4a 0x17d42d5836f0aa9) (w 0x4960d08294812b 0x14724eec9dd0f51 0x287257ac4f5083e 0x13e432b4af78bf2)))) (q (q (q (w 0x5c006833495f3 0xad4171812e95f7 0x2bfe15a812c95fb 0x2c0619b83390715) (w 0x18ea581c5f908d9 0x17e44224b0585d6 0xcf419c89c6908b 0x19841758636960f)) (q (w 0x68415082949613 0x2c360388b009617 0x22e2587c88b0f39 0x14ac2fc83730ac6) (w 0x2c343ce8b070f52 0x1c941728b0b0ee6 0x2c3458787a09623 0x29aa589c77315be))) (q (q (w 0x82c333830509ee 0x17e42f688950c42 0x1d6c58387a90a56 0x1e943b980310f5a) (w 0x31c06288959626 0x69c0d281a1066a 0x29ae58887b50e4a 0x17ac2238afd0525)) (q (w 0xa4c13b81309627 0x2bf60188a6b15fa 0xa4c15082e11129 0x2c4c57e80c50522) (w 0xc45888a6b0f6a 0x11543d040c58e4a 0x31406489cb112b 0x18e2062c3370676)))))) (q (q (q (q (q (w 0xba431a4a6b89aa 0xbd414d4afd8c2e 0x164457e4b11820a 0xad4268863695fb) (w 0x13f4096812b002e 0x2bf455f83051376 0x1eb43ad86610c2e 0x2bfe57f8636825b)) (q (w 0xcf419d860b0bad 0x2c5634981969627 0x23445a86890396 0x144416480a50c82) (w 0x484142813d0a16 0x1e940b982370bae 0xcec57f8493098e 0x48c1d3833d0006))) (q (q (w 0x1d0406b812d0f72 0x9b456687a11626 0x1e7442289dc8007 0x5cc08d8aeb01fa) (w 0x35c001866d0f4a 0x10fc19e83390e82 0x2b343d0812d0f72 0x2ec07983348007)) (q (w 0xc26a845d011b 0xe56687a1087e 0x29621f8aeb161d 0x1e9433384f71275) (w 0x175c30687b9014a 0x23619e833b011a 0x1ed4046890b0e81 0x9b456687a10006)))) (q (q (q (w 0x1c9401880c50f12 0xc621185228007 0x11b2046c56d0c11 0x46a052c46b07ee) (w 0x4b608280c582ca 0x17cc235413d81b2 0xe9e2c7863a866b 0x9b44f646098996)) (q (w 0x11741eb845e8c83 0x277651f845c8d13 0xcd251fc3791021 0x5b42854aff89fa) (w 0x2c4e2cc8544961f 0xaf615e82b90ca9 0x180258bc26d0bad 0xc043204b198ac2))) (q (q (w 0x2c760be85209637 0x1ea42b68b070ee5 0x2c1c3d44b1f8ac2 0x11140984b078ee6) (w 0x15c2354b21857a 0x25bc3dc4b2388ce 0x3c267812a964b 0x2ca62028a9a964f)) (q (w 0x2c8a595c2a30f11 0x2cbe2f98b2d887e 0x17cc3038acd1655 0x2cae3928b2f0f42) (w 0x17cc30086651649 0x1ed2592cb2b09c2 0x17cc0018b251132 0xff42db4899963e))))) (q (q (q (q (w 0x2c962ad85550386 0x11a41f884450025 0x17cc1d1886b08da 0x1802435c04b00aa) (w 0x1542348b250c9a 0xdf4295855b0aaa 0xc58f88990f52 0x154236464d8be6)) (q (w 0x2c7e0be851e9133 0xe8a58cc5f11631 0x2a0432a4a8b9516 0x2c962f78a818ca2) (w 0x1ee2595c3550a69 0x4c4e78b3189d6 0x117424984870a16 0x2cce21f87ad0d12))) (q (q (w 0x1ee24e8c43f13a1 0x4aa59ac6610602 0x116c445848b028e 0x1e8421f83551646) (w 0x1ed43388adf0bee 0x2bbc27f800f166a 0x13840b68160828f 0x20543dc85f71646)) (q (w 0x58656f87a1087e 0x19843dc816d15e5 0x48c0a381610f6a 0x51e32687250006) (w 0x4be30d848f025d 0x51e3928105028d 0x58619e833b162d 0x5b42858493158d)))) (q (q (q (w 0x2bac3ce864d86aa 0x24c40d4af38e4a 0xaf40944b3582f2 0x1ed459885f7157e) (w 0x138400781611276 0x2bbc0b68b32857b 0x244c234493b81ea 0x2bac3ce83751666)) (q (w 0x1e2449d874102e6 0x1c9457984e1057a 0x186c2478130857b 0x28142498863091f) (w 0x1ed40078acd0f12 0x2b9c3a0491395be 0xaf43d083371226 0x51e0a380030e4a))) (q (q (w 0xbac31b800f091d 0x18da15ec66d099e 0x4bc3368129056a 0x121c593412f801e) (w 0x2c8a097c2bd025e 0xa15ec5d90bc6 0x4be0a387a5025e 0x226a247c0c91115)) (q (w 0x10943ae489b84da 0x1d76333880d0a3e 0x3f4489c0d90189 0x10fc24388bc9277) (w 0x24ec3d0800f0256 0x281600187250e82 0x3c50288730255 0x21ce00181470f4a))))))) (q (q (q (q (q (q (w 0x1ee4502c4e1100d 0xdd4428846915df 0x2c9e212851c95e7 0x1d743c48b1b0f71) (w 0x5f43d684c9139a 0x2cce1a9839c9663 0x124c57a8013084a 0xcdc19d87ad08a2)) (q (w 0x2bd60be8b310f42 0xc04598c59b132d 0x17e43dc87a9166f 0x122c2438b230eba) (w 0x1c943d68af5091a 0x2bcc024805702fa 0x1e9409787b510e6 0x1472246c003028e))) (q (q (w 0x122e243848b1652 0x122c0bf881d0e09 0x1e743a0812b02ca 0x124c2648a8e8257) (w 0x14744068aee8917 0x4ac0be8b290916 0x1c94007848d020a 0x51c3d2812f0f6a)) (q (w 0xb8c0a640038006 0x1e243a0812b82fa 0x2b3424980c901b2 0xcdc19d8a8f08aa) (w 0x110c22e412f8f42 0x1eb40098afa828f 0x158c2b78b06891b 0x21ce221888a8ebb)))) (q (q (q (w 0x112c097c003025d 0x2bce295853895df 0x116a57acaef0e49 0x1eb44e5843f1592) (w 0x179c3ae88aa9593 0x118c4458669098a 0x2bd43d083551592 0x13c443b46698f5a)) (q (w 0x1e8421f899090ef 0xde43d44ac995de 0x16e43dc85451022 0xcf419c8631105a) (w 0x2bbc1608b0a95df 0x1a2424984b9091a 0x2a6c097843f08ba 0x2b243da8b0d0ee6))) (q (q (w 0x2182097c6690f3a 0x4bc3924a9b8cda 0x79402880ac825f 0x2ca4150817f04ce) (w 0x1b43b987050342 0x1e745808b0d00ba 0x32444a89cb0e4a 0xcdc19d8669025e)) (q (w 0xcdc19d89b480a3 0x13c4246412f8f42 0x147c29283d507e2 0x58430687b90cce) (w 0x5340a582eb0f6a 0x14409787890006 0x38422a412f8916 0x4ba245c3370676))))) (q (q (q (q (w 0x1e84245874102fa 0x1c92097c0510f12 0x13dc3dc83010c82 0x13241368ad10917) (w 0x5f40288789025e 0xfc41f986568cd3 0x12342208990912b 0xc1414288950192)) (q (w 0x20f411383d30582 0x12363d6875b104e 0x20f614280d70e49 0x12344dac7b5059a) (w 0xb0441e448d84da 0x1ee430687b50c6e 0x584305826d091a 0x1234245851a891b))) (q (q (w 0x19a43a0812f159e 0x586028878902c2 0x1d040b084c71369 0x1e24136812f0cd2) (w 0x178c319405180a2 0x5861368550825f 0x2312245c19903ad 0x89c2cb448d8366)) (q (w 0x20f62228b228cd3 0x180218fc31f0c6d 0x21ac45c46018ada 0x159c1b985f31282) (w 0x3f414d486b8a56 0x26d60d98908918b 0x20c24e5c2a30c05 0x23c0a4483184da)))) (q (q (q (w 0x48444685109593 0x324249816d111b 0xd5421f888b08b6 0x1e7456f875d0f42) (w 0x2b3e02887a515d6 0xd5421f84d508b5 0x2b3c3da8aeb0f3a 0x28c2568c0510f4a)) (q (w 0x1e8454784550926 0x5cc3a082eb15a2 0xc19b833b02c6 0x1443d28acf0f6a) (w 0x2b4608288d69463 0x2c2c0bc87730e0a 0x3243a082f1029a 0x115457384930f12))) (q (q (w 0xcec3d08a8f159a 0x2b3c3da8003066e 0xe51880510f4a 0x116c06484931119) (w 0xc1aa843f08be 0x2bac3ce875d1462 0x143a001c0510f4a 0xc392405189c2)) (q (w 0x1c1621f888a8007 0x22f2392c37f08cd 0x11142354741887e 0x138420285208ebb) (w 0x28c6263845a911b 0xa4a547c4f70ca1 0x1fc1ce4acd85e2 0x3400b86e2959f)))))) (q (q (q (q (q (w 0x2a1a575c7d30026 0x17e4234846b06fa 0x52e049814a95df 0x2bd60d082770519) (w 0x1552429c25f10a5 0x11d41d54afb8bea 0x17e45164b01879a 0xbe417f8856945b)) (q (w 0x2c3601b81a8960f 0x2ca61c681130a1d 0x2ce606980e305e5 0x3400980170dd5) (w 0x111443b4b3b8e66 0x109400948778976 0xacc1054b3d883e 0xace31b8633044e))) (q (q (w 0xa2e05e828b04f5 0x2c0259fc16515c1 0xa14316802305e6 0xa125a0c2830c5e) (w 0x111454f47078e0e 0x18344444a9f8bee 0x212e262884a9113 0x16d25a1c2170c61)) (q (w 0xa0a127c24f0802 0x14f25a1c2cb1686 0x3f408d4b45868e 0x2d260b6811a968f) (w 0xa725a5c06b0241 0x1c7408281850306 0x6160d289048307 0x1c760d0856f12e5)))) (q (q (q (w 0xe22482c52b1439 0xd844bc49738796 0x2d361ec835e943b 0x2d3e32d85e308e1) (w 0x2a925a8c4e1127d 0x110c5224b538946 0xa8416a8af4948b 0x2bd621c85d685ab)) (q (w 0x2d562b686650c05 0x14925abc4a113c1 0x10142874b5987e2 0x15b43034b5b89c2) (w 0x2d7626a86ac8c0f 0x1ab25afc60b0ca9 0x10fc2474b618992 0x14a619e8528891f))) (q (q (w 0x1b520c3c33d030d 0xcf436b46d5867a 0xcd621f8334867b 0x2bfa36bc66115f9) (w 0x15d45804afd887e 0x16362ba858c95ff 0x2c82541c5f71505 0x17643d345dd8bba)) (q (w 0x10d41d684328f4f 0x15642ed855c8867 0x31e06385dc886b 0x1eca2acc4ad1485) (w 0xeaa2aec78300f6 0x274a2eec4950942 0x1ca206ac18301aa 0x74a451c94d1146))))) (q (q (q (q (w 0x19ca0dac1b500be 0x197c45046738306 0x18642618862929b 0x290e1ec863a93a7) (w 0xa62580c0710239 0x151a590c2ab055a 0x8bc11688e791ce 0x2d963308b0496c7)) (q (w 0x29da5b3c5d108a5 0x11142384a7781ee 0x126c2284b698bee 0x60c17986730756) (w 0x12b446c845096d7 0x16a611a85a891b3 0x2ab25b6c20f0331 0x5bc37e4b6f82d2))) (q (q (w 0x15fc4a14b7182d2 0x1c224a1c5f50abe 0x105420d87c5114e 0x3400b86f696e7) (w 0x147a5bac7130026 0x13dc2384b5996b2 0x8d42e34b778bee 0x84c2c6422b8456)) (q (w 0x10f25bcc5c10b8e 0x134234447b88f6 0xdcc4a44b7b8092 0xd5c5674b7d8bf2) (w 0x2b3e40f864686af 0x142a5bfc5e708c1 0x16925c0c50f078a 0x60c39345a58306)))) (q (q (q (w 0x19d60c186748e4f 0x19da002c1830009 0x60c17746778306 0xbce0c182f285df) (w 0x19fa33cc1830cf1 0x60c355467f8306 0x4fe0c1813e8d57 0x19f2353c1830d4d)) (q (w 0x60c351467d8306 0x7de0c181f68d47 0x215a157c183055d 0x60c52c48578306) (w 0x285e0c18a1694b3 0x2892074c18301d1 0x60c4cd4a258306 0x2a5e0c18a969337))) (q (q (w 0x1c1a583c183160d 0x60c5a047078306 0x60e0c18b389683 0x6f259cc0ed0da5) (w 0x1b825c1c67f0d3e 0x158c4824b858d9a 0x2e1e33f86aa920b 0x1d4342c6750d09)) (q (w 0x2e2633f869480eb 0x10542e34b8b832e 0x3400986f2971b 0xeaa5c7c7df002e) (w 0xff459d4b9185e6 0x198455588650902 0xb94503883f07b6 0xa742e985469727))))))))) (q (q (q (q (q (q (q (q (w 0x2b025cbc1b3172b 0x17dc5c94ac18b0a 0x2e4c36b83049727 0x290a5c9c71f0e66) (w 0x263c3944a4387ae 0x1ef40b288f6931f 0x35c3a34b998e8a 0x89c0a84b9b81be)) (q (w 0x1b7c25942298452 0x8c5c544b38d4a 0x22d236fc283050a 0x2c1c42b8997046a) (w 0xb2c16284ad0936 0x19141f185c09717 0xdf42ad4b9d8b42 0x2e861a48b90973f))) (q (q (w 0x1cca4b1c1ab12c5 0x124c2294ba381be 0x2e9e2b18af6974b 0x18d25d4c5810afe) (w 0x1fea5d5c57d0b06 0x148c270880509ee 0xee41d9842f175b 0x1fdc5d4831705ea)) (q (w 0x2ebe18c830d1756 0x15fc51089631269 0x1f143998bb18b02 0x94c20285f90f02) (w 0x1fdc5d78267175a 0xc5c17a8ba91756 0x215a18bc30d0632 0x168c41684e3058a)))) (q (q (q (w 0x2eb61f587ad0ae6 0x2eb43fd85f514c9 0x161c2c4850909c2 0x6ac2ab4bad8946) (w 0x2eb45d587f6975f 0x94c5b98b8d0b92 0xc3418c82090ed2 0xecc1dc8b8f0f8a)) (q (w 0x15fc18b8ba7077a 0x158c59543178b02 0x2a923b4c5810afa 0x28b423587c509c2) (w 0x17e4136829b01fa 0x3b435e4a2d887e 0x157c1be845d01e6 0x12ac3a788b50356))) (q (q (w 0x17e421f8a2d0926 0x1f4c17a85810afe 0xecc1dc8b8f062e 0xc345d587f7077a) (w 0x260418443198632 0x824102827b0186 0x160c2fc843f0bda 0x1f4c18c827d0b02)) (q (w 0x32411b4317862e 0x155c02c85548633 0x1f12516c5810afe 0x6441464aa58ed2) (w 0x6ac0ed878103a2 0x157a0edc79704a6 0x15fc51681db06fa 0x2fc35e41db8b02))))) (q (q (q (q (w 0x160c3d7828f0bda 0xc3418881db0b02 0xc220edc3170f2e 0x82410281db0bea) (w 0xecc5888b3a83b7 0x76c13583bd0772 0xc5e0d9829883b7 0xc5a35ec1b303a9)) (q (w 0x5bc288431784da 0x28b60b581208f5f 0x2dce0bb841b0a21 0x24425d3c1b3120d) (w 0x7845ba829502d6 0x2e9c3cb878104ce 0xc3418882f50c82 0x2cec08281db0fd2))) (q (q (w 0x7861d983b9077a 0x20da186c4eb171d 0x2dd40b5811f00ba 0x1e5c3c081ab04ce) (w 0x4143208ba7053e 0xef459d831105ea 0x76c3f483b30772 0x15f459541db83c2)) (q (w 0x15ac29b41e18b02 0x74449a81910f8a 0x6cc41bc5810afa 0x5d425285109657) (w 0x25460c88950975b 0x16042be81d7071e 0x2ed60b5811e9767 0x14225dbc0df0239)))) (q (q (q (w 0x16745274bb989d6 0x10ec2a3854905e6 0x2cec02f84550ba2 0x1eb41de83b90766) (w 0x2e8c14a8796949f 0xd543e98a4f0192 0x14fc2fd85710702 0x1cca527c3470f02)) (q (w 0x14ec52787f3106e 0x7540c8801f0a6e 0x1e042c0857d03a2 0x1b6636c841c8fe7) (w 0x1fca41bc4eb12bd 0xc8c3c082530366 0x17cc55747f3864e 0x2abe21f8724949f))) (q (q (w 0x20da5d1c5f3165e 0x17dc32948378b36 0x20dc5dec7fb1777 0x18ca5dfc57f0b06) (w 0x1fdc5d582eb09b6 0xecc2c184ff177e 0x1dd25dfc57d077a 0x1d3c3cb8bc181c2)) (q (w 0x2f0e16082eb05ca 0x124c317860d1779 0xcb4160857f0b06 0x160c5dd4bc58fee) (w 0x22343224bbb8afe 0x1fec2cd860d0b8e 0x2f0c3fb8bc51776 0x2efc3ef817f065a)))))) (q (q (q (q (q (w 0x1384291488d8fa6 0x18342e38645080a 0x2efe5dd87fb0b36 0x162420584e3160d) (w 0x260c2e386450b0e 0x15cc2cd860d1662 0x2efc5c78bbd0f5a 0xc9418e8bab0fee)) (q (w 0x15fc2c18253111a 0x76c1de83b90766 0x1fcc10281ff04d2 0x14ec1aa857084d3) (w 0xc762c0857d0a6e 0x9a418e819114fd 0x9a63c0853f04a6 0x2cea192c58910ad))) (q (q (w 0xef41dc83b31656 0x22360d9891c8fe7 0x9a43c082530fe5 0x1fce3358baa84d3) (w 0x15f40f181df0a6d 0x1d3a0efc2690b02 0x2eaa0f1c28501ae 0x8143fb894f0cc2)) (q (w 0x2cae2b781e094ff 0x5dc28784e11401 0x199c5c7841b1676 0xee41338b751776) (w 0x76c13483b3077a 0xa120edc5830afe 0x1e5c3a780d71232 0x2466160894f05d6)))) (q (q (q (w 0x15f410285830c6a 0x124c5b94bbb8fee 0xc8c3368639171e 0x2dd42be85831776) (w 0xecc1de83b904ce 0x1fec13487f70b36 0x106c2e34bbb83b6 0x2dd4129866d171e)) (q (w 0xecc1de83b904ce 0x76c3fd82690b36 0x1b440228678977b 0x11f420685470a8a) (w 0x174c138808b0112 0xa140a181410b8e 0x1e5c3a780d702e2 0xb044a782eb0926))) (q (q (w 0x8142c186350c66 0x1fdc3d6857d0ae6 0x2dd41298bbb177a 0xecc1de83b904ce) (w 0x1fec13487f70b36 0x171a044c73303b6 0x5f426f408b8832 0x15bc0f0851b0a46)) (q (w 0x1384202841b0fbe 0xef41d9893f0b8e 0x1fec30686230b36 0xee41338b7503b6) (w 0x94c13483b3077a 0x22c3e241418112 0x99c5ba82530282 0x166c1d983bd0772))))) (q (q (q (q (w 0x22e0ed87fb04d2 0x5ac0a0c15f0235 0x1c743e9879701be 0x10643e2856f03c2) (w 0x15f449f86470b8e 0x2cec3fd860d0b36 0x76c044808b0646 0x9a41338b7503be)) (q (w 0xef41dc83b304a6 0x22e2c08af68113 0x1c4a0edc5f90aa9 0xe343c0806d04ce) (w 0x6445a241df9442 0x9a603581d483c3 0x1c40eb89510715 0x131c46087f68647))) (q (q (w 0x158c3f4440d8926 0x1c45d9447d8112 0x15f419187c48e3b 0x1b62191c7810b02) (w 0x1eb42b9849b0946 0x2546082811c8db3 0x6ac191836112ed 0x11f4191c7c5126a)) (q (w 0x16042bf82530f02 0xef459d80890fd2 0x1fa42b283b30772 0xd840ed447d8112) (w 0x99c5ba841903be 0x1fa423e85810afe 0xee41de8b3b0112 0x64429b41db8766)))) (q (q (q (w 0x76c3c0807103ae 0x2cec2c0857d04a6 0x11f41d983b9077a 0x22e2bf808a83b7) (w 0x11f40ed8af70f89 0x2243f4857f0b02 0x76e48287c48113 0x1fdc102894f1755)) (q (w 0x14dc586853483bf 0x16042be81ff08fb 0x2c362fa8aaa95ef 0xb044a7860d1261) (w 0x2d1622987d29263 0x139c28082ef08a1 0xd025bac7ad0ae6 0x2e4205dc0350176))) (q (q (w 0x160c3194bb387c6 0x240414c4bbb8afa 0x2efe0ad829e977b 0x2b625e1c43f1461) (w 0x196a5e2c4c7087e 0x2f1e2bf858309ee 0x15fc2c185f7151d 0x1a163428072951f)) (q (w 0xee41d983990859 0x2f2634986a68733 0x2f2e307849b0c55 0x28360d98a0d0531) (w 0x75a5e6c5df0519 0x16444c4bcf80e2 0x16602c837e9133 0x2bda5e8c59f10ad))))))) (q (q (q (q (q (q (w 0x18b257bc2a3054e 0x2bdc47d4bd38c1a 0x199440a87fa95ef 0x1fdc42c866f0fbe) (w 0xaac42b4bd59586 0x2f6627587fa97af 0xe640568393010d 0x117c050846d0132)) (q (w 0x3c06189dd0292 0xaec13d828b0012 0x200c3e9843f0bda 0x8140ff87df02da) (w 0xef41dc83b30412 0xc4c15380890b02 0x1ccc08282a30f2e 0x1fec329830b0fe6))) (q (q (w 0x2bdc5ea85ff0bfa 0x1fec547857f0b06 0x26657b8bd50bfe 0x1fa20ffc1731199) (w 0x1e5c3c08561091a 0x2bdc5ea82a3054e 0x14c1bf40998132 0xb0417581e280a7)) (q (w 0xe4e0668a9683c7 0x2e421ccc99b0d4d 0xbbc22943bd819a 0x1fce13782828bff) (w 0x1b1617986c5069d 0x144257bc0cf0239 0x2f56207838f0792 0x18cc24984c71689)))) (q (q (q (w 0x78c3a785d501ae 0x77c3cb8bab05d6 0x15f42c186230cda 0x2f6e17d8856968b) (w 0x2f763d685730936 0x1da438ec71d0f89 0x18345ee862e97bf 0x2f862d085a317bb)) (q (w 0x75c038806b0db1 0x15cc24d8857042a 0x1fda36cc3c50f5a 0x1ccc3ef8b45100e) (w 0x1c765d4871c97c7 0x5744cb4be58e66 0x1fdc306862d0b72 0x2f9e39987df168a))) (q (q (w 0x9408a80df0915 0x19f45268acb0d22 0x122e3d6857310ae 0x19402f81150bfd) (w 0x18a4245823103aa 0x190c15585c30b12 0x122e39987ad0ae6 0x2ea40ad8b010f89)) (q (w 0xab429485d7089a 0x18ac23a86d90d9e 0x122c4cb85a30b72 0x1eb42b9855917ce) (w 0x1fa45f283e30c1a 0x1ccc3ef8b450fee 0x1f4c3b483228917 0x15fc3f48be30916))))) (q (q (q (q (w 0xc8e39987810b02 0x122e49f815d1661 0x2d143fb860d0646 0x2f5a191c7330fbe) (w 0x18ac316849b095a 0x201432285a10b76 0x17fe30687ad0ae6 0x16ec42b82fb132d)) (q (w 0x15cc416862d08ea 0x2c062ff860d0f5a 0x215c5f2c2ad13d9 0x265c2dd862b08ea) (w 0x1eb42b98b0102ba 0x95412c85ff0c1a 0x1ccc3ef8b450fee 0x28842fc81da9603))) (q (q (w 0x18aa0edc57f07ce 0x2c045f3c587095a 0x1fdc30685ff03b6 0x95439987df168a) (w 0x25da580c7e904b2 0x14ec0c881d30356 0x28841c78361068e 0x1f4c3b487c500e2)) (q (w 0x15f42bf87e91602 0xda2580c7330b02 0x122c5804be980e2 0x1f7c5a287f70c1a) (w 0x122e3c083230e66 0x16f44cb815d0c89 0x1fdc30683230916 0xc8e39987df168a)))) (q (q (q (w 0x18343228be11009 0x122e3998b450fee 0x122c1558a590d4d 0x20143d685730b12) (w 0x1fdc30686450b46 0x1b62245c733168a 0x18ac31685c90556 0x161c24546d98e66)) (q (w 0x19142d185a10db2 0x2d143fb860d100a 0x2964368448b8e66 0x1ad406f82d08db3) (w 0x15cc42b867d1596 0x13b436c4b018f5a 0x1ccc5f0c7ad0ae6 0x10725f5c7df0916))) (q (q (w 0x364565441d80d6 0x1eb42b988571602 0xf8c2d085c69603 0x2fb45f38bea97db) (w 0x2d143fb860d0916 0x2f7a245c7330fbe 0x28925efc7330b72 0x104011813b0502)) (q (w 0x1c408f812103ae 0x18ac3168aa5126a 0x24fc32287e917be 0x2d143fb860d0f5a) (w 0xa063e987330f02 0x2a962cd8bdf0fd1 0x75c01180d70331 0x1c420e4be78242)))))) (q (q (q (q (q (w 0x12cc34b86db17ce 0x15cc23a8aff0d52 0x13b442b441d8f5a 0x2bfe3d685730db7) (w 0x6443e287690639 0x2bfc11881d1126a 0x171c20e882d0556 0x16242c38aa5132e)) (q (w 0x2fb43e98b450fee 0x1f7c191848b0502 0xc7604c87810e66 0x12cc16382cf10ad) (w 0x172423a85a3078a 0xc74315862d0b86 0x15cc245828117da 0x2d143fb860d0f5a))) (q (q (w 0xc8c39987810fbe 0x2f741558b008503 0x16ec2c3899709de 0x1fdc12c82550bfe) (w 0x2f8218ec733168a 0xc745ce862b095a 0x2d143fb860d0bfe 0x1f7c12c82550e66)) (q (w 0x20b423a8bda863b 0x96412a87ad0ae6 0x16ec32289970b0e 0x2d143fb860d0502) (w 0x10763c087330fbe 0x15cc20e82ab0db5 0x161c12c82550f5a 0x16ec4cb860d0c8a)))) (q (q (q (w 0x1f7c5a287f70502 0x282220ec7330f02 0x1f142a5888b039a 0x76c51087e9087e) (w 0x16fc322841d07ce 0x2d143fb860d0b76 0xc743e987330fbe 0x76e3c083230502)) (q (w 0xb44154c27d0551 0x19f435a862b093e 0x1fdc306862d0556 0x15cc3998099168a) (w 0x122e038838e883b 0x1b3c1e487690f8a 0x16f419586ab083a 0x191417a82ab0fd2))) (q (q (w 0x1eb42b98805127e 0x5fc12c82550112 0x18ac5ce825b0e26 0x1fdc306862d0582) (w 0x10763998781168a 0x15cc42b82c70965 0x10ac28e454b8f5a 0xf241e2848b0f8a)) (q (w 0x107427084750a96 0x2e74315862d081a 0x5fc18e87d303b6 0x96c12a82590e26) (w 0x1fdc30683230502 0x1f7c3998781168a 0x114c06e88be83b7 0x19142e6861308a2))))) (q (q (q (q (w 0x1054209840b0b72 0x1ccc3d685730a12 0x1c742cd87e88503 0x124c14085050b8e) (w 0x5cc3a782eb0c72 0xc76399857d0b06 0x18e2191c23103a9 0x1036249874f05d6)) (q (w 0x15f42c1850b0d7e 0xbac252874e883b 0x152e2c188550a22 0x2dd40eb803d03a1) (w 0x104c2c688bf042e 0x1074273854b082a 0x15cc18e89b91426 0xc763fb87330f5a))) (q (q (w 0x143c399816d03b5 0x6c433c441d83b6 0xa742ffc6a70a97 0x17542e6864705f2) (w 0x114408780cf01ba 0x1eb42b9850308ae 0x1ad41e685108d6b 0x138c2738b790796)) (q (w 0x9642dd85bf083a 0x76c3d6831d04aa 0x29aa18ec7810e66 0x160c0b9874f05d6) (w 0x246431c441d8afa 0x142c28784930b72 0x10742be82050b06 0x1f1235ac7330fee)))) (q (q (q (w 0x1fa43a085f91762 0x171c288859b0926 0x50c3a746db8e66 0x86c10c80c909aa) (w 0x1f142c6888b0e82 0x1b6c20a84130a02 0x138c3fb841d0f5a 0x1ccc35a843f09ce)) (q (w 0xac40f141438fa6 0x215c4a78a3d0f2e 0x144424983cd0c72 0x95412c85bb0b7e) (w 0x1ad427184e70286 0x160c18e87d3083a 0x1eb42be8573040a 0x1fdc3c0873303b6))) (q (q (w 0x260c5d487e88287 0x86e2e484150f8a 0x215a158c5f91209 0x16f432286130c2a) (w 0x1eb42b984130816 0x14240b9840c863b 0x15f42c1831d0a1e 0x96412a87f70e66)) (q (w 0x292c29d421b8436 0x122c1b083470abe 0x24143e280711442 0x17042cd87e90bf2) (w 0x1ccc2c0857d0afe 0x50c275821a863b 0xa020a1c78103b6 0x2f7a10dc4a309d6)))))))) (q (q (q (q (q (q (q (w 0x24fc32287e90b76 0x86c3e984eb0c1a 0xcbc0bc87128437 0xaac42b82150f46) (w 0x15cc402892705ea 0x188c33880890f5a 0x125c5ce84ff0c7a 0x1d3c31682c1094e)) (q (w 0x1ccc10d862b0956 0xc7204cc0990c1a 0x86c31580990a02 0x1e040ed81430c1a) (w 0x50e3338a8e8133 0x1fea0edc5f7178d 0x1f7c04c81438286 0x183c23a862a8437))) (q (q (w 0x15fc2fb8aaa8503 0xbd404c87fb063b 0x16360b68a62881b 0x124c20a87410f89) (w 0x1f4c0b6850b0a1e 0x10343fb86138b1a 0x1e5a206c21b0e66 0x19c63fd8a7f0c82)) (q (w 0x86c30987330132 0x2802206c40d0e66 0x1fec2bf858305ea 0x1ad620684e10132) (w 0x9ac3cb80c9051d 0x27b432081050236 0x299418a830f02da 0x138435a85f70cb6)))) (q (q (q (w 0x1fec2bf8583081a 0x26610d87330132 0x86e30882c50c59 0x1fea206c4c71775) (w 0x19b454786b58602 0x168c35346db8fee 0x124c160863a8e27 0x202c4808453050a)) (q (w 0x1fec3cb87d301be 0x19b454781df081a 0x1f7c399857d0db6 0x84442b440d8fee) (w 0x1c7600e80e88db7 0x12b424d8589160d 0x1eb42b9882d0c5a 0x161c1d547698c1a))) (q (q (w 0x114c315813f0872 0x1e5c06f8b8b0596 0x1da4160832b0542 0x26404487ad0ae6) (w 0xbfc306873305ea 0x2f8c3fd476985f2 0x76e3ef82f503b6 0x17b2045c5690115)) (q (w 0x221407e829b04d6 0x1e062c08583087e 0x10343ef88050285 0x105459441db83b6) (w 0x171c10985c0881b 0xbd418e86b48f47 0xd84206431d8fee 0x17e4045855f0f8a))))) (q (q (q (q (w 0x21f440f81ab0fd2 0x16042bf8649177a 0x19c40ed87330132 0x1ccc309831d0e66) (w 0x9b4588408b83b6 0xf141e685c083b7 0x9b40f18baa863b 0x1fdc33681df0f2e)) (q (w 0x14420efc7330fbe 0x266c14d440d8942 0x1eb42b98a5d160e 0x160604584e70e66) (w 0x184e0ef816d0e65 0x19c60458a7f17b1 0x184c33888f70f2d 0x77a309c1df0e66))) (q (q (w 0x7c2c046718ce2 0x48411b84130592 0x35c27185110eea 0x18e43a787fb0926) (w 0x9b40f18a6b140e 0x1f4c20e86710f2e 0x15f42c181df0c26 0x77e3fb808b0e66)) (q (w 0x17020f1c6a30d35 0x10762c3862b078a 0x81417189310e9d 0x15f4184832a8afb) (w 0xa840448209040a 0x22a044c63d0132 0x17e43f4420582ba 0x814104cb310f02)))) (q (q (q (w 0x22c27080890fa6 0x1f7c0a181df02c6 0x5f44d9874e840b 0x2263ef87330112) (w 0x2243e983010411 0x8140ef808b09c2 0x65a044c7df0286 0x2e743488629137a)) (q (w 0x15cc17f87690cfa 0x77c3068099038e 0x78e0f181bc840b 0x2cc414d80410b46) (w 0xb1410288b50c8e 0x203c47080df0596 0x2640e387330ae6 0x81613681df0c1a))) (q (q (w 0x77c317891f0509 0x28c595842e8613 0x1d3c0be82048147 0x2243cb87df1266) (w 0x972102c1df0c1a 0x19f42e386af0146 0xee41d982ff0c86 0x22c04c81c70ae6)) (q (w 0x5f428e8209080a 0xb14166874f0992 0x10fc465826d0612 0x138430682050fa6) (w 0x1e5c3ef81df0116 0x2263ef81430112 0x224051c4eb0115 0x46c06481248287)))))) (q (q (q (q (q (w 0xc3c18a816d020a 0x1fec2fb86510cb6 0x2642bf85830286 0x1ccc044808b09c2) (w 0x28c50087fa8133 0x13842bf858305ea 0x1e5c32080890116 0x2c12044c7330132)) (q (w 0x2272045c66d099e 0x172c2a3409981e6 0x4962cd893f0147 0x171a0a1c1690a1d) (w 0x2c5435341df8472 0x8260b486be840b 0x1722184c4050739 0x38c33c43b38432))) (q (q (w 0xfac1f185c68773 0x15f632f88648ae7 0x257a23cc4790bad 0x1b8425a457f87d2) (w 0x183c31744b58d9a 0x285a2c1c49b0b03 0x17c08e461388ea 0x15062a085d68c87)) (q (w 0x1722338c253065d 0x2db40ea46b58422 0xe0c33946cd83a6 0x18a414443838042) (w 0xb4c0fb86b88dc3 0xb94336833283ef 0x1cdc5c987388d73 0x185c58447338e46)))) (q (q (q (w 0x1da600e8a2a8e9f 0x1e0600e802303ad 0xf861f083e90b81 0x8da1f4c61513c5) (w 0x64c0c04615832a 0x8d42e2418184da 0x175a2e2c25503aa 0x95435345298a52)) (q (w 0x126c368479784b2 0xb143f947ad895a 0x11541e486728f8b 0xbac19747d388a6) (w 0x185607186148fbf 0x1d323f4c5cf0c55 0x17223f9c7dd099e 0x1fde4d183ab0796))) (q (q (w 0x1fee0c982c90511 0x14a631f859b0a51 0x1cfa31fc5e10a69 0x16440d4480b85d6) (w 0xc16044830490ab 0x2292105c0890415 0x22416f48a58112 0x22ae04488aa85bf)) (q (w 0xb5a476c08911d9 0x2244c942d78112 0xb7604482dc920b 0x3248cc089126d) (w 0x22449c400d8112 0x205e0448816923f 0x4a453c089114d 0x22400b40138112))))) (q (q (q (q (w 0x249e0448aa2802f 0xaca498c0891481 0x22442942b38112 0x21ae044886a90a7) (w 0x175a044c0891679 0x85c0cc493384e6 0x24ce3088932926f 0x75249cc00d0de9)) (q (w 0x19f44f9493f8076 0x109420f89d69327 0x5c00986e89367 0xb8418249b9801a) (w 0x27ce308899293c7 0x24e600b80131271 0x215a37fc3470dfd 0x5c3694a099686))) (q (q (w 0x133c41c4a2b801a 0x1ae416a88529483 0x1ae62b28af285ab 0x292e39680df0f21) (w 0x234c38d80e10e45 0x29962cc865694bb 0x29ae288841b0df5 0xc2253fc691032d)) (q (w 0x4842878a8f80ba 0x1f4e01387d29547 0xa2223fc60f08fd 0x4c51547d38fa6) (w 0x2a9625287549457 0x6f2555c59f0b8d 0xd2c1c54af38462 0x2c0605c86f495ff)))) (q (q (q (w 0x2e8216aca6705a9 0x1a840de4b098696 0x33c06e82f2962b 0x22fe19b88be9653) (w 0xa0a595c5a30c8d 0x65c1434b3d842e 0x2db610a8196968b 0x1cd25bac3c50711)) (q (w 0xe7a5c5c75101b2 0x36439c4ba1868e 0x3643964ba98eaa 0x128c2294bab8e92) (w 0x2eee25e87429763 0x2f1e21184290e85 0x82a58acb150bb9 0x5e41954bd98b22))) (q (q (w 0x22ce459835e97b7 0x14e429b80351699 0x176c2ef8291006b 0x2f762e78646969b) (w 0x5a192c5870649 0x191a5efc4bd099a 0xf942e14be1846a 0xf45c14be38b92)) (q (w 0x2fae1af88aa97cf 0x2fb62d585f51299 0x1d0a5ddc4cd1775 0xd25f7c4f309f2) (w 0x1d225f8cb0b12e2 0x6845e64bf38962 0x47c036870297eb 0x24e25fbc16302f6))))))) (q (q (q (q (q (q (w 0x4725fcc4bb0996 0x93c32d4bfb80c2 0x2ffe212874297fb 0x215a600c0270f75) (w 0x1c6a601c4ad0936 0x6ec5c34c058962 0x1f4e3e987ba970f 0x163c1a9863f0c65)) (q (w 0x301e10a81f68c7f 0x104425a4c098556 0x302e2cd89c8896b 0x205a0c0c1950301) (w 0x1b5c182423f847e 0x2192606c6550daf 0x194e30b865307fa 0x2d2a432c17711ad))) (q (q (w 0xcdc58448d782ee 0x1fee3fd87269613 0x142a111c2230351 0x102c2844c0f82ea) (w 0x14d442a85389823 0xd640d3853890ab 0x305602a855a9827 0x7ae438885303d5)) (q (w 0x1b5c48285ad1619 0x21c60e382a890a7 0x2132482c00f1171 0x4c36e4b0d8b1e) (w 0x203a60bc017001a 0x2fc25b6c8e116da 0x22c25f8c2a10342 0x130c31b48b186a6)))) (q (q (q (w 0x2f6630d8bd89833 0x306e2c784d70c65 0xb7c31b8bd90c75 0x624459885485bf) (w 0xd7c42a48b38016 0x2f6626782de90ab 0xa0a5e8c59d17a1 0x18c0ea4c1d8326)) (q (w 0x2da627d8b6880c7 0xbba302c5f30c09 0xcdc33942ef8676 0x29c62fc8a708ce7) (w 0xe0a342c0030d09 0xa8416a43398672 0xc962ba832485ab 0x2d8a1c1c57717a1))) (q (q (w 0xcdc3fb4b638372 0x2dae1778b6a8fef 0x3d414a84d50a65 0xfc19c453385e2) (w 0xb5617282d48673 0x18ea3fbc9af0fed 0x108c3844bd18a5e 0x308610c85c2983f)) (q (w 0x308e212841f0019 0x1cea612c195050d 0x1ca2613c71f01b2 0x36439e46838d06) (w 0x108c2904c298e42 0x1cbc06c874a9857 0xb744e2820a985b 0x27162f0863685bb))))) (q (q (q (q (w 0xa1a526c34d1499 0x13445154c2f84e2 0x110c4334c31897e 0x1354582486781da) (w 0x30ce4298838960b 0xd74490803308c5 0xcbc1308816986b 0x205e0b4871a84c3)) (q (w 0x30de25d84cb15d5 0x30e629585631125 0x30ee2c7835b0a75 0x30f610b820f0b91) (w 0x8fe196823f0665 0x30fe25f84d10e85 0x310626384cf0e8d 0x2c62621c0ed0de9))) (q (q (w 0x256c59d4c458cd6 0x31261f9855e988f 0xefc0098017067d 0x118c625c35d06b6) (w 0x313e0be823e989b 0x1e42628c16d1559 0x6c40744c5382da 0xbac3368c4e98ab)) (q (w 0x315e4418016989f 0x27a262cc2311705 0x1a2c0734c5b82da 0x1c4a073c0030cea) (w 0x10442e485c70b16 0x22d2345c6d10f2e 0x8fa389c2ff035a 0xfcc0094c5d8cda)))) (q (q (q (w 0x3242314c5f879e 0x12fc220845a98c3 0x1b5e36b865298c7 0x319613681b31219) (w 0x319e38a806d0f8d 0x11825fac2a117e9 0x34009834301f2 0x163c62583bf002e)) (q (w 0x12fc2688b8e88c3 0x31ae1838af898d3 0xa32636c1711039 0x6240c682e50542) (w 0x2fd61728bf498df 0x146a2d8c5b118d5 0x2e407c4c6b883e 0x11840978a3098e3))) (q (q (w 0xd0a097c4c71896 0x178c60d8013077e 0x4bc51888670132 0x47204cc4c71896) (w 0x13e45f6412f8192 0x12a6254851090cf 0x13843404a31881e 0x1c6c0ba86fa97db)) (q (w 0x202e172880a98e7 0x1d62092c1b30249 0x7c0cc4a6794ce 0x1af435381d10d26) (w 0x2e5a63ac59f0366 0x104c2544c778b36 0x12de5c284b68953 0x269a5c2c25910ad)))))) (q (q (q (q (q (w 0x19449149a780ca 0x14f4295857098f3 0xd1c2c281910a76 0x1bc4bd85c903ae) (w 0x28aa037c38104b6 0x14d24bdc4270842 0x6ac48b4c7b8ac6 0x4e409b8774922f)) (q (w 0x142c24c89a2826f 0x124c2884c7d8a1e 0xe24010834e98ff 0x3443ba4c81871a) (w 0x320e2f0855e81a3 0x321606d80cd05e5 0x6240c7856f1125 0x322601781a8990f))) (q (q (w 0x322e1d2804d0735 0x1baa646cc6f0eb1 0x83c4c14c8f81ee 0x324e012838a9923) (w 0x1a7c33b80d51235 0x2cc073469f8d36 0x32560b28a289237 0x16d2357c67d0d5d)) (q (w 0x13dc2334c9787f2 0x326e20a89e69933 0x119a447c43f111d 0x15dc2a34c9d887e) (w 0x5f456b4c9f8af2 0x5060ae814095af 0x312c22d4ca181be 0x225e44b84529947)))) (q (q (q (w 0x17fa286c4e90a19 0x266c14e45ff835a 0x9b406680db0bfe 0x155c45d8554994b) (w 0x329e32f8a829177 0x30415a81450251 0x10ba655c6371953 0x12ec45e83b1076e)) (q (w 0x186431b4cad8882 0x32c646989c2995f 0x64414489c30e45 0xe5c31b85390582) (w 0x11a452e85db0722 0x58c655886108d6 0x18da1c8c51b0a3e 0x111443b8391028a))) (q (q (w 0xe4625d851f0c32 0x4a4234800f06fd 0x4a631b82b51952 0x4a42fc8cab0eb9) (w 0xe44217817b10ee 0x146c30c83b1076e 0x10ba094c4bb0a3e 0x147c1d883b702fe)) (q (w 0x1e3a15ac4bb0a36 0x1d1c430872b1062 0x32b428f8491028a 0x146c15a81290856) (w 0x186425d86370582 0x29bc1c64129888a 0x40c1794145823e 0x1f4a15ac3ab01fe))))) (q (q (q (q (w 0x17b2138c5d504e2 0x18ea1c8c18d031e 0x96c49a439785d2 0x1c2c03687bc8fa7) (w 0x32a61b6846690ef 0x10fc5e280f91321 0x290c5ac83be9957 0x32ac26382eb02fa)) (q (w 0x19b400a87611786 0x267c1748c889957 0xd4c2c783dd0c76 0x31aa644c66d084a) (w 0x5ac08d4c6b89ea 0x32a627a8ca8995b 0x3222659c3031655 0x13d45544c898996))) (q (q (w 0x32d60358bb49553 0x17e423385e70abd 0x25362fb894c996f 0x32e61f7801306fd) (w 0xc265dc301053d 0x13c4094403189ea 0x32fe2fb8c98997b 0x2112660cb1b0dd5)) (q (w 0x145416a4845821a 0x11b45d385d91456 0x19b465e810d0602 0x11a228ac2e50dd6) (w 0x330437a8515021a 0x1b9c1da88450dd2 0x14563368cbd1262 0x131c3c788311881)))) (q (q (q (w 0x211452e811a908b 0x29743ba4845899e 0x131c422872b0e46 0x18d417282c1099e) (w 0x3f41ce83a30a5a 0x58c15e884596f6 0x31ac55484f508de 0x24c428a80890026)) (q (w 0x11ba28ac66d197a 0x330600883bf021a 0x13d423781631089 0x2240098c6b1552) (w 0x24c428a85e30686 0x2263368cbd1982 0xdd421280491665 0x21162ec89a48a2b))) (q (q (w 0xdd428a858f0c66 0x1bd228ac66d0996 0x1b9c0c48a191636 0x3ec28a83af0dd6) (w 0x132c4e8895b02fa 0x34044c66d0112 0x1c0864515802e 0x192a50cc089134b)) (q (w 0x1362599c4e70b42 0x2bea660c61d0c2e 0x1b7a57dc5ab06f2 0x7408d4cc38b12) (w 0x13dc2be4cc5823e 0x5fc056457d8bee 0x117c24184dc998f 0x131422d4cc988c6)))))))))) (q (q (q (q (q (w 0x305c666cc4b1997 0x30761658c1c999f 0x114c01d802105dd 0x334608d812108ae) (w 0x177e2ef85eb08cd 0x334e1a0834308cd 0x27ce31889f30c55 0x14e2037c41900dd)) (q (w 0x183c1924cd58ac2 0xe0c2e04cd78c22 0x5f416b832c99b3 0x22b601688ac99b7) (w 0x156a66ec16d1385 0x17e41b9818b031e 0x13f427d893899bf 0x338e25e83be99c3))) (q (q (w 0x25de0c7818b12ed 0xe42672c5f30c0d 0x13346714ce7887e 0x2dd61e48b7499c7) (w 0x2532673c61719cd 0x158c66f494d89ee 0x25da674c76519bf 0x62429b497786e6)) (q (w 0xd6c2cb4ceb831e 0x339e2fb8ce699db 0xefa3fdc0e10ff5 0x13345934cef888a) (w 0xfec2008b4e964f 0x34c1dc44018bee 0x33c621d84528773 0x15b43ab4cf381a6)))) (q (q (q (w 0x2d562f78b5499eb 0x144267bc3250b81 0x228267cc50902ba 0xfbc1bf4cfb8cc2) (w 0x23be477845299fb 0x33fe3ac82e514cd 0x33d2680c4e90a11 0x13dc2914cf592b2)) (q (w 0x6244954d038cce 0x24ae29b8597031e 0x157c1bc8cef14f1 0x62c008800b002a) (w 0x276c29d4a79831e 0x6240fd892a93b7 0x25d450f492b831e 0x1baa4bac0c9022a))) (q (q (w 0x4400a800b18a2 0xd8444f853a943f 0x972677c58f113f 0x29cc14946af8d5e) (w 0x129c42b821b0eb2 0x18b431582c10956 0x1d6c0c48011031a 0x2a441c44a738ece)) (q (w 0x6242c2853b068e 0x2a4621f84e1031e 0x2a4431686b514e5 0xe443058a1f082a) (w 0x276a35ac76d087e 0x6241ef83eb1896 0x139435a49db831e 0x10fc1c8861d13b6))))) (q (q (q (w 0x1ad620a8a1f0bee 0x2a442e4822f0b81 0x17dc50f84150d6a 0x5408683348d6b) (w 0xedc31049db8022 0x81c2f98ba30722 0xbfc67b4a73887e 0x1ba42cd899705f2)) (q (w 0x1d6c008800b002a 0x157a548c76f0eda 0xec42db8597113e 0x17e41c88621076e) (w 0x138c273843f1522 0x6240fd86b50ede 0x81c100818f0316 0x119a35aca1f082a))) (q (q (w 0x8042fc8a7912ae 0x63c0c48c3b09c2 0x227e50f843f0d6a 0x2b3c35882ab0d45) (w 0x44c12e8c8d0eea 0xe3c2458571022a 0xf2c4668b7319d6 0x2d8c1e6858b0b0a)) (q (w 0x17ec2e38b790b82 0x10541c087670eb6 0x139c27186b50c46 0x1ba42cd871f143e) (w 0x440058015113e 0x3cb8ede 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(24,1153045213557817489),(26,8560307180278673342613),(40,122602056712224),(41,1035941177416278159),(44,1035941177416278183),(49,328789163828887559),(55,1116985071463899153),(58,178283314408939000453610389508),(68,9372085523858725159044),(69,139104060448925),(70,140754199969961),(74,9408884439714182586569),(76,77380587521267341435977908),(81,67627347927078),(82,135254024773782),(93,7342691439533838475398),(98,15944596504596),(99,1153061707239284891),(104,32988905840659),(106,14942159953224739758086),(115,25388475337673277540712452),(116,207993875794555023565875363844),(146,69825901346857),(148,1153060607929073883),(149,8302025724603659403412),(150,1946361876),(151,81915294171144),(155,51130847731741),(158,5704491033),(159,1842030525603495980),(160,52231030382612),(161,53332622835741),(162,609133602459388546232088731656),(163,120960574455955),(165,66498483964537087903039633),(176,68725181423645),(192,2576128482901506729126833940480006),(193,15089819494550180372486),(194,1139538264241643693),(195,26643054691),(203,1315075283132653572),(204,1315079681447600132),(212,810742502202318980),(218,463893304023654407),(222,10847144907794660253702),(226,105014636109975),(236,136905171460193),(237,12818227225),(238,382843355278901268),(239,43984693362735),(240,129757941899301),(241,262474118076930293647676858374),(245,8560127020898335375496),(251,37480611392548597035008028),(255,436899746289000473),(258,32038674249289998237212676),(260,53332622876701),(261,102266259734690),(269,68726724976693),(273,851279296895164548),(276,8744747577974843482260),(277,5369094183),(281,3355828239),(283,3557064724),(286,1153024870445277344),(287,77380587498732848678191264),(290,1035944471051493460),(291,13825794191),(295,16040902799),(304,633901772789628505770020831377),(308,216195324652494865),(312,210471569778508172905779724294),(317,102266662445202),(320,68726725271643),(325,102266997989525),(340,136351858360373),(343,37782916774036839080493084),(344,15973802185),(345,77380587633858430155210914),(346,262470492037476332790977060868),(349,12081062043),(350,16846143623),(362,1139534412930949280),(363,103915527094429),(366,77380587498728999716487330),(367,9445872497402972487837),(375,32039670540121858879045636),(377,1842008532686258180),(386,140200551743650),(388,905332389907071057),(390,8265123243004034801759),(395,56629010014249),(396,9999654948),(398,7382736973),(399,9445872513898734100641),(401,283753167957860360),(402,37782953658532082238308398),(410,136904097570966),(412,342312608973602825),(414,26374619235),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,1459208065542299652),(423,1459212463857246212),(427,7859249834636969386117),(431,954875284611965060),(436,1468216364308684806),(437,1468229558850871302),(440,7674777890300112208007),(447,1035941177416278150),(449,33551491928950896100589612),(456,137455463973027),(457,144296838723706290206013813650359027146756),(459,1153060608667254957),(460,262463237744553761984097738756),(467,1153060607593390268),(469,15053020595190753755202),(471,923326993851793540),(473,43984559145005),(474,932334193106534532),(476,14647097636781151133702),(477,986377388634980484),(478,17614096554156082120614521895129235460),(479,119860593524899),(485,9371905345783400767561),(496,7248404551),(500,8523595835),(512,9408839390521352962191),(518,436895898468458528),(526,68727664918605),(537,123159329702032),(538,1071984270166769830),(542,1801489334609272850),(560,626469296850763880140341936284),(564,14899789974),(567,123708951306390),(572,441403896880578610),(573,1801492083388342290),(574,8707908162161353261224),(575,4612109407376003186714),(581,360328106927792153),(582,69825901010985),(583,14295834645),(596,53331481591837),(601,2150173130585465956269840052797468),(602,20605184107796781495951768475314700316),(603,2515281262251981731506388558430236),(646,436899746759172128),(650,76776124611460026378846409),(660,14905541229739265114162),(664,1049455825259896980),(665,1139527816062607517),(672,4501505510174120886311),(677,14647012054643396198404),(678,1076488417469587590),(679,554659404659050867546205044872),(680,562996686222671901),(684,68725181653069),(686,74960817064825511073480744),(697,6375989296),(702,140204712927422),(703,572025878461669447),(704,68725651497020),(705,68725584339004),(710,563003286044188697),(713,1044959372122628260),(715,138554371571884),(722,314470321470415540720478142508),(724,13503584176538181550119),(728,1153061707440578735),(729,139654017630414),(730,131407076245678),(731,139654017433774),(738,486432743375577096),(750,123314344747336099095494722),(751,14899790003),(767,262463237744544753136515039236),(768,140754200477865),(770,139104932864184),(771,136905707946153),(772,1153060607928934588),(777,168797668190788820784223236571619326476292),(778,46732801286149),(784,1144052860663316666),(799,9445872504003129614537),(800,4161183769),(801,184661330094096391),(806,959377228058837017),(809,9445881522749001294014),(811,1153061708313116862),(812,17181909224),(820,138554371571901),(824,1153025970829262897),(825,2804229396311381688324),(826,1751936540138848260),(827,1769950938648330244),(828,1787965337157812228),(829,129757942939685),(830,1751958533056086060),(831,1823994134176776196),(832,53332622934045),(833,900805693085909013),(834,21761550277852453192908804),(835,3350793),(836,117112082899092),(837,8032148671855894959514784274792489),(838,56631425687559),(839,3350805),(841,3252517),(843,3350821),(844,3186983),(846,3252519),(847,730406688509696678035254820870),(848,3350823),(850,14352044320389790793794),(851,1783483730447679532),(852,14499618272979467206722),(853,1819512527466643500),(854,14765695124),(855,32038674262801896899411984),(857,3350833),(858,1135024215025262665),(860,127006747730084),(862,56628070391816),(863,436900846605959197),(864,3252549),(865,3318085),(866,25390246427791075900964868),(868,3252551),(870,10773132748769539981316),(871,14942340130748496445506),(872,14610298737421724516418),(873,756685010740740136),(874,27381252195),(875,9445881522749001293986),(876,2150158272886700134584117446836249),(877,2150158270771006118243477641109550),(878,900800198816596040),(879,163426221028544491710826299398),(880,4612176961917619044372),(881,954843394345042004),(882,1134987379439861884),(883,1143994578694602878),(884,1035908187637710950),(885,80273342496792),(886,4160954387),(889,1008886589873487968),(890,810728206269186100),(891,657604719426961424),(892,37782953658532082641051652),(895,8338666980381257408572),(898,14295834772),(899,2150098844208105591415719610859524),(905,69822545518633),(910,207993875794555023565875388422),(914,74357424408488180461404294),(915,2150098844208105591415721020260358),(921,69277554475032),(928,14765695177),(929,1117012568181407864),(935,140204712886429),(942,135254830178454),(948,22542538678277),(954,4026966036),(960,26391030702085),(965,1035926878865449012),(971,1783483730447704105),(975,59378527240209),(977,7382630445),(979,9261305965378909757502),(981,6493974569610130817105),(982,119688268305299409180672066),(983,53332488618001),(985,1116972980930379896),(987,53331213451272),(989,382843355748802580),(994,68723436593188),(1001,328785315336757265),(1007,9445872480910432272541),(1012,68726725247027),(1017,1139532208941039644),(1019,15052980062794107363376),(1021,2150145887743245451231439786057734),(1025,382835107532316694),(1026,69827377741886),(1027,8523849822),(1028,563009333223923780),(1029,139100904914972),(1030,1148541614803255456),(1031,46733271146521),(1032,140201827098822),(1033,56629546762262),(1034,8523849825),(1035,85768416796696),(1036,1153061708313116883),(1037,66498963579883003948712076),(1038,328780366661992465),(1039,8254898198),(1040,69825297104918),(1041,62870636653085369849487502),(1042,4161183766),(1043,1153061709319864540),(1044,140202632429718),(1045,68725651243059),(1046,69827377725500),(1047,117111478722693),(1048,32988905840665),(1049,1148557009912430812),(1050,141303955292256),(1051,69827377815649),(1052,140204712886460),(1053,141303955308668),(1054,135254830178439),(1055,140204712886453),(1056,141295700902008),(1057,9076843046387410608294),(1058,16845947030),(1059,101712878960664),(1060,101716972601368),(1061,1013427028241260745),(1062,1153061709319864508),(1063,122059280793735),(1064,1148541613527711879),(1065,1148557008704086178),(1066,5132024102214232180264296217116804),(1067,262470492037476332793191841836),(1068,17181909176),(1069,846777897163399315),(1070,959370087072440467),(1071,905332937381265540),(1072,1153060609606779061),(1073,9445872513898734067869),(1074,436871705521209361),(1075,1148557008704381135),(1076,563000534983155732),(1077,136904701452456),(1078,959379434061930643),(1079,1134960438653132824),(1080,136351857418281),(1081,117111478452371),(1082,69825498669118),(1083,7822320286348798533641),(1084,46733808001044),(1085,17114800312),(1086,69825901346878),(1087,1139548159779184797),(1088,130300517498972),(1089,9224371956933029240979),(1090,135254830129302),(1091,9076816019291618558130),(1092,572025878662783005),(1093,117112082866324),(1094,56628405936150),(1095,14295400581),(1096,1157562007659987028),(1097,1044959372659728548),(1098,1153061706366836926),(1099,414377898989232148),(1100,135254024446087),(1101,68723033743380),(1102,120960574455941),(1103,9371986438067302703177),(1104,9445881522749001547998),(1105,109960826789897),(1106,9298203972522273767557),(1107,102266460979345),(1108,95668719894569),(1109,1135034664614461636),(1110,623993417214851918167220232325),(1111,4026966052),(1112,1139538264241840329),(1113,626467785914823261992053440675),(1114,4161183782),(1115,101167217918125),(1116,74357498236005667501834374),(1117,74357719601440902301991080),(1118,120960574963913),(1119,32039854985043498058162180),(1120,69827377856604),(1121,9335160511064878760114),(1122,10133946418),(1123,90713266470932),(1124,140754200363239),(1125,68727664451629),(1126,53332488560672),(1127,1148555905367113890),(1128,83015275585544),(1129,810733700538114069),(1130,414377898519330836),(1131,436871705521192977),(1132,563017029335531597),(1133,81919790981188),(1134,53331213467656),(1135,436889300727308313),(1136,46732801245209),(1137,436895898602283028),(1138,53331213467716),(1139,60480052248614),(1140,563009333223923732),(1141,328801260268757017),(1142,103915996954786),(1143,563000536660934676),(1144,563000536661000252),(1145,828761849185280148),(1146,382835108740366361),(1147,46732801212441),(1148,103915996545052),(1149,16712007864),(1150,53332018634777),(1151,109960827248721),(1152,69825297104947),(1153,756683907134595081),(1154,74357498236005667501834387),(1155,4161060889),(1156,8523137049),(1157,562979093835128857),(1158,3355754521),(1159,17593863831559),(1160,81915763957782),(1161,46731190542358),(1162,9445881522749001547966),(1163,12819161110),(1164,77378263046846124922241169),(1165,25388475337674377253666820),(1166,3557081110),(1167,77380661141591754940874897),(1168,1044959372659425413),(1169,238708374114467845),(1170,68723033743385),(1171,557137400726875964603970633879),(1172,1044959372122824868),(1173,16913334435),(1174,8560226109437798293637),(1175,14295793812),(1176,8043699260975622668420),(1177,68726054076475),(1178,328789163828887577),(1179,1315111018065862660),(1180,981897982156111924),(1181,83018832388121),(1182,562996688168656916),(1183,216195324652478471),(1184,136904701427878),(1185,631419243840446821342454792354),(1186,16711950520),(1187,1108009217485824198),(1188,135255031505094),(1189,9445881521099733999806),(1190,140204713033953),(1191,103915996954748),(1192,1677885448),(1193,562996688168656921),(1194,5192920848324896149781944565596316),(1195,139654017376430),(1196,60480052314153),(1197,9445872500153832251552),(1198,1144051210187161672),(1199,69827377872990),(1200,1153045214363123869),(1201,9076870067985173766183),(1202,16711999672),(1203,40136738021393),(1204,40136738152465),(1205,124257968619629),(1206,9076843046387410083975),(1207,69827377815646),(1208,1022420481855627428),(1209,490936345016475718),(1210,66498778752108109456678933),(1211,130857387499683),(1212,140202833658006),(1213,8043721778971679006760),(1214,1153022670414536765),(1215,8560329696077853819015),(1216,140202833756310),(1217,69826236964912),(1218,76472675504764283819761758),(1219,79168125870104),(1220,1134986279256465449),(1221,6494006103054195196039),(1222,116558702747783),(1223,109960827117592),(1224,1139534415078768788),(1225,32038784983802034472189980),(1226,9076838540037124833391),(1227,69827377872958),(1228,9445881518899099295766),(1229,1787965337627713540),(1230,138004548583588),(1231,9445872506202152796324),(1232,846777896827879487),(1233,15053020599039849799746),(1234,10134634629),(1235,184665178854596613),(1236,53332488708128),(1237,53332421115933),(1238,8523595801),(1239,876592),(1240,1116994974048518160),(1241,9371959419221405409406),(1242,69825900912665),(1243,572010485097168925),(1244,1035947774888738918),(1245,1153061709319749822),(1246,414377897445457925),(1247,53332421550112),(1248,46731391868947),(1249,2147688468),(1250,1153060608063275196),(1251,56631426072617),(1252,8523726945),(1253,1153058410315186357),(1254,120960574726301),(1255,140201827098825),(1256,139102516781257),(1257,1153060607526084765),(1258,76472675504764283819638864),(1259,1144034165945630846),(1260,1148557009710989502),(1261,136904097570979),(1262,76170591758968490734878868),(1263,53199119357155448965939336),(1264,53332488593440),(1265,1148522921024987298),(1266,22542136057863),(1267,876624),(1268,328785314934104086),(1269,69826236964944),(1270,4161159193),(1271,544759510679549847462585974924),(1272,563003285440167968),(1273,309517654729598767095030841372),(1274,17614096554156082120650568836170743836),(1275,120960574963733),(1276,1153024870512328767),(1277,8389484636),(1278,68725651243067),(1279,68725651234845),(1280,1148555359906676926),(1281,69827176046639),(1282,14966317181),(1283,140204713017532),(1284,170158797597617918186886011465999340421166),(1285,127008492921033),(1286,56629546958889),(1287,3288719382),(1288,68725651152941),(1289,382828510462550021),(1290,12818202662),(1291,168797668150216573936684183442075429158916),(1292,9372085523858725200018),(1293,8523702366),(1294,140202833264711),(1295,89616707993673),(1296,360328107062009881),(1297,563017030878765101),(1298,207993875794555024665588318212),(1299,7268863942938726662278),(1300,328785314934104084),(1301,981897982156013608),(1302,13745237663752),(1303,990909029164687517),(1304,436891499951816733),(1305,14899789847),(1306,9076797998842304970887),(1307,10067107911),(1308,13288333335),(1309,6375923735),(1310,69826370846779),(1311,140203236409551),(1312,1148557008301424797),(1313,1153060606586691772),(1314,117111478722707),(1315,7859249836836194402440),(1316,1108007568419635350),(1317,1008905279020638229),(1318,97926385999568826144456708),(1319,16711753912),(1320,14899396679),(1321,2147688456),(1322,1044962121103253640),(1323,1108007568217923730),(1324,14647097636780345917465),(1325,122408425186410819356295234),(1326,98966516178965),(1327,110621361560689984376537134),(1328,1008921229187940551),(1329,563003286044188704),(1330,1153061707239112815),(1331,103366442377268),(1332,1130504673687797908),(1333,648571678829576216),(1334,1108007568217915463),(1335,1108007568217268247),(1336,8560329703774234132630),(1337,628949711471123399968500023459),(1338,123314344747335549675126816),(1339,7859209291242790887558),(1340,9335160517662753783971),(1341,1044949476249747589),(1342,959382182505652371),(1343,1747420847360221188),(1344,77380661420849021262217422),(1345,9445881522747927675086),(1346,7674750867053080666247),(1347,116009349464196),(1348,66498484090639526938181777),(1349,76775608134141813517041800),(1350,436892599463739424),(1351,905332389906620425),(1353,1468216364308684839),(1354,56628204453895),(1355,17614360195764927892965315670062546948),(1356,56631426162767),(1357,1139548159779504309),(1358,53331683303456),(1359,17114554566),(1360,1076486768202145926),(1361,497711744852354372390789259284),(1362,9371648620262064889941),(1363,436900845800595473),(1364,1153045213558153376),(1365,56630217932847),(1366,53332622778400),(1367,74357424408489829728845958),(1368,74357424354439486904647814),(1369,56631426146377),(1370,135805256892580),(1371,129757943226532),(1372,136905037242564),(1373,135254226026646),(1374,7859128219301800099880),(1375,140204712829085),(1376,15906250862),(1377,16980582584),(1378,10810269458237556883522),(1379,14765695172),(1380,56825417187140972093513861),(1381,52232909922324),(1382,9334867750697129189524),(1383,69826370846742),(1384,22542136057873),(1385,1126035162276708530),(1386,1108007568217882758),(1387,1121520017173348509),(1388,120960574963845),(1389,10403111046),(1390,436899746758762521),(1391,68725986992195),(1392,238708374383042582),(1393,436878302859436054),(1394,66498779337637093843378310),(1395,436895897662758937),(1396,140754200477897),(1397,981901280825409620),(1398,1139548161390117045),(1399,1040453570586132612),(1400,990909029500035205),(1401,10847144917140509089798),(1402,549493036716564530),(1403,382819713698390024),(1404,9445881514501254799550),(1405,1148545463832297679),(1406,1148554808473018518),(1407,382846105198592005),(1408,6641507992001781465140),(1409,127007687491734),(1410,1153060608667197597),(1411,314468809833471633322033012780),(1412,262470492295739760873408970758),(1413,103366241099924),(1414,1153061709319610556),(1415,53332622934041),(1416,12818202649),(1417,131398552535110),(1418,144296673199048180279921125094338419023878),(1419,67076786634805),(1420,17181909223),(1421,8523259929),(1422,9445746397716005126301),(1423,1153045214564941981),(1424,4094124070),(1425,135254830104711),(1426,77380661420850670529659086),(1427,8302034745000006516893),(1428,15089819494548301324294),(1429,69827176153135),(1430,135254830129287),(1431,136904097570951),(1432,69827377815614),(1433,69825498570814),(1434,66498963782544987180384401),(1435,8523849831),(1436,64381498707634834069553192),(1437,119860593524760),(1438,490925348289396781),(1439,29139004497942),(1440,170161456337575601869779096912309474443270),(1441,563000534513369133),(1442,88253540411943916274876420),(1443,83015275585556),(1444,53327991848980),(1445,184665178586120209),(1446,74659729605326637284892836),(1447,77078097870495645380886678),(1448,122604070322279),(1449,563003286044188745),(1450,140204444156073),(1451,53332018831392),(1452,1153045214430617760),(1453,122609573044256),(1454,139102516387988),(1455,9445881518899099844731),(1456,123709353599124),(1457,6912614447),(1458,1148557009039884445),(1459,54432000286740),(1460,140202431004822),(1461,20771337580030681127413450389388836868),(1462,10773281374154447331332),(1463,53332622778397),(1464,85771571437601),(1465,53332488167441),(1466,51132458672198),(1467,1148541614132084886),(1468,37480759097117672680816706),(1469,14899290247),(1470,127008694296777),(1471,1022438075987951764),(1472,53332622811168),(1473,252559716987521837668862312452),(1474,2150158270771006118241827769663529),(1475,2150190453584585906418744278794244),(1476,1319590975911280644),(1477,1116978477548609557),(1478,60479649685552),(1479,1008926177124515936),(1480,262470492037476332790507159556),(1481,140204712566808),(1482,60480052051990),(1483,60480052076566),(1484,7822320292945063223321),(1485,954848886466486293),(1486,69827176529999),(1487,9076843046387410321543),(1488,8560226109437932273733),(1490,121501739794452),(1491,56629009915929),(1492,1144000075715485717),(1493,1008892084881104917),(1494,436895898468065297),(1495,9076870068535266394151),(1496,563003285440184340),(1497,2150170653798360943369593620054020),(1498,13745371881480),(1499,382835107062530056),(1500,69825498677328),(1501,9150598491985956544632),(1502,69825297104934),(1503,52230963380257),(1504,46733271146525),(1505,139103322153156),(1506,139103322153093),(1507,9150598490336890331256),(1508,1319612968828518444),(1509,68726725238869),(1510,1112492474403037348),(1511,328789163828871193),(1512,9445872504552885289125),(1513,69827377856572),(1514,436891499951816712),(1515,2150158270771006118244577354039340),(1516,9445872500151751557277),(1517,7010609525906457469073),(1518,69826370846771),(1519,1013431426018943123),(1520,572024227046481959),(1521,7248404528),(1522,34088954585113),(1523,252559716987521837668862337028),(1524,98530332310445891638075398),(1525,76170886942901916948562052),(1526,122602056810525),(1527,9408956494009484279928),(1528,8560244123286015221929),(1529,8264843975289668870229),(1530,139104798285993),(1531,557127425280862479029104746518),(1532,9335065932723052249140),(1533,328776518169952263),(1534,77078245480481431733387407),(1535,74961702832839809687953528),(1536,3136216737647807332357),(1537,2535563671855448907461402672087084),(1538,702630267588354072),(1539,37480611392548597034950684),(1540,37480611401557445557133340),(1541,8523669601),(1542,77380661434362020241326242),(1543,436900847075696657),(1544,53332622934095),(1545,1044959371854258309),(1546,74357498236005667501695111),(1547,981897982156275784),(1548,9445872513898667016349),(1549,1153060609606656157),(1550,562979093835259945),(1551,8301976199304294498320),(1552,60477233561645),(1553,1013429776953188485),(1554,238718270792957957),(1555,89620667342869),(1556,756690505009790997),(1557,77379554490089513927573649),(1558,1035913683047981077),(1559,29139474219027),(1560,9335047913926496157736),(1561,1148557008704340130),(1562,1044959373129588869),(1563,9335065932723455115348),(1564,127007888842916),(1566,5369077797),(1567,9335169515514951745656),(1568,1139534415614607388),(1569,64381941429492603098791988),(1570,16980582631),(1571,633901772974222057194904616984),(1572,74357461319990176701268134),(1573,119861063303365),(1574,990911779084812436),(1575,9335065932171819892893),(1576,53332622778393),(1577,1008905276067422233),(1578,1703885830509474449467859286507524),(1579,75566055071188231870718099),(1580,252559717614711136174987067396),(1581,436889298781020182),(1582,76472860116353749062271136),(1583,1076480171736342663),(1584,120960574849045),(1585,139102919499972),(1586,56628405936153),(1587,9150485859658302169097),(1588,9335061429123894853728),(1589,1153045214430617801),(1590,328778717394550801),(1591,139100369002659),(1592,810733704968315012),(1593,702640713216827416),(1594,274854729055864725253814321193),(1595,69825900912662),(1596,238713322386694149),(1597,1062976520820695236),(1598,123314344747336647575863325),(1599,121502545084448),(1600,11953868506118054551622),(1601,9261373541367915528358),(1602,15089733919008555704326),(1603,117111478624419),(1604,9335065923926623682728),(1605,1044949476249731207),(1607,7859128208856238309400),(1608,572016533216534565),(1609,328801257114370053),(1610,328785314732777492),(1611,131407076188334),(1612,1148553160010907846),(1613,7181443145),(1614,135254830129350),(1615,7181492262),(1616,427888698072670233),(1617,990911779084845262),(1618,8052379075887457743594241323638805),(1619,9408979014756534567118),(1620,1108009217485824201),(1621,9335065931072039837780),(1622,13745371906065),(1623,1153060607593504956),(1624,810733700538171417),(1625,8523825199),(1626,22541666271249),(1627,1071983719806976166),(1628,8486484173537817460935),(1629,8523137046),(1630,140754468741339),(1631,140202833756358),(1632,9408970004258476425420),(1633,2535571091334512887541831674511366),(1634,17593863946245),(1635,8301971678658546483336),(1636,76170591736445543856177300),(1637,1013427028241260740),(1638,8302016735000147902669),(1639,68010121093121211618623560),(1640,262471096758649569834780794900),(1641,9076797972452616487044),(1642,1121523315976470692),(1643,4612240021110173220910),(1644,267426181646271479103239962668),(1645,77379554345954532427841693),(1646,6509764628),(1647,15503794339),(1648,1148540514217656372),(1649,1013431426018992285),(1650,16711614633),(1651,140204712829091),(1652,13490217062),(1654,1135037412521058476),(1655,76472896942293948041920585),(1656,50583239294995),(1657,50583239565331),(1658,9187527977038114512966),(1660,53332488618047),(1661,1148557009711120606),(1662,1035942826683719814),(1663,139100570279988),(1664,53332488618063),(1665,140202833739936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596257,get4 s2596257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1964233836119e9 0xf2c3b585f30cd6 0x10fc44f86e90b36 0x4400580150ede) (w 0xf2e35a8a1f09c2 0xf2a1e6c2f91479 0x29e21e5c6b519ce 0x1d942fc855f19de)) (q (w 0x139c5bc85990b36 0x1db417588390ede 0x128425284a30e76 0x62c0c4849308ea) (w 0x287c20a875b031e 0x1c7a1e5c3cb0ec2 0x20222c5c51102da 0x162a351c3490b0e))) (q (q (w 0x17021e5c3cb082a 0x434238458b882a 0x25dc1fe8a0a8d63 0x202624987408d6b) (w 0x1384326489f8a16 0x19361e5875f0e3e 0x3f463b8c870ead 0x1ad4374864d08d2)) (q (w 0x1dbc1e5875f06da 0x4400a800b19ce 0xefc25f87408c9b 0xf2c3af89d10c9a) (w 0x309c56687588c9b 0x6240c680c901be 0x151c54985448d6b 0x5b435a89c292ef)))) (q (q (q (w 0x193632687610e3e 0x5406f87050dc5 0x287e06480110016 0x18c425582e30e75) (w 0x63c1aa853b0b0a 0x63414982c10eda 0x1bfc4784a798312 0xb0453c87610946)) (q (w 0x1c7c50f87590526 0x63c0c4818d0192 0x19343b683cb0ebe 0xd1c4b5862a8dff) (w 0x128c22984570b9a 0x25ae0c7818911e3 0x14ec2cb83db0e81 0x7ec4b586e306aa))) (q (q (w 0xf2c3af818f0312 0x54005864d0eda 0x24aa0fdc6ff0022 0xa8c67f43cb8ad6) (w 0x15ac32c464d84fa 0xf2c4b5c66b0dff 0x287e27b88848797 0x81c53984f10c41)) (q (w 0x29ce2f9843f0722 0x32aa4edc4f713b5 0xa8c4ed8a73197a 0x19bc2258b1910b2) (w 0x276e1e581fb0ec6 0x21142c784cb0c65 0x13d4086837f077e 0xefe65e8011002a))))) (q (q (q (q (w 0x10dc5d2831f0a3d 0x17f41df8ad50bc6 0x193435a82a71166 0x1d8c337818f0c0a) (w 0x441e5871f03f6 0xc7e4ed8761002a 0x24f42498ad70e75 0x1db456a843708a6)) (q (w 0x1bd406f85f3063e 0x1d8c33788590546 0x1c7c4ed876103f6 0xefe008800b002a) (w 0xefc27b848d0edd 0x19bc42c82a30dea 0x1b4c37481fb0ec6 0x2c18f892b0ada))) (q (q (w 0x19bc58c80150022 0x28a218fc1fb0ec6 0x312c36e8b5902c6 0x339c5e18cbd0112) (w 0x1bac06480fb098e 0x31bc4a786d30526 0x1d8c1008189031a 0x54005862303f6)) (q (w 0x7ec3b1866d0022 0xf2e06c88ee877f 0x643b084b10582 0x1db400580150022) (w 0x1b4a2fec71f077e 0x1d042b286dd192a 0x117437580c91256 0x1db400c862f0926)))) (q (q (q (w 0x5400583bf0582 0x17e41c8860b0022 0x2aba326c5fd087e 0x2b52422c3b709e2) (w 0x1d04422862109ee 0x1764305862f0926 0x10fc0fd8763040e 0x81e00880150eda)) (q (w 0xf9c1a383890db9 0xc9422d874107c6 0xbfc17c8493093e 0x2cc44b7862f0c5a) (w 0x1d6c2fb876f0c1a 0x1ba421f82c10032 0xefc2fe876d0c9a 0x127e00880150016))) (q (q (w 0x193424f82070721 0xefc16085fd087e 0x2c0b28018840f 0xa4a1c8c011002a) (w 0xefe0c4818d0192 0x81c1df83911385 0x28143b742078e3e 0x23bc249880d0a3a)) (q (w 0x6240c682930192 0x81c0be82e30856 0x25421c8c1fb0ec6 0x32436983bf80e2) (w 0x63453382930542 0x81c171827d0312 0x2c3b083910dba 0x33a21c8c0150022)))))) (q (q (q (q (q (w 0x1ac12d875f0d7a 0x299c15086d300de 0x9f417183910dee 0x54005831f040e) (w 0x2d8c4c9406b8022 0x31d45ca431f84b2 0x1af40e88113042a 0x1d9c0d98b21063e)) (q (w 0xc7e103813304fa 0x337c1c8c3bf0db9 0x1b4c4e1831f0eca 0x63414980c90542) (w 0x1ac1608a670312 0x4400a800b04fa 0x1dbc333894a80d7 0x6264f682f50602))) (q (q (w 0x31bc04483910da5 0x2904008800b002a 0x1ac3b686b505e2 0x1d8410381fb0ec6) (w 0x63626489cc80d7 0x1c7c0fd876300d6 0xfbc624406b840e 0x147c671818f0316)) (q (w 0x199c27b85f71a06 0x1db40b0873b02fa 0x54005806b0dea 0x62e0fd87630022) (w 0x63e2be81db0dd5 0x178c32b8c9708e1 0x4344f6818905ea 0x199c27b85f70402)))) (q (q (q (w 0x9b400880150e3e 0x1ac37a81fb0ec6 0x62c00880150016 0x1d8c03586f5031e) (w 0x54005801103f6 0x17dc56a41898ec2 0x62421f84f70317 0x7ec3b18011002a)) (q (w 0x1dbc58d871e8313 0x2c03586f50312 0x25ba005c011002a 0x2d6c1ce40118282) (w 0x1384358401588ce 0xd0c1a0846c80d7 0x26fc53a41898016 0x7ee2c3862a831f))) (q (q (w 0x166c43e8a39159d 0x81e25686a28403 0x19fa178ca330535 0x2eda18fc0cf01ba) (w 0x184584439180e2 0x1ba42fc8cd2877f 0x1b9440284e11662 0x192224fc3010016)) (q (w 0xd042ec860b00d6 0x1ae180800b0686 0x36422985d513d9 0x2a6c43f84930032) (w 0x2f0c37586e300d6 0x127c180800b067e 0xeec1da83af061a 0x6ac5de40198016))))) (q (q (q (q (w 0x1ba42cc85f90abe 0xd1400c887d0c96 0x6600583010682 0xd0432385cf05e1) (w 0x2c2cd887d09c2 0x1ae18085f90dd2 0x21f432589950dd1 0x6ac07e847109c2)) (q (w 0x1bd413688b50536 0xd0c1a083450032 0x6603583010016 0x52035c4eb18a1) (w 0x62407e811f00ba 0x17dc1a18341067e 0x13840b68aad182e 0x1b9c27b8b8f0dd6))) (q (q (w 0xebc1da83bb0032 0xd0c1a084670016 0x6437385f70016 0x17c42b388b8802b) (w 0xb3406b88688033 0x284411789f28313 0x8be31285c10b92 0x2c8a178c4f51645)) (q (w 0x197c094430d89e2 0x6a4015839e868b 0x22ac29a822507a6 0xeee0828864875f) (w 0x144224fc5310529 0x15f62078531894e 0x29a2fec5ff0539 0xfd60bc80af07ea)))) (q (q (q (w 0x432310c0d7046d 0x11bc1ce80b90092 0x12e449889d71366 0x189621f876f1096) (w 0x13c46258ccb13ad 0x46a325c43f09ea 0xdd40b98aa31472 0x3d407787550dce)) (q (w 0x18943f283190f36 0x1d041aa81910e72 0x1f6438280330192 0x189464a87ca8c4b) (w 0x68407a87870eaa 0x1e6a326c0c90fb2 0x64439c864d046e 0x131465c464d8192))) (q (q (w 0x1ad628f85230972 0x11b424083f71895 0xfde2fc843f15de 0x17e42aa83fd08cd) (w 0x19e4066879a8dbb 0x13943c386d10342 0x142c0388061081e 0x46c08f8cc50a22)) (q (w 0x124c3e587b90ff2 0x5b407e862508ba 0x1ce43ec864d087e 0x68403887868dc7) (w 0x5943cd811f0dcb 0x64426487550c42 0x101c288462188ba 0x1f940b684930dc6))))))) (q (q (q (q (q (q (w 0x1f2c22e80fd0c42 0x1f64326843f0c4a 0xff423446218e72 0x28dc28443fd87f2) (w 0xd1c3e584150712 0x117431086250926 0x1f64326843f08be 0xe2c372879a8dc7)) (q (w 0x1d544008361124a 0x192c264899108d2 0xd1c31086e30fca 0x1f6421f845f08ba) (w 0x1ce431287cb0c9a 0x18962708c508c43 0x22e2325c0710289 0x1304006464d982a))) (q (q (w 0xde44a346e389a6 0x18448746e58bf2 0x1ba617a88248dcf 0x1bae05c80c10291) (w 0x54437bc4870261 0x1d6e2218a7c8e77 0xe7e1bb8079073d 0x1d7e16785890c61)) (q (w 0x1d7225ac4090969 0x14ac66a476589e2 0x110c077845c8ecf 0x1db617286688887) (w 0x83e108820f0511 0x1dbe25185590a21 0x1372422ca5b0d55 0x32425c3ad076e)))) (q (q (q (w 0x24e2432c93106da 0x21fe24083f107a2 0x24e2455c0b90e09 0x432459c4290846) (w 0x1c07c48ef80aa 0x19642968b0481f3 0x243e0b28a528cb3 0x260a495c30110f9)) (q (w 0x13bc19288571446 0x25bc18182fb09da 0x1e243068997083a 0xbee3c587930f2a) (w 0x1c0a498cc6b1271 0x1dc40b1817f15a2 0xf6445649478e46 0x22b60d185370a72))) (q (q (w 0x17fa4a5c2d7065d 0x5b44f8494f84e6 0x9a612d8268932b 0x26ce17c82ff1325) (w 0x17224e6c4eb0f35 0x19bc57449db84b2 0x28463378b1893e7 0x24e2511c5e30ca9)) (q (w 0x12242f64a37999a 0x2f605c80bd08d6 0x12141fb80c30bd9 0x10fc05e845d08be) (w 0x2c0205ec52b0bf2 0x1d94186845d15b2 0x10fc3728a370972 0x2405e40c38bf2))))) (q (q (q (q (w 0x16dc101827a87ef 0x1224670855f0bda 0x10fc44c8b2306fa 0x1dc2101c3b10bf2) (w 0x1ae43c681731452 0xcc505873f0e46 0x117c24084c10192 0x80c37a835d15b2)) (q (w 0x14ac21f875907ee 0x28a2019c0c30f22 0x1dc43c6872302e6 0x1cfc29a85650ac6) (w 0x116c06484d307b6 0xcc49c8c4b0d12 0x30c3c8852b087e 0x1dc462d87228067))) (q (q (w 0x1b742b285630f1a 0xcc052837901fa 0x17e421f80c30f22 0x13ac55640338a56) (w 0x2a7c41e837e8187 0x9ee03086788407 0x21fc67d43f780ce 0x101428489cd07e6)) (q (w 0x31fa244c7910926 0x10843c8870302de 0x46235cc405083e 0x1c8c07e816700da) (w 0x1e3c39f8a5d0e06 0x131c267842308d2 0xfbc35c887f0f1a 0x124c2028bb88233)))) (q (q (q (w 0x122235cc1190f22 0x46435c879b0bee 0x12260b485108233 0x130c39f8493080a) (w 0x2fe43c883d11272 0x5b439141198232 0x107c5be89388d73 0x226643f8a0a8ecb)) (q (w 0x119a4e6c16d0a21 0x1d941b984d90906 0xf4443f88990bf2 0xcc26c44838232) (w 0x4641e8842d076e 0x234423448998906 0x1c0c036816b0e46 0x1c8c43f83ef0846))) (q (q (w 0x120e44c84830f1a 0x5942fc8b470eb9 0x12f43c7873f14ba 0x226424189390972) (w 0x120e1e8887f0e46 0x17f62ea843b0bf9 0x265a44cc2fb0f35 0x10144e64a398602)) (q (w 0x4824e6c7230926 0x161c1c185450672 0x17342e8843b0c56 0x1d7c0b8845308ae) (w 0x1e3c39f8a5d13fe 0x1c0c23984b9097a 0x1e4420f842b1272 0xf442498789139a)))))) (q (q (q (q (q (w 0x120c3c981190f32 0x29745b343398e46 0x27e24e6c3610a8a 0x1e6c4168b310582) (w 0x171c12989cd153e 0x1a8c4ff875f0706 0x12e425e878f0e7e 0x124c202878908e6)) (q (w 0x120c3c983390f1a 0x146428b81190f32 0x273640c88108d47 0xb042e382f50ce1) (w 0x1e6c416878b1662 0x24e465c83f3139a 0x101428b85190d46 0xce41e8887f0926))) (q (q (w 0x4643cc84830f26 0x2cc410c89b28a2f 0x20443cd882d13d6 0x212c26c8133087e) (w 0x145c2168a61076e 0xf4424984050f2a 0x1e6424187930672 0xfbc4e641198232)) (q (w 0x2c64592433987e6 0x145e2f98c9c8907 0xf441db83ef09b2 0x19c63468a9489b3) (w 0x1222346c025117d 0x19b43c886a3894a 0x186431c86331016 0x1e6a43fc119080a)))) (q (q (q (w 0x2d94530cb790f16 0x128424a84a50e7e 0x1c0c3c8816f0a22 0xfcc210841f0562) (w 0x10143c4893907be 0x188c08c87410f1e 0x18e45d6880a94cf 0x109c2f087910e06)) (q (w 0x21fc53388b1084a 0x4643a0878f080a 0x1cfc3a78a6090ff 0x14442508495094a) (w 0xac4381879102de 0xf7c1f98421083e 0x1e3c20287891272 0x298631181190e82))) (q (q (w 0x299e2cc82b10f15 0x1d3c3cd84eb13aa 0x1e3c351873f1016 0x19b465e46a38e82) (w 0xf4c53086a30f22 0x1a8e202811910fe 0x19b465e863f1261 0x1b5e2fb86d690ff)) (q (w 0x24c627589ad0e45 0x1e6c43f8a618f22 0x2722539c7590dae 0x198453ac79b14ce) (w 0x24e443f879114e6 0x6ac04181ea94e7 0xb642cd8547012e 0x6743cd82eb0642))))) (q (q (q (q (w 0xbc31c87930446 0x149c295853d0cc2 0xd4c31f83dd0bc2 0x1a020f5c58f1162) (w 0xb663cd822389d6 0x30cc54145278cc2 0x1afc27084eb0f36 0x202c252852702d2)) (q (w 0x149e3a0878f0eb2 0xedc293883914e9 0x21fc3c881eb14e6 0x17dc60641eb8d46) (w 0x1cfc16c85278cc2 0x1d6430c84c30902 0xe6a16cc1eb0926 0x18e64e8835510ca))) (q (q (w 0x1c8c31fc4eb161d 0x82439f46818926 0x138467084d70413 0x1a043cd86170a4e) (w 0x1d6416c86390f1e 0x32c216cc1eb0d46 0x2aa4391878f02c6 0x131c2678bf90cda)) (q (w 0x7ae0f582d90f22 0x32f449c89471551 0x7ac2b7866d1912 0x18e633086d685b3) (w 0x274460d82090f1d 0x185c29384e119c2 0xb643c887590cc2 0x1dc427581248413)))) (q (q (q (w 0x7ac2b187930ade 0x8243cd82d90f22 0x8265d0845083d7 0x119c16cc3610a89) (w 0x156a340c4370ba2 0xdcc29585630492 0x16ce2d985b70bf2 0x26b2351c4f7194d)) (q (w 0x8c22a487f89d6 0xe2a0ccc1990696 0xfc1b548b186d6 0x14224a3c389071e) (w 0x147a539c4e7080e 0x114253ac5230232 0x2e4253cc0dd05de 0x9444674a7d89ca))) (q (q (w 0x2a461be8b0284a3 0x17dc27088070f35 0x7ac3cc846d08d2 0x2262236c43f06ea) (w 0x7ac3cc85f70bf2 0x7ac40387989133 0x1e3444c8b2309c2 0x24442314a93887e)) (q (w 0x1e441ce816d0232 0x1e6c6708c9906a2 0x12444c8b231526 0xdd4391846d01fa) (w 0x11aa08cc43f0f1a 0x199c53a405180a2 0x13ac5b7446d89ee 0x24460798c429133)))))))) (q (q (q (q (q (q (q (w 0x2cbc19a80b90681 0x5cc28543358a2e 0xd0624984d30e7e 0x124c2708b0f0e45) (w 0x2a5626289389527 0x1204549879109ea 0x1cfa549c43f08ba 0x1c8c3cc84d503fe)) (q (w 0x2a8e1aa878d0926 0x161c271822d17ad 0x1e2c4b78b8d1662 0x2a8c41688c10432) (w 0xd543c9878d14e6 0x124c3ca87890066 0x117c21f845d0f22 0x16944cb422d887e))) (q (q (w 0xd841c48301078e 0x1aaa2d2c78908d2 0x24244cb80d5046a 0x3f418086e70236) (w 0x117c3c683470b4a 0x2a4c3ca87890e0a 0x59421f89910f32 0x1e2c4af445f8e46)) (q (w 0xb3c460845f09da 0x26443cc882d058e 0x10fc37287930e7e 0x124c26484b91272) (w 0x8b621f845d045a 0x13143c884eb0681 0x8b6391822d0d5a 0xeb421f8a3714c1)))) (q (q (q (w 0x3c07c43418762 0x116c05d849081f3 0x13c427a89388177 0x1696082872288bf) (w 0x1c8c0b28a378236 0x28da530c22d0192 0x1324391851d02c6 0xd841808200946f)) (q (w 0xd1c51b84050712 0x2c8c2fc845b0f26 0x1cfc26489110232 0x24c43c8845f14c2) (w 0x10fc11680c90682 0x9ee13d86d0845b 0x1e6a1a0c1771039 0x58c629822d08da))) (q (q (w 0x13ec230445f8e46 0xba418289bb0ca6 0x185c41c86610c66 0x17dc3ac84ab0f32) (w 0x1cfc249822d0f36 0x1e34036838c85d3 0x1c0c20283610e46 0x18ce30e8a8088c3)) (q (w 0x10943b2881d9272 0x146c1f7817f08c2 0x13dc3338c9d14ea 0x1186116879b0bee) (w 0xe0408c891108b9 0x1c7408f4931887e 0x43405886e70236 0x3f4391871d8f12))))) (q (q (q (q (w 0x1bd644e86f4946f 0x4cc22f844b146d 0x237251bc9310f1a 0x1e241ef86d107ee) (w 0x1c8c23087910f2a 0x18744414a6186c2 0x1e340588a611272 0x17dc51b84711262)) (q (w 0x1bd421f822d0f36 0x17dc21f8b231222 0x2cb237ac22d0f36 0x28de116879b0bee) (w 0xce1d6803306fd 0x1c8c07e81330e39 0x1bd451b803308e2 0x10fc22589310f1a))) (q (q (w 0x8b43cd845f0bee 0xd4448884628067 0x2cd208cc78d0232 0x1b407487030162) (w 0x46c08f80c9003a 0x13ec08c81050dce 0x129c24b803319c2 0xba40998abf0f32)) (q (w 0x1e2422f84610f22 0x8b43cd87230896 0x93445040338926 0x46630b86550566) (w 0x10fc56c83350d59 0xace2038a9c849b 0x3fc08186790da2 0xba612580a081ff)))) (q (q (q (w 0x8da19ac4b91529 0x117e49180db003e 0x35c3c68c6d0e05 0x114c1e486728deb) (w 0x1124443471d88aa 0x14e4490833e8893 0x221c0d38014910f 0x230e22288c2910f)) (q (w 0x1e1439e84b10c55 0x24c630f89429223 0x3ae07580f10029 0x1d1251bcc4b0a69) (w 0x15463de87c90aa2 0x11fe21c849b08fd 0x298625c84c51455 0xc2539c0ef191d))) (q (q (w 0x16541cb4a9382fe 0xa3c13c8014872f 0xc122cac295034e 0x17dc50f4a958016) (w 0xa6c579829c943f 0x29e653c84569547 0x182c2e58b130cb5 0x23041e38972955f)) (q (w 0x13143a143c796ea 0x131c61b49738972 0x2b362638c68957f 0x25122d8c6670b61) (w 0x13cc1a249458546 0xffe1ff8400868b 0xce2186c4450619 0x133c627433989fa)))))) (q (q (q (q (q (w 0x1b761bc86dc8803 0x27323b2c4250ec9 0xfc426c49cd89fa 0x24c62f0893089b3) (w 0x2ed2568c0cd185d 0xcec2fe4ad580da 0x8be4f3822e8677 0x282037c1c700dd)) (q (w 0x90605780a90482 0x17f63678b2b0d55 0x2bce39b80df0f31 0x114422989fb0d19) (w 0x2c063338b1c8d1b 0x2ca2581c00d0029 0xfdc090811f020e 0x1036207840c960b))) (q (q (w 0x21e004800f010d 0x103e4af85b90a11 0x2c4e15682ab0535 0x17e429585631085) (w 0x1f7e33687de9087 0x2c762fb84f71645 0x2c9625c84c5182d 0x25920a3c0ed028d)) (q (w 0x37408e4b2d8546 0x13d428e4b2f80ca 0x10941bf4b358846 0xeb428d82bd08ce) (w 0x15fa5a3c5e30bb2 0xf240fd457f87ce 0xf941f1895e83f7 0x8642c389f48793)))) (q (q (q (w 0xf96317862b1626 0x9b414d897d0509 0x27d619c852292fb 0x2d6e28f83d10a45) (w 0x1e1427f88350119 0x2ae2046c785054e 0x16b44674ab987b6 0x1e64136890c96cb)) (q (w 0x2340d98737128a 0x13fc41a8b18811b 0x204a046c08d0fda 0x12e445e48358366) (w 0xa9c5aa44418882 0x30e41aa83ae917b 0x10ec58443af8a56 0x2d5622b84530872))) (q (q (w 0x1b42410c3011041 0x13545174ba189d2 0x14c64d185309747 0x221407e848f0235) (w 0x2c3e2708b0e891f 0x2e9601986b91199 0x1e6c2fb848f0e45 0x2c3c5d2878d045a)) (q (w 0xce35c87230066 0x46439f84e116dd 0x1e3433087590e9e 0x3384293448f83d6) (w 0x1ae630b875907b6 0x1ae442684891015 0x1e342478493082a 0x123e2fb81eb0cc2))))) (q (q (q (q (w 0x18c466b84e91821 0x106c3d746b98c5e 0xc94156829a8f5f 0x13a40ad84e50c56) (w 0x1444284815d045e 0x2522156c7890d72 0x230235cc93906fe 0x6bc2a3484d8926)) (q (w 0xc3435c41af8b3e 0x1ae645984290846 0xa7a459c3d30a79 0x233c32d4939836e) (w 0x10ec07245b58b6a 0x2b762558adc81cb 0x154e23885530cb5 0x27041d58b050da1))) (q (q (w 0x2c3e203850e960b 0x26fc20682b31609 0x94c5e7440d82da 0xa745378548960b) (w 0x2dbe2ea84370ba2 0x2ee25d2c8150f21 0x2f3c3914bad882a 0x215c12c89db042e)) (q (w 0xfa44ea85a30b42 0x124c25084950a06 0x2e943cc880b175a 0x10543c787890f2a) (w 0x1e4444c87910ee2 0x2112061c7910186 0x16244af82ff083a 0xf34251860d1182)))) (q (q (q (w 0x7ac5338799132e 0x1e243ca80c30f1a 0x63a061c7910f1e 0xbf4155813f02ba) (w 0x1e54317862b0432 0x7ac3cc84a30f12 0x1b043cb48458f1a 0x1a340128573069a)) (q (w 0x183c308845308a2 0x5a4156434d8b9a 0x1dc412a85bf0a22 0xab60f587990946) (w 0x15ce010802703ad 0x14142b989bf0df1 0x18ac27482ad0b8e 0x1e642518795069a))) (q (q (w 0xab63b8878d03d6 0x6ac0d988430f25 0x19cc2dd893e8c23 0x114c2288025055a) (w 0xa6414f85d504ea 0x1e541a6862b108a 0x18440f587990946 0x8ba156c7710f1a)) (q (w 0x18ac31888e9026a 0x128c3b785590b0e 0x18ac2e6868c845f 0x1b0c526434d9796) (w 0x24dc34886950d4a 0x16fc0ea81d1003e 0xab4284840b069a 0x1e642518611045e))))))) (q (q (q (q (q (q (w 0x1e243ca878d03d6 0x139428441d18ee2 0xf92117c4150946 0x33e40ad8169103e) (w 0x142428887890f2a 0x128c284822f09d2 0x16244ed422f882a 0x123c1178798855b)) (q (w 0x1e3c061879b03a2 0x158c1d740c38f22 0x1e4401980c283a3 0x8be27183248187) (w 0x1e540f5840d0f19 0xcc3c787230f12 0x16343cc43af8f22 0x1e44019878f075e))) (q (q (w 0xdcc104448f8e46 0x2e5414e87930baa 0x15bc083811f007a 0x10143c485b916d6) (w 0x1c0c466878d0106 0x33c06e80c316e6 0x123c4f883e319a2 0x1e643b787950946)) (q (w 0x1e44019878f075e 0x23341f1834d0e46 0x128c247876f13e2 0xcc3c783af0f32) (w 0x6ac42140338f22 0x1c8c0b680328187 0x32a437a40338f22 0x5fc19a811b0e7e)))) (q (q (q (w 0x10fc082816302fa 0xcc2fb846d08c2 0x41c5fd42098f36 0x17f21a6cb55066b) (w 0xb3c27784ed040e 0x1e344168805058e 0x12c430687890f2a 0x5fc37a43af8602)) (q (w 0x58c5fb811b0e7e 0x13dc53a878d0066 0x1c8c01987650f36 0x11863cd80330cce) (w 0x17dc019842b0d71 0x107c40e442b8f36 0x2b543c68667084a 0xcc27b842b0e06))) (q (q (w 0x1e6c39184610bee 0x11861db86328857 0x1e6c27b817f0a45 0x1e6c333842b0066) (w 0x5f4236442b8066 0x46a236c79b0066 0x11b439f88d302e2 0x1c0c39182090f1e)) (q (w 0x2a8a104c5a50856 0x84c357442b84ea 0x312109c5c10b8e 0x4cc2d2872314ba) (w 0x316104822d0f1e 0xbd40458ac10fbd 0x11b61048033159e 0x27142af823d17b1))))) (q (q (q (q (w 0x133c3ac880b0cda 0x11b43c585f90b32 0x1e34019872317ee 0x824062873f03d6) (w 0x32ea062c5a50f32 0x32dc23481ab01fa 0x82450285990412 0x28e4104423d818a)) (q (w 0x31417d823d018a 0x213428e40c58412 0x47211ec4050b72 0x4141c583e5089e) (w 0x1b4439186ed07ee 0x1e341e383af09da 0x201411683730f1e 0x3141b087890f2a))) (q (q (w 0xc0410485a10c1a 0xbee1048a390412 0xe221d7c3010411 0x1484202838d077e) (w 0x1c0c27084ed02fe 0x2b3c56a89010b42 0x1e54336810513da 0x3141bc8bf906c2)) (q (w 0x1e3c1d786ed0066 0x7ac3c68209045a 0xce39182fb0f32 0x172c0f5c3010c8d) (w 0x1e4c06283610a8a 0xce01982090f16 0xe4a029c3fb00a5 0x23b401940c585ee)))) (q (q (q (w 0x4a627981288413 0xf2a116c2e50065 0xbc400942e58962 0x19e434542f1861a) (w 0x3a63b480e885f7 0x9961708265065d 0xe4e2fa861d0ca9 0x82a1d7c4a50fad)) (q (w 0xfac2fe42b7856e 0x2f9a1dfc8050c8e 0x9d44a743c785fa 0xfee27d84608797) (w 0x11b607980ed0029 0x60411b811103a5 0x223417c8101020e 0xc62247c1b3116a))) (q (q (w 0x2d8c11d43198322 0xbfc11985a70372 0x156622f899a8a3b 0x187427d888310bd) (w 0x169616287748b1b 0x147a2d3c2c513f9 0x301a2ddc17d0992 0xa7414d8b130462)) (q (w 0x1846641865a8bfb 0x209414e8231170d 0x13ec3ae423184da 0x2a3c28846338bee) (w 0x41c5d9468d8242 0x10ec21c80210786 0x1afc08d85110242 0x129406c88e315ce)))))) (q (q (q (q (q (w 0x233c15f43c382e6 0x20aa15fc20b152a 0x1a5648582cd0956 0x298c3b784e919a1) (w 0x1abe0b680df0946 0x137a35cc0b91115 0xdb427a8c6b193a 0x1f6235fc3ad076e)) (q (w 0x2352361c739176e 0x16140f046f581be 0x2304275840e83c3 0x1cec0a4440f8946) (w 0xa22173c2e70e07 0x12ac3a34723842e 0xa41da473b8946 0x1cfe33285b6876b))) (q (q (w 0x14ac3b38ced0a6d 0x2a423acc1a90ac2 0x272a3aec37d0c9a 0x36c1de47658cd6) (w 0xd7c1d685b6877b 0x14d423e803703f2 0x22941ae8ab8806f 0xd762b0852b186a)) (q (w 0x1dc614280cd0dbd 0x1f8a3c4c59708f9 0x13cc1c9478b811a 0x16ac1bc89cc8f1b) (w 0x1e4621485248f1f 0x14602880fd13d1 0x316c3e44793882a 0x133425e800c8f2b)))) (q (q (q (w 0x1e6e3718ad88f33 0x64124804b1515 0x259200cc52b1282 0x2514019404b854e) (w 0x9e407782928493 0x202e3108c388fbf 0xe8421a8c5f0745 0x20764238964886b)) (q (w 0x2072415c585156d 0x1cb240ec1c70bf6 0x255c00c48459422 0x158429585f11176) (w 0xa6c1e5829e8033 0x16ac57c43cb8006 0x247c4f18918909b 0x22963328b189133))) (q (q (w 0x16da3acc1f90eb1 0xdc0fc843f0dba 0x17042c2882b08fa 0x10541c088c90cca) (w 0x16642b0852b103a 0x23ea01bc84503b2 0xde2b080370546 0xdc394881d10d5)) (q (w 0x1d9e4948766806f 0x46240ec96d12fd 0x308c53d482b8cba 0x21ae59783ca908b) (w 0xdde1bb896d0741 0x10d602480550869 0x12f4009c0131605 0x4a45dc4cd17be))))) (q (q (q (q (w 0x5ec3c84013802e 0x258401880128f23 0xff2018c17b0f22 0xca0bdc3790c9a) (w 0x14ac3b343fd965a 0x13f445047678ac2 0x4143ca47918b56 0xf2c2c487e88f2b)) (q (w 0x19cc53c48c98536 0x130c26b80128ce7 0x12fc268801291a7 0x2c3c78c3309a3) (w 0x21de43b811e8f1f 0x6a246aca9f0025 0xd4c3b383d3125a 0x640fc878908fa))) (q (q (w 0xff413e88a50096 0x662958567188a 0x78a0d4c4250025 0x24941fe41f9858a) (w 0xe1c28843d3806e 0x1f2401b812108ae 0x1f5c2528c450032 0x35c622817307a6)) (q (w 0x1e2a1c3c3fd006e 0x31141c3847d9216 0xe1e01b83fd04da 0xff41368c4508f9) (w 0x1443c2447d806e 0x5cc2f884150096 0x643e4843f006e 0xe1c23e8c4507a6)))) (q (q (q (w 0x1e6c08680a480a3 0x10fc2f88009000e 0x16dc0258758870f 0x15840ec86dd114a) (w 0x9f421f83870a56 0x1f5a1e9cc4507fa 0xff401b8c4511fa 0xf4e622875307a6)) (q (w 0x2f40a384d3002d 0x5ec3ac873e817b 0x15840ec8b1906ba 0xff413e85f10a56) (w 0x270a0a3c04b188a 0x41462d417b82c6 0x26521aec03703b3 0xf4e01b83d3082a))) (q (q (w 0x1de43008b1b1121 0xff401b85f107a6 0x1ef21aec35d028e 0x51c1ae83d391fa) (w 0x14400c803707fa 0x6450887be828f 0x2fac463876686bb 0x6413682a7115a)) (q (w 0xff406f844b188a 0x662b0852b006e 0x1dec23ec1050721 0x641fe803706ba) (w 0x2f437940199422 0xe1c025875d0dba 0x1d8c3e68749087e 0x17c429585611422))))))))) (q (q (q (q (q (q (q (q (w 0x6602881470032 0x18b201bc4290a41 0x2552025c2cb167a 0x2a0432883ad07e6) (w 0xa94019405188c2 0x17241e28382817b 0x17cc4a441478b86 0xd762fb8460854b)) (q (w 0x186425f80bb08b9 0xe1e17180328177 0x1dc2151c2a30065 0x1ad428b43c58582) (w 0x13cc23043fd8032 0x22ea230c0190bde 0x187c45344bf8672 0x145e332891e89e7))) (q (q (w 0x2b1a2b0c66515d1 0x16de26885679896 0x17c62e88ab316a9 0x13f440883f91141) (w 0x13ec62546018bee 0x1804618811908b6 0x1d5c33085f7087e 0x1e142558bec8dbb)) (q (w 0x2af43448cc88e7f 0x1d7634a87208eb3 0x1d743c247678066 0x4340d287de8ebb) (w 0x121432a830505c2 0xcc55e89dd08ba 0x4cc27f87570eba 0x17dc2358b230dba)))) (q (q (q (w 0xc3c513475d887e 0x93c056430f862a 0x1ddc38084051416 0x1744668b730a22) (w 0xc9c1948173023e 0x43218ac4ab1092 0x23b42d6837f148a 0xc3c32d8315144e)) (q (w 0x1d644ee845d090a 0x4cc27f8757157a 0x119c59186dd0f0a 0x10fc2fb846b01fa) (w 0x1b743c287670eba 0xc3e3c386dd0e7e 0x277456c8a7718e1 0x13f405288111646))) (q (q (w 0x10fc18783b71096 0x4cc27f87570bee 0x1c82052c7870dba 0x1de43bf87730786) (w 0x1b5c51540a5814a 0x1d5c41f89d309ae 0x1904390430f8cc2 0x130c515865305ea)) (q (w 0xcc2fb866109ae 0xfb2187c74f061e 0x134c3a0431586c6 0x331401c8b908653) (w 0x41412089bf1382 0x1de41e083ad02da 0x1c040bc80930652 0x1dcc202841b0816))))) (q (q (q (q (w 0xfb6052873d0efe 0x1e1419489950ef1 0x29439e830f07da 0x5b452943298f0e) (w 0xca6194805d07db 0xacc66284971721 0x5b408288cd0dce 0xb8c4078032890b)) (q (w 0xb8c0a844c38582 0x240c01981790126 0x47c06684930192 0x41424288cd1692) (w 0x1e143bf877302da 0xc3c19487770782 0xb8e3c380a50e7a 0xf9401e85cf1219))) (q (q (w 0x27044df87af00ea 0x331408f84a30d5e 0x1de2194c10502da 0x1ddc4328329193a) (w 0xf7c3ab877f0ee6 0x150c64043e59456 0xbdc17e83250b82 0x2d43768aa3121a)) (q (w 0x1b4424286a10d82 0x1b9c24b84a70756 0xf9420a840d119a 0x13f40b681050236) (w 0x1dfc3b98a2b07be 0x1cf418787850bee 0x14fc5fe80ac87cb 0x1bb455188a705ea)))) (q (q (q (w 0x12143508127016a 0x129c0bc83ab0922 0x240c159842d0926 0x1dcc1c088cd0dce) (w 0xedc27f87570efe 0x17408d861d08e6 0xc3c3c2816d023e 0x20f408640b5820a)) (q (w 0x49e26088851106 0x298c4f883e30651 0x5b405a81270ef2 0x1e142fb877f0ee6) (w 0x1874222873d061e 0x29417183e509f6 0x56c41240a58f0e 0x142405ac51119f2))) (q (q (w 0x2960528720824f 0x4720efca0f03bd 0x148a171c06701b6 0x5f43c3830f8cce) (w 0x2032194c0a50ef6 0x1e1c19484f91176 0xca6052877b02fa 0x2943bd84f70f0d)) (q (w 0x10b633385ba87cb 0xca41f284bf0a3d 0x1dec0be87870cce 0x340c3bd4329814a) (w 0x21221f2c787014a 0x5840198899027a 0xfec3c28b7d085e 0xf4419c8a2b0976)))))) (q (q (q (q (q (w 0xca439e86670eae 0x2943bd85f707ca 0x4b439e44858f0e 0x121428f44bf8652) (w 0x2943bd866709ee 0x35435544858f0e 0xa7c139822b007a 0x4144f689c3023e)) (q (w 0xbd4182820d02ca 0x3563ab877f0ee6 0x147a26bc4411455 0x1de427b833914c2) (w 0x1dec33383e5090a 0x22521f2c787014a 0xca439e866701aa 0x2943bd84050e42))) (q (q (w 0x318409040d58f0e 0x1ddc2178903079e 0x121421284d6890b 0x1c840bf816301aa) (w 0x2943bd83e50a32 0x109661484be81ab 0x1c8419480d50ef2 0x1c84194842481ab)) (q (w 0x1afc530851a884b 0xca433384f70bee 0x1b7406a80a50ef6 0x3563c384250ef2) (w 0x31b41c680fd1439 0x3543bb89030832 0x1c84194873d0f0e 0x1dec1f2817f0e02)))) (q (q (q (w 0x41456a40a5814a 0xca623f885681ab 0x2921f2c8490065 0x2cc43be441990fe) (w 0x13ac0524425814a 0x29c0268cfc890b 0x12fe02980911046 0x2ce226bc99b167d)) (q (w 0xc0421244f981e6 0x26443c280a50a33 0x6360c680328d43 0x80a07ac0f50065) (w 0xca101c3b709f6 0x280c2e3427984f2 0xe9c00945a38b46 0x1b762b28bf0874f))) (q (q (w 0x7ee0fd8411071d 0x2602119c2330475 0xca05fc0bf0172 0x66c019423b85da) (w 0xa3614680328337 0xca148c2910065 0xb84019428f851e 0xa4e149803285c3)) (q (w 0xca14ac2950065 0x3bc01940f181e2 0x3de07b803281df 0xca150c2a10065) (w 0x9dc019419f833e 0xb6e16d803284ef 0xca0d0c1a10065 0x69c01941a5834a))))) (q (q (q (q (w 0xbb64318032834f 0xca15dc27d0575 0x25c4019473f91e6 0x1d7651780328eb3) (w 0xca3b3c83f0065 0x2c2c019478991f2 0x4ae09580328f37 0xca406c8610065)) (q (w 0x2a6c019481195da 0x20f657280329047 0xca41fc9cb0065 0x274c019482f905e) (w 0x218653b80329093 0xca431cb930065 0x9f45254883979a 0x225613e8a5c9123))) (q (q (w 0xca16ac2d50065 0x216c01948a1969a 0x14ce299803290b7 0xca0c2c1850065) (w 0x2fd401948a59826 0xb7616e8032915b 0x31c204cc27d0131 0x110c01948c784fa)) (q (w 0x127e24f80328887 0xca3b6c76d0065 0x2174019475b8eb6 0x238e13e8af290bb) (w 0xca443c8870065 0x3ac01948ed94e6 0x3e613e80f881d7 0xca2cac5950065)))) (q (q (q (w 0x9f40e848f394d2 0x23e65d1803283a3 0xca132c2650065 0x9f442a47df8fbe) (w 0x215644c803284fb 0xca3b2c7650065 0x1b740194899916e 0x11542ea88f48067)) (q (w 0x86010801f0dbb 0x190a45bc0d90699 0x13b45834643820e 0x414656490189de) (w 0xf242bf838c9207 0x15ce2b986f88793 0x19fc17b82fd0d55 0x38c60082888aff))) (q (q (w 0x56c0ac88048513 0x24662fd806e900b 0x247e0ea89630719 0x24a626084d30025) (w 0x9b414e87130731 0x24b62e885468733 0xe6249fc0db1849 0x6540c988b505f2)) (q (w 0xaac50186da8733 0x2f4c5ce85c30502 0x183420e895f132e 0x197c36b86a28503) (w 0xd5c3d946db8016 0x9dc2f6435780f2 0x107c0d449418c3e 0x6a45be835c8353))))))) (q (q (q (q (q (q (w 0x14921aec4f70a46 0x2aa45dd896117fe 0x221c2f3888a928b 0xe6c1d2804d10c2) (w 0x17dc524439b8eb6 0x2e45918cd2874b 0x17dc21f8bc51322 0x196a443ca1f09ee)) (q (w 0x16ac2b48cb7038a 0x179c2f18469012a 0x7161b985f908ce 0x18e2ff80630cfd) (w 0x24de2c48bc9126d 0x1c524a7c7050f8d 0xdd41ce8357181e 0x2494077882f0f66))) (q (q (w 0x1f1c4e883d10ffa 0xd5e22c849309c2 0xe7402e8105022d 0xd5c3a1886507e2) (w 0x1f1c3b580c908b2 0x253c1abc1730902 0x10fc4e743f18ea2 0x12065428aba88b3)) (q (w 0x12e400b88ab08dd 0xed200bc741098a 0xd54445839d16f6 0x6a443284f5087e) (w 0x131425c800b0026 0x219200bc0170e82 0x28621dac4bb0996 0x219c372846f088e)))) (q (q (q (w 0x194418d865a8ed7 0x19e45c086d08637 0xac2087c0db021e 0x13dc4fa47b38b66) (w 0xbd453289589117 0x26c44ef48ab941a 0xb9a4a7c1fd0e2a 0x55414d42e783fa)) (q (w 0x42c14e415382a6 0x8e445a49558362 0xd3c3db4235846a 0xd3e13b89428473) (w 0x18b24abc1a50a75 0xf4426e462d8b9e 0x258e12a8aaa89bb 0x259616684ab10d1))) (q (q (w 0x1c5412d859b0b8d 0xdc23c1c7830fd6 0x3b443943718842 0xdc603c837090e7) (w 0x1fc03c88730029 0x3cc46b855c92e3 0x1f8443987050192 0x1d0438a87350992)) (q (w 0x22243fe40f392e2 0x20a41b687ff187e 0x10fc1c0835708d2 0x1cd41aa875b0172) (w 0x1c143a080f30ea2 0x541f88b7a8173 0x1c143a080290172 0xa607987350702))))) (q (q (q (q (w 0xa405cc0170fc1 0x3ce5f7830e8053 0x119c2fb8c0b0ffd 0x210c07a83f10fd6) (w 0x1543828741087e 0x15e39a838100ae 0x1c1441780ef0029 0x213a02bc057061f)) (q (w 0x1d0418780f507e2 0x1cd41c080570e0a 0x2c6c3ff40578172 0x1cd434a87fc86af) (w 0x24a21f8c0b900ae 0xfc61f8875108b2 0x1faa0e8c36f03a1 0x2e402b81d1106e))) (q (q (w 0x24a41f887ff0ffa 0xd541b683a083a3 0x7421b7c9290052 0x1d420e8c36f0ade) (w 0xfc43ff81d11112 0x1d043fe80b900ae 0x101421087828173 0xe841ce85630ade)) (q (w 0x30fc22c836d0ffe 0x2e401483550e82 0x7464d687208053 0x1e1459185f90849) (w 0x147c39e866d09f2 0x41408d816302ca 0x10fc0e884e10282 0x298405280c90e42)))) (q (q (q (w 0x74621f8a6108ba 0x10fc0e886e50d41 0x294008842486df 0x1b9439080c90efa) (w 0x461b781d1087e 0x259c380817b1669 0x1e145e184c7068e 0x7441b780c90022)) (q (w 0x4600b87770e42 0xa4a0e8c03f05e5 0x13ac1f4436f834a 0x10862698a8887e3) (w 0x4600884190ef5 0x3fa20cc4fd1895 0x4439040ff936e 0x109630085b68023))) (q (q (w 0x20aa27cc1a90a35 0xb04407451f8bde 0x19b441187210c6e 0x28aa2dbc0110ef2) (w 0x300c2c046378b1e 0x18f4052458190ae 0x17241088c028d43 0x16dc3c247839182)) (q (w 0x1602411c60b0c1a 0x1e1a2c0cbd30b12 0x20a639086a1135a 0x20ae04780f102a1) (w 0x2df40d4881d1171 0xdcc2fc85630a56 0x213e2fc8904906f 0xfcc01588b30861)))))) (q (q (q (q (q (w 0xd6453d83a112f6 0xddc62f881c86b3 0x14ac42783590da6 0xdcc15885f90ac6) (w 0x19342384359906e 0x17e429584e1088a 0x20a41ac83730ac6 0x10c6242882886b3)) (q (w 0xdac2388039150d 0xdae2fc853f06c2 0x6ac05289090e41 0x193620485c0890b) (w 0x17e429584850aad 0x37c37086f4890b 0x12142cc8a388aaf 0x328439046d38f0a))) (q (q (w 0x1de441480a5132e 0x1b8624285990022 0x6c3528a7f0de9 0xf8c20884b5041e) (w 0x163c2e085c304fa 0x1e143b9877f0b0a 0x1de43bb80df1596 0x64436e420f8022)) (q (w 0x37c29a8537068e 0x6c26b86d08d4b 0x170413e83e30822 0x1a942c2858f041e) (w 0x1dcc3bf80df1596 0x443bc87770f0a 0x14ac41486e10e42 0x12142cc843106b2)))) (q (q (q (w 0x18642d786368037 0x19b42db82dd0c76 0x14ac3ab8185045a 0x6c24284310ef6) (w 0x8f200dc0a50da6 0x2f4c3c1891102fa 0x1dcc3bf8623064a 0x18ea0c2c0110ef2)) (q (w 0x8b433688c30c6e 0x157c1bc81850f0a 0x166413582730356 0x2b3c14d829f1966) (w 0xc043bd8825103e 0x138427584ed09de 0x2942fc852b1052 0x113c1c5418581fa))) (q (q (w 0x20ac082836b023a 0x1c0436383f702f2 0x23043cf86a90da2 0x264c2c482111796) (w 0x81c3b987570efe 0x443bc860d1656 0xe1c099827304ea 0x16040c284e10e42)) (q (w 0x20a44cb83eb04e6 0x294103860d1656 0x443bc83590eee 0xa3a107c77f0ee6) (w 0x254c49e83e50192 0x1604160820f0e7a 0x1dfc13585d504e6 0x183459582070ee6))))) (q (q (q (q (w 0x1ddc052899707d6 0x20a4008877906b2 0xcf457a86a8841f 0xa6c02081bd0d36) (w 0x9b410741bd8532 0x265c59583eb037a 0x1dcc3bf82070c1a 0xd643bb853f1052)) (q (w 0x83e05280110ef2 0x1dec149866d17a1 0x1de456584e30192 0x8f611688290022) (w 0x8b414981a715dd 0x2c2419a8720834f 0x8f40d380c908aa 0x175413a864707d6))) (q (q (w 0x1d5c3bf826b0b9e 0x1ddc00d882909c2 0x294008877906b2 0x6e1078785030a) (w 0x139c1158b1516a9 0xde4515423d882a 0x16dc31d87a70b1e 0x32411e877b0cda)) (q (w 0x1d5c3bf88c3034e 0x14fc41484e10ee6 0x8b40c285f90a56 0x1040d5820f0f0a) (w 0x29400d82990536 0x443bc83590eee 0x69e2f5846a8037 0x17e441484e10036)))) (q (q (q (w 0xf040de401b830a 0x2cac1bc83eb1456 0x208c30c87a70c8e 0x6ac275877b0b6e) (w 0x1e1400d826d116a 0x20a43b9877f041e 0x29400887790a7e 0x251a00dc0a50602)) (q (w 0xc341bf41858d8e 0x28a0dec5f3054a 0x28e2cd85a30456 0x119c28d8b471971) (w 0x208c0f5420f8bc6 0x20a4275877b0b36 0x152200dc01b0efa 0x47c2e8803f007a))) (q (q (w 0x2ca445f899b08a2 0xeac3688cd101ba 0x6e00d80a4807f 0x6f600c83b70379) (w 0x10e41a48301077d 0xb3c163893d08ae 0x1dfc052860d0c5e 0x1cf400d84930ee6)) (q (w 0x30a400887790eee 0x1c820f5c0110ef2 0x443bc877f116e 0x132c25d8a2b07be) (w 0x124c39e81eb0f0a 0x2d520f5c7770036 0xd24562423d8072 0x115c01381970872)))))))) (q (q (q (q (q (q (q (w 0x9f606f86f508a6 0x2c4c14f81b71325 0x2f9416841b7820e 0xd340db831f0d76) (w 0x1dcc3bf827d1366 0x183431782190266 0x29400d84931182 0x20920dbc0110ef2)) (q (w 0x1c82020c8b50082 0x1e1451583df036e 0x7ac26784cd097a 0x2eb20dbc7770036) (w 0x1ddc0db877b0926 0x6de00d86a10f0e 0x1a020f5c8db0525 0x9f62cd85cd16a2))) (q (q (w 0x10c43bd88370a31 0x24ec23742a5836e 0x132c25d873d1456 0x1de41528785099e) (w 0x10c43bd801b0022 0x460528721036e 0x12d200dc6a90309 0xd1427c40a5882a)) (q (w 0x25a0c2c4f70cbe 0x5fc4cf83dd005e 0x132c4ad858f072e 0x804397402f8cda) (w 0xbc00988650ed6 0x2c0d4812d0602 0xd1c3368cbd0266 0x4c2118cc6805f)))) (q (q (q (w 0x18642c783110496 0x203431d826105ba 0x5fc005866d18ba 0xf7c0094097845a) (w 0x124c26584bb16aa 0xb0c0848180836f 0x2f0411b88250082 0x138461542018602)) (q (w 0x18642c786490026 0x19b4406863b0c16 0x2552125c22d02fe 0x124c0db84530baa) (w 0x1bc37d82010496 0x4b439887290602 0x17ec19b8011005e 0x132c2d58012805f))) (q (q (w 0x4b60c2894d0db6 0x270c14281650bf9 0x6161368105046e 0x32f4554895b13ad) (w 0x5f45d4817a836f 0x4b40db80170fb2 0x1dd20dbc66d197a 0x32f409642019736)) (q (w 0x4b60db87390cda 0x311a0dbc48d0e5d 0x28ca125ccbd1552 0x173c28d829b076a) (w 0x166c43e864709c2 0x1c7c09681a90602 0x119a152c66d197a 0x18ec2ec85e30a26))))) (q (q (q (q (w 0x2f0411642c78c6a 0x132c2c7863b0582 0xa94397876b1676 0x32f4125817d0e36) (w 0x92e33680170e56 0xa963368cbd0a29 0x22b2167c0091349 0x14b41d142d19636)) (q (w 0x32a41688085073a 0xb3c044800f088e 0xdb420f846f1526 0x18f4336858f054a) (w 0x8b2042c24b025a 0xb1c044c2c10402 0x92c336836d1552 0x806042808b002e))) (q (q (w 0xa9426580890c75 0x5c042808b0402 0x92c096863d0cda 0x2260b1811a810b) (w 0x11741f788c708d1 0x2f1421f85bb0a36 0x4b633684c709ea 0x1c6c44a802f08a9)) (q (w 0xbe38f84370802 0x1cbc2fc837908e1 0x209407e802f062e 0x4b427a872b0602) (w 0xbe2fd82a90022 0x19b401786d70e71 0x19b436b402f8e3e 0x12bc42b42018e3e)))) (q (q (q (w 0x65c0008b55093a 0xb0c164867d0d22 0x1c6c44a8bc1046e 0x27aa125c7310006) (w 0x22c2908585080a 0x147412584cf02fa 0x13d41ef826d0cda 0x80439c802f038e)) (q (w 0x214394812d0e56 0xa64181824a8117 0x156c2d781ab17b2 0x9b429585650aaa) (w 0xde40e3871f07be 0x1ce4045872f0bf2 0x1ca4336802f0402 0xbe096872b010a))) (q (q (w 0x1cbc0d9898703a9 0x19b454988a30032 0x1cd43028847010a 0xe64470402f805e) (w 0x80658d87ee8117 0x2904125cb1b0fb1 0xa96096802f05d6 0x188c1528b9b0309)) (q (w 0xa9609687d1005e 0x59421187f30a41 0x3544e1871102c6 0xa9406f84f5030a) (w 0xbc336862309fe 0x5ac60f8520830b 0x2e6447b84cf02fa 0xbc0c287bd09ea)))))) (q (q (q (q (q (w 0xbe042866d025a 0x26e204cccbd0131 0x26ea096c7430032 0x61633684f7060a) (w 0x2bac39581290495 0xbc33680988253 0xa9624687388133 0xb041758bc10e35)) (q (w 0xaa433686088553 0x32ba163c0990e56 0xb1c164c0130976 0xbc336872b0552) (w 0x19b416442a98132 0xaa440782c1005e 0x203c160866d0c12 0x61412542c78552))) (q (q (w 0xb1c55f8129072e 0x2c017866d0552 0x21c04b402f8132 0x2124114861b0262) (w 0x1c2c406863b0256 0x59465a8c410e8e 0x47c0b1822d0cda 0x44038811d0192)) (q (w 0x21da043c72b0f7a 0x21c16a816302fe 0x414042802f0e56 0x163c00940878e56) (w 0x110c178833e812f 0x2c5e18bc51486 0x131c40685d90bc6 0xbc116866d010e)))) (q (q (q (w 0x13d4372820e810f 0xe9a04cc5e30bb2 0x264017822d0cda 0x32f40178085101a) (w 0x1bc37d40998cda 0x36437e41298e52 0x4a408f811d02d6 0x228c1f7846901fa)) (q (w 0x228c52981288257 0x44095852302c6 0xbc1248087010a 0x4c54984f5099e) (w 0x19b404c84cb197a 0x41456a86fc8253 0x4c634180d90257 0x9f422941859386))) (q (q (w 0x1e6c456872f0192 0x58c0c287330066 0x4c549812905aa 0x26424984cf0996) (w 0x8b43368623197a 0x214043802f0896 0xce2cc8402805f 0x18e00180630d55)) (q (w 0x21617f8be11169 0xe3c1c4801d03a1 0x266252871a810f 0x19d2094c4a311d1) (w 0x2a8a0c2c101020e 0x61448e8bb7007a 0xf65b686910d32 0x1d4a0e8c1ab1219))))) (q (q (q (q (w 0x32fa114c73b075e 0x9b401e427d86e6 0x28c403380fe8553 0x4207fc1210236) (w 0x1141c541a18342 0xb1e0b989c2808b 0x42164c1bb1721 0xe1c14a41ed83da)) (q (w 0x1d9c1ed8a0685a3 0x17a414742d5845a 0xbc613b828c85bb 0xa3a181c58507b9) (w 0x181c00843118bca 0x1d240b3870c863f 0x22f4008416796e2 0x19bc33287e4866f))) (q (q (w 0xcfe6728010867b 0x421a2cccd0259 0x7a400843498ada 0xaae1558a3c83d3) (w 0x10fc4e880bb10c9 0x41c03a40bb86ea 0xd3608d81210202 0x2bc24383d10019)) (q (w 0xc9c0a8814907ea 0x27aa006c08f0642 0x8c48d43218b0e 0x244375870286b3) (w 0x5421b5c1fd0476 0x13f4009436d81d6 0x13c174438989f6 0xe2e331846085d3)))) (q (q (q (w 0x1e421cbc5f707f5 0x17dc10143a38bea 0x71627e81c48407 0xff21d3c6170a4d) (w 0x15d449b43af802e 0xefe2fa8552876b 0x15fa010c0dd0041 0x176410740dd8006)) (q (w 0x1cfc15b8310841f 0x98c00842b78bca 0x66e0cd801084c7 0x4212fc25f0021) (w 0x1594008426784ce 0xfbe2b7801087bb 0x421fdc5690021 0xa8400842a7854e))) (q (q (w 0x20e04180108543 0x4203ec07d0021 0x1ec008407780ee 0x67e0cf801080f7) (w 0x420dfc1bf0021 0x67400841c18382 0x68e0d18010833b 0x42040c0810021)) (q (w 0x79400840bd817a 0x460f3801083cb 0x27ba0e3c1c70ae1 0x125c4d441e7801e) (w 0x10060d0853887fb 0x752201c4170719 0x107e001878118aa 0x36c08e801f050d))))))) (q (q (q (w 0x860108afe8847 0x46c2fe813919e1 0x4e619a81850cea 0x10c630c82eb1831) (w 0x1432230c0190e5d 0x1674326446f8816 0xa6c45389a0890b 0x2aa243c26b04ee)) (q (w 0x1952023c0af008e 0xb42055c65716ca 0x12760d082d181ea 0x2cea257c2c51681) (w 0x4a25ac4b9098a 0xb6423444bd8972 0x191c07e84e10b96 0x166c180882510fa))) (w 0x5b3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,1805979735667294212),(5,163),(6,636357098915507887999626051717),(8,8560081975006121230376),(9,14631420108),(10,9798992004),(11,15101239497),(12,2040039),(13,2150187984958874054217995293065282),(16,3136275293789885767685),(20,136353737678968),(23,2072801),(24,1153045214430208145),(25,8191291231262276173935),(26,8560307180278673342613),(27,77379554490089513793355921),(30,252565460123093322949770551300),(31,144296839251128177735911218719126972530713),(32,4161183751),(34,328800158810701831),(35,7674638256168252833927),(37,563017027187785773),(40,42540468503563585849271541239979344028),(41,126457260597391),(43,1117009819066105908),(44,1035941177416278183),(49,2150116174764008209491517925113860),(53,69825498521625),(55,136344341127185),(58,178283314408939000453610389508),(59,79723788034088),(61,110510113611816),(62,79723788017704),(64,110510113595432),(65,110510650499112),(66,69827176079407),(67,123615616863447787264712722),(68,88512363937812),(69,314468809648950136743347404825),(70,138555177050236),(74,9408884439714182586569),(75,139104127500494),(76,702614874425565208),(81,69825901232175),(82,307041169708493862059672879132),(85,633902378211953671195803877538),(90,436901396831928373),(92,1135043459835043960),(93,9335052417525788237986),(94,136901613223976),(95,140202833256595),(97,15503794215),(98,144296838723718669606406667453108018388996),(99,1153061707239284891),(104,32988905840659),(106,4899151889),(110,3910993494593413103620),(114,683368594421590441425461485572),(115,25388475337673277540712452),(116,1703885830509474444964259659137030),(117,86321663098932),(119,117107988783156),(120,86321663090740),(121,77078171598917448884289656),(122,117108525670452),(123,117107988668468),(124,85771907293237),(127,2576128492271235292004268147679252),(135,1182071540700742911100902374766373612128714758),(140,77380661434359819607441570),(146,69825901346857),(147,53332488618037),(148,563009333559468052),(149,702640711606173721),(150,981897982155620454),(151,81915294171144),(152,7379400270196232101909),(155,51130847731741),(156,4337663738782194116232216008214010368251559940),(158,5704491033),(159,1842030525603495980),(160,52231030382612),(161,53332622835741),(162,609133602459388546232088731656),(163,267426181756996974043675885612),(165,66498483964537087903039633),(169,3355713563),(176,68725181423645),(179,123155772473377),(189,10804731924),(192,2576128482901506729126833940480006),(193,15089819494550180372486),(194,1751936540608749572),(195,26643054691),(196,563000534513197081),(197,1148539964864217222),(198,123709353599028),(199,123314344747335549339582496),(203,1315075283132653572),(204,88254721147695765486141477),(205,95118829191208),(206,11611185192),(207,90718635196456),(208,11073388584),(209,11074052136),(210,11611185204),(211,135254829850774),(212,123709689569481),(215,56631425884201),(218,463893304023654407),(219,1035897736840683544),(222,136904298946760),(223,96218475716648),(224,127004801294376),(226,140203236384969),(227,1117020816129196073),(232,11207589913),(236,53331213230105),(237,12818227225),(238,382843355278901268),(239,43984693354518),(240,127550664253477),(241,262474118076930293647676858374),(242,6789194543930004275240),(243,544759510679549847462585925767),(244,8560118003803140194344),(245,56826081301418733940015156),(246,8560118009300698333224),(251,37480611392548597035008028),(252,20771337622115503679715684487864311814),(253,563017028798586888),(255,436899746289000473),(256,1144040756034838553),(257,140203169374408),(258,32038674249289998237212676),(259,68725181620297),(260,103915527094324),(261,102266259734690),(263,633901168695811224612172939464),(265,33249371109465787843543056),(269,68726724976693),(273,69825498677277),(276,1135023664799686749),(277,5369094183),(278,16980090932),(279,2576175537620391169643820341477422),(280,2150190453584585937943940529537028),(281,4058562946884010631206),(282,7449518127),(283,3557064724),(284,97926570435479417844203524),(285,103915459944500),(286,40805157536115261268631572),(287,77380587498732848678191264),(288,62871743399174749788635270),(290,1035944471051493460),(291,13825794191),(292,16711950388),(293,1144030859222229017),(294,1121518367771631778),(295,16040902799),(296,5172635966768994041551097521520782),(303,11879702568),(304,633901772789628505770020831377),(305,11879686184),(306,9445588744786985230388),(307,11879456808),(308,22542538711057),(312,210471569778508172905779724294),(315,12550823988),(316,12013690932),(317,17614096554156082378927485722017472516),(318,1148544913673699529),(320,4686036005156035575874),(324,46733271146501),(325,102266997989525),(326,846777896962129972),(327,846777896961998900),(328,828760198978109492),(329,846774597487591476),(330,846777896022474804),(336,12415565864),(337,16711622708),(338,1143970933758042136),(339,16711622696),(340,30830744643932289727930372),(341,69826370838587),(342,68724845813801),(343,37782916774036839080493084),(344,15973802185),(345,53331616145440),(346,262470492037476332790977060868),(347,9261094283002015547444),(349,12013756469),(350,16846143623),(351,77075957777940727406543002),(355,53328260309012),(356,2150190460838878828989551158116356),(359,1237125),(360,959367886706810932),(362,140204712763444),(363,103915527094429),(364,8523669557),(365,103916399468596),(366,1022420481855356980),(367,9445872497402972487837),(368,12684992564),(369,328791911534084101),(370,562996686692261913),(371,6383294111765480226956),(372,113262516691087),(374,9445872513898733871156),(375,32039670540121858879045636),(376,846779546632224820),(377,1842008532686258180),(381,172881056492390894614820572913055528173572),(385,8117504253867792105581),(386,140200551743650),(388,905332389907071057),(390,135255031505031),(391,117111478337588),(392,1130506872912248884),(394,33249260492063837212188686),(395,56629010014249),(396,11074183221),(397,9408965512754617893025),(398,7382736973),(399,136905707946024),(400,572025879065657421),(401,283753167957860360),(402,37782953658532082238308398),(404,170158797638170357993796498511144381939738),(410,40133852299271),(411,17114800168),(412,140754602827983),(413,262468981064588178354757353476),(414,141303955308640),(415,16711614504),(416,436889297707253777),(417,950348591616016516),(418,68010121093121211617968230),(420,16712015912),(422,178283314409002055796934180868),(423,5172586445540940328912192267370548),(427,1144050652847448089),(428,25388807397082652425232390),(430,1153061707440529568),(431,954875284611965060),(436,1468216364308684806),(437,52291945363584463420923956),(438,66497856775238580838645812),(439,846774598091571252),(440,932355636938809479),(443,74357498236005667703390343),(447,1035941177416278150),(449,33551491928950896100589612),(451,12684861492),(452,17114587340),(453,140204444491995),(456,3136275284443231625238),(457,9445881510652762874046),(459,140754603000027),(460,314468808947915308549957525529),(461,70125556787483128968265780),(463,70126220870269782511984775),(465,1153061709319823567),(466,1148539965065969814),(467,140204712902818),(469,15053020595190753755202),(471,9445854485756463718560),(473,43984559145005),(474,37782953514402599168942084),(476,14647097636781151133702),(477,53329065615377),(478,2150158270771006118239077379776518),(479,631424986422665531154534555798),(481,3911146639523953483801),(482,467961284081477461279772975110),(483,252559717614711136174987091972),(484,572025877454987272),(485,3910988990995329368068),(486,8523726907),(489,7822320260509470203929),(494,15638257704),(496,7248404551),(498,101708315557912),(500,8523595835),(502,6509764616),(503,15638011944),(504,8523620411),(506,7637744766371566289032),(507,14647043593583743614985),(509,128108608430120),(510,68725987041312),(511,1148531717184864399),(512,1044959371517657128),(513,436889300727111688),(518,3911146639524423548953),(519,69827377766485),(524,1148540515157450949),(526,68727664918605),(527,207989644406670970417735417864),(528,64382863906313925882445969),(529,238718269719232517),(530,9445881522747122294994),(533,10847144904494917246982),(534,1148541614937514141),(536,140754468692125),(537,123159329702032),(538,70126220915305778919956615),(542,1801489334609272850),(544,123709756711113),(545,120960574447668),(548,9076816019291618295955),(556,140202028425417),(559,29139205824517),(560,16710942744),(564,14899789974),(566,117108525670534),(567,53332488609824),(572,441403896880578610),(573,1801492083388342290),(574,382846104058011673),(575,563001636575420442),(576,74356797156134331214233735),(577,9445881521099935301838),(578,59380540760137),(579,465521071963669305802422124566),(580,53332488618013),(581,360328106927792153),(582,69825901010985),(583,38387305946415151781847065),(590,959367886236188712),(591,70427788251386837885681716),(596,53331481591837),(599,170161456337575601869779092408709847072774),(601,2150173130585465956269840052797468),(602,1013431426489106456),(603,2515281262251981731506388558430236),(606,1013431426489106636),(607,569512871704852527901645709457),(609,103914385612825),(616,139103053717710),(620,9298280532616964350159),(622,9298167940976811319452),(633,1148555905568358545),(651,77078208325759213132578961),(654,69825900986415),(655,9408979025201693687970),(660,14905541229739265114162),(664,1010196854899879903752865988640),(665,1139527816062410804),(672,4501505510174120886311),(677,14647012054643396198404),(678,1076488417469587590),(679,554659404659050867546205044872),(680,76170148956014583069712434),(683,4612176957519572533273),(684,14647012061239996260375),(686,74960817064825511073480744),(688,140204444664009),(691,120960910532814),(697,309517956370694820995495493673),(702,563003284903239712),(705,68725584339004),(709,60480388079689),(710,631415919036201982025327157380),(713,1044959372122628260),(714,846777894948618292),(715,138554371571884),(722,68723436593172),(723,68725651234869),(724,13503584176538181550119),(728,140202833731759),(729,139654017433801),(730,5172623584951930275257692554887330),(733,1153045214564884637),(738,486432743375577096),(750,123314344747336099095494722),(751,14899790003),(760,262474421562939456145378672646),(766,37480611392544198384386070),(767,262463237744544753136515039236),(768,1153061709319651535),(776,631423777755140872551546732710),(777,168797668190788820784223236571619326476292),(778,46732801286149),(784,139649050722388),(786,122602056654873),(790,68726724984883),(793,17114554518),(796,140204712779938),(799,69825498677273),(800,4161183769),(801,22541666254855),(805,609133602459388546232692768793),(809,9445881522749001294014),(811,1153061708313116862),(812,9445872513348508623005),(820,138554371571901),(824,56631425908743),(825,17614137136307054805880950819716644868),(827,1769950938648330244),(828,1787965337157812228),(829,129757942939685),(831,1823994134176776196),(833,900805693085909013),(834,21761550277852453192908804),(835,3350793),(836,117112082899092),(837,8032148671855894959514784274792489),(838,497711744852354371291277631508),(839,3350805),(841,3252517),(842,563003283292266521),(843,3350821),(846,3252519),(847,730406688509696678035254820870),(849,1148557008637272270),(851,1783483730447679532),(852,14499618272979467206722),(853,1819512527466643500),(854,14765695124),(855,4612163453319907811353),(856,9076797998844385312902),(857,3350833),(858,633894821650777291323883446432),(860,959382182840950931),(862,56628070391816),(863,77380550722358634079658140),(864,3252549),(865,9371900821838244265992),(866,25390246427791075900964868),(868,3252551),(870,10773132748769539981316),(871,14942340130748496445506),(872,14610298737421724516418),(874,27381252195),(876,2150158272886700134584117446836249),(877,140204712968417),(879,163426221028544491710826299398),(881,995412629462950021),(882,127008694223055),(883,40134322102279),(884,12818227222),(885,6936696433976968110220),(886,4160954387),(889,1008886589873487968),(891,121508518387858),(892,37782953658532082641051652),(895,17181909193),(898,14295834772),(899,2150098844208105591415719610859524),(905,69822545518633),(910,25692699257109127823933444),(913,490925348289355796),(914,74357424408488180461404294),(915,2150098844208105591415721020260358),(921,69277554475032),(928,14765695177),(929,1117012568181407864),(935,140204712886429),(940,1022420481855488052),(941,117111142899764),(942,990909029164490804),(943,68725651120157),(946,1139547611433074740),(948,22542538678277),(950,130305819648052),(951,563003285440143392),(952,163426221028544491710826356742),(954,4026966036),(964,103912170749980),(965,138555176222816),(966,9445881510652964200638),(967,1153061709319823573),(969,74356685975699951037186073),(970,9298059801251318931481),(971,1783483730447704105),(972,1013431426018943109),(977,7382630445),(981,6493974569610130817105),(982,119688268305299409180672066),(983,6510313489),(985,139653480562889),(987,53331213451272),(989,382843355748802580),(994,68723436593188),(1001,328785315336757265),(1007,959370085729984564),(1012,68726725247027),(1019,15052980062794107363376),(1021,2150145887743245451231439786057734),(1025,382835107532316694),(1026,69827377242135),(1027,8523849822),(1028,14295834717),(1029,9371986438069853077588),(1031,46733271146521),(1032,1139548161390116916),(1033,56629546762262),(1034,8523849825),(1035,85768416796696),(1036,1153061708313116883),(1037,66498963579883003948712076),(1038,74357498236005668173193351),(1039,8254898198),(1040,8523595798),(1042,4161183766),(1043,1153061709319864540),(1046,69827377725500),(1047,117111478329396),(1048,32988905840665),(1049,1148557009912430812),(1050,56629546786838),(1052,140204712886460),(1053,141303955308668),(1054,66498779337637092232577076),(1055,1153058410315186228),(1056,141295700902008),(1057,15503794342),(1058,8560302679977648242821),(1061,1135030266232430748),(1062,9445881510652964102334),(1064,1148541613527711879),(1065,1148557008704086178),(1066,77380661123565261669146676),(1067,262470492037476332793191841836),(1068,17181909176),(1069,846777895552704564),(1070,959370087072161844),(1071,905332937381265540),(1072,7859209280796557885492),(1073,140204711510040),(1074,981896882443313314),(1075,1148557008704381135),(1076,563000534983155732),(1077,32039670445527572657938454),(1078,959379434061930643),(1079,1134960438653132824),(1080,136351857418281),(1082,69825498669118),(1084,46733808001044),(1085,17114800312),(1087,8523620377),(1088,130300517498972),(1089,1112492474402897972),(1090,135254830129302),(1091,1148557008301629602),(1093,1153061707440578720),(1094,56628405936150),(1095,14295400581),(1096,1008859098793811989),(1097,1044959372659728548),(1098,85767611654165),(1099,414377898989232148),(1100,101167016550452),(1101,68723033743380),(1102,120960574455941),(1103,959377228058837024),(1104,74659729605326637284753460),(1105,109960826789897),(1106,1044959371853865012),(1107,102266460979345),(1108,95668719894569),(1109,9445881505696973373481),(1111,4026966052),(1112,98531217785704222159863814),(1114,4161183782),(1117,123709890871453),(1119,32039854985043498058162180),(1122,10133946418),(1123,702644564997996597),(1124,37782842987066041464700932),(1125,68727664451629),(1126,53332488560672),(1127,1148555905367113890),(1128,83015275585544),(1129,139103053660317),(1130,140201558638790),(1132,563017029335531597),(1134,53331213467656),(1135,436889300727308313),(1136,46732801245209),(1137,1134975281522974741),(1138,53331213467716),(1139,60480052248614),(1140,563009333223923732),(1141,328801260268757017),(1142,959348643239198744),(1143,11208417426),(1144,8338666980381593083924),(1145,1130504672546816052),(1146,382835108740366361),(1148,1139527816867717172),(1149,16712007864),(1150,53332018634777),(1151,109960827248721),(1152,38387305910391853193617452),(1153,1677885457),(1155,4161060889),(1156,8523137049),(1157,562979093835128857),(1158,3355754521),(1159,1946361864),(1161,46731190542358),(1162,9445881522749001547966),(1163,12819161110),(1164,66525352763409),(1166,3557081110),(1167,4990062091780815136696132941717512),(1168,1044959372659425413),(1169,238708374114467845),(1170,68723033743385),(1171,557137400726875964603970633879),(1172,121510330744989),(1173,8523669598),(1174,60480052420646),(1175,14295793812),(1176,77078282306397989200248994),(1177,68726054076475),(1178,328789163828887577),(1180,34088014757895),(1182,562996688168656916),(1183,238718270792998917),(1184,9408947487359112798260),(1185,631419243840446821342454792354),(1186,77380403053817254934454392),(1187,12027736547206319644740),(1188,135255031505094),(1189,77378263010813479612579997),(1190,140204713033953),(1191,614070551430912195864778702864),(1192,1677885448),(1193,562996688168656921),(1194,3355779079),(1195,1062973770028130356),(1196,60480052314153),(1198,1144051210187161672),(1199,69827377872990),(1200,1153045214363123869),(1201,56630217924649),(1202,563003283292266516),(1204,40136738152465),(1205,16980582601),(1206,9076843046387410083975),(1207,69827377815646),(1209,9150598491986426708088),(1210,66498778752108109456678933),(1211,12027772588649064546376),(1212,140202833658006),(1214,9445561716035213770772),(1216,140202833756310),(1217,69826236964912),(1218,76472675504764283819761758),(1219,79168125870104),(1220,1134986279256465449),(1221,6494006103054195196039),(1222,116558702747783),(1223,109960827117592),(1227,69827377872958),(1228,9445881518899099295766),(1229,1787965337627713540),(1230,138004548583588),(1233,15053020599039849799746),(1235,184665178854596613),(1237,53332421115933),(1238,8523595801),(1239,876592),(1242,69825900912665),(1243,572010485097168925),(1246,414377897445457925),(1247,53332421550112),(1248,46731391868947),(1249,2147688468),(1251,56631426072617),(1252,8523726945),(1255,140201827098825),(1256,139102516781257),(1260,1148557009710989502),(1264,53332488593440),(1266,22542136057863),(1267,876624),(1268,328785314934104086),(1270,4161159193),(1272,563003285440167968),(1273,136905708282057),(1275,120960574963733),(1276,1153024870512328767),(1277,8389484636),(1279,68725651234845),(1280,1148555359906676926),(1282,14966317181),(1284,170158797597617918186886011465999340421166),(1285,127008492921033),(1286,56629546958889),(1289,382828510462550021),(1290,12818202662),(1291,168797668150216573936684183442075429158916),(1293,8523702366),(1295,140202833780886),(1296,360328107062009881),(1297,9445881518899100016830),(1298,207993875794555024665588318212),(1300,328785314934104084),(1302,13745237663752),(1304,436891499951816733),(1306,9076797998842304970887),(1307,8707908162163903733966),(1309,6375923735),(1311,140203236409551),(1315,7859249836836194402440),(1319,16711753912),(1320,14899396679),(1321,2147688456),(1322,1044962121103253640),(1323,1108007568217923730),(1324,14647097636780345917465),(1325,122408425186410819356295234),(1327,110621361560689984376537134),(1329,563003286044188704),(1330,1153061707239112815),(1333,648571678829576216),(1334,1108007568217915463),(1335,1108007568217268247),(1336,8560329703774234132630),(1341,1044949476249747589),(1342,2150175607069564678944537427623940),(1343,1747420847360221188),(1344,77380661420849021262217422),(1345,9445881522747927675086),(1350,436892599463739424),(1354,17114325164),(1355,17614360195764927892965315670062546948),(1356,56631426162767),(1358,53331683303456),(1359,17114554566),(1360,1076486768202145926),(1361,10847144909993683369990),(1362,9371648620262064889941),(1363,436900845800595473),(1366,53332622778400),(1367,77078097798420454123036742),(1368,74357424354439486904647814),(1369,56631426146377),(1370,135805256892580),(1373,135254226026646),(1377,16980582584),(1379,14765695172),(1380,56825417187140972093513861),(1382,1139532216055480416),(1384,29139474259987),(1385,1126035162276708530),(1386,40133852315665),(1387,1121520017173348509),(1388,120960574963845),(1389,10403111046),(1390,563003285104205849),(1391,68725986992195),(1392,238708374383042582),(1393,436878302859436054),(1399,1040453570586132612),(1400,990909029500035205),(1403,382819713698390024),(1405,1148545463832297679),(1406,1148554808473018518),(1407,382846105198592005),(1408,9408852909568586023069),(1410,797177268970749977),(1411,314468809833471633322033012780),(1412,262470492295739760873408970758),(1414,1153061709319610556),(1415,436900846203641888),(1416,12818202649),(1419,67076786634805),(1421,8523259929),(1422,140202833756295),(1423,1153045214564941981),(1424,4094124070),(1425,135254830104711),(1426,8302030245798761529416),(1427,8302034745000006516893),(1429,69827176153135),(1431,382828509992763397),(1432,69827377815614),(1433,69825498570814),(1435,8523849831),(1439,29139004497942),(1441,563000534513369133),(1442,88253540411943916274876420),(1443,77380513756812893629415629),(1444,53327991848980),(1445,184665178586120209),(1447,77078097870495645380886678),(1449,563003286044188745),(1450,32039928803546089866297350),(1451,53332018831392),(1452,1153045214430617760),(1453,1153045214564819104),(1454,139102516387988),(1455,9445881518899099844731),(1456,123709353599124),(1457,6912614447),(1459,54432000286740),(1460,140202431004822),(1461,20771337580030681127413450389388836868),(1462,10773281374154447331332),(1463,1108007561036718118),(1465,53332488167441),(1466,51132458672198),(1467,1148541614132084886),(1468,37480759097117672680816706),(1470,127008694296777),(1471,1022438075987951764),(1473,252559716987521837668862312452),(1474,2150158270771006118241827769663529),(1476,1319590975911280644),(1477,1116978477548609557),(1478,60479649685552),(1479,1008926177124515936),(1483,60480052076566),(1485,954848886466486293),(1487,9076843046387410321543),(1488,119687567288493311418531906),(1491,56629009915929),(1492,1144000075715485717),(1493,1008892084881104917),(1494,69825498677321),(1495,9076870068535266394151),(1496,563003285440184340),(1499,382835107062530056),(1500,69825498677328),(1501,9150598491985956544632),(1502,69825297104934),(1503,52230963380257),(1507,9150598490336890331256),(1509,68726725238869),(1511,328789163828871193),(1514,436891499951816712),(1517,7010609525906457469073),(1518,69826370846771),(1521,7248404528),(1524,98530332310445891638075398),(1529,8264843975289668870229),(1537,2535563671855448907461402672087084),(1538,702630267588354072),(1540,37480611401557445557133340),(1541,8523669601),(1549,1153060609606656157),(1550,562979093835259945),(1552,60477233561645),(1558,1035913683047981077),(1561,1148557008704340130),(1564,127007888842916),(1566,5369077797),(1573,119861063303365),(1574,990911779084812436),(1576,53332622778393),(1579,75566055071188231870718099),(1580,252559717614711136174987067396),(1584,120960574849045),(1585,139102919499972),(1586,56628405936153),(1587,9150485859658302169097),(1593,702640713216827416),(1595,69825900912662),(1596,238713322386694149),(1597,1062976520820695236),(1598,123314344747336647575863325),(1602,15089733919008555704326),(1605,1044949476249731207),(1608,572016533216534565),(1609,328801257114370053),(1613,7181443145),(1614,135254830129350),(1615,7181492262),(1617,990911779084845262),(1618,8052379075887457743594241323638805),(1620,1108009217485824201),(1625,8523825199),(1626,22541666271249),(1629,8523137046),(1631,140202833756358),(1632,9408970004258476425420),(1633,2535571091334512887541831674511366),(1634,17593863946245),(1639,68010121093121211618623560),(1640,262471096758649569834780794900),(1644,267426181646271479103239962668),(1645,77379554345954532427841693),(1646,6509764628),(1656,50583239294995),(1657,50583239565331),(1660,53332488618047),(1662,1035942826683719814),(1664,53332488618063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc40e8a7b0029 0xac42b1852b0b66 0x2e3a266c3730bf2 0x1d6c37944d7953e) (w 0x1b8c57844f9905e 0x2a7c260858c8a1b 0x1f6a260c4590a1a 0xb7a289c1b31086)) (q (w 0x194c19788d30486 0x1582121c2eb122a 0x13f423442df8bde 0x18cc3b18865171e) (w 0x20403d80148a2b 0x20e43008acc8103 0xb0416687e30cc2 0x19843c74519887e))) (q (q (w 0x109621f84248a47 0x16642e98a151401 0x149e0d98959138e 0x2482296cab11575) (w 0x68e1ee852b0346 0x146606b85190ee9 0xd4422d84dd0739 0x10fc54f8b8f13a2)) (q (w 0xdd4187454988b2 0xe5426b45498a92 0x6221cac45906a2 0x27440c4c7e31012) (w 0x12455d44d78a2a 0x146427c851586ea 0x6221cac5f7072a 0x1d8c26b84650176)))) (q (q (q (w 0x291c1e887408313 0x15240c48a9f171e 0x6263a48459072a 0xeb434480f906fd) (w 0xf4656c88c6872b 0x27b2232c2a310f5 0xa4226bc30117ba 0x10fc29644f98342)) (q (w 0x14b613c84f88a33 0x1b422a4c3490c05 0x97c1054553890a 0x9c01282368aab) (w 0x2c3427d8b8e804b 0x1d8c42983a3074e 0xb5431c8b8e8ab7 0x1da411b45618ec6))) (q (q (w 0xc5c60e80dd032a 0x424085826d0366 0x312c269846281bb 0x15a60388a528acb) (w 0x134427d8097104d 0x239a04bc639074e 0x12ec00944d18366 0x2c7439244bb8996)) (q (w 0x1cda265c5f709ee 0x19522b6c7ed174e 0xa8444c456f9622 0x15d632087368ae3) (w 0x164a2bfc17f10a9 0x4c2d6820b033a 0x19541c986570c3e 0x9921c9c52b0016))))) (q (q (q (q (w 0x414435426582fe 0x16c415b831a8b03 0x2c741fc88610d6a 0x17dc21f8c9d0996) (w 0xc4c32b42b789ee 0x195c1fc84ca8637 0x163627b843f193a 0x218422e86890979)) (q (w 0x21343c68012897b 0x1cbc492874a8b27 0x20645bb45a38fda 0xd842cc80fd0b5f) (w 0x6cc45584d1053e 0x5f44a545b189ee 0x1cbc56a870e8b67 0x12343f645b78f82))) (q (q (w 0x176606a8716891b 0x6762c8819d0a6d 0x896110822503d9 0x1f3c2c8c40d0e5d) (w 0x2dd22f7c7a90f82 0x326c3e1460186c2 0x34c22780868c07 0x2c2400f87b6810f)) (q (w 0x42c084844f85e6 0x21c3ba82370bfa 0x26fc15984a50bba 0x105413680030a22) (w 0x1e8c2ce83aa8c0b 0x8c424a84a1010e 0xc0ac82f719f2 0x1dd40698289082a)))) (q (q (q (w 0xc562ce83148c0f 0x56c0c185090bba 0x181c412804102ae 0x181e20a80030eea) (w 0x7da1d9c2110765 0x1772304c2f705fa 0x772227c495089e 0x1774584844f010e)) (q (w 0x4242848495062a 0x2094020815702b6 0x5a430383b30c12 0x21e20a80030c0a) (w 0x128c20a80b516a5 0x10e4052838e816b 0x8dc22b8455003e 0x29600180e3004a))) (q (q (w 0x1a42071c1a103c9 0x119a09ccb6d0272 0x195c2f182bd1542 0x11e20abc5f70caa) (w 0x294420141dd88ee 0xd0403684e101fa 0x172c3384315954e 0x100e2038d00871f)) (q (w 0x115a203c4e508fd 0x14820f0c12903c2 0x1a8c4a684cf07e6 0x2d9a227c4f70cbe) (w 0x11de55984850c52 0x2b4049809d0025 0x315c358409d808e 0xec430e844506fe)))))) (q (q (q (q (q (w 0x2d521d8c5f7076e 0x12c406c833508ee 0x46625d811888f3 0xcb61318a950659) (w 0x204a242c4a30f5d 0xd9408584bb8376 0xee46618552899f 0x9b42c1877501a6)) (q (w 0x21e301808681a7 0x41447089130bf9 0x21c3ee872d101e 0x180c206408784da) (w 0x10342b087e2881b 0xc31e80870e66 0xbb431c88d2810f 0x185c08287451006))) (q (q (w 0x1ca41e1816d0cc2 0x21c3df87c30f92 0x4a043c0030016 0x21a176c2d50c72) (w 0x16443e040878406 0xc04387db0fce 0x14863578728810f 0x11dc17e81410651)) (q (w 0x19042d281530596 0x22444e18207101e 0xc05a87dd0e5a 0x1f0c290415384da) (w 0x3aa0a9c1530f7e 0xe1c14a80c9047a 0x68428881690e36 0x103420182a1082a)))) (q (q (q (w 0x8f600186030946 0x5e41c384870519 0x244c38681a10e92 0x8f4396810501aa) (w 0xfa11ec2a10016 0x5b4237876f137e 0x1efc3e187290946 0xfe0018153047a)) (q (w 0xfc3ed87e70bdd 0xcb4199403f810e 0xa84333817d070e 0x9b40018138810f) (w 0x115a09cc8e1101e 0x940528137826e 0x1fd4471813908be 0x15fc2ec41538e6e))) (q (q (w 0x2c39b81530542 0x15520a9c02f0cce 0x1954197861f04c6 0x11dc6018456847b) (w 0x1a9c33c83b9004a 0x209445a81090372 0xb2c162823d05ea 0xc26780d30582)) (q (w 0x5f410387310e5e 0x34e0b086670e36 0x5ec0edc1db0479 0x34c40780df0582) (w 0x15345bb40d38cce 0x263401a8651021a 0xa542f285eb04f2 0x13dc2fb828d0eb2))))) (q (q (q (q (w 0x18bc54a8b5e8653 0xca4196c2c105c2 0xa8438d84b10342 0x199c0a980d3010e) (w 0xfc2fb84f70016 0x12c44fd84788653 0x5c4387440385ca 0x4ac06c89c30806)) (q (w 0xa84043857f0652 0x13dc2fb815301a6 0x34e01f86670016 0x1544160817d03b5) (w 0x199c017826d101e 0x1a0c48187088257 0x4ac15080870afe 0x199c2fb80d30e52))) (q (q (w 0xfe01f800b09ee 0x8da069c5991401 0x943db801f003a 0x39c2d286a6803b) (w 0x83408481b90cf2 0xbd454a8825116a 0xbd427089d8803f 0x17dc0b689ed155a)) (q (w 0x15f40668a7c82a7 0x33742678aad0566 0x33620b8c01d02da 0x76e24b84a70c52) (w 0x9b40a981710fad 0x1f343d087d10e56 0x54e01f87cf0f7a 0x12fc0cd85df0519)))) (q (q (q (w 0xcac42a8a950c9e 0x99c150838702f2 0x1d1c11481fe8653 0xbb418a870b0652) (w 0x54c10187cd0e56 0x54e01f87bd0ec2 0x266411e88cb0789 0x190408284cf05ea)) (q (w 0x24943a3817d04da 0x199c3d087610bee 0x1cac01787d709ee 0xfc0a987bd0f9e) (w 0x15fc06a870a85db 0x199c17682a10e56 0xfc3de876102a6 0x54e2cc87a2807f))) (q (q (w 0x29fa176c40b1539 0xc08d845f030a 0x203c470821501be 0xc560d581e4830b) (w 0xca600185590235 0x4a1e2c43b162d 0x18a40a3440389f6 0x17a40f541478936)) (q (w 0x7ae29e8537068e 0xf0c3a9440d8b0a 0x11de00187e30fea 0x1cda23cc3c30e95) (w 0x121437d452182da 0x5b40c244858e6e 0x4a2a6c083090a 0x185c31c83971836))))))) (q (q (q (q (q (q (w 0x4a2a8c00b0cc2 0x27e30e88cf013e 0x2440498a951402 0x101405680af049e) (w 0x99c0bc851109c2 0x1cdc24284a30a16 0x28020c2c00b030a 0x2bc12780930806)) (q (w 0x13f45004403815a 0x93e056824f0806 0x93a04fc00b013d 0x244049809f152a) (w 0x49c20280ad015e 0x238204fc48504ce 0x128c04f80df03c2 0x15440c281630a42))) (q (q (w 0x15442a6803f07de 0x99c008409f807e 0x24340b581ab0e1a 0x9b401f83ef1386) (w 0x224411b81910e5a 0x1744a84185813e 0x27c448872d030a 0xe5c5868012813f)) (q (w 0x61600586610c72 0x17440cb86711711 0x115c2298cf1004a 0xb0410a81850452) (w 0xc1368775046e 0x1cba012c09f112a 0xc01287e708f2 0x6143f14025813e)))) (q (q (q (w 0x1d243ba81610582 0x9604f8895004a 0x27e1eb83ef0a69 0x14426f83db0bc2) (w 0xd740d4817d0a36 0x17dc36d84f7072e 0x9601f80250cce 0x1cda0f0c26717b5)) (q (w 0x612127c71b02c2 0x273c46a4403845a 0x22942f5835310be 0x1d6442d828d0802) (w 0xfbc150800b070e 0x20c0f644798342 0x31cc53544df84ce 0x2dcc1e186fc8a6b))) (q (q (w 0x14d423b800313f6 0xb0420644778452 0x1f8c25882e511d2 0x11dc3a4872d1756) (w 0x684201847909be 0x94150803f07de 0x146c1ed809e85cb 0x1afc0d485e10026)) (q (w 0x13dc36d839700a2 0x17dc1728667010e 0x18c2012c025007e 0x19ec457409f842a) (w 0x4c16083530b1e 0x198431c8185072e 0xbb416442e58016 0x2d8c2e142c9921a))))) (q (q (q (q (w 0xb2c3148a970706 0x2b443e2828301b6 0xd32141c26d046e 0x76c283841b08be) (w 0xd363ba85a50596 0x103613681770591 0x99c04181d10021 0x36c066840d0e16)) (q (w 0x129c1418191069a 0x9b43d087d1092e 0xe041f782e50fae 0xa0e01287cf007e) (w 0x2d0c317838f0ee1 0x414118434d84da 0x36c066834d058a 0x1cac1418b4319ba))) (q (q (w 0x1e843e882e50fae 0x1f3c13687cd07de 0x336a06dc03f004a 0xa0e0be833104be) (w 0x8dc2d282cb0409 0xc7425942058eea 0x5f41ae41dd83ba 0x9b4395890b0e8e)) (q (w 0xbc3eb8667007e 0x19e206dc02501b6 0x215c36882c301a2 0x5a417684a91356) (w 0x27b40628cdc81a3 0x36c0d040c584da 0xc760648cdc85cb 0xa841c38331852a)))) (q (q (q (w 0x137a1c7c72b069b 0x8a45b9870b07de 0xa84172838f0806 0x9406d872b0f9a) (w 0x2fc18842e5807e 0x2604249810d065a 0x4c2f182bd168e 0x13dc35f839700a2)) (q (w 0xbc3eb86670bee 0xa8401f82e5010e 0x12a2012c02501b6 0x414211403f82e6) (w 0x111c21a8342810f 0xdcc13e8979108a 0x19842ad40db96fa 0xb961ee802484fb))) (q (q (w 0x2c3427d88d309b5 0x2c42983a71866 0x941c7c6610746 0x1cdc47181388747) (w 0x103600e86030746 0x103620688fd0e51 0x10d647a89bd0551 0x10d223bc0b50819)) (q (w 0x9b429f872901be 0x103423b84a30006 0x21c154440d804a 0x9b4001840d0e5a) (w 0x1cda043c0250a7e 0x210c1c781ab121a 0x10361368025010e 0x1adc0d58b2105a5)))))) (q (q (q (q (q (w 0x5640af850a85a7 0x210c0d5829d0532 0x21c206826d0946 0x744421440d804a) (w 0x21c206872d04da 0x4dc22f4087804a 0x1f2409c8027014a 0x36a052c2370fea)) (q (w 0x238c052413787f6 0x7e436f40a58e6e 0x83420281090456 0x2c0445a8041104a) (w 0xe4c45d82f5152a 0x93c398852b15f6 0xc01780a504da 0x14fc2fa866709ee))) (q (q (w 0xd84010803c814b 0x20940d580fd14e2 0x5ec11e82f5116a 0x37c407812b0582) (w 0x13dc001826d014a 0x4dc29f85f50cce 0xb9401280870016 0xf6433482948043)) (q (w 0x68429b8539006a 0xa5201ec52b07ba 0x14e401a83d90eda 0x14ac1ee81a10a6e) (w 0x9401080878542 0x2541ec88d4814b 0x14ac0d085370a72 0x84052837307f6)))) (q (q (q (w 0x9e40404021804a 0xf642cb8571044a 0x14ac0d085370a72 0x46204ac3fb0542) (w 0x462052c4f70cbe 0x13dc2fa865f10ce 0xbd407e83be8233 0x17ac0d58299053a)) (q (w 0xa4c008826b0bca 0x884113835f005a 0x14e401a83d90b2e 0x14ac1ee81a10a6e) (w 0x13dc09b8119004a 0xf1a008c0250016 0x2434662811f019a 0x5b466e8641020a))) (q (q (w 0x9429f802d84da 0x843e6872b0f42 0x16ca09cc02f0257 0xbd413386570b5a) (w 0x2c06a86410e16 0x4ac3338021004a 0x2c27b81370f7a 0x24943a3812b004a)) (q (w 0x8409c87d70e56 0x170412987aa8043 0x21c012412b8b86 0x841d180950042) (w 0x840084025804a 0x64c11b4011804a 0x142c2ee88570306 0x57c1768b57137e))))) (q (q (q (q (w 0x327c17b82fd02b2 0xc0d98317111a 0x23f4397826d12aa 0xd8429340218022) (w 0x17dc23584690bc6 0x1d2416087fa804b 0x15440c2895505fa 0x9b43ee87a50fc6)) (q (w 0x37204ac7db062e 0x223404a87db0fba 0x8600880210fb6 0x25644680fd0049) (w 0x4e6008802109ee 0x168c0be810512f9 0x37c438802f0cce 0x442fd81390e5e))) (q (q (w 0x2f8c52f40218042 0x57e1dc87068273 0x315c5b4837d0029 0x5ee009861d0026) (w 0x49c205841316d5 0x9b40018955016a 0x128c67989fb0c2a 0x1a9c36a8932816b)) (q (w 0x1dd40af8183089a 0x61c1e2867882bf 0x57c16286270d4e 0x95417e823282bf) (w 0x60e13681ad046a 0x33cc33c85a70d4d 0x60c0af81d18006 0x307430a800312aa)))) (q (q (q (w 0x9f43f1815f84da 0x23ac2048b0883f3 0xe3c39b42219442 0x4401088fd016a) (w 0x1f7429f81f8816b 0x2d60108011016a 0x29206dc56301b5 0x842fa800b10ce)) (q (w 0x2cfc2fe40a5816a 0x9b44078105046e 0x29439b88e30fea 0x24340e488f4814b) (w 0x57c1368731135e 0x44010853f014a 0x2e5c17a80d28043 0x1b62052c1b3053e))) (q (q (w 0x2d65ab82ed137e 0x2d2069c0210805 0x1fc00641f982da 0x1fd43da80b480ff) (w 0x1ccc06987e3044f 0x8ce01080110c7a 0x45414e82750e39 0x24d4032805f0226)) (q (w 0x8ca032c1b30d7a 0xe3c06987e30a42 0x1cdc290822681a7 0x34e00880d30fc6) (w 0x1a12089c9fb117d 0x1af405980430222 0x16e42df8b9712b2 0x11443b481131796)))))))) (q (q (q (q (q (q (q (w 0x128c0d98b6f1762 0x44620d8413082a 0x284c4f280cf0ce5 0x27ec088872f19a2) (w 0x14441f184150826 0x89e25185f70a16 0x8ce2848cf9177d 0x6cc119840b0221)) (q (w 0x5b425185f70e5e 0x4460698011044e 0x4a45d885b91259 0x1a3c0728450844f) (w 0x48c20389a30226 0x89c06487690292 0x6cc38d83870126 0xf04311848502d2))) (q (q (w 0x128c4fd8adf02c6 0x2d4c284816d0816 0x5b439740e58946 0x13841c4850b01ca) (w 0x128c00880210222 0x16fc2b940e581a6 0x1054251812908ae 0xe403986cc8223)) (q (w 0x16b40d588a90ed2 0x1a1c08882b11086 0xc272818f0d2e 0x106c28583e30e62) (w 0x128c28884150e52 0x44e2958c7a80e7 0x84069807301c9 0x27ec05a40738022)))) (q (q (q (w 0x128c00880730006 0x10e4088407381a6 0x1fa205ac40b1762 0x8ac14d8273064a) (w 0x33e427284e902b6 0x1142088c5090466 0xe41cf82ef068e 0x6ac2d687691152)) (q (w 0x27ec42182b10ac6 0x102c20980b50e52 0x12140888405082a 0x1cc2518adf0c46) (w 0x2d6069801101ca 0x1ce05a816d00e5 0x47c365859d17d1 0x4141798835172e))) (q (q (w 0x2d650989e51382 0x443ed872d0f4a 0x96403240e580e6 0x11fc46c838280cb) (w 0xbdc0aa85cf172e 0x2e9c486810502ba 0x394032c0650366 0x1f6c39681b316de)) (q (w 0x1e9406980110bee 0xdac4a140e580e6 0x9dc48684710356 0x17dc13585e90bd6) (w 0xbdc17e86a68247 0x162409c41298796 0x1bc409481ef04b2 0x4e65098a59020a))))) (q (q (q (q (w 0x1f743d280d30c7a 0x1cb400880e50a7e 0xdf40c5415b80e6 0x9e4243828b0246) (w 0x41400585eb04ee 0xac006418b870e 0xe1c577828f0526 0x4c2958448801b)) (q (w 0x1bac0608093029a 0x17dc5918a3f002a 0x4c1ea80a68057 0x1242d58327015a) (w 0xd0c500828f009e 0xac2f18445088e 0x34167836b152a 0x31c564400d870e))) (q (q (w 0x2b62fb846b15de 0xdac0158a951445 0x4bc00680ad059e 0x17dc00587bf00e2) (w 0x841c3872d0022 0x109c181812a801b 0x16642d580130126 0x280448b855e8057)) (q (w 0x2b62f385e30bee 0x1e424983470055 0x324075845308aa 0x1fc02383428057) (w 0x109c015828f064e 0x2b42d580130126 0x11c45b48437088e 0x1fe1b983870bee)))) (q (q (q (w 0x3ac056c0551085 0x33042d68a008257 0x304049814d057e 0x2a5405680150dd6) (w 0x4ac1c3800b06d6 0x34005807f059e 0x5ac38680210316 0x1cb408281650e92)) (q (w 0x394039815b02c6 0x5240488a9480ff 0x31c40c86550056 0x11c45b485e3086e) (w 0xae1b983870bee 0x2a5432a84f3065d 0x1fc015812b06d6 0x1c341c3818b001a))) (q (q (w 0x594082816b0e92 0x1cb42fb80210016 0x1cc072815b02c6 0xa742ea8064801b) (w 0x1cb40d980b5020a 0x27a015c7a50fb6 0x18e5e78063076a 0xcec349819903a5)) (q (w 0x18c12c87970bfe 0x124c46482f705fa 0x4bc08e8151019e 0x1fe0828b2f00e2) (w 0x1e405482471085 0x1e6213809301d6 0x5441eb83db0225 0x24c03f87bf00f2)))))) (q (q (q (q (q (w 0x58c3868749070e 0x41409c8cb51226 0xe24015853f0e5a 0x1e943ee800d09fa) (w 0x8431e80d300e6 0xae4500400d8022 0x1e6437b85ab0c3e 0x1c27b836d0292)) (q (w 0x714009402b811e 0x178c65f407396fa 0x20d4052807986c2 0x13dc01280fd09ee) (w 0x23e11d836e804b 0x2a540c88b05065d 0x27e1c3808f0526 0x2965ad888b0025))) (q (q (w 0x13dc2d583790b5d 0x2ae54a80aa8153 0x1ca056c12f06d5 0x18f43994073964e) (w 0x33e09e8752818f 0x19201ac7590069 0x1960d980b516de 0x1bc30f88a70df5)) (q (w 0x16c417a8655065e 0x17dc005872f0e52 0x199c2fd801109ee 0xbd45328b9680df) (w 0x15ba05ac56d0fda 0x27a069c26b0bca 0x1f02072c071025e 0x2d406980e500ca)))) (q (q (q (w 0x199c1c3806f020a 0xc27b85f70042 0x2d6006844f0022 0x2d4072c66706b9) (w 0x12c419640b5801a 0x17dc38d80c700de 0x1d2a037c66709ee 0x414067891300ca)) (q (w 0x13dc2fb802f00de 0x3401080110006 0x19600680e5016a 0x5ea037c0eb0b29) (w 0x13dc05488bb006e 0x24078802a806f 0x3241a588788013 0x3f41b583cb0536))) (q (q (w 0xbd41068009006e 0x246437d802b84ca 0xe1c33387310e52 0x246401587168153) (w 0xae1c386670fea 0x2cbc1e5821f13f1 0xe1c001810500fe 0x2b203fc711041a)) (q (w 0x1fc004803701fa 0x199c038802b1232 0xbd41324009870e 0x32d459787090796) (w 0x2a400487c3020a 0x17dc33380ab041a 0x19408c801109ee 0x1cc0058021001a))))) (q (q (q (q (w 0x26032800d09ee 0x16141a3899d0bd9 0x24f44748457086e 0xae25880c90516) (w 0x17fc1b0806915fd 0xa6c14c84710212 0xde001826b0bd6 0x14ac0d2802b0525)) (q (w 0x231401b402b83fa 0x99417a802b04d6 0x199c055832d0afe 0x24644ff875f0df6) (w 0x1ca438d87370962 0x4427b85f70e62 0x1602015c00b0232 0x1d3437e826505ea))) (q (q (w 0x88201bc20d0cce 0x10dc21c80fd14da 0x190c08e89fb19e2 0xdc06c84b112a6) (w 0x17dc0388919019e 0x14ac4ab403789ee 0x23a422b8585068e 0x1f2434187450962)) (q (w 0xac33380ab006e 0x46400884f70bee 0x2c010800d00ca 0x2600680e50012) (w 0x172411580270769 0x27fc0ea81d712d2 0x261c37d898f0962 0x228c39487330e36)))) (q (q (q (w 0x9c0988120804f 0x18f40be817f1146 0x58c008800d0042 0x1e445540278012) (w 0x13dc2fb872f1502 0x2c43186bf01b6 0x9c00885f70042 0x34004817d0cce)) (q (w 0x270c0128c2c8043 0x9c0be802101b6 0x2c006800902c6 0xe1c03740098022) (w 0x9d421d85d6801b 0x9e20482ac8043 0x2c5cd81790485 0x14c4368402b8cc2))) (q (q (w 0x17c066867905e6 0xbb463c811f0236 0x129c4f0403787fa 0xff415a803680cb) (w 0x5b40328c7905da 0x1be06d87ce806f 0xae32082f50055 0x8b4039c38f0309)) (q (w 0x46c1dd870b0056 0x17dc395810502da 0xae00487cd0022 0x22bc1ac81cb1239) (w 0x1664314891f0eea 0x1e620a8b8d0b92 0x73c42b83e111b9 0x1dd411b85a50c52))))))) (q (q (q (q (q (q (w 0x129c24b826d183a 0x734360823880ff 0x39c084891d0252 0x344295807900fe) (w 0x9b460e8955003a 0x105409384a70306 0x1fe06e888c80f3 0x14ac1bb85ad1151)) (q (w 0xd4c15888430ac6 0x30c3e740a98bee 0xda413a8835121a 0x1b443de86c90cf2) (w 0xff44f282ed13d2 0x4140b68cc500ca 0x1f5c39587a10fa2 0x2400887cd0056))) (q (q (w 0x3292055c02f0057 0x1904094811d05ee 0x1f4403880ad820a 0x2d61368c1d0f42) (w 0x2d43de802500dd 0x1cac49f802b0016 0x2ac3eb801104da 0x27c3a340258012)) (q (w 0x47408f80c902ca 0x34c1ae87bd00e2 0x32d4385866702fe 0xac27b85f7020a) (w 0x243958011004a 0x4619285c28013 0x298c3b783fd1741 0x9656f816d14b2)))) (q (q (q (w 0xae13a80b30539 0x16641b080fd169d 0x6cc2688a0d053e 0x414397406f8bee) (w 0x2ae1368c1c813f 0x2ce31782190c55 0x27a4159857d0569 0x1c4491816d07fa)) (q (w 0x3f437440b582da 0x10fc2fb815708d6 0x54c32d40c38012 0x19040ef82f5018a) (w 0x180436840c7820a 0x33e07e899b08e2 0xd841c288d10749 0x34e1a3875c81a3))) (q (q (w 0x1f603b807d0029 0x27441c480bb08cd 0x2ee005843f0bee 0x11c206cc9650e35) (w 0x324a06dc05900aa 0x4840a28a2501a2 0x10fc2fb844b023e 0x198454140dd8012)) (q (w 0x18e2078c73701cf 0x3c439b81138016 0x1dd42d281da81e3 0x2abc1a388cb18c2) (w 0xc00485f711ca 0x4fa08cc493082a 0x6e42a182f70f46 0xeac07e891d104a))))) (q (q (q (q (w 0x4641b0836308e2 0x129c24b84ab003e 0x112c2fb84cf024e 0x1cc40018009087e) (w 0x1cb43978415003a 0x30a00fc0f10e52 0x7e00f80c38cce 0x98c12f8a950b69)) (q (w 0x13407140f18016 0x38a02cc37f00b2 0x16423880db0092 0x23b4296810c81b7) (w 0x3c402c847101b6 0xa84004843f0bee 0x2e3421980328233 0x124071825304ce))) (q (q (w 0xdec2388055009e 0xa84004843f0bee 0xb44425889c8067 0x23b42968015033e) (w 0x2439681190066 0x7c39482a110c6 0x2c33382b680ab 0x7c15080550233)) (q (w 0x2dd450b401f8012 0x15d423a84e90282 0x153c0b18aad119a 0xe4026806d0e2e) (w 0xd84029837f071a 0x7420a87f50006 0x11ec2a040558fc6 0x3343d1860b000a)))) (q (q (q (w 0x337406280c7155a 0x1fd4004844b0a42 0x6ec00e826d082a 0x209448e81df018f) (w 0x105402a847101fa 0x2421f87e30fda 0x3c40738003003e 0x5e42a740558bee)) (q (w 0x1c3438881708253 0xc08280d50b6e 0x14c1bf804d0252 0x1d243a68170809b) (w 0xc029c9250b46 0x9ea026c0e7009a 0xbb408f8065019a 0xb8c0b68b4907fa))) (q (q (w 0x153a095c6030253 0x52a098c04f0092 0x43400980ed0182 0x1c340bc81310762) (w 0x24a4001812b01aa 0x154026847101fa 0x17dc004843f01e2 0x7c02a8053003e)) (q (w 0xb22026c0e70006 0x108c06683fd00ca 0x9b40828cdd02da 0x1f043e187c900a7) (w 0x7c02680558f7e 0x31a026c0e70006 0xc2ba890d05fa 0x17dc3f1826d0fda)))))) (q (q (q (q (q (w 0x3060268113003e 0x23340a28067019d 0x17dc0b6812907fa 0x180c20a8009087e) (w 0x19e1ef8003003e 0x12fc063c2511401 0x17dc23883ff07f2 0x24406340cf8016)) (q (w 0x12404e80a707e6 0x13e00583b7009e 0x172c557854303b9 0x2c41188b430096) (w 0x5e4067804f021a 0xbdc38681ab04ce 0x35448682e305ea 0x1f6c3a481050c82))) (q (q (w 0x112c2fb80670fba 0x9b41ef8003087e 0x7c0268009124a 0x13408980550182) (w 0x12e0618003003e 0x1ac2026c0ef0a59 0x17dc078805901b6 0x13e1508009087e)) (q (w 0xb8402aca951401 0x11c414a88f307f2 0x5408680f7033e 0x17dc026804f0066) (w 0x12c1508119087e 0x23bc23840338012 0x38c0d5881306c2 0x1c34133804d00fa)))) (q (q (q (w 0xcc3ed810501aa 0x46400f843f0bee 0xce004804b0542 0x1d1413580cb0591) (w 0x3240d082d10522 0x33741fe8065198a 0x1f0c150816d020a 0x1efc3e087c9009f)) (q (w 0x46420180030066 0x2400f804b0542 0x10fc35c810c803f 0x221421f8b230012) (w 0x7e00485f7003e 0x2b4c51b82bb0921 0xce2c283dd0a56 0x22d4020820d03c5))) (q (q (w 0x8d432d82f5152a 0x12e10d85c10b32 0x12c0198493024d 0x105429f843f0bee) (w 0xce0048a0b0e52 0x312c23183190a71 0x28dc1ed804b87ba 0x178430e801307ba)) (q (w 0x148c39b86030066 0xce004801f1416 0x247417a81ab0c21 0xde423880fd104a) (w 0x2421f85f70b56 0x164016803280b3 0xce00f80030a7e 0xcd2033c4b31411))))) (q (q (q (q (w 0x232c21081e30192 0x19c239860f0026 0x84c16b84090822 0x5e432d85990b5a) (w 0xbdc486870d05ea 0x112c06a864105fa 0x9b43ee853f0012 0x17dc00589250e92)) (q (w 0x148c3f18a0b0f7e 0x19e00f80590012 0x19c2f0861d0095 0x16449287491252) (w 0xc019872d0fc6 0xce004801f0a46 0x131449383cf0a35 0x209417a86670b26))) (q (q (w 0x10fc37285f7193a 0xcc50f80fd003e 0x1272019c00b0012 0x12ac244404b8542) (w 0x18f439984150e36 0x7c50580330e52 0x24396804b0012 0x10ac1fb40598066)) (q (w 0x51437386d10d3a 0xbb41fe810500ca 0x2421f85f702da 0x5e40914067882a) (w 0xd843c48753051e 0x285c38b8b751462 0x331423a80610192 0x14440a2811b0682)))) (q (q (q (w 0x41403382ed155a 0x14fc21f85f702da 0x180c29180330542 0x1054004801f1416) (w 0xdf41a740678016 0x66c14782dd0382 0xe1c07a8929107a 0x2c150843f05a2)) (q (w 0xc442d58054813b 0xe1c07a809d0336 0xa8400f800905a2 0xbf449c40558066) (w 0x27fc065885700ea 0x47c6628b730ebe 0x12ac254811b07fa 0x1d140b6810505da))) (q (q (w 0x282c30180670f92 0x154004801f0a46 0x29e13584f880cf 0x324065869f1546) (w 0x594082811b0dce 0x14fc03387bf0e92 0xa8402c80031416 0x154004801f0066)) (q (w 0x327437284bc80ab 0x2c21f85f7163a 0x19e0e08b9e80b3 0x7c019805900a9) (w 0x21b4432401f8012 0x116428684c110be 0x266c48e40338016 0x2234537852680ab))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c3ed86170bee 0x2c608980e680b3 0x1f244468a6f11bd 0x16405887370fda) (w 0x7c004843f0bee 0x180c03f872e80b3 0x1fc01b801e80ff 0x1fe00f80030c06)) (q (w 0x9b4055893f0159 0x1f7439680710157 0x16403f80ad8f7e 0x168a02cc003003e) (w 0x2ec2338033012a 0x2421f85f700b2 0x1e5439b4059803e 0x7c0048a0b0a46))) (q (q (w 0x148c3f1407f80b2 0x1fe004805900fe 0x17dc301844b00f1 0xdc00f80091416) (w 0x7c0048a0b0c06 0x1e401b872880f3 0x282c301807f0006 0x2b402c801f0012)) (q (w 0xc02c8a0b00fe 0x1e5202cc01f0012 0x7c31e8733074e 0xc3a03cc00b00b2) (w 0x17dc03c807f9646 0x1e602c8009087e 0x1be42b82f700dd 0xd1c0488a8d152a)))) (q (q (q (w 0x3d40bc875d02a2 0x124c255871b070e 0x194556851108ea 0x246437d87310012) (w 0x7c20a8963055a 0x2a541b1806e812b 0x5441a3809111ca 0x124c24b84a70eba)) (q (w 0x10544b182ad0222 0x3d41c38163003e 0x246437d87310012 0x25440b8095003e) (w 0xd1c546801a80df 0x124c255871b0eba 0x194556851108ea 0x2b6a00dc4150e62))) (q (q (w 0x82c23889430386 0x244472894106c2 0x1d740a883470a56 0x17dc0888493029a) (w 0x58c20a8003087e 0xe1c005800901ea 0x6c39789190df6 0x24001801f00de)) (q (w 0x24037801b102e 0x6e02c800300f2 0x37447589a70d89 0x2f544f280d10202) (w 0x112c2fb864b13d2 0x7c0388009087e 0x164001801b02da 0x7342d480108037))))) (q (q (q (q (w 0xac41a82fd05ee 0x1bbc17983690dda 0x331435483ab0d8e 0x270c1fe82ed023e) (w 0x18f44f28065020a 0x5b400f87290f86 0xc03c801b0e52 0x10fc2fb807e8023)) (q (w 0x16400480110037 0x133c01580e88023 0x24a406940658366 0x1be1b0837911d6) (w 0x74c0d5893115a5 0x48c1b582930322 0x1943ed806f08e2 0x10fc2258105023a))) (q (q (w 0x4cc39680710f4a 0x1c340bc80f5070e 0x1efc2fb801f1232 0x4400480590036) (w 0x243c3a440658016 0x1cb4038806500df 0x7c004801b0f7e 0x432008c01100b2)) (q (w 0x21340098689017e 0xbd4333858d0f1a 0x2c7400b85f7104a 0x4450f80fd087e) (w 0x22ac397401b8012 0xd1c37288eb0cce 0x1a2449784b90026 0x7c00d886108ba)))) (q (q (q (w 0x32741b0843f163a 0x2c00485f70022 0x16600588868037 0x9b4485842d0e89) (w 0x1b9441a87c080cb 0x194430845d164a 0x7c00d87290f92 0x3f421f8b1d002e)) (q (w 0x17dc64e8361143e 0x2c004801100b2 0x2c33080968023 0x1f8c2908aac8037) (w 0x13dc27080090036 0x2b4c397401f8022 0xb2c0ed82bb0c3e 0x1dd42d2814f03ce))) (q (q (w 0x206c04d80c905ae 0x3c03b898b00b6 0x99c24984150006 0x3134004400f8016) (w 0x16600884fd09f6 0x76c007837d0e5d 0x1dd42d281310596 0x24c02c80c908da)) (q (w 0x124c37d871b04ce 0x4440b1816f02d2 0x17dc3968415155a 0x13dc2708009087e) (w 0x4427e84fb0026 0x3e001801f0702 0x3c02cc6250021 0x1f74064820480b7)))))) (q (q (q (q (q (w 0x9b44f682fd05c6 0x1d244948c4d020a 0x3c136890b00b6 0x13f427d84f70012) (w 0x43a007c01f0022 0x48408f80cd0206 0x12c38d401f82da 0x442708aad02d2)) (q (w 0x12e02c8009001e 0x38c0d580a71219 0x1f413389c30192 0x35438682a1009a) (w 0x13dc004800f0e5a 0x782026c04b0022 0x21543a4864f070e 0x1c34026816302ca))) (q (q (w 0x12c39682a101aa 0x2c00884f7001e 0x14242498ca2801f 0x13f4004843f082a) (w 0x12e00884e109f6 0x13607a83870841 0x4427b804b0e59 0x35c2b2874880b3)) (q (w 0x4c0048a290192 0x3c02c84fd09f6 0x16e00884f70096 0x313403880c912a1) (w 0x16c0b2874909a6 0x13f427d80130012 0x13dc025800f00b2 0x15a402c405b8022)))) (q (q (q (w 0x134386400f801e 0x58c0b2816b0e92 0x12c02c805b001e 0x13ec00984f70012) (w 0x1ca2007c01109fa 0x362025c73713a2 0x1d0438284d30192 0x13f427d80130096)) (q (w 0x2400787290022 0xe7402480148097 0x137424040499576 0x116c07a88ed10be) (w 0x27441a886890eb6 0x17dc0258729105e 0x4c27b8009087e 0x3c00884fd09f6))) (q (q (w 0x138444f404b8016 0x1740238240809b 0x1d1400f81790126 0x6c3e4869507fa) (w 0x4c47f82ed04ce 0x1f0c3ce84fd09f6 0x12c2878405001e 0x13400884e10012)) (q (w 0x1f2200fc0090022 0x1e7400f80370036 0x24025800f0f86 0x6e0048011009a) (w 0x12ac3e0809d0e89 0xb543e4804f0a16 0x13f427d801309c2 0x24025816d0036))))) (q (q (q (q (w 0x7e007879d0022 0x12644cd840b0da1 0x3243a2811b134e 0x143c2498c4d0eba) (w 0x4c1e084e10a16 0x7c62587c30f3a 0x3c025816d0036 0x4427e800909f6)) (q (w 0x137442f8048803f 0x1a2422d875b01ea 0x7c41789d106a2 0x17dc025816d0036) (w 0x4c27b8009087e 0x2c00884fd09f6 0x1cb426981888037 0x2400787bf0e82))) (q (q (w 0x6c27e84fb0026 0x1f62007c01109ee 0x2643954011954a 0x7e00787388037) (w 0xc042cc8baf1779 0x7da023c4eb1392 0x26142c540498556 0xa1460482868097)) (q (w 0x147c2c78388809b 0x302c3e0404f9066 0x16e12289c880b3 0x231c07c87410a31) (w 0x1de1ee853680cb 0x10fc3568ad900c9 0x120a032c5f30032 0x146c0d48339041e)))) (q (q (q (w 0x64331838b09ee 0x1fe186801480f3 0x10fc50f83d108b9 0x1962049c4b10faa) (w 0x124c56380650cd6 0x23f400c805a812b 0xa9c2a4405b812a 0x2c1c12c89828133)) (q (w 0xf7c04c809b862e 0x1cbc001858f0026 0x161421887310032 0x1c6c33582eb0c76) (w 0x1cac24a84a1094a 0x2542f9849300b6 0x25658d872c80b7 0x201c39b405b80b6))) (q (q (w 0x124c12684e11636 0xc7a04ec05b0016 0x128c3e740a7854e 0x1f4404d40ad8fda) (w 0xbe425184a7064a 0x13204dc31705fe 0x26c3eb87f501be 0xbfc09284e309ce)) (q (w 0x4cc001826d062e 0x13600c80ad0452 0xcfa04dc86f0e55 0x26c02680b1854e) (w 0x2ee12b85c6809b 0x16c04e804d0129 0x2b1c32c8064809b 0x13e005804e80b7))))))) (q (q (q (q (q (q (w 0x5e413082f5120d 0x1f4c00582eb0e32 0x2540d987ee812b 0x1bfc02780110f96) (w 0x124c02d80190926 0x17cc04c86231082 0x6a008c6231082 0x4439c874f00ca)) (q (w 0x13ec20c40118926 0x1f2a00dc24d158e 0x1d041ad838918a2 0x2c563824d09c2) (w 0xef202dc493009f 0x2b204ac36306ca 0x16e00c805b18ca 0x2c204ec6650a91))) (q (q (w 0x6c39c405b80b6 0x124c008805b0136 0x1f6a008c00b009a 0x6e396801918ca) (w 0x134008833d0132 0x35c66e40118be6 0x1ac3e3404d8ea2 0x1cd43f0802900b7)) (q (w 0x210404b409b8022 0x188c008809b0ffe 0x23f439a409b8016 0x443f0809b0faa) (w 0x2b658d87348137 0x184060cc850235 0x5b43d88105023e 0x1fc427483ab0fc2)))) (q (q (q (w 0x5b428787e10f62 0x1f1a030c7e1082a 0x125c25380610172 0x1ff425187d50e6a) (w 0x4600887e10136 0x18608280c10755 0x26e27884f50acd 0x1d4205cc0ad0ffd)) (q (w 0xbc3fe84930126 0xd8c03040938022 0x1860b586e7071a 0x13dc3338b1f0125) (w 0x24e00884930172 0x24c2f9866f0131 0x2c6c3aa40c18022 0x31e12584b10187))) (q (q (w 0x1940638c050e55 0x124c017808d00f2 0x257a032c0110126 0x1c62063c7d9048a) (w 0x1fbc3fc87cb00c2 0x186001849b1636 0x184397896f0e71 0xf044518ac7018e)) (q (w 0x4c20281a9079e 0x2d64292896109c2 0x1940be8ad70062 0x64337802f011a) (w 0x304249809300f2 0x13439a40118022 0x23343e340318fc2 0x1862cc89c8809b))))) (q (q (q (q (w 0x1442032c8fd0fa9 0xd44436855d0612 0xcc260850d0e86 0x10fc008804d139e) (w 0xc4032816d0016 0x2b43ff87350fc2 0xb1416586a68063 0x440b6804c8067)) (q (w 0xa4026c7e10e6a 0x19600882228053 0x1ca03cc0df112d 0x1943ff80790582) (w 0x1f8400881610ffa 0x18fc3ff40658faa 0x1e639a87e10022 0x1be2039c2eb00e5))) (q (q (w 0x10e449f862b08de 0x114c22b85d50b9a 0xe04046c16d01be 0x1e403987fd009a) (w 0xa43ea80650ea2 0xc43f087350022 0xb3441887348053 0x1d44014802f0ffa)) (q (w 0x13606b81168063 0x2b43ff84f70859 0x28b2032c0310052 0x5ea039c71518ce) (w 0x2eec0508397000e 0xfd45e3842905d2 0x47402e80af129e 0x270c0b587150122)))) (q (q (q (w 0xc141838263020a 0x199c43482c1047a 0x37c05c85f709ee 0x1cd400880650faa) (w 0xc40be802f0ffa 0x132003c00b0052 0x16ec07e875102ca 0x1ffc27b8667143e)) (q (w 0x1cd43e38071015a 0x60447040318052 0xb141c883350202 0x1cd2032c0df10d2) (w 0xc43ea87c708fa 0x2c1054007800e 0x1e600588ce8063 0xb5a049c00b0411))) (q (q (w 0x2c1a140a18016 0x2be0058860815b 0x93205cc00b047d 0x2c28b40c18016) (w 0x32e0058854818f 0x25a067c00b0735 0x2c14140978016 0x34e005857e81a3)) (q (w 0x1ff2005c00b026d 0x356014802f02c2 0x5f44a2866706ad 0x5c3ea80d50ea2) (w 0x132014c0290e6a 0xa4003404d820a 0xa60708896800f 0xc5a06ac25b03a9)))))) (q (q (q (q (q (w 0x10545a9851102ba 0x42c084867881b3 0x3760b688cc81b7 0x272045c1b30115) (w 0xa438d409d854e 0xa60c285510582 0x1092070c0b1000d 0x640db40e38cba)) (q (w 0x3a606e873901cf 0x4c56384d30729 0x17cc55d8afd1896 0x3b600c8203087e) (w 0x3f400c888d0e5d 0x3a606e80e901da 0x1ce2078c0dd01cd 0x1cac00c80f10052))) (q (q (w 0x1cba014c0dd01d2 0xa439b801901b2 0x38406e80e90e56 0x162014c0070022) (w 0x16601480070032 0x17cc04e80290f96 0x38c1e9409d800e 0x6402c87cb0406)) (q (w 0x1660148729000e 0x3663948b1b0f95 0x3f400c888d0f81 0x1ef206ec0d901da) (w 0x1643e480dd011a 0x440148729013a 0x2c6c3f24029800e 0x26c262801280b3)))) (q (q (q (w 0x134061408d89ea 0x132433783af02c6 0x1c4003808d0182 0x1c0148059037a) (w 0xb34416404d81c2 0x1324263871b0f16 0x6f4396808d0182 0x44026872d0e72)) (q (w 0x1f32026c0070052 0x1f743ed87e50116 0x13401780190f4a 0x236003802901c2) (w 0x1f9c3f780650f9d 0x1e2c00c8c650006 0x3840148011011a 0x382008c04d000e))) (q (q (w 0x4439c800701ce 0x6c070401181b2 0x29200dc0070052 0x198c0ab88590626) (w 0x6c00c820309ee 0x1f3a008c0070022 0x3f4442401b91fa 0xa6092888d09c2)) (q (w 0x25ac40080190919 0x1360708011000e 0x24a423684d91915 0x1c141aa890b0eaa) (w 0x804014895d009e 0x9b41c085f30032 0x6a014c4ff0c46 0x1c0148c650032))))) (q (q (q (q (w 0x6e02680e10022 0x138c52d89a30641 0x6c152872e8053 0x6e07080070032) (w 0x1f6a026c01700b1 0x1f32027c01913e6 0x1f74045406593e6 0x17cc4f9408b8006)) (q (w 0x1f92045c08b011b 0x13c032808b011a 0x1cb2026c5f3009a 0x1c00d804d011a) (w 0x2b200dc01101c2 0xb7c00d404d888e 0x282003c0070022 0x1da008c6570b5a))) (q (q (w 0x98c018401b8a56 0x1961318a94809f 0xf540a8830b0021 0x22ec3338b01085e) (w 0x14dc13185968023 0x105456e407783da 0x318c1b880128117 0x23603587c08027)) (q (w 0x1d5204ec197115d 0x5cc07f40a190fe 0x2b6001802c814b 0xc05240c180b2) (w 0x1a9c0f18054814b 0x4d428840558006 0x17e402340c38276 0x1ce4397852b07ba)))) (q (q (q (w 0x1b7a023c0c10e5a 0xc26a89750dce 0x1d54066880f0fb2 0x306136828501ae) (w 0x125c04a81070975 0x86c2d385871986 0xc54b80c11002 0xa14066801d082a)) (q (w 0x2d8c5c6409584da 0x30f404a40c1846a 0x2560608415115e 0x30404a83b30189) (w 0xc43f8415003a 0x324204ac3810c06 0x8c0668a97042e 0xc13688af050a))) (q (q (w 0x3161088c208047 0x256023809500b1 0x1a4c00e826d1689 0xa44b740d98d4e) (w 0x36406181f68053 0x1a9c349801d013a 0x1cc41e684150f46 0xf34355813f0052)) (q (w 0x10542cd80c10f46 0x254398872d0e72 0x1912014c003008e 0x1b2a023c5a109ce) (w 0x51204ac25d0d66 0x12da04ecaa709c2 0x37c06b847507ce 0x28a455688cd17aa)))))))) (q (q (q (q (q (w 0x5b446f80710006 0xe043018003016a 0x2caa02cc0590052 0x1a2a05ac2550646) (w 0x208443a8b3301b6 0x306275830107e2 0x1ce43988003003a 0x3c02c80290e5a)) (q (w 0x2c6c400401d800e 0x1fd2014c01d005e 0x33462c4059805e 0x117c4e18641121a) (w 0x30e001826d0dce 0x1dd419a82cb00a9 0x2e0c1a3804480ab 0x324066811508c6))) (q (q (w 0xbf417b84c900aa 0x1904486875505c6 0x5941368b1b020a 0xb8a022c0030186) (w 0x2c6c3ec82a9020a 0x7401480450006 0x1c400180aa808b 0x1fe2022c029008a)) (q (w 0x11602280559636 0x2002055c02f0fad 0x2d843aa40c3805e 0x32406f80d70fb2) (w 0xb8c17e8204819b 0x2cdc06681050c82 0xa6022801d0052 0x123a06cc0490e4d)))) (q (q (q (w 0x11400e80c30006 0x56432040c38052 0x2cdc0668a29023a 0x7401480710186) (w 0x1c0078055008a 0x11612f804e8053 0x472027c62d0509 0x1cda02ac121100a)) (q (w 0x12bc0f140c3805e 0x22d402084ef0212 0x21418088070536 0x1ce430688cb04da) (w 0x1cc40038003001e 0x106014801d0186 0x21601480c30039 0x33620e88cb1201))) (q (q (w 0x2144b7860d1662 0x1ce42cd87310006 0x1040148007001e 0x11b45028b228083) (w 0x1ce444d871b08ba 0x12d42fc8007001e 0x27dc061843f0dca 0x1cbc21f86e5096a)) (q (w 0x3740af872a81bb 0x1040428731003a 0x3344b7401d8052 0x1ce4306859b1662) (w 0xa43988003001e 0x760428007003a 0xa60bb84170139 0x2002020c00f0fdd))))) (q (q (q (q (w 0x1b40144085801e 0x1b600787e48053 0x1ee204ec00f0ff1 0x1c8c02740cd801e) (w 0x2c3c367404f8596 0x37651889b714b6 0x3863ba8215046d 0x38e13782c30509)) (q (w 0x4fc3558a5b18f9 0x35c0b9803f01c6 0x2b8401d8120807f 0x115c21e403b81ae) (w 0x2ae05587cc81cf 0x1f6205dc41b0175 0x1f92074c75516ba 0x3b6042800f005e))) (q (q (w 0x3c6090845f00e9 0x2c6c003802d01d9 0x3e647e87d8805b 0x1d2a016c0030059) (w 0x37c06b87cf16ba 0x2c6c04240ff8192 0x39a083c0070207 0xfa429487f70a06)) (q (w 0xbcc00288751666 0xa5c0fb80d90cfe 0x4743ed81730202 0x72c0e4802f0242) (w 0x1c4c1cc8643050a 0x10407f8237032a 0xc003826d0fce 0xbc43f87be800b)))) (q (q (q (w 0x1c06cc00f0f96 0x112c40540e7803a 0x210a07fc007001e 0xf0c2fe899b05a6) (w 0x3fc3ec880f11c2 0x24fc04e800301da 0x2c6c1368007001e 0x16016800501ce)) (q (w 0x32406f80d701d1 0x140c98b1b046e 0x41c003800f005a 0x31401f8048800b) (w 0x14742cd83cd0046 0x167c05d402384da 0x40422f80750d4e 0x38c07081210652))) (q (q (w 0x35c57181730076 0xc74074402d8006 0x112c0078023005a 0x252016c0070006) (w 0x279c4d789770836 0x7cc0fa85770af2 0x74002802d0752 0x106c28280f0805b)) (q (w 0x279c010867101be 0x15ec2bc8a1b0fa2 0x1413680030046 0x3c07c802d003a) (w 0x146328007005a 0xb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,1139478881955651609),(3,983093),(4,17114497145),(5,1148544913673625640),(6,101165606944820),(7,2089081),(8,347126400281827390644599992276244770226320),(9,76472417322445533625852039),(10,9798992004),(11,15101239497),(12,2040039),(13,129757875568680),(14,598069),(15,8456708120),(16,67076786659347),(18,4612163453319907713049),(19,562993389029924905),(20,9076743893518060298257),(21,2550308883),(23,2072801),(24,12483674284),(25,14610384314609596538926),(26,574468258676400430279296196660),(27,37782843009586239430271001),(30,76170849986356776333115432),(32,126452293902438),(34,12483698728),(35,69827176439887),(37,626464157735029013050683015241),(38,14161068164),(39,68723033874452),(40,42540468503563585849271541239979344028),(41,37782843036624880497238041),(42,572025873830674440),(43,1117009819066105908),(44,15100510315),(45,9150485850312453922841),(48,16040058977),(49,1393940869919341135298852337062524274625101828),(50,140200551784488),(51,9076843046387410067496),(53,69825498521625),(54,123153759019104),(55,1008892084880613384),(57,9150485859658302169108),(58,178283314408939000453610389508),(59,623991905836216463848069201960),(60,140204578291884),(61,110510113611816),(62,80274080735272),(63,1108009218089304196),(64,110510717607976),(65,110510650499112),(66,138546921832569),(67,1040448075577327656),(68,88512363937812),(69,563003284634443801),(70,8486403063657702105113),(71,801735851965055028),(73,12685000756),(75,140754603188437),(76,140754200477736),(77,123710025203925),(78,8456708203),(79,15435874327),(80,1144000073768861721),(81,69825901232175),(82,38387305919397400697577492),(83,16712122408),(84,1148544912331448361),(85,116556554829908),(86,459420491862835225),(87,959376132037197876),(88,2039848),(89,68727664771117),(90,572024226039799816),(92,9445872497403912192160),(94,136901613223976),(95,140202833256595),(96,38387305919397403180736516),(97,15100510232),(99,9408960977265528930449),(101,9445881484810078265396),(102,8456708163),(103,8560248631284561641524),(104,9445746380121402744872),(105,9445881507351677247540),(106,22542538645512),(108,1139520665008275481),(109,218257487486980),(110,1002769819127077420071471284253),(114,140202833682592),(117,86321663098932),(118,69277555040352),(119,117107988783156),(121,77078171598917448884289656),(122,117108525670452),(123,117107988668468),(129,1134975283938893849),(140,77077507516133543851262004),(146,69825901346857),(150,981897982155620454),(151,81915294171144),(161,53332622835741),(163,2535556244215213141133808969842732),(175,4612163456068686880809),(179,123155772473377),(195,26643054691),(198,123709353599028),(206,1139538264241578024),(208,11073388584),(209,127007888285736),(210,11611185204),(211,135254829850774),(212,123709689569481),(215,56631425884201),(218,463893304023654407),(219,1035897736840683544),(223,96218475716648),(224,127004801294376),(226,140203236384969),(227,1117020816129196073),(232,2535563671553217339956758638018564),(236,53331213230105),(242,6789194543930004275240),(244,8560118003803140194344),(245,71335183493280218613456948),(246,8560118009300698333224),(252,3911146639523953582105),(253,563017028798586888),(255,436899746289000473),(259,68725181620297),(265,33249371109465787843543056),(274,8744801627218558124072),(276,1135023664799686749),(278,16980090932),(279,2576175537620391169643820341477422),(292,16711950388),(303,11879702568),(307,11879456808),(308,22542538711057),(312,210471569778508172905779724294),(315,12550823988),(316,12013690932),(320,4686036005156035575874),(324,46733271146501),(326,846777896962129972),(328,828760198978109492),(329,846774597487591476),(330,846777896022474804),(336,12415565864),(337,16711622708),(342,68724845813801),(343,37782916774036839080493084),(344,15973802185),(350,16846143623),(355,53328260309012),(359,1237125),(360,959367886706810932),(364,8523669557),(365,103916399468596),(367,17114800329),(371,6383294111765480226956),(376,846779546632224820),(381,172881056492390894614820572913055528173572),(390,135255031505031),(391,117111478337588),(394,6789194542828612812839),(397,9445881514501053292705),(398,10000015385),(408,6936804524212691042329),(410,40133852299271),(411,17114800168),(418,68010121093121211617968230),(420,16712015912),(422,6051239174648034033689),(436,1468216364308684806),(449,33551491928950896100589612),(451,12684861492),(474,37782953514402599168942084),(481,3911146639523953483801),(484,572025877454987272),(485,3910988990995329368068),(486,8523726907),(494,15638257704),(498,101708315557912),(502,6509764616),(503,15638011944),(509,128108608430120),(512,1044959371517657128),(513,140204712968244),(519,69827377766485),(527,207989644406670970417735417864),(529,238718269719232517),(544,123709756711113),(545,120960574447668),(560,16710942744),(562,17114800180),(581,360328106927792153),(591,70427788251386837885681716),(602,1013431426489106456),(609,103914385612825),(613,9408875429215319212232),(614,139653480521874),(619,8523726873),(623,8560194574892410216488),(649,8265046659812888485927),(650,1108002619811504263),(665,1139527816062410804),(677,14647012054643396198404),(683,4612176957519572533273),(692,40134926139417),(705,68725584339004),(715,138554371571884),(722,68723436593172),(738,486432743375577096),(760,262474421562939456145378672646),(767,262463237744544753136515039236),(769,13422649441),(777,168797668190788820784223236571619326476292),(784,139649050722388),(811,1153061708313116862),(820,138554371571901),(827,1769950938648330244),(828,1787965337157812228),(831,1823994134176776196),(833,900805693085909013),(838,497711744852354371291277631508),(852,14499618272979467206722),(853,1819512527466643500),(865,9371900821838244265992),(868,3252551),(872,14610298737421724516418),(877,140204712968417),(882,127008694223055),(883,40134322102279),(886,4160954387),(898,14295834772),(921,69277554475032),(928,14765695177),(940,1022420481855488052),(942,990909029164490804),(946,1139547611433074740),(948,22542538678277),(964,103912170749980),(965,138555176222816),(969,74356685975699951037186073),(977,7382630445),(982,119688268305299409180672066),(985,139653480562889),(987,53331213451272),(989,382843355748802580),(1007,959370085729984564),(1027,8523849822),(1032,1139548161390116916),(1034,8523849825),(1035,85768416796696),(1039,8254898198),(1046,69827377725500),(1053,141303955308668),(1055,1153058410315186228),(1056,141295700902008),(1061,1135030266232430748),(1064,1148541613527711879),(1070,959370087072161844),(1087,8523620377),(1088,130300517498972),(1089,1112492474402897972),(1090,135254830129302),(1095,14295400581),(1097,1044959372659728548),(1099,414377898989232148),(1104,74659729605326637284753460),(1106,1044959371853865012),(1112,98531217785704222159863814),(1119,32039854985043498058162180),(1126,53332488560672),(1132,563017029335531597),(1135,436889300727308313),(1142,959348643239198744),(1144,8338666980381593083924),(1145,1130504672546816052),(1148,1139527816867717172),(1149,16712007864),(1156,8523137049),(1158,3355754521),(1159,1946361864),(1161,46731190542358),(1173,8523669598),(1182,562996688168656916),(1183,238718270792998917),(1187,12027736547206319644740),(1188,135255031505094),(1194,3355779079),(1196,60480052314153),(1198,1144051210187161672),(1206,9076843046387410083975),(1207,69827377815646),(1209,9150598491986426708088),(1216,140202833756310),(1220,1134986279256465449),(1227,69827377872958),(1229,1787965337627713540),(1235,184665178854596613),(1238,8523595801),(1242,69825900912665),(1249,2147688468),(1256,139102516781257),(1268,328785314934104086),(1270,4161159193),(1272,563003285440167968),(1300,328785314934104084),(1304,436891499951816733),(1306,9076797998842304970887),(1309,6375923735),(1319,16711753912),(1322,1044962121103253640),(1323,1108007568217923730),(1354,17114325164),(1356,56631426162767),(1359,17114554566),(1366,53332622778400),(1370,135805256892580),(1377,16980582584),(1390,563003285104205849),(1403,382819713698390024),(1421,8523259929),(1422,140202833756295),(1426,8302030245798761529416),(1431,382828509992763397),(1432,69827377815614),(1435,8523849831),(1445,184665178586120209),(1459,54432000286740),(1461,20771337580030681127413450389388836868),(1465,53332488167441),(1468,37480759097117672680816706),(1470,127008694296777),(1471,1022438075987951764),(1473,252559716987521837668862312452),(1474,2150158270771006118241827769663529),(1477,1116978477548609557),(1483,60480052076566),(1491,56629009915929),(1492,1144000075715485717),(1493,1008892084881104917),(1494,69825498677321),(1499,382835107062530056),(1500,69825498677328),(1511,328789163828871193),(1521,7248404528),(1529,8264843975289668870229),(1537,2535563671855448907461402672087084),(1541,8523669601),(1564,127007888842916),(1595,69825900912662),(1614,135254830129350),(1620,1108009217485824201),(1625,8523825199),(1629,8523137046),(1634,17593863946245),(1639,68010121093121211618623560),(1646,6509764628),(1662,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f72011c02f0f7d 0x2c6c076402d80b2 0x1f62002c005000e 0x3c3e587e5002e) (w 0x1c00281028077 0xfe00787ca800b 0x1f62024c00f0ea9 0xc02940598012)) (q (w 0x140038815013a 0x7401d4053815a 0x20c52a4095800e 0x2df40b581a90e32) (w 0x112c06f80090236 0x14c0368105012a 0x1c00e803f07f6 0x1d421d80b68107))) (q (q (w 0x6ec0aa842302d6 0x27b406f89c3176e 0x9b40828095121a 0x1c0668053003a) (w 0x1c58d80830082 0x9c41b3854480a7 0x12b445f83830ba6 0xa243dd8583050a)) (q (w 0x1d62d2804f112e 0x17c0e7814703a1 0x13c019899b0d86 0x33402080750b4a) (w 0x37c143893f013a 0x1400b80090fb2 0x14c58d801d007e 0x51c5b34033800e)))) (q (q (q (w 0x170202fc255035e 0x126c60183831532 0x9fc22988d90aae 0xcc2e785d30baa) (w 0x274020807500be 0x37c2d2804f019a 0xfc00b80090fb2 0x140298b1b003a)) (q (w 0x14fc0af4033800e 0x5c00487d90066 0xfc04e8053000a 0xce003801d1636) (w 0x1c066809d006d 0x14003803300da 0x1cba002cb1b00a6 0x1b943d9403385b2))) (q (q (w 0x6a452a8081088e 0x1c00783fb16fa 0xcc002801d0e52 0x14003800f0e72) (w 0xde03082b08067 0x1cb4027c01d0e52 0x1c00787390066 0x24ac3974053800a)) (q (w 0xcc39684eb00a6 0x14003800f0e72 0x13342238ca88067 0x2562029c5f90f66) (w 0x14c0db405f9476 0x74394800f0e72 0x1439680070066 0x1c0078739009e))))) (q (q (q (q (w 0x3c39c81b7000a 0x160198007000a 0x135a003c17501b9 0x21439b801d8b36) (w 0x21744b680148067 0x10041ec866900ee 0x14ac1ee801b0346 0x1415081a10bf2)) (q (w 0x6c01987ec8037 0x63448787528067 0x492027c87f0fc6 0x17e2cd8c7700be) (w 0x1d043d980f51095 0x18600280170e0a 0x1843e48071009d 0x21439b805f0fda))) (q (q (w 0xce0028033001e 0xfbc1ba807b0741 0x13e0028355061e 0x1e8c35580070425) (w 0x10542cd80a3079a 0x1cbc1ee8066800f 0x220c476871b000e 0x1cb414a85330eb2)) (q (w 0x684061822d0542 0x3c39c87310006 0x14019804f0e52 0x1c06c8032800f) (w 0x2940504067809e 0xa8429982950192 0x3c0d08603045a 0xc203ac005009e)))) (q (q (q (w 0x743ed407784be 0x7044b681e88107 0x3dc00a808307ba 0x1f7c3ac8883052a) (w 0x140d0822d0542 0x19c0198075005e 0x28d40f24075800e 0x99c03e84e101fa)) (q (w 0x1c6400a8aad0236 0xa406480f702e6 0x14cc44182950092 0x3b411682a10fbe) (w 0x684019806700ea 0x14007843f000e 0xa6605872e800f 0x1c1439680ef099a))) (q (q (w 0x3c39c8729002e 0xc743824067800a 0x1d443f803e80eb 0x1c340b38b4a80eb) (w 0xc3c06480f50026 0x5c38289d106aa 0x19c03a8023000a 0x302009c0070066)) (q (w 0xc1a387b700d2 0x13ac0a140678e62 0x105403388f90e36 0xcc002800f0e72) (w 0x1cb2033c0070026 0x184a033c0670186 0x2ab4466804307ce 0x269c5188a2913d2)))))) (q (q (q (q (q (w 0xd1c47c804902e6 0x180c43f88df0f6e 0xe0400180710066 0x14003801300ce) (w 0x1bb42de841e80eb 0x41418084d7023a 0x4cc47c83470916 0x1f600280710896)) (q (w 0xcc03e802f00dd 0x1c009806700e2 0x1e03a80ed00ea 0xdd42b585150741) (w 0x142f98355061e 0x1e2407a849e8027 0x23ec3c981730ea6 0x1e2c39b843f0546))) (q (q (w 0x17cc05380130f92 0xce00280070ffa 0x16a033c0f7111d 0x1cd401787e100ae) (w 0x16e00280070066 0x16c42080970ffd 0x2b0a003c033000e 0x1401980070546)) (q (w 0x8b44418764800f 0x2cdc3974033800a 0x1c311801b00b7 0x1d63ac853680df) (w 0xfbc22081a9019d 0x1a03ec00506aa 0x295c4424085902a 0x1b9425a809b0886)))) (q (q (q (w 0x1cbc2fc80850e5a 0x1bc002843f00be 0x17c00f873480bf 0xa04023822e80bf) (w 0x13c30687c30f7e 0x166c4b782f905fe 0x11e00180071662 0x188c027801b0f81)) (q (w 0xa42023c047000e 0x5b44e180c90542 0xfbc44985e9000a 0x684023803f00da) (w 0xa841684047800a 0x2cdc00d87da809f 0x17c003862310fe 0x13e002804e80df))) (q (q (w 0x1b420a8add0092 0x17c0d0804700de 0x165a023c005000e 0x3d40478b7f09a6) (w 0x142f480070c46 0x19e002806680df 0xfc00d8b370f81 0x1f603e80070c46)) (q (w 0x1d2a042cb37000d 0x23e00386230036 0x331437686e71705 0xc040b289091966) (w 0x23c04ac003020a 0x1f4003860d010a 0x1f600281a1009e 0x9ac12f83151219))))) (q (q (q (q (w 0x32414a82910126 0x59448789c300ba 0x1f402480050542 0x11c00281a1009e) (w 0x2b743a8404780be 0x1c3f08415009e 0x15c3e381a100be 0x1ffa027c005008e)) (q (w 0x6c3f58119166e 0x1c311804f0542 0x6e002804700ae 0x1f6a023cc770f81) (w 0x41459b8047002e 0x1a3200bc00710fe 0xc3c064849306ea 0x112c01d87050e82))) (q (q (w 0x11e01f800506aa 0x1c140b980f50ea9 0x14225800f0076 0x5e00b803f008e) (w 0x2c94667844300fd 0x21fc3df86e500ce 0x188c21f80610bf2 0x1431e8017000e)) (q (w 0x188201dc05f0036 0xec01f8c39001e 0x6c02f844b002e 0x13b42bb8b84802f) (w 0x154376841f04e6 0x5944f6880709ae 0x183405a80030602 0x112c01dc569000a)))) (q (q (q (w 0x1c430681fb0792 0xf240fd803a808f 0x5c02380068077 0x14f2023c05f0036) (w 0xd1c3aa853900de 0x1c20a87b715ba 0x122027c44b0c42 0x156036818d121e)) (q (w 0x1c41c081c7009e 0x17c00d8017001e 0xaba027c005008e 0x14ec24985850b8a) (w 0xab41a387550eba 0x1c20a87b715ba 0x14225862100e2 0x3c027852b00aa))) (q (q (w 0x17c00d801700e2 0x1f82007c005008e 0x1c43a8818d07da 0x6c00780570f8e) (w 0x1a00bc00500be 0x17c02b87c70116 0x5e002800f002e 0x464333831b01e5)) (q (w 0x327467e83ad07f2 0x17dc27b8b1d0996 0x1c29f8b370ffe 0x5c3f0843f00ae) (w 0x252200dc005001e 0xd1422e830d015e 0x1fac2fc86e512e6 0x10fc00b87e10036))))))) (q (q (q (q (q (q (w 0x34a007c005001e 0x118200bc0050cce 0x14232401b966e 0x11c00d8738808f) (w 0x19a200dc00f000e 0x176c55a853706b6 0x2f41a480a71106 0x3c00386230342)) (q (w 0x24243e54007800a 0x643e084650366 0x1ac3ed4047800a 0x4c0238019010a) (w 0x140078249001e 0x4c0ec8046809f 0x11943f24013801e 0x9240074047800a))) (q (q (w 0x11943f74055800a 0x154009804680af 0x3c003801b009e 0xdcc54f812c800f) (w 0x3e3f581c50152 0x1cda009c40f0e6d 0x6fc0f4401b902a 0x229404080150062)) (q (w 0x1d6413c8277033a 0xfbc00d822d051a 0xa2018c0050342 0x1ce41f28031010e) (w 0xa600280070012 0x1cac00480130e71 0x14045bc4013800e 0xc62cd812509ce)))) (q (q (q (w 0xc401bc0370e5d 0x1cac00184950942 0x19da023c623000e 0x114c36387690056) (w 0x139c02185d106d2 0x49463b89590a8e 0x11c01b859b0366 0x1ce400183810026)) (q (w 0x4e003872b0012 0x1b1c4a3834b0181 0x125420a87310d52 0x1684025402b8942) (w 0x1284018802b09ce 0x2439c8493092a 0x8b431180070e56 0x1ca400d8bad000a))) (q (q (w 0x2439c80290026 0x4e39a8003000e 0x7b410e822500e9 0x1f6200dc0050342) (w 0x4c003800910fe 0xae43f80128053 0xa543ac80c911e1 0xc600281a10542)) (q (w 0xf0c01884c30ea9 0xa401587f91002 0xc00980070012 0x1fe401288008063) (w 0x2401480310056 0xcc2012c0070026 0x140d0822d0542 0xac3fc81f88063))))) (q (q (q (q (w 0xc01480250062 0x9600380090026 0x9dc0f6801b00ed 0xe1c006828d00f6) (w 0x1415083ef0342 0x1444081ea801b 0x12945b987148037 0x34150875109be)) (q (w 0xfbc0d080070faa 0x1342f64029800a 0x4a015c005114a 0x7e2014c0250052) (w 0x4c01487f10006 0xa600380250faa 0xd32018cb8b19b9 0x1f540d08031000a))) (q (q (w 0x1f1c0ec8005000e 0x4e00980250052 0x9600282db05e1 0x1caa014c0350529) (w 0x1c0144031800e 0x68405e8349000a 0xa8c5274029800a 0x302c3994035800a)) (q (w 0x32a01bc00508c2 0xda021c00502f2 0xd4394841513e2 0x2e42498bb8806f) (w 0x1cdc399866b045a 0x1ce2023c0050546 0x5bc40a86fb018e 0xe1c00281630546)))) (q (q (q (w 0x1ca420a8163008e 0xdc40b8005006a 0x1d1a018c0130062 0xa420a838715ba) (w 0xcc3eb80350f7a 0xa8c00381a10692 0x7643de4037800a 0xde0038037006a)) (q (w 0x1400980bd149d 0x12e0028386808f 0x143c481ff0f91 0x12c0198229105a) (w 0xd240d080290582 0xce00280bd000e 0xa600283870051 0xcdc3e581ff0ea9))) (q (q (w 0xcc42084a30052 0x228404c80370bf6 0x2f400383490342 0xc40098047000a) (w 0xd4605808c8053 0x100c3e440338032 0x11e002801912ba 0x2004021898903a9)) (q (w 0x1794297828c809b 0x1c402688110c76 0x20ec2f9883f008e 0xe1c15184930946) (w 0x2dcc3844047800a 0xa8c3e586650086 0xdc02381d9000a 0x11e0d98033006a)))))) (q (q (q (q (q (w 0x7643a28683058d 0x15c01a8037008e 0x4c00c80290066 0xa32009c0050062) (w 0x141514029800a 0xce00282928063 0x9e201ac0050529 0x140d24037800a)) (q (w 0x136002822c808f 0x1d62027c00507c9 0x144524055800a 0x17600282ae80af) (w 0x23ca02fc0050491 0x140654061800a 0x1ae00280ea80cf 0x682037c0050769))) (q (q (w 0x141504075800a 0xf6002803c80ef 0x18a03dc005010d 0x6440194005800a) (w 0x20b4160801a80c7 0x4c396401b8c1a 0xfbc02b80fa80fb 0x20a02bc007001a)) (q (w 0xa401b805700f6 0x13403b8055006a 0x1f4009800700ea 0x15e0d58512809b) (w 0x13402b890900f9 0xbea03fc0130fc6 0x1bb40d883eb04e6 0x27b426b84ed165e)))) (q (q (q (w 0x4141808909135a 0x1c3e680030103 0x1fc3df807d0fba 0x13600987e3009a) (w 0x1f340068bf30035 0x1d40268013000e 0x2cdc3ed407f87de 0x1fc026800700f6)) (q (w 0x15c484404d8026 0x15e009807d009a 0xc02b80810f7d 0x1c00987cd0fba) (w 0x30c026c07d009a 0xb0402a853680af 0x156315862f0b0a 0xf202dc05b00ad))) (q (q (w 0x188c02d8053009e 0x13431e800700ae 0x1fb200ec01d007b 0x13400e804f805e) (w 0x1d2c258801a80b7 0x16c00e87cf001a 0x6e1f78075000e 0x1d2c135804b0051)) (q (w 0x183403b809513da 0x1f0401787ed0602 0xf403a804d003a 0x17c449e401b8036) (w 0x14c03d401d8962 0x13431e80070036 0x15c4da804e8037 0x1f22017c04d0036))))) (q (q (q (q (w 0x842a540238046 0x61c06d881f053e 0xf60808af68043 0xc016808100ad) (w 0x8c00380ab0036 0x13431e802f00a6 0x2cbc5b540238026 0x175413a88d90102)) (q (w 0x32ec14d872f0362 0x13bc3e787e7013e 0x1c18088071662 0x6c011860d0006) (w 0x6c446c8b6a805b 0x1bb42778b2f0baa 0x201c08289ed1212 0x1f0c394860d0602))) (q (q (w 0x6c01180070f7a 0x18f401680530006 0x1c401d402f809a 0x8c30680070e56) (w 0x22c201dc02f0036 0x8400080690696 0x13b42bb86d10d92 0xc04403899709de)) (q (w 0x14fc017803b040e 0x8c00d8003005a 0x1aac3d680b28003 0x9c00dc67f0cf2) (w 0x161c0f8805c8043 0x19e45b5801b0f5a 0x8e02c87d48037 0x1f82013c0090e71)))) (q (q (q (w 0x173402a402d80da 0x2ea402484b1127a 0xfbc0768077001a 0x4c0038009007e) (w 0xaa017c0750002 0x26040d385e30bce 0x13dc2fb83ef10a2 0xaf405f80148057)) (q (w 0x3402882cf00c2 0x1b6c015866700ee 0x1ffc00585f709ee 0x8c03a802f0f8e) (w 0x4009802d000e 0x36000801e8017 0x27b417a80450655 0x5f4012802904d6))) (q (q (w 0x1dc01180750986 0xcd400e4015800e 0x1fbc00a8ba90092 0x27400680ed00f6) (w 0xe0400380230012 0x4c000802d0016 0xcca00ac735001b 0x12c0be80d100ca)) (q (w 0x4c016866700ee 0x76000800d0ffe 0x2e2c03b801700e5 0x343ff8015003a) (w 0x40118013005a 0x2c40058381000e 0x401387348017 0x243f0400d800e)))))))) (q (q (q (q (w 0x1ac03140158fca 0x6c0258039036a 0x173c13a859d0092 0x244c59782fd04d6) (w 0x4145d3890d172e 0x8c006809d0006 0x2c0d980070002 0xfc07680530082)) (q (w 0x4c00080150012 0x9a438a4009800e 0x6cc3ff80e502fe 0x243ff87c7001e) (w 0x400a800b001a 0x82004c0070026 0xf2c13981b1035a 0xf44f6829f103e))) (q (q (w 0x3e0828b2f00e2 0x2f3c0e982590bfd 0x2f8c3d6401780e2 0x25540e48679000a) (w 0x1bc019826b121a 0xbf417b80170322 0x124064804b001e 0x243c597811d01da)) (q (w 0x1c401e809d020a 0x4c00080230006 0x340058009000e 0x165d387ea8007) (w 0xbd4197825303a9 0x12c3f581b3000a 0x244008400580e2 0x194454a85ab05ce)))) (q (q (q (w 0xd42f280370caa 0x12c0be86670066 0x13dc2fb8381025e 0x1e2007c071020a) (w 0x2a5432b86550b5a 0x44023800e8023 0x13dc2fb817d000a 0x2c00680090cce)) (q (w 0x400a80030ffe 0x1d42002c0070026 0x240388005121e 0xe00680030016) (w 0x10c0338bab0111 0x1efc03880d50e1a 0x41416f86650062 0x1f9400387cd0e5a))) (q (w 0x4c3ed81b30002 0x17c00580030032 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h76 h91 h96 h107 h108 h114 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4167,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R u101 Z2000 101),(R (R Z3099 u108 108) u122 122)⟩,⟨Z183,Z1305,(R u101 Z2304 101),Z3327⟩,⟨(R u27 Z515 27),(R u27 (R u15 Z1572 15) 27),Z2437,Z3900⟩,⟨(R u21 (R u1 Z836 1) 21),Z1818,(R u101 (R u85 Z2745 85) 101),Z4029⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1106 85),Z2044,Z3155⟩,⟨(R (R Z352 u69 69) u79 79),(R u96 Z1431 96),Z2340,Z3506⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1645 96),Z2485,(R Z3922 u76 76)⟩,⟨(R u114 Z924 114),(R Z1868 u108 108),(R u56 Z2814 56),Z4081⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1158 85),(R u121 Z2096 121),Z3227⟩,⟨(R u65 Z443 65),Z1500,Z2362,Z3635⟩,⟨(R Z694 u142 142),(R u101 (R u65 Z1698 65) 101),Z2607,Z3947⟩,⟨Z972,Z1905,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4107⟩⟩,⟨⟨Z150,(R u96 Z1216 96),(R Z2168 u122 122),(R u96 Z3294 96)⟩,⟨Z478,(R u96 Z1537 96),Z2382,Z3746⟩,⟨(R (R u15 Z747 15) u143 143),Z1765,(R u114 Z2675 114),Z3996⟩,⟨Z1028,(R u37 Z1959 37),(R u121 Z2939 121),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1073 85),(R u56 Z2017 56),(R (R Z3104 u108 108) u122 122)⟩,⟨Z258,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3375⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R Z1605 u79 79) u91 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3906⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2768 56),Z4036⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1112 85),Z2052,Z3178⟩,⟨Z401,(R (R Z1444 u76 76) u91 91),Z2344,Z3522⟩,⟨(R (R Z665 u69 69) u79 79),(R u96 Z1651 96),(R Z2511 u50 50),(R Z3928 u76 76)⟩,⟨Z930,(R u37 Z1880 37),Z2832,Z4089⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),(R u121 Z2109 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z459,Z1517,Z2368,Z3645⟩,⟨Z718,Z1723,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3952⟩,⟨Z990,(R u37 Z1910 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4112⟩⟩,⟨⟨Z157,(R Z1231 u120 120),(R (R u107 Z2218 107) u108 108),Z3302⟩,⟨Z484,(R u96 Z1541 96),(R u15 Z2391 15),Z3773⟩,⟨(R u15 Z781 15),(R Z1787 u43 43),Z2683,Z4008⟩,⟨Z1039,(R u37 Z1970 37),(R u121 Z2943 121),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1078 21),(R u56 Z2023 56),(R u57 Z3112 57)⟩,⟨Z287,(R Z1338 u122 122),Z2325,Z3488⟩,⟨Z567,(R u96 Z1637 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3912⟩,⟨Z883,Z1845,(R u114 Z2797 114),Z4041⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1140 21),(R Z2061 u120 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z406,(R u21 Z1458 21),Z2348,Z3546⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 Z1657 96),(R u114 Z2583 114),(R Z3934 u76 76)⟩,⟨(R u27 Z944 27),(R u101 Z1891 101),Z2852,Z4097⟩⟩,⟨⟨(R u65 Z126 65),Z1180,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3258⟩,⟨Z465,(R Z1521 u32 32),Z2372,Z3665⟩,⟨Z723,Z1749,Z2636,Z3958⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1933 101),(R u57 Z2926 57),Z4118⟩⟩,⟨⟨Z161,(R u57 Z1245 57),(R u107 Z2222 107),(R Z3311 u120 120)⟩,⟨Z502,Z1545,(R u107 Z2409 107),Z3821⟩,⟨Z788,Z1798,(R Z2698 u120 120),Z4017⟩,⟨(R u21 Z1046 21),(R u101 Z1986 101),(R u121 Z3027 121),Z4156⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1085 21),(R u56 Z2030 56),(R u121 Z3137 121)⟩,⟨(R Z296 u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2333,Z3498⟩,⟨(R (R Z587 u44 44) u140 140),(R u96 Z1641 96),Z2476,Z3917⟩,⟨(R Z908 u50 50),Z1856,Z2806,Z4048⟩⟩,⟨⟨Z88,(R u21 Z1144 21),(R u57 Z2070 57),(R Z3209 u122 122)⟩,⟨(R u65 Z434 65),(R u85 Z1487 85),Z2356,Z3602⟩,⟨Z687,(R u37 (R u1 Z1672 1) 37),(R (R u114 Z2591 114) u122 122),(R Z3939 u76 76)⟩,⟨(R u27 Z954 27),(R u101 Z1896 101),(R u56 Z2862 56),Z4101⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1195 56),Z2161,Z3262⟩,⟨Z472,(R u96 Z1530 96),Z2376,Z3689⟩,⟨(R u15 Z730 15),(R u114 Z1754 114),Z2643,Z3984⟩,⟨Z1017,(R u101 Z1937 101),(R u121 Z2935 121),Z4123⟩⟩,⟨⟨Z174,(R u121 Z1271 121),(R u37 Z2284 37),Z3321⟩,⟨(R Z506 u76 76),(R u27 Z1566 27),Z2416,Z3868⟩,⟨(R u96 Z817 96),(R u107 Z1808 107),(R u37 (R u21 Z2719 21) 37),Z4023⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R u121 (R u107 Z3039 107) 121),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1066 85),Z2009,(R Z3100 u122 122)⟩,⟨Z186,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3328⟩,⟨(R u15 Z517 15),(R u15 Z1573 15),Z2439,Z3901⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,(R u101 (R u85 Z2746 85) 101),Z4031⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1107 85),Z2046,Z3158⟩,⟨Z353,(R u96 Z1433 96),Z2341,Z3517⟩,⟨Z618,(R u96 Z1647 96),(R Z2486 u108 108),(R Z3923 u76 76)⟩,⟨(R u114 Z925 114),(R Z1869 u108 108),(R u56 Z2815 56),Z4082⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),(R u121 Z2100 121),Z3231⟩,⟨(R u65 Z446 65),Z1506,Z2365,Z3639⟩,⟨(R Z697 u142 142),(R u101 (R u65 Z1703 65) 101),Z2613,Z3948⟩,⟨Z981,(R u37 Z1906 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4108⟩⟩,⟨⟨Z151,(R u96 Z1219 96),(R (R Z2169 u108 108) u122 122),Z3296⟩,⟨Z479,(R u96 Z1538 96),Z2385,Z3756⟩,⟨Z777,Z1771,(R u114 Z2676 114),Z4000⟩,⟨Z1033,(R u37 Z1960 37),(R u121 Z2940 121),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 (R Z1075 u69 69) 85),(R u56 Z2019 56),Z3105⟩,⟨Z262,Z1317,(R u101 Z2317 101),Z3412⟩,⟨(R u27 (R u15 Z529 15) 27),(R u96 Z1633 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3907⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2769 56),Z4037⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1130 21),Z2055,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z403,(R u21 Z1449 21),Z2345,Z3524⟩,⟨(R (R Z666 u69 69) u79 79),(R u96 Z1653 96),(R u121 (R u114 Z2516 114) 121),(R Z3929 u76 76)⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),Z2849,Z4090⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),Z2117,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z460,Z1518,Z2369,Z3651⟩,⟨Z719,Z1727,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3954⟩,⟨Z992,(R u37 Z1911 37),(R u57 Z2923 57),Z4113⟩⟩,⟨⟨Z158,Z1235,(R (R u107 Z2219 107) u108 108),(R u96 Z3303 96)⟩,⟨Z491,(R u96 Z1542 96),(R u15 Z2392 15),Z3774⟩,⟨(R u15 Z782 15),(R Z1791 u43 43),(R u114 Z2687 114),Z4012⟩,⟨Z1040,(R u37 Z1972 37),(R u121 Z2944 121),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1080 21),(R u56 Z2025 56),(R u57 Z3117 57)⟩,⟨Z288,(R Z1339 u122 122),Z2329,Z3491⟩,⟨Z570,(R u96 Z1638 96),Z2465,Z3913⟩,⟨Z894,Z1847,(R u114 Z2798 114),Z4043⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1141 21),(R Z2062 u120 120),(R Z3205 u122 122)⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2351,Z3551⟩,⟨Z671,(R u96 Z1658 96),(R u114 Z2586 114),(R Z3935 u76 76)⟩,⟨(R u27 Z945 27),(R u101 Z1892 101),(R Z2853 u120 120),Z4098⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3259⟩,⟨Z469,(R Z1524 u32 32),Z2373,Z3666⟩,⟨(R u15 Z725 15),(R u114 Z1750 114),Z2639,Z3959⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u57 Z2927 57),Z4119⟩⟩,⟨⟨Z163,(R u57 (R u27 Z1248 27) 57),Z2276,Z3317⟩,⟨Z503,Z1546,Z2411,Z3823⟩,⟨Z790,(R u107 Z1799 107),Z2700,Z4020⟩,⟨(R u21 Z1048 21),(R u101 Z1987 101),(R u121 (R u107 Z3028 107) 121),Z4157⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1086 21),(R u56 Z2031 56),(R u121 Z3138 121)⟩,⟨Z332,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2335,Z3500⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 Z1642 96),(R Z2482 u108 108),(R Z3918 u76 76)⟩,⟨Z920,(R Z1865 u108 108),(R u56 Z2811 56),Z4049⟩⟩,⟨⟨(R u1 Z90 1),(R Z1154 u151 151),(R u57 Z2074 57),(R Z3210 u122 122)⟩,⟨(R u65 Z437 65),(R u85 Z1490 85),Z2358,Z3603⟩,⟨Z690,(R u37 (R u1 Z1677 1) 37),(R (R u114 Z2592 114) u122 122),Z3942⟩,⟨(R u27 Z956 27),(R u101 Z1898 101),(R u56 Z2863 56),Z4102⟩⟩,⟨⟨Z139,(R u56 Z1201 56),(R (R Z2164 u108 108) u122 122),Z3263⟩,⟨Z473,Z1532,Z2377,Z3690⟩,⟨(R u15 Z731 15),(R u114 Z1755 114),Z2644,Z3991⟩,⟨Z1022,(R u101 Z1939 101),(R u121 Z2936 121),Z4134⟩⟩,⟨⟨Z177,(R Z1282 u91 91),(R u37 Z2287 37),Z3322⟩,⟨(R Z507 u76 76),(R u15 Z1569 15),(R u107 Z2420 107),(R Z3895 u76 76)⟩,⟨Z818,(R u107 Z1809 107),(R u37 (R u21 Z2720 21) 37),Z4025⟩,⟨(R u85 Z1061 85),(R u101 Z1997 101),Z3052,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1068 85),Z2011,(R (R Z3101 u108 108) u122 122)⟩,⟨(R Z188 u76 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3351⟩,⟨(R u27 (R u15 Z518 15) 27),(R u96 Z1583 96),Z2444,Z3904⟩,⟨(R u21 (R u1 Z847 1) 21),Z1825,Z2753,Z4032⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1109 85),Z2048,Z3167⟩,⟨Z366,Z1435,Z2342,Z3519⟩,⟨Z651,(R u96 Z1649 96),(R Z2487 u108 108),(R Z3926 u76 76)⟩,⟨(R u114 Z927 114),(R Z1870 u108 108),Z2823,Z4085⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1166 85),(R u121 (R u107 Z2102 107) 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z449 65),Z1507,Z2366,Z3641⟩,⟨Z700,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3949⟩,⟨(R Z983 u91 91),(R u37 Z1907 37),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4109⟩⟩,⟨⟨Z155,(R u96 Z1222 96),(R u107 Z2214 107),(R u96 Z3297 96)⟩,⟨Z480,(R u96 Z1539 96),(R u15 Z2386 15),Z3767⟩,⟨(R u15 Z778 15),Z1775,(R u114 Z2677 114),Z4004⟩,⟨Z1036,(R u37 Z1961 37),(R u121 Z2941 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1076,(R u56 Z2021 56),(R u57 Z3106 57)⟩,⟨(R Z270 u5 5),(R Z1336 u122 122),(R u101 Z2320 101),Z3417⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u96 Z1634 96),(R (R Z2459 u64 64) u176 176),Z3909⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2778 u50 50),Z4038⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1131 21),(R Z2058 u120 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z404,(R u21 Z1452 21),Z2346,Z3525⟩,⟨(R (R Z668 u69 69) u79 79),(R u96 Z1655 96),(R u114 Z2579 114),(R Z3931 u76 76)⟩,⟨(R u27 Z941 27),(R u101 Z1889 101),Z2850,Z4092⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),Z2124,Z3245⟩,⟨Z462,Z1519,Z2370,Z3661⟩,⟨Z720,(R Z1735 u50 50),Z2626,Z3955⟩,⟨Z995,(R u37 Z1913 37),(R u57 Z2924 57),Z4115⟩⟩,⟨⟨Z159,(R u57 (R u27 Z1239 27) 57),(R (R u107 Z2220 107) u108 108),(R u96 Z3306 96)⟩,⟨Z492,Z1543,(R u15 Z2398 15),Z3816⟩,⟨(R u15 Z784 15),(R u107 Z1796 107),(R u114 Z2688 114),Z4014⟩,⟨Z1041,(R Z1983 u167 167),(R (R u121 Z2945 121) u122 122),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1081 21),(R u56 Z2028 56),(R u57 Z3118 57)⟩,⟨Z290,(R Z1340 u122 122),Z2330,Z3495⟩,⟨Z576,(R u96 Z1639 96),Z2471,Z3915⟩,⟨Z897,Z1848,Z2799,Z4044⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1142 21),(R Z2063 u120 120),(R Z3206 u122 122)⟩,⟨(R u1 Z414 1),(R u85 Z1481 85),Z2353,Z3598⟩,⟨Z683,Z1659,(R (R u114 Z2588 114) u122 122),(R Z3937 u76 76)⟩,⟨Z946,(R u101 Z1894 101),(R Z2855 u120 120),Z4099⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1189 56),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3260⟩,⟨Z470,(R u96 Z1527 96),Z2374,Z3668⟩,⟨(R u15 Z727 15),(R u114 Z1752 114),Z2641,Z3960⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1935 101),(R u57 Z2928 57),Z4121⟩⟩,⟨⟨Z164,(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),Z3318⟩,⟨Z504,Z1553,(R u107 Z2413 107),Z3854⟩,⟨Z792,(R u107 Z1800 107),(R u37 (R u21 Z2710 21) 37),Z4021⟩,⟨(R u21 Z1052 21),(R u101 Z1988 101),(R u121 Z3036 121),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),Z2033,(R u121 Z3143 121)⟩,⟨Z333,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2336,Z3501⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 Z1643 96),(R Z2483 u108 108),(R Z3920 u76 76)⟩,⟨(R u114 Z922 114),(R Z1866 u108 108),(R u56 Z2812 56),Z4079⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),(R Z2086 u43 43),Z3211⟩,⟨(R u65 Z440 65),(R u85 Z1493 85),Z2359,Z3613⟩,⟨(R Z692 u142 142),(R u37 (R u1 Z1678 1) 37),(R (R u114 Z2593 114) u122 122),Z3943⟩,⟨Z959,(R u101 Z1901 101),(R u56 Z2869 56),Z4103⟩⟩,⟨⟨Z141,(R Z1203 u32 32),(R (R Z2166 u108 108) u122 122),Z3291⟩,⟨Z474,Z1533,Z2379,Z3703⟩,⟨(R u15 Z734 15),(R u114 Z1758 114),Z2645,Z3992⟩,⟨Z1023,Z1957,(R u121 Z2937 121),Z4135⟩⟩,⟨⟨Z179,Z1288,(R u37 Z2291 37),Z3323⟩,⟨Z512,(R u27 (R u15 Z1570 15) 27),(R u107 Z2425 107),Z3896⟩,⟨(R u96 Z819 96),(R u107 Z1811 107),(R u101 (R u85 Z2736 85) 101),Z4027⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),Z3087,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1069 85),Z2016,(R (R Z3102 u108 108) u122 122)⟩,⟨(R Z191 u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3359⟩,⟨(R u27 Z520 27),(R u96 Z1588 96),Z2450,Z3905⟩,⟨(R u21 (R u1 Z849 1) 21),Z1831,(R u56 Z2767 56),Z4033⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1111 85),Z2050,Z3168⟩,⟨Z400,(R u96 Z1438 96),Z2343,Z3521⟩,⟨Z654,(R u96 Z1650 96),Z2488,(R Z3927 u76 76)⟩,⟨(R u114 Z929 114),(R u37 Z1874 37),Z2824,Z4086⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1167 85),(R u121 (R u107 Z2106 107) 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z450 65),Z1510,Z2367,Z3644⟩,⟨Z704,Z1712,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3950⟩,⟨Z989,(R u37 Z1908 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4111⟩⟩,⟨⟨Z156,(R u96 Z1225 96),(R (R u107 Z2217 107) u108 108),(R u96 Z3300 96)⟩,⟨Z481,(R u96 Z1540 96),Z2390,Z3769⟩,⟨(R u15 Z779 15),Z1784,Z2681,Z4007⟩,⟨Z1038,(R u37 Z1969 37),(R u121 Z2942 121),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1077 21),Z2022,(R u57 Z3111 57)⟩,⟨Z284,(R Z1337 u122 122),(R u101 Z2322 101),Z3420⟩,⟨Z566,(R u96 Z1636 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u114 Z2796 114),Z4039⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1133 21),(R Z2060 u120 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z405,(R u21 Z1456 21),Z2347,Z3545⟩,⟨(R Z669 u69 69),(R u96 Z1656 96),(R u114 Z2580 114),(R Z3933 u76 76)⟩,⟨Z943,(R u101 Z1890 101),Z2851,Z4094⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1171 85),Z2135,Z3247⟩,⟨Z463,Z1520,Z2371,Z3663⟩,⟨Z721,(R Z1737 u50 50),Z2630,Z3956⟩,⟨Z1001,(R u101 Z1932 101),(R u57 Z2925 57),Z4117⟩⟩,⟨⟨Z160,(R u57 Z1242 57),(R (R u107 Z2221 107) u108 108),(R u96 Z3309 96)⟩,⟨Z495,Z1544,(R u15 Z2402 15),Z3820⟩,⟨(R u15 Z786 15),Z1797,(R u114 Z2689 114),Z4016⟩,⟨(R u21 Z1044 21),(R u101 Z1985 101),(R u121 Z3026 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1083 21),Z2029,(R u121 Z3132 121)⟩,⟨(R Z294 u69 69),(R u27 Z1358 27),Z2332,Z3496⟩,⟨(R (R Z586 u28 28) u140 140),(R u96 Z1640 96),Z2475,Z3916⟩,⟨(R Z906 u50 50),Z1850,(R Z2803 u120 120),Z4045⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1143 21),Z2064,(R Z3207 u122 122)⟩,⟨(R Z429 u137 137),(R u85 Z1482 85),Z2354,Z3601⟩,⟨Z684,(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2589 114) u122 122),(R Z3938 u76 76)⟩,⟨(R u27 Z953 27),(R u101 Z1895 101),(R Z2856 u120 120),Z4100⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1192 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3261⟩,⟨Z471,(R u96 Z1529 96),Z2375,Z3670⟩,⟨(R u15 Z729 15),Z1753,Z2642,Z3982⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4122⟩⟩,⟨⟨Z173,(R u121 Z1268 121),(R u37 Z2281 37),Z3319⟩,⟨Z505,(R u27 (R u15 Z1565 15) 27),(R u107 Z2414 107),Z3866⟩,⟨Z795,Z1801,(R u37 (R u21 Z2716 21) 37),Z4022⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u121 (R u107 Z3037 107) 121),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1105 85),Z2042,(R u121 Z3144 121)⟩,⟨Z336,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2339,Z3505⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1644 96),(R Z2484 u108 108),(R Z3921 u76 76)⟩,⟨Z923,Z1867,(R u56 Z2813 56),Z4080⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),(R u121 (R u107 Z2093 107) 121),Z3225⟩,⟨(R u65 Z441 65),Z1496,Z2361,Z3632⟩,⟨(R Z693 u142 142),(R u101 (R u65 Z1692 65) 101),Z2594,Z3944⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),(R u56 Z2875 56),Z4105⟩⟩,⟨⟨Z149,(R u96 Z1213 96),(R (R Z2167 u108 108) u122 122),Z3293⟩,⟨Z475,Z1536,Z2380,Z3742⟩,⟨(R u15 Z743 15),Z1760,Z2646,Z3994⟩,⟨Z1026,Z1958,(R u121 Z2938 121),Z4136⟩⟩,⟨⟨Z180,Z1293,(R Z2299 u173 173),Z3325⟩,⟨(R u15 Z513 15),(R u27 Z1571 27),Z2435,Z3899⟩,⟨(R u96 Z823 96),Z1814,(R u101 (R u85 Z2742 85) 101),Z4028⟩,⟨(R u85 Z1064 85),(R u101 Z1999 101),Z3096,Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
