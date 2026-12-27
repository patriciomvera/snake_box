import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2711032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335422) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 14027432077) (lf 1153060609606910140)) (node (node (lf 1155085) (lf 1925187) (lf 1155085) (lf 1155085)) (lf 864788446912544912) (lf 119311441748167) (lf 3309867)) (node (lf 100615582834823) (lf 68723839311917) (lf 1585320401323032608) (lf 3473761)) (node (lf 35736342700049) (lf 680003) (lf 131407344877742) (lf 10200834072))) (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 14027448519) (lf 3195139)) (node (node (lf 82209907429036952849055752) (lf 1032276) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387141674136125476) (lf 6376104027) (lf 3309885)) (node (lf 153933775577096) (lf 139101174472885) (lf 1044961022799544484) (lf 3285391)) (node (lf 1335331) (lf 112163408068740) (lf 679987) (lf 138548666662936))) (node (node (node (lf 2617319431) (lf 12214501430) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 6510223437) (lf 3178765)) (node (node (lf 1269907) (lf 15436906596) (lf 1269907) (lf 1269907)) (lf 100617327796375) (lf 53332555767885) (lf 3408201)) (node (lf 10478164982626875817996) (lf 69823216672815) (lf 136904835916005) (lf 3219847)) (node (lf 99517413531813) (lf 7046995977) (lf 16577781975) (lf 16644276252))) (node (node (node (lf 1122313) (lf 15436611648) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 14698602707) (lf 3440925)) (node (node (lf 1237015) (lf 1925246) (lf 1237015) (lf 1237015)) (lf 12819325083) (lf 53332690001999) (lf 3490133)) (node (lf 10403111055) (lf 1441187619047702560) (lf 7315693613) (lf 85771570872336)) (node (lf 96218610196615) (lf 1925327) (lf 16980598971) (lf 14362001443)))) (node (node (node (node (lf 286739) (lf 1376323) (lf 286739) (lf 286739)) (lf 1044931881915941000) (lf 15906611405) (lf 69826438225983)) (node (node (lf 112710479126669) (lf 16912449603) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 122609976533143) (lf 3391797)) (node (lf 14429642899) (lf 68723570810909) (lf 8634112179769926238370) (lf 3228003)) (node (lf 10625612834976674545680) (lf 1728707) (lf 7449944113) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 14966972615) (lf 3260675)) (node (node (lf 114910844559503) (lf 14362173526) (lf 114910844559503) (lf 114910844559503)) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 3375425)) (node (lf 14563942553) (lf 103915996946589) (lf 131407143526599) (lf 3457393)) (node (lf 811043) (lf 5839052807) (lf 2023635) (lf 11275567132))) (node (node (node (lf 4765048839) (lf 15436529718) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 6510223377) (lf 3227927)) (node (node (lf 12013756563) (lf 138553766936676) (lf 12013756563) (lf 12013756563)) (lf 1107989974220161174) (lf 53332555702301) (lf 3539273)) (node (lf 10805813403) (lf 12953575611) (lf 136355080093924) (lf 3441021)) (node (lf 125906229469349) (lf 1477237857080344584) (lf 141303956185305) (lf 1376419))) (node (node (node (lf 1677795333) (lf 138551351017536) (lf 1677795333) (lf 1677795333)) (lf 1450033) (lf 51132995625029) (lf 3326241)) (node (lf 47830433718279) (lf 9224227824150620029082) (lf 69825364418639) (lf 3424599)) (node (lf 855771900466610318) (lf 141300197744817) (lf 110016824868412175078228012) (lf 105562780467216)) (node (lf 127004935774343) (lf 5436448837) (lf 68727732019261) (lf 15301640227)))) (node (node (node (node (lf 1335429) (lf 1376352) (lf 1335429) (lf 1335429)) (lf 483375) (lf 5436465223) (lf 1720444884026638398)) (node (node (lf 9731956871) (lf 14362001492) (lf 9731956871) (lf 9731956871)) (lf 12550840499) (lf 9076770979996205891734) (lf 3522869)) (node (lf 14429905047) (lf 106115557187765) (lf 59930162274341) (lf 3391845)) (node (lf 12953329821) (lf 6778626117) (lf 1657385143260282928) (lf 10201235480))) (node (node (node (lf 13221568645) (lf 12080472116) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 14966972559) (lf 3416479)) (node (node (lf 7674638247921714299016) (lf 14362329174) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 14698569883) (lf 3506497)) (node (lf 1270064576834265106) (lf 9298023808194401632412) (lf 9076870068535266394310) (lf 3359091)) (node (lf 1859747) (lf 127007486173319) (lf 2056371) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 14027440272) (lf 3424537)) (node (node (lf 12147990675) (lf 2031846) (lf 12147990675) (lf 12147990675)) (lf 4228358203) (lf 105181121531399715726917660) (lf 3260747)) (node (lf 14832378013) (lf 12819325111) (lf 1007723) (lf 3359103)) (node (lf 125905692565637) (lf 745551) (lf 140754200363224) (lf 12215148598))) (node (node (node (lf 92918464454791) (lf 14362001475) (lf 92918464454791) (lf 92918464454791)) (lf 11215908654132681342992) (lf 1531274456545771588) (lf 3211559)) (node (lf 10256777027746147745798) (lf 68723839311931) (lf 122610177982670) (lf 3359067)) (node (lf 999903581619536014) (lf 1153027620231151792) (lf 139104127393965) (lf 125353990062096)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 14020088513050138345532) (lf 876579)))) (node (node (node (node (lf 1597575) (lf 1925288) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 5302181903) (lf 17249042624)) (node (node (lf 13892706439) (lf 876628) (lf 13892706439) (lf 13892706439)) (lf 12550824083) (lf 16644776150) (lf 3473719)) (node (lf 18143619768329) (lf 139100906021045) (lf 13134568226422339960868) (lf 3539301)) (node (lf 88521223381137) (lf 55531042086981) (lf 1007699) (lf 15436283928))) (node (node (node (lf 1613957) (lf 12080627764) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 6510223439) (lf 3547567)) (node (node (lf 1204243) (lf 1925216) (lf 1204243) (lf 1204243)) (lf 1396146124410372118) (lf 53332555817045) (lf 3211591)) (node (lf 120407060603027) (lf 35738356211759) (lf 9076870068535266164902) (lf 3539315)) (node (lf 55528357404677) (lf 7047012421) (lf 1126035161941164210) (lf 125354795368476))) (node (node (node (lf 11208417415) (lf 12885590080) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 6107603027) (lf 3195163)) (node (node (lf 12147990661) (lf 2031851) (lf 12147990661) (lf 12147990661)) (lf 12819341499) (lf 121510666272924) (lf 3375445)) (node (lf 8117414157133615939724) (lf 35738356260897) (lf 2056427) (lf 3473791)) (node (lf 8412526040113556504708) (lf 1794253) (lf 8389615675) (lf 1597475))) (node (node (node (lf 92919001325701) (lf 15301640259) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766697) (lf 1540282755446358086) (lf 3162411)) (node (lf 118207768879251) (lf 35738221977645) (lf 12986944728738600452128) (lf 3318163)) (node (lf 35736342732825) (lf 1153027620096835744) (lf 8523735119) (lf 16644177936)) (node (lf 92919941079177) (lf 7315496973) (lf 141304224768189) (lf 2031779))))) (node (node (node (node (node (lf 155653) (lf 12080971828) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 14832738501) (lf 1153060609606779068)) (node (node (lf 9887797121270329483268) (lf 1597547) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466419) (lf 119311441748119) (lf 3326251)) (node (lf 118207768879239) (lf 68723839311901) (lf 1859683) (lf 3490145)) (node (lf 53328528744465) (lf 811075) (lf 131407344681134) (lf 10939990040))) (node (node (node (lf 872488965) (lf 105565196386356) (lf 872488965) (lf 872488965)) (lf 1053944579064430754) (lf 14966989007) (lf 3219847)) (node (node (lf 97316511015053) (lf 14362083414) (lf 97316511015053) (lf 97316511015053)) (lf 1387141674136125476) (lf 6241869851) (lf 3211583)) (node (lf 14563877015) (lf 106115557073053) (lf 1062975421309026468) (lf 3375473)) (node (lf 303139) (lf 125357547602052) (lf 1666398938913718322) (lf 10201579544))) (node (node (node (lf 4764803079) (lf 117659958689846) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 663629) (lf 3244301)) (node (node (lf 1728659) (lf 15301697636) (lf 1728659) (lf 1728659)) (lf 105015642742935) (lf 68725987057749) (lf 3424585)) (node (lf 10478164998020239958042) (lf 11732417495893935570990) (lf 128108608659625) (lf 3375485)) (node (lf 95119098552453) (lf 7047094281) (lf 16577781943) (lf 138548935098396))) (node (node (node (lf 1140924423) (lf 12885778496) (lf 1140924423) (lf 1140924423)) (lf 16040583343) (lf 14430134419) (lf 3490077)) (node (node (lf 30238247673875) (lf 16913465468) (lf 30238247673875) (lf 30238247673875)) (lf 16845889723) (lf 69825498701911) (lf 3539285)) (node (lf 12819062927) (lf 1441187619047604256) (lf 8389501005) (lf 11275468816)) (node (lf 127005338443943) (lf 1794243) (lf 16846119099) (lf 14362632278)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597608) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 15906480269) (lf 1720444884832075870)) (node (node (lf 112711552868493) (lf 16913031292) (lf 112711552868493) (lf 112711552868493)) (lf 3959873587) (lf 9076798002144061571270) (lf 3424565)) (node (lf 118209782145171) (lf 68723570745373) (lf 1876069) (lf 3309923)) (node (lf 10625756950164750401552) (lf 1859779) (lf 7315726385) (lf 105563317338136))) (node (node (node (lf 9463472261) (lf 12080382004) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 16040714439) (lf 3293443)) (node (node (lf 114908697043081) (lf 15772336214) (lf 114908697043081) (lf 114908697043081)) (lf 169328817643556) (lf 14967087323) (lf 3408193)) (node (lf 14563877001) (lf 139100905971885) (lf 131407143526567) (lf 3482023)) (node (lf 1351843) (lf 12027664488512300269574) (lf 2023603) (lf 98966515908636))) (node (node (node (lf 9597689991) (lf 12214689846) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 663569) (lf 3277079)) (node (node (lf 14161240211) (lf 15301853284) (lf 14161240211) (lf 14161240211)) (lf 1107986125593821334) (lf 68725987057693) (lf 3162443)) (node (lf 10537361549) (lf 106115691372719) (lf 893035) (lf 3473789)) (node (lf 125905424130181) (lf 1477237857751449608) (lf 140754200477928) (lf 12080021539))) (node (node (node (lf 1677860873) (lf 12885934144) (lf 1677860873) (lf 1677860873)) (lf 4362477615) (lf 1531274456545771588) (lf 3178789)) (node (lf 47832447000599) (lf 1548349) (lf 12913288357932669026382) (lf 3473751)) (node (lf 999887088542466190) (lf 141300197728433) (lf 139104127590605) (lf 9664364560)) (node (lf 127005875364007) (lf 6241787981) (lf 1711436586065690716) (lf 15302156388)))) (node (node (node (node (lf 1597573) (lf 15302197348) (lf 1597573) (lf 1597573)) (lf 483363) (lf 6376005711) (lf 14093884496544365527102)) (node (node (lf 11745239183) (lf 786516) (lf 11745239183) (lf 11745239183)) (lf 12148170899) (lf 9076798002144061472918) (lf 3359031)) (node (lf 118209782145159) (lf 106115557187741) (lf 13134568226422340206660) (lf 3424613)) (node (lf 10805780625) (lf 6778691653) (lf 1657385142991847472) (lf 117657945423896))) (node (node (node (lf 1155205) (lf 15772057652) (lf 1155205) (lf 1155205)) (lf 7315365933) (lf 16040714383) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 15301640288) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307680279) (lf 16846119067) (lf 3522881)) (node (lf 10537361555) (lf 1564735) (lf 9076870068535266394278) (lf 3391859)) (node (lf 1351717) (lf 127008023044231) (lf 1859795) (lf 10469670940))) (node (node (node (lf 10134610055) (lf 12214845494) (lf 10134610055) (lf 10134610055)) (lf 7449600047) (lf 14027423888) (lf 3473689)) (node (node (lf 10537345157) (lf 16913318012) (lf 10537345157) (lf 10537345157)) (lf 4094124083) (lf 139103053766813) (lf 3293515)) (node (lf 14832345229) (lf 12819292335) (lf 1941739) (lf 3383707)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 2056315) (lf 12885426211))) (node (node (node (lf 92919001325703) (lf 14362894422) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783081) (lf 186923151433796) (lf 3227943)) (node (lf 10256777044238822162438) (lf 33539064504349) (lf 53332690051153) (lf 3178845)) (node (lf 999903581216882830) (lf 1153027620231151776) (lf 1067481769849749676) (lf 15436218384)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 1711436585126035516) (lf 1925155)))) (node (node (node (node (lf 1335443) (lf 2031784) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 7449862223) (lf 17249009856)) (node (node (lf 13892968591) (lf 1925204) (lf 13892968591) (lf 13892968591)) (lf 6863008549520194945170) (lf 14564376728) (lf 3506487)) (node (lf 153933775577110) (lf 139100906021021) (lf 130307766132901) (lf 3178861)) (node (lf 106113677893785) (lf 55531042021381) (lf 1007667) (lf 10201423896))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 663631) (lf 3383707)) (node (node (lf 1812127763) (lf 2031712) (lf 1812127763) (lf 1812127763)) (lf 1396149973036613654) (lf 68725987057755) (lf 3227975)) (node (lf 12550627475) (lf 69823350956087) (lf 9076870067985174806694) (lf 3252619)) (node (lf 55528894275589) (lf 4765294601) (lf 16712130791) (lf 15436316700))) (node (node (node (lf 13355901063) (lf 117660629778496) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 5704933395) (lf 3244315)) (node (node (lf 85772108710020) (lf 16912449643) (lf 85772108710020) (lf 85772108710020)) (lf 12685107355) (lf 1826911) (lf 3391829)) (node (lf 10805797015) (lf 35738356162593) (lf 1941613) (lf 3506559)) (node (lf 1368103) (lf 1925325) (lf 8523833435) (lf 1335363))) (node (node (node (lf 92919001391241) (lf 15302418532) (lf 92919001391241) (lf 92919001391241)) (lf 97318390276241) (lf 1540282755446358038) (lf 3195179)) (node (lf 10268893319) (lf 35738221977629) (lf 1585320401457348640) (lf 3375457)) (node (lf 53328528777241) (lf 1597507) (lf 8523735087) (lf 138548129792016)) (node (lf 128104984289447) (lf 14027432133) (lf 141304224653533) (lf 16912449571))))) (node (node (node (node (node (lf 155655) (lf 12215189558) (lf 155655) (lf 155655)) (lf 1044928033423917192) (lf 15906480325) (lf 1139548160517701820)) (node (node (lf 86321394720901) (lf 2031683) (lf 86321394720901) (lf 86321394720901)) (lf 3691421747) (lf 122610110881991) (lf 3211569)) (node (lf 118209782161559) (lf 33538661785629) (lf 13060772240729089523746) (lf 3514795)) (node (lf 53330676293657) (lf 1614019) (lf 7449976913) (lf 11275534360))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 16040730831) (lf 3227907)) (node (node (lf 88520417992841) (lf 125358687682646) (lf 88520417992841) (lf 88520417992841)) (lf 169328817643570) (lf 6376087579) (lf 3277119)) (node (lf 119307817394327) (lf 139101174472877) (lf 1062977070777794724) (lf 3408241)) (node (lf 319523) (lf 1630279) (lf 2056439) (lf 10469269532))) (node (node (node (lf 2617434119) (lf 12214599734) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 6510223437) (lf 3457297)) (node (node (lf 12013723795) (lf 15772450916) (lf 12013723795) (lf 12013723795)) (lf 855784546461073558) (lf 53332555767837) (lf 3457353)) (node (lf 10478164998020038606860) (lf 11732696719620923932718) (lf 136904835915945) (lf 3391869)) (node (lf 125905692598437) (lf 1477237857751449668) (lf 16577650871) (lf 10470015004))) (node (node (node (lf 1677795335) (lf 15772155968) (lf 1677795335) (lf 1677795335)) (lf 16040452239) (lf 14698569875) (lf 3522845)) (node (node (lf 47830433718291) (lf 2031742) (lf 47830433718291) (lf 47830433718291)) (lf 12550824091) (lf 69825498701903) (lf 3359063)) (node (lf 14966546575) (lf 1441187618913386528) (lf 8389500973) (lf 98965710602256)) (node (lf 100616656707719) (lf 1053962173398220994) (lf 1135045110511911098) (lf 786467)))) (node (node (node (node (lf 1106053) (lf 1376340) (lf 1106053) (lf 1106053)) (lf 368675) (lf 8707854109071898083468) (lf 1720444884832075838)) (node (node (lf 112711552835717) (lf 1032259) (lf 112711552835717) (lf 112711552835717)) (lf 3691405331) (lf 8191327264458147414166) (lf 3473717)) (node (lf 12282159239) (lf 95509714830349899919622172) (lf 59930162520101) (lf 3342691)) (node (lf 10805813401) (lf 1613893) (lf 1657385143260479568) (lf 10201096216))) (node (node (node (lf 1122437) (lf 125356405981236) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 13893165199) (lf 3326211)) (node (node (lf 6493974569610265067656) (lf 16644751446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058213) (lf 16846151899) (lf 3440961)) (node (lf 972865490711134344) (lf 139100905971869) (lf 127008828350631) (lf 3506545)) (node (lf 1368227) (lf 127008023109831) (lf 2056419) (lf 100066027552796))) (node (node (node (lf 10134560903) (lf 15772074038) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 6510223377) (lf 3375385)) (node (node (lf 10537345171) (lf 1884267) (lf 10537345171) (lf 10537345171)) (lf 1107989974220062870) (lf 68725718556749) (lf 3195211)) (node (lf 14832345243) (lf 12953575607) (lf 909419) (lf 3506557)) (node (lf 99517413499013) (lf 1477237857751433224) (lf 140754200477912) (lf 12080930868))) (node (node (node (lf 9739988966106397196292) (lf 688195) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4362477613) (lf 186923151433810) (lf 3227941)) (node (lf 47832446984211) (lf 35738222026805) (lf 14967070935) (lf 3490135)) (node (lf 999903581619568790) (lf 141300197630113) (lf 139104127590573) (lf 117657408552976)) (node (lf 127005338427527) (lf 7315529805) (lf 1711436586065690684) (lf 1884195)))) (node (node (node (node (lf 1204359) (lf 1884328) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 6375989319) (lf 141304224751809)) (node (node (lf 13892722831) (lf 15301640276) (lf 13892722831) (lf 13892722831)) (lf 12550856883) (lf 9076798001593970114710) (lf 3408183)) (node (lf 7896026202252887867526) (lf 139101174472891) (lf 13134568226422340206628) (lf 3457381)) (node (lf 12953329817) (lf 5704818693) (lf 1657384043480219696) (lf 10201333784))) (node (node (node (lf 13221601413) (lf 16644472884) (lf 13221601413) (lf 13221601413)) (lf 7315234829) (lf 8781650092566125265038) (lf 3482023)) (node (node (lf 7674638256168252850312) (lf 1884256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396149973036711974) (lf 9224371956933029675162) (lf 3547567)) (node (lf 12550643867) (lf 35738356244535) (lf 8781695141208057757862) (lf 3473779)) (node (lf 29140078338053) (lf 963883583311200390) (lf 1859763) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 12885450816) (lf 11208351879) (lf 11208351879)) (lf 11879702695) (lf 1728595) (lf 3490073)) (node (node (lf 12147990681) (lf 1884286) (lf 12147990681) (lf 12147990681)) (lf 4228341787) (lf 139103053652125) (lf 3342667)) (node (lf 14832607389) (lf 864796144299327662) (lf 1958123) (lf 3408255)) (node (lf 6641602578041397330052) (lf 1695949) (lf 8523849851) (lf 12886237248))) (node (node (node (lf 84122371432581) (lf 786499) (lf 84122371432581) (lf 84122371432581)) (lf 97318524493969) (lf 1761367) (lf 3309863)) (node (lf 10268893331) (lf 68723570860085) (lf 53332690051105) (lf 3277149)) (node (lf 1318945) (lf 9445602264933595480224) (lf 1135037413930401964) (lf 9664552976)) (node (lf 8486322024707295297670) (lf 5167947789) (lf 141304224768237) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 16912810108) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 7449731087) (lf 3162371)) (node (node (lf 927837190414786694) (lf 2031700) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 16644776088) (lf 3522871)) (node (lf 153933305790472) (lf 106115557138605) (lf 1062977070778040516) (lf 3309933)) (node (lf 106113677893777) (lf 125907840311429) (lf 811091) (lf 15771828248))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 6510223439) (lf 3178761)) (node (node (lf 5570224147) (lf 16912449632) (lf 5570224147) (lf 5570224147)) (lf 11437260579116744491030) (lf 53332555816989) (lf 3342663)) (node (lf 981886983818403986) (lf 69823350956079) (lf 1908841) (lf 3449251)) (node (lf 10773132750418740527108) (lf 7047012361) (lf 16712130775) (lf 10469859356))) (node (node (node (lf 13356032135) (lf 12885688384) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 6107619411) (lf 3277083)) (node (node (lf 98966248243332) (lf 16913358972) (lf 98966248243332) (lf 98966248243332)) (lf 16845873339) (lf 53332690034775) (lf 3424597)) (node (lf 12819112087) (lf 35738221944865) (lf 8389501029) (lf 3539327)) (node (lf 1324083581831888902) (lf 1695939) (lf 8523833403) (lf 688163))) (node (node (node (lf 684626317392527492) (lf 1884227) (lf 684626317392527492) (lf 684626317392527492)) (lf 106114751766673) (lf 1540278906820018198) (lf 3244331)) (node (lf 12282175639) (lf 68723839311925) (lf 12986944728738600452128) (lf 3408225)) (node (lf 53328528777233) (lf 565315) (lf 69826438094895) (lf 9664708624)) (node (lf 97318121808009) (lf 14832771277) (lf 141304224653501) (lf 16912769148))))) (node (node (node (node (node (lf 286727) (lf 12886278208) (lf 286727) (lf 286727)) (lf 1044931881915957384) (lf 13758931085) (lf 1153060608667254972)) (node (node (lf 95118293082253) (lf 2031811) (lf 95118293082253) (lf 95118293082253)) (lf 3959857203) (lf 119311441649815) (lf 3375413)) (node (lf 12282159251) (lf 68723570810925) (lf 15504023779) (lf 3539297)) (node (lf 53330676293649) (lf 1630403) (lf 7449976881) (lf 98966247473176))) (node (node (node (lf 4630585349) (lf 12080283700) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 14027448463) (lf 3252619)) (node (node (lf 97317584773263) (lf 15436791894) (lf 97317584773263) (lf 97317584773263)) (lf 169328347856932) (lf 8255135771) (lf 3350935)) (node (lf 119307280507017) (lf 139101174472861) (lf 128108608413863) (lf 3441009)) (node (lf 417827) (lf 5839118407) (lf 2023651) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 794705) (lf 3211543)) (node (node (lf 14161207443) (lf 16644866148) (lf 14161207443) (lf 14161207443)) (lf 1107989974220161190) (lf 68725987057741) (lf 3490121)) (node (lf 10478164998020239958028) (lf 106115691405495) (lf 136904835899561) (lf 3416479)) (node (lf 99517145063557) (lf 1477224662940811272) (lf 141303956299993) (lf 1376291))) (node (node (node (lf 1140924421) (lf 16644571200) (lf 1140924421) (lf 1140924421)) (lf 8781505959783715618958) (lf 981902380672499858) (lf 3178785)) (node (node (lf 30238247673863) (lf 16912466044) (lf 30238247673863) (lf 30238247673863)) (lf 16845856923) (lf 69825364451415) (lf 3408215)) (node (lf 14966841487) (lf 141300197744829) (lf 68726792429613) (lf 100065222246416)) (node (lf 127005875314855) (lf 1679437) (lf 2072701) (lf 1335392)))) (node (node (node (node (lf 1204357) (lf 14362673238) (lf 1204357) (lf 1204357)) (lf 483373) (lf 1695823) (lf 1720444884831944766)) (node (node (lf 112711552966797) (lf 1597566) (lf 112711552966797) (lf 112711552966797)) (lf 12282405043) (lf 9076798002144061571222) (lf 3506485)) (node (lf 14429642887) (lf 95509714816837451367415836) (lf 57731139018789) (lf 3375461)) (node (lf 10805813393) (lf 5704884293) (lf 1657385143260479536) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 15436513332) (lf 11074084997) (lf 11074084997)) (lf 3020201997) (lf 16040845519) (lf 3350935)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241173668) (lf 14967070875) (lf 3473729)) (node (lf 1270046982634954770) (lf 139100905906333) (lf 131407143297191) (lf 3539313)) (node (lf 1466531) (lf 118211393151111) (lf 2056403) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 16644489270) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 14027440332) (lf 3408153)) (node (node (lf 12147957907) (lf 1925350) (lf 12147957907) (lf 12147957907)) (lf 9076653868811560468630) (lf 68725718556701) (lf 3244363)) (node (lf 103914386186381) (lf 12953575599) (lf 876643) (lf 3539325)) (node (lf 125906229502117) (lf 745549) (lf 136905708339416) (lf 12214255651))) (node (node (node (lf 84122371432583) (lf 1597524) (lf 84122371432583) (lf 84122371432583)) (lf 4362477585) (lf 186922681647172) (lf 3309861)) (node (lf 47832446984199) (lf 35738222026781) (lf 14967038159) (lf 3539287)) (node (lf 999903581619568782) (lf 869299194305052832) (lf 130307497500845) (lf 9664462864)) (node (lf 127005875298439) (lf 5436448781) (lf 1711436586065559612) (lf 1884323)))) (node (node (node (node (lf 1335431) (lf 1376363) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 7449731143) (lf 17249042680)) (node (node (lf 11745222791) (lf 1884244) (lf 11745222791) (lf 11745222791)) (lf 12282388627) (lf 136903762043033) (lf 3424567)) (node (lf 1253401) (lf 103916399665309) (lf 13134550210374361710628) (lf 3506533)) (node (lf 12953329809) (lf 6778560517) (lf 1007715) (lf 125354526933016))) (node (node (node (lf 1351813) (lf 138550545711156) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 1712209) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 876640) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036711958) (lf 1810525) (lf 3162439)) (node (lf 14698127515) (lf 69823350956091) (lf 9076843046387410583718) (lf 3506547)) (node (lf 55528894341157) (lf 1035941177349128326) (lf 1728691) (lf 10469769244))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (lf 12819243183) (lf 5839167571) (lf 3522841)) (node (node (lf 12147957893) (lf 2031723) (lf 12147957893) (lf 12147957893)) (lf 8254873627) (lf 138553297944780) (lf 3359055)) (node (lf 121508719730829) (lf 1581121) (lf 1925347) (lf 3441023)) (node (lf 8412490009117514285188) (lf 1679555) (lf 8389615707) (lf 548899))) (node (node (node (lf 92918464454789) (lf 1597536) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783057) (lf 52232641372183) (lf 3326247)) (node (lf 100615582834835) (lf 68723570860061) (lf 1585320401457348688) (lf 3211615)) (node (lf 18143888220177) (lf 1153027620231053472) (lf 1957999) (lf 15771762704)) (node (lf 97318121824421) (lf 7315628109) (lf 141304224768221) (lf 2031651)))) (node (node (node (node (lf 873787397950718084) (lf 1376382) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 100949364644900102929432590) (lf 3187075)) (node (node (lf 44531361882121) (lf 16912449620) (lf 44531361882121) (lf 44531361882121)) (lf 33538661834789) (lf 1794139) (lf 3277117)) (node (lf 1261025489527685128) (lf 106115557138589) (lf 1062977070778040484) (lf 3342701)) (node (lf 864779649611399312) (lf 125358017388738) (lf 811059) (lf 16644243480))) (node (node (node (lf 1543577607) (lf 13087719478) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 53331750412305) (lf 3326217)) (node (node (lf 1237139) (lf 1032288) (lf 1237139) (lf 1237139)) (lf 105015642841255) (lf 68725718605909) (lf 3375433)) (node (lf 1286173) (lf 69823216705591) (lf 860261) (lf 3187075)) (node (lf 10773348923200854310916) (lf 5436383241) (lf 16712130743) (lf 15771861020))) (node (node (node (lf 7305658333200028598407) (lf 125357211287616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 5839151123) (lf 3375389)) (node (node (lf 98966516727940) (lf 1032299) (lf 98966516727940) (lf 98966516727940)) (lf 12819325107) (lf 69825498701915) (lf 3473749)) (node (lf 14966841505) (lf 1441187619047702576) (lf 7315693645) (lf 83572547584016)) (node (lf 100617059377319) (lf 1794255) (lf 16980599003) (lf 1335380))) (node (node (node (lf 756688309476966532) (lf 1884355) (lf 756688309476966532) (lf 756688309476966532)) (lf 106114751733905) (lf 1540282755446259734) (lf 3260715)) (node (lf 14429659287) (lf 35738221912093) (lf 1585320401457250336) (lf 3440993)) (node (lf 53330676293661) (lf 581699) (lf 131407143362735) (lf 85772107743256)) (node (lf 792726454291169416) (lf 15906513101) (lf 1153060609606910172) (lf 1032227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1616285ab0599 0xb36328873d0dfd 0x183a474c28f0591 0x115c23d48eb8baa) (w 0x17ac2cc846a91db 0x18d43a486df11df 0x146438987150c66 0x23c62ae83930a7e)) (q (w 0x1c42479c5990c1d 0x23de39288f58e8e 0x1b9247cc2850549 0x1d4c34948fb8ea6) (w 0xadc47fc64d11fb 0x1d12480c2850236 0x241637e89038e8e 0x19ac0df49078bd6))) (q (q (w 0x2426005861d0c3e 0x242e2d585b50a65 0x1932486c0eb0235 0x244623d890f91f6) (w 0x1a6c307859b056d 0x1bb431986370eae 0x168423d49138dd2 0x245e14282b6922b)) (q (w 0x7a48cc45708d9 0x1d4248dc0cf01ae 0x3ec00f491d8ea6 0x2486042891f81ea) (w 0x123624685a90925 0x17ac249c9030e49 0xbec15249238b1a 0xa5c14a813c924b)))) (q (q (q (w 0x24a630a885c924f 0xd3c111492b917a 0x654096492d8692 0x1b943a986d8925f) (w 0x1a2c39e86609263 0xa8615081471267 0x24d631d87310b45 0x21aa49bc7470d55)) (q (w 0x1bea49cc8e70c2a 0x24f63a8893b8ea6 0x24c4237493f89fe 0x250e39e868a9283) (w 0x13fa4a2c6fb09fd 0x251e35886370e06 0x1a1a4a4c93911c9 0xd34429494b91fa))) (q (q (w 0x253e2ce8516929b 0x1bf44a8c7470db5 0x24ee49d86e492a7 0x18c44aac6fd0a01) (w 0x256634982b492af 0x18424abc9570db5 0x1c0a4adc63b0ea2 0x257635887038e0a)) (q (w 0x4c24afc9370d11 0xb2216bc4a705ae 0x175430544a78b8a 0x258e39e86dc92c3) (w 0x11c60a384710cc2 0x1b8431b868f054d 0x259e2cc860a92cb 0x18ec4ac496988f2))))) (q (q (q (q (w 0x88a4b5c6fb12b3 0x6ac0e081c9118a 0x25be19d860e92db 0x7a402f49718baa) (w 0x25d63a986a892e7 0xd8a32cc7410cb1 0x25de3a8863b0d52 0x128e25284a309f9)) (q (w 0x5a227ec8fd0d51 0x191c0784979831a 0x25ee13c82228c8f 0xa9a4bec18d02d5) (w 0x156c302497f850a 0x1d4c3914981896e 0x12f426483d29307 0x261e27e8362930b))) (q (q (w 0x1b4a331c6370cc5 0x8541e986810df2 0x262e0f282ca9313 0x25a24c6c5bf0b99) (w 0x180a20cc419083a 0x18bc341441d8642 0x25a636a8683842a 0xb124c7c8f308f1)) (q (w 0xcb4301499183ca 0x26562f082229327 0x209a324c73b0c91 0x88a4cbc7b301aa) (w 0x1d1c3444999846e 0x1fe4443801e9337 0x1b84382868e910f 0x25964b2846e933b)))) (q (q (q (w 0x1cac36f499f850a 0x145c23789a18e2a 0x79c2e185389347 0x269e0ef82c4934b) (w 0x18424bac9750ea1 0x255c239497792ee 0x26a638286e092af 0x8124d5c34d0591)) (q (w 0x183a4d6c1ab035a 0x16dc16549af8bb6 0x177c25a45a98b52 0x26ce26983e49363) (w 0x8524dac5a108dd 0x260c3a846818d02 0x26de0f482069307 0x4e623281390969))) (q (q (w 0x26e613c81c10411 0x1a524ddc8f308f5 0x9cc10349bd8c62 0x1f8c439891e937f) (w 0x132c0a3491f81fe 0x270e2e282ca9383 0x27160d681af0fa2 0x271e0cd832706f1)) (q (w 0xae227ec4fd06c1 0x1d224e4c63b0d26 0x17bc15289cb9286 0x1d224e6c4cb0612) (w 0x272c2f749cf8e7a 0x274e26585ee93a3 0xbec457861510b5 0x12b42f249d58612)))))) (q (q (q (q (q (w 0xad210fc21f043a 0x157444a44ad8676 0x275e2f785ed0986 0x276612d825506dd) (w 0x276e06980cd003d 0x13f619d84fd0569 0x156c2ae851f0f2d 0x277e49b874493bb)) (q (w 0x27864eb89cb0545 0x15d24f1c1e71019 0x12bc27849e5880a 0x5c40b48429095f) (w 0x279e31c874e89e3 0x27a617d817f09f9 0x5c24f5c5a10549 0x1bb44c749ed82ea))) (q (q (w 0x1a6c31986370eae 0xcec27182b50d2e 0x27be39e86e8931f 0x16844b784790eae) (w 0x263e271898f0b36 0xd924f8c5bb0b9d 0x1cf436149f385f6 0x17b24fbc6ff13eb)) (q (w 0x1a5a4f3c69d13ce 0xad434bc7570e7a 0x78c3c249f98c1e 0x27f639d862493f7) (w 0x15d24ffc00b0cfa 0x280628e85210482 0x15d411d82410411 0x28162f285b89407)))) (q (q (q (w 0xc6618c832b0445 0xf4c00589fd0d9d 0xb2417185e493fb 0x13da503c2970b72) (w 0x24142f74907920e 0x1e12505c5011413 0xa8a506c78903ce 0x165c28a4a0f850a)) (q (w 0x284e27184789423 0x285636d87470d81 0x126c2e74a17878a 0x16ec50dc4751433) (w 0x134c25a4a1d8a4e 0x5fc3bf8a1f826e 0x4dc3bf4a218bbe 0x140425b84c5096a))) (q (q (w 0x1e2419d8a2112d6 0x16e4141878503ce 0xe1c1f284610bbe 0x1e7429681db0b76) (w 0x28743c983ad0f22 0x111c3d186150f16 0x79c256878892d7 0x1e5c2b5851c9443)) (q (w 0xd8a511c38d0726 0x15ac28f4a258676 0x16ec24085ce944f 0x17842dc4a298a4e) (w 0x88c516c2991457 0x147c1ce81c5003e 0xad2517c56b0a3a 0x1b6c2374a31850a))))) (q (q (q (q (w 0xf14519c6c10c62 0x28bc3cb853f146b 0x16ec1d2838703c6 0x111c3ce805d035a) (w 0x149c29687911446 0x1e4c4b58a290f0a 0x63c0b8496b943a 0xc6c19782229447)) (q (w 0x26ce26a89b29453 0x7c2b880390819 0x4d406083e50446 0x26cc5148159026e) (w 0x7c2ef8138946f 0x28dc044808507ca 0xdc1224a399366 0x17840608223003e))) (q (q (w 0x1004054860502b2 0x28a451c844f07fe 0x26cc0d6825d013a 0x91413d87848153) (w 0x304111801f006e 0x100430281590bc2 0x26cc228844f07fe 0x28ee3ce8a29070e)) (q (w 0xaf251cc79d1471 0x1e24311833b0c8e 0x1e1400581e70c42 0x1914050806700c6) (w 0x1c0431d86350d26 0x1e343c081db0df6 0x5ac17083548143 0x1916070862382e2)))) (q (q (q (w 0x7a323c789057a 0x4cc11183e5011a 0x5c40b58351026e 0x18c005408d8222) (w 0x23f435f406380ce 0xcec1e38647147b 0x1894046878900c6 0x13941e986cf0c4e)) (q (w 0x140427f84c108d2 0x61c51b80810142 0x28ec51c875f04de 0x1e040ed81ad074a) (w 0x1e8c3c5878d0f36 0x116c22c85a1088e 0x1e743c983ad0152 0x2064fd838700ba))) (q (q (w 0x18c046c62f0c59 0x13941e983c70daa 0x140427f84c108d2 0x116c22c86bf0df6) (w 0x76c15a8a0c80c7 0x28419d8a0c8143 0x1d7c031863b0d26 0xe940408175031e)) (q (w 0x28743c6879b0f02 0x111c3d186150f16 0x18e3c8896b0b42 0x18ec3498a210f09) (w 0x13140bf85010df6 0x25ac2d080630efe 0x18543c587a3088e 0x2792031c79103b6))))))) (q (q (q (q (q (q (w 0x147c10485210476 0x5d44ab40818392 0xb8c16e861906de 0x7c24082990b72) (w 0x7dc0e585cf0143 0x15bc20282230a42 0x1740d683871406 0x173c050822288d3)) (q (w 0x147c0fb81c50396 0x1740d6838708d2 0x1e443d084c30f3a 0x28429f87968143) (w 0x16644ee85ea8adf 0x18c436d874508d6 0x1840fc83c70d82 0x1e8426183a50ade))) (q (q (w 0x5d44aa456f8f22 0x18643a2836f0c62 0x174c17182dd0bd6 0x7c24082990b72) (w 0x72c2ad85cf0446 0x148428e81f7038a 0x18b61c683930f2e 0x1740d683870ade)) (q (w 0x1e443d084c30f3a 0x6b41c3862c8adf 0x1e84261879d00ba 0x7e405087968c5b) (w 0x16642f589dd0aba 0x18c436d874508d6 0xe9431683c50d82 0x2863c887a10986)))) (q (q (q (w 0x11ac0fcc59d0a25 0x18b631886db0e22 0x78c223856f0141 0x1e4c29685270b76) (w 0x15be14a85b88143 0x1e12317c38d0a39 0x18e50e80630142 0x13dc2f585850c15)) (q (w 0x18cc37d87430eae 0x28637286e90c76 0x1c14376464788f2 0x7a4aac69b0dd3) (w 0x183a4b5c0d901a2 0x88a4eec3330ba6 0xcec51849e5852a 0xed424285ce93f7))) (q (q (w 0x149c02e85bb070e 0x16e2031c0630852 0x13142364a0d8bbe 0xf942b882229443) (w 0x181c30185df0bc2 0x172a51cc9b31452 0x28fe2938a3b8b76 0x17542f7406380c6)) (q (w 0x290e22384fe9483 0x17ac522c9050a01 0x29264ae8360948f 0x13ea525c39310bd) (w 0xe1c1da4a4d92a6 0x29462ae8846949f 0xd82529c45708f1 0x295e1528a5592be))))) (q (q (q (q (w 0x61452cc4470a01 0x282650484fa94b7 0xed252ec9e31081 0x255415c4a5f8852) (w 0x1b1e38286c692ab 0x195a530c18f02d9 0xc8c49646578c72 0x298e0c8837906ee)) (q (w 0x11ca532c44d09fd 0xe4c2354a678726 0x29ae4b1874894d3 0xe34536c5eb08e6) (w 0x29be28f85210ab6 0x1b842f7859908d9 0x1a3c31986370e92 0x299c4234a718d16))) (q (q (w 0x189c312800a94e7 0x29de17588f894eb 0x11b253cc39312ad 0x1d242d086330dba) (w 0x29ee53885ef054a 0x28562398a15078d 0x115c23689311425 0xa9c2d0846c94fb)) (q (w 0x140253fc6890db6 0x4d40b64a818306 0x2a164c7880e9507 0x29ea543c3931059) (w 0xe4c4234a8985fa 0x2a361f985ea9517 0x2a3e41081e71005 0x6b40f589e50591)))) (q (q (q (w 0x2a4e1c988129523 0x281a54aca8b03ce 0x7c1d083d907b6 0x281e28e851f0076) (w 0xaba54bc03b0745 0xb8c2dc4a99851e 0x88c54882951537 0x1a7254ec1eb035a)) (q (w 0x78c111469d8c72 0x2a861ab8618953f 0x2a9651f8aa38bce 0x204a553c55d1059) (w 0x2aae5368aa98aba 0x154c54e824114dd 0x2aac2e78487140e 0x6b42dd838708aa))) (q (q (w 0x179c296852700ba 0x281a556c1e70baa 0xe1c2e784870902 0x17ac2ad8aab140f) (w 0x11ac36e86330e92 0x1740d685bb155a 0x17542f3852d0a4e 0x120454e4aab83ce)) (q (w 0x173c2a98241090e 0xe3454a851d0a42 0x149c2dd82b11556 0x562555c4c30a5a) (w 0x27643d68223026a 0xaa40ba817b05d6 0x102c22385a10a02 0x2084500846d0812)))))) (q (q (q (q (q (w 0x6cc2a981ad1076 0x2ab628e85210482 0x1eac12e81350445 0x5d40bd817102da) (w 0x18644968a59035a 0x2ab44bf8aaf835a 0x18cc37e868b0dba 0x17ac3a287490c62)) (q (w 0x154c2ad81b30482 0x17542f3851d0a42 0x1dc1d0468b8986 0x71428f8209080a) (w 0x60c0f8876504f2 0x6b45578501042e 0x11ca556c4471066 0x1bf4557c6310db6))) (q (q (w 0xe1c4118aad1563 0xe3426185e700ba 0x18e43484aad8d16 0x1b8c348c97f0c73) (w 0x2ab453784730366 0x1a2c1c684c30baa 0x201413f80b6955b 0x1841fd84070ece)) (q (w 0x28541d081750306 0x29bc223803b12ae 0x1a2c1c68aad1076 0xe1c2e78485090e) (w 0x1a2e26185d5074a 0x294431987490bd5 0x168a528ca730dba 0x2852539c3810706)))) (q (q (q (w 0x940148aad888e 0x189c3128a730016 0x152c0d182150cfa 0x25fc1a080e701c6) (w 0x1a3c15a82b90bd6 0x18dc34987310e92 0x1b74370863b0c66 0xbd418382850db2)) (q (w 0x189626185d514f6 0xccc3b8827f06dd 0x1a5409082b50306 0x13944fc46278c9e) (w 0x1b2c10a83d30682 0x46428047318cf2 0x1a5437e86270572 0x19ac0df8a7f0c62))) (q (q (w 0x27640f887310c3e 0x230c3dc8191088e 0xe541c9838f0fd2 0x11cc236837d08b2) (w 0x1740d683a50c4a 0xbac0ed8285139a 0x175453d82f5060e 0x27fc10a46258986)) (q (w 0x39c07181bb0c4f 0xad415c897f0682 0x18ec31b86930d1e 0x292c23986d90dc2) (w 0x217c3e9885510c6 0x29ec18382f50c4a 0x17540ed8a51050a 0x1b041e246258986))))) (q (q (q (q (w 0x1d1429f84470c62 0x20b45538a870bd6 0xe94555868b0c4a 0x175429685270b76) (w 0x2a9451f80630986 0xc420283a08c4b 0x724040851f0a42 0x87450381f08c6f)) (q (w 0xa4c1ec85b90bca 0xec00f83a108c6 0x6b41c3851d0a3e 0x4240b9468b80ba) (w 0x96c10f85e50966 0x6b40f8821d04ba 0x42c54e421f8bce 0x118c14985b9043e))) (q (q (w 0x14840e781d3003e 0x11ca10fc1ad0b76 0x18cc36e821f071a 0x156c31b85eb0e92) (w 0x149c02e83870aa6 0x175426185e70a5a 0xf6c345421f8c4a 0x147c01d81c90742)) (q (w 0x189410f84b38a3a 0x14b429385bb070e 0x27dc280421f8bce 0x12ce1c384b28d17) (w 0x207a398c4471501 0xe1c25985530c6e 0xe3429044b38bce 0x27fe53882a493b3)))) (q (q (q (w 0x2a2417e8a078b36 0x2854030846894a3 0xe9428f8521071a 0x29ce2f3861888d3) (w 0x1404171817506dd 0x18c414c86fd0b72 0xbac53f801f0446 0x6cc0e581f7038a)) (q (w 0x111c240846913fe 0x20e442985cf050a 0x79c0f18a7311c2 0xe1c10f84b3103e) (w 0x149c02e81ad0b76 0x28fc26185e70a5a 0xe4c50b8472843f 0x232c234c53f088e))) (q (q (w 0x19f633e82148967 0x17ac50bca6b08d9 0x11b42cc85ea94e7 0x144a53fc6d90e86) (w 0xe942594a818b2e 0x2aa42f54a898986 0x130c36e86330e92 0x1b3e36783d2954b)) (q (w 0x130c5528a9308e5 0x65c04e4a938baa 0xd240b9836f154b 0xabc4b681f70182) (w 0x26e4111496d8526 0x71c1578291005a 0x275c175896d003e 0x140437e86310e8a)))))))) (q (q (q (q (q (q (q (w 0x231422387b902f6 0x25ac2ea84c30726 0x25b60d685e70c32 0x1ee2553c3110445) (w 0x111c2ae895702f6 0x1b7431987490bd6 0x78c4b5896d08e6 0x173c24284871526)) (q (w 0xe1c54485d50c4a 0x149c02e81ad0b76 0x28fc26183ad00c6 0xc5c111421f843e) (w 0x277c2f943178652 0x18962cc85ee8653 0x1ca236ec6fd14b1 0x25b638087298e56))) (q (q (w 0xf124efc5010b2a 0xe4c29f850113ee 0x2aa64098a89888e 0xf12555ca791191) (w 0x232a559c3930a7e 0x172c49c81851512 0x256435f4ab5874a 0x2ade09b84b492b3)) (q (w 0x78c104827b0445 0x145c40e877b0366 0x4842ce806100d6 0x23741c981ad08de) (w 0x63c05481709573 0x3844ac877d0666 0x48408d85a100d6 0x207c0f3885308de)))) (q (q (q (w 0x136c47388e10f8a 0x1b6c37f865309fe 0x1b1431886330c6a 0x111c55986c10d86) (w 0x76c1d283870726 0x24e40c283ad00ba 0x2ad42628a3f1196 0x280a55ac5270b76)) (q (w 0x148420283a10062 0x118c5164abb8a3e 0x72c0e2801f0446 0x2af62628956945b) (w 0x14842b580390741 0x207c0f18a2d0a3e 0x6b42dd838711c2 0x239c296852700ba))) (q (q (w 0x111c4ab4ab5956a 0x1a243a3864e957f 0x2b0e47a86c09583 0x1b6c562c9b5054d) (w 0x2b263188ac78d12 0xfec203807f0161 0x4cc0cf40b18076 0x2c601d80b1003e)) (q (w 0x2c428e803703ad 0x177c1f2817102e6 0x206430a85b90bea 0x1d8c51187a88163) (w 0xd8c280826f098a 0x1a4c31d86a90df6 0xcec0588283056a 0x85c12e825b04aa))))) (q (q (q (q (w 0x76c0d681f1100a 0x1fe017807e8163 0x1ea41c684c51559 0x177c1f28a37081a) (w 0x7c14b85b90bee 0x11443b1806b006e 0x20641d28387015a 0x67e120823f046e)) (q (w 0x1ea40e784c51551 0x24dc56340df81be 0x1034137838d06c6 0x34422887631006) (w 0xccc1f280df031e 0x16e416485f70bbe 0xe941c3801f052e 0x90411f88190366))) (q (q (w 0x2acc56486c083af 0x204c54a8803047f 0x6cc22381d1039a 0x67c05480de839b) (w 0x7ac54e81cd03ae 0x61440c80b10562 0x18540d683a5100e 0x1204223807f090a)) (q (w 0x28fc2dd85cf090e 0x18c1d6821f156a 0xe1c02e85270a5a 0xa4c515822280ff) (w 0x26f456340b18382 0x167423740df9462 0x18c436d87110a2e 0x67e29f8ab30d82)))) (q (q (q (w 0x211c416833b01bd 0x252c25640df833e 0x2a1c54a828512fe 0x217a06fc1db01be) (w 0x37c4118a4b047e 0xe8428e40df888e 0x67e51683db0aa6 0xa4c05885590b71)) (q (w 0xe1c00f819f01be 0x1740d685bb074a 0x79c0d9852d0a4e 0x72c06f419f83c6) (w 0x1fc0f3819f038e 0x28fc30a85cf0902 0x149c2dd83a50366 0x1fe031821f156a))) (q (q (w 0x16e206fc6150b95 0x2a220cfc2af0bf2 0x7363d68847098a 0x74619d89870959) (w 0x36401c8521039a 0x1da20e6c1db074a 0x2194035822304f6 0x1841048269039a)) (q (w 0x276442f41d7835a 0x8fe2238ab3078e 0x9a41edc02d0411 0x18d4362823f039a) (w 0xe940eb81210ca6 0x5ec06c87ae839b 0xa4400f81cd030a 0xe1c0cf82830526)))))) (q (q (q (q (q (w 0x188a0e6c05d035a 0x21943d780a98152 0x75e0ba818502f6 0x194c206c72b0d89) (w 0x8fe090823f0bef 0x5b2054c18f0151 0xb9416f8173014e 0x9ec11185e10b72)) (q (w 0x18403582090ed2 0x82211fc865047e 0x1ee2052c0a7014a 0xf1c262838d0a42) (w 0x1bfc2238ab30a02 0x18d436286510c66 0x5b2053c1210ca6 0x17842dc82e505be))) (q (q (w 0x184104827b0446 0x27405480a5014e 0x6b41c3805d03ae 0xb7c0b940a5874a) (w 0x29e2f085b905ca 0x2562064c0c90535 0x111c55982850676 0x24de3b887650ece)) (q (w 0x24dc13d808b0489 0x17e42ef851f07ca 0x5cc06485b90bea 0x29405383550446) (w 0x1740eb823f03b6 0xe940d681cd070e 0x16e417282228117 0x17ec2fa856d096a)))) (q (q (q (w 0x296517851f07ca 0x14b40f381e30115 0x29843df408b8a4e 0xa1427e82fb0192) (w 0x20cc3bb83550b72 0x22c1108559109a 0x1740eb823f03b6 0x79c0f181cd070e)) (q (w 0xe940d685270a5a 0x20cc14281d08117 0x1b0c55940a7909a 0xa14356882d0c66) (w 0x88619d81d106c6 0x1ac55985f70241 0x29c0528221108e 0x8fc045826f089a))) (q (q (w 0x121c24081cd03ae 0xe941c385cf090a 0x14b402e81db035a 0x37c0f181e7075a) (w 0x25ba045c5bb0a4e 0x1a4c3a884ad0b36 0x61427f86fb0c76 0x2ad403f808a814b)) (q (w 0x16ec2e58063043e 0x63c3b1408b8a4e 0x744070826f02e2 0x29e19d82851202) (w 0x5260b8814902e5 0x52408480d9003d 0xe1c0c280a71006 0xe3455740a7900e))))) (q (q (q (q (w 0x2aa428085210dfa 0x111c0c287a9098a 0x15c455b83e48293 0xe1c40c89b30c0a) (w 0x75e3568362839b 0x91436182690c66 0xccc409808f1566 0x177c164851f07ca)) (q (w 0x2a740e685b10bea 0x173c24284870902 0x28e40c284470b76 0x7ac5148387075a) (w 0x2064293852d0292 0xba20e6c3a5035a 0x136c0534221826a 0x201412e825b014a))) (q (q (w 0xe940a481cd03e2 0x149c02e81db035a 0x2ad440384470a5a 0x22c03f8063043e) (w 0x1fe29385bb01be 0x11ba045c56d0a3d 0x5ec3d740a7871a 0x166c3074149830a)) (q (w 0x8fe4a8864e839b 0x17e630f861d0015 0x2a2230ec1e71039 0x1f0c46484c502f6) (w 0xe941c3896b0c6e 0x4d455c461f91ba 0x1b6c388865302da 0x18c431a83330322)))) (q (q (q (w 0x1b0436289590f86 0x2aac29f8ab3098a 0xa1422381db1192 0x2a940b94635906e) (w 0x88c496813b02da 0x2aec0e581c5003e 0x6b41d283870c6a 0xeb4296852700ba)) (q (w 0x18d60f1885111ba 0x7c496813302d9 0x1b1655d81cb038a 0xccc3448a7706dd) (w 0x2acc36089590c62 0x1dec13f86c51192 0x5d40bd81830f86 0x187c41b82850c6a))) (q (q (w 0x76c0d683a5070e 0x111c46e852d00ba 0x173c243848510a2 0x187e40e85270b76) (w 0x16ec30f86190b95 0xd341b7461f8a4e 0x1fc30e861e8c6b 0x11b203fc063043e)) (q (w 0x1a1a10fc6310db6 0x243c23e461f91f6 0x1a2622b80eb121a 0x11f2362c4c509f5) (w 0x8fc08d46db92aa 0x69c153471188da 0x16ec50c47518346 0xdba03fc07f0a4e))))))) (q (q (q (q (q (q (w 0x79c40f4777832e 0x194639e86508f7f 0x213608d88338d5a 0xa5417448dd86c6) (w 0x20e44c78a8e921b 0x1eb44c787c4921f 0x11cc1df8500926f 0x115c509494b8242)) (q (w 0x256626287ac92ab 0x4824c3c6fb1485 0xbbc4b449b380d2 0x9ac4b587b3130a) (w 0xd8c1b0850104da 0x21b43ee86a90df6 0x71c00f49699132 0x12b4141819f0162))) (q (q (w 0x13944b4863b0d26 0x111c40680a503c6 0x263c19d88910902 0x76c0d683a5070e) (w 0x228444d852d00ba 0x28fc30a8859030a 0x16ec2e7806300fe 0x29603f8a5d0a4e)) (q (w 0x2a2058c07f13c5 0x1ecc406876b03c6 0x121424382fb04de 0x224427e81d1075a) (w 0x2c4420898f050a 0x6142e780a5104e 0xe1c44d88591142 0x1740ed85bb074a)))) (q (q (q (w 0x185403f80630a4e 0x17d42b740a5947e 0x185440340a98446 0x18ec326811a8163) (w 0x6b44b5419f8d26 0x5ec2658a468adf 0x15bc44a87b30aba 0x111c44f889b0c6e)) (q (w 0x14b402e8387101a 0x149c45085d500c6 0x15be03f80a5113e 0x18641b781910f65) (w 0x174c16e82e3139a 0x88c24082990b72 0x7dc0e285cf003e 0x6b41c38abb0396))) (q (q (w 0x2104142889b00ba 0x6441b741f7913e 0xad417587b30666 0x175430c89d7139a) (w 0x227c0f38841050a 0x165413488a103b6 0x18cc34987450e4e 0x1b04361863b0c62)) (q (w 0x227c44a855d0d7e 0xff40b1815885bb 0x21c05b80ad089e 0x2784175836f125a) (w 0x1ecc0c882090366 0x175430c89cd04fe 0x184035876b1142 0x225429f82dd0796))))) (q (q (q (q (w 0x2104142844703ee 0xeb440681e703c6 0x209c51f8a1d1122 0x16ec1d2889b113e) (w 0x18c2968527035a 0x18e2b780a500fe 0xae419980e109e1 0x21c059407f856a)) (q (w 0x7de1a684f0814b 0x11fc16ec93b09fd 0x17de2fb811e8adf 0x156454e82190bc9) (w 0x138c40f46318b5e 0x6444934633901e 0x2574280463782e6 0x185448788228c77))) (q (q (w 0xe940ed88371052 0x149c2dd85cf092e 0xe1c0d6891b00c6 0x16ec2e5806300ba) (w 0x32c23347458a4e 0x255422382dc921f 0x29f2493c4e31082 0x1afc559495d898a)) (q (w 0x25ae24b85ce92d3 0x18c29389858b76 0x1d603a80ae937b 0x147c04584670151) (w 0xe7c1d0803b001e 0xe7e23385b88153 0x88c0ea8295001e 0x147429085f50ada)))) (q (q (q (w 0x13144ae84b293af 0x6b44ed44b38f52 0x203c259805d070e 0x18741ea80a913ae) (w 0x1741da83df074a 0x79c0f58063137a 0x149c2968745053a 0x20340d685bb070e)) (q (w 0x149c2dd85cb03ce 0x12ce4b583b48153 0xe1c2dd80a907c2 0x2a6031852700ba) (w 0x2d40568401089d 0x257654288048c3b 0x188c03d8921015d 0x61c49b8767015f))) (q (q (w 0x263c493817502fe 0xe1c1d281ad03b6 0x2bc3b6476786ae 0xd5c0bf81870f6a) (w 0x1db403d80b4815f 0x2bc1b1826904de 0x1ed40cc876c815f 0x13f41b182fb04de)) (q (w 0x1d4c35480af02ea 0xa1419d89fb0d26 0x10a40d687671086 0xe1c1da842d0842) (w 0x18c0f181db00ba 0x25744de80a90e8a 0x26f405483a503b6 0x28844ed87ae815f)))))) (q (q (q (q (q (w 0x255437287530db2 0x185442d885908ae 0x16ec0d680af0b96 0x26f40318527074a) (w 0x1fa057c05d070e 0x191423e407f850a 0x1fc34d87050dda 0x22c422b8853074a)) (q (w 0x28840c6893680ff 0x27ca322c4570dc2 0x6343be893704de 0x191438286b10326) (w 0x78c450807f02ea 0x1d1403183a503b6 0x24e440f88b10152 0xed421684290c2a))) (q (q (w 0x2bc2e5805d070e 0x1fe29385bb137a 0x1b6451089db0f85 0x115c4aa86e50ea6) (w 0x173c44f8497115e 0x27a2054c387074a 0x6b405440af850a 0x149c03188e700ba)) (q (w 0x4b203fc07f0b76 0xc244ff40a98326 0x1a4e060816a8c8b 0x17aa370ca550545) (w 0xafc1cf46e58aba 0x6344be84f10266 0x125c407439f870e 0x149c2dd81e70b9e)))) (q (q (q (w 0x243c2dc46ed80c6 0x5ac17080c90bca 0x18623a2c38709e2 0xf7c2168745032a) (w 0x6b424b88ab076a 0xa742f3805d070e 0x138c37687678b9e 0x14b429385bb09b6)) (q (w 0x1d9a455c07f00c6 0x1741c3896b14be 0x175405089548ecf 0x1bb43b340a18986) (w 0xe942dd88ab0142 0x1fc031852d0a4e 0x5fc0fb88588143 0x132c1848a0902ea))) (q (q (w 0x10b4318839f0f66 0x125c1da83df0852 0x1741c385bb0b9e 0x179c031852d0a4e) (w 0x2bc3d941f780fe 0x1d140ca818d10b2 0x125c1da83df085a 0x76c2e7889b1082)) (q (w 0xa7402e8387035a 0x1741c384b2815f 0x16ec0fb80af0852 0x179c031852d0a4e) (w 0x2be050807f0baa 0x2bc271896b1121 0x18c29385bb0142 0x2be14d8a048143))))) (q (q (q (q (w 0x7de17382e50b71 0x7dc0b782df1535 0x3f407a8467015e 0x4941da83df085a) (w 0x16ec0d685cf092e 0x14b4293805d070e 0xa7403f85e700c6 0x122452f40af8142)) (q (w 0xed2092c05d070e 0x49405783e101fe 0x18c02e83870142 0x159418385ec8143) (w 0x1f140c68744815f 0x76c36d864501c2 0xa742f383a5035a 0x2284458845711c2))) (q (q (w 0x22842618853050a 0xf7c214842d0f7e 0x2842e78497076a 0x149c02e83870b76) (w 0x28603f80630a5a 0x1d2092c4c314b1 0x97404e4075810a 0x1754271864685cf)) (q (w 0x209c26184571072 0x28403f83a51052 0x6b448d407f937a 0x2a9a050c05d070e) (w 0x28403f439f863a 0x132c483406380c6 0x138c223855d0baa 0x224444a88a10f66)))) (q (q (q (w 0x18e0318a3e80ff 0x22fa050c4050a3d 0x133c32243b580c6 0x12262ad824487c3) (w 0x1452259c0fd0591 0x29ac2f746318b3e 0x191618484cf1232 0xe7a323c3ad0935)) (q (w 0x1bb61bb837304ee 0x16ac300851b055d 0x146e2e885cd0b4a 0x18042d88237055d) (w 0x133c23647458476 0x1efe4c185928ecf 0x141c29b489b8c16 0x1c4a455c5bb0a82))) (q (q (w 0xb6419848e1939e 0xcc601b80d91532 0x2392487c0371531 0x11b248dc5ef0baa) (w 0x88a490c8ed1262 0x11ba493c3130646 0x285c2f749319496 0x17544aec4cf126f)) (q (w 0x17de2fb83ca931f 0x26f602d805d0595 0x14ca4e7c42b0b05 0x1cf439349d78a0e) (w 0xde41a5892693b3 0x1cf438949db86ee 0x1cf64d085128e27 0x11ba44dc5d51135))))))))) (q (q (q (q (q (q (q (q (w 0x17b24d0c457150e 0xe9429d49e18aba 0x27a61df851893c7 0x149e24885270595) (w 0x4b238ac72b0e29 0x15042e7472b805a 0x276436149f38b76 0x276612a83768d87)) (q (w 0x27fe18e839f125a 0xdcc1bc827d1259 0x9dc0498266940b 0xc741cf89ff125a) (w 0xe9429b49ff940a 0x7ac1634a0983b6 0x288e1a38222943b 0x2662515c5770a61))) (q (q (w 0x124c2ca499984ae 0xc429044938bd6 0x28be2da82ae945b 0x112c1e64a378a3e) (w 0x236046800a9473 0xb2a51fc5d50925 0x24c0b84a4783de 0x297604880b494ab)) (q (w 0xb2a52fc25f058d 0x298614788e904b6 0x29f62d285e10446 0x1aca542c5c311d1) (w 0x9740b846b38d6a 0x1652547c353058a 0x115c4c74a958896 0x2a9606185b8953b)))) (q (q (q (w 0x2a9e00a800d01b5 0x88a554c059058d 0x2482555c325062a 0xd34162492188ae) (w 0x2ad61c988c8955b 0xa6a173c05505cd 0x15642f2429b835e 0x16062aa85808ab3)) (q (w 0x14221dbc387076d 0xe2423345098716 0xe861c283a088cf 0x7c21d1c3850745) (w 0x6b40fa41f1835a 0x7ce0d681f283eb 0x15ca2c1c5550b05 0x154c2ba45738aa6))) (q (q (w 0x7560d581d48aeb 0x23a20ecc1ab03b1 0xe1454b45e58b7e 0x32617280c891d3) (w 0x2662172c5bf0b95 0x15544e749998356 0x15a62a58568939f 0xeaa0eec1a503b9)) (q (w 0x68c0de43ab86fe 0x14162a78504837b 0x12ca0dfc1a3037d 0x66403a44b38b7e) (w 0x1d16195874480eb 0x280a548c5c31521 0x65c50245538aa6 0x106627484189407))))) (q (q (q (q (w 0x24224ffc19713fd 0x18ac00549098346 0x1886310800a8c57 0x852005c6290015) (w 0x19ec10a46298cf2 0x85633f82148cf3 0xf4a33dc6cb07a5 0x1b441e9467f8d9a)) (q (w 0x1b3636983d28d97 0x107a1e9c6d507a5 0x1bc4254441f8dae 0x1b4638485048953) (w 0x1412369c70d0a09 0x1ccc2d145058e16 0x1b5e39c85a28dab 0x168a378c7370b45))) (q (q (w 0x1d4c20f45a38e6a 0x12a63a984a8883f 0x195236ac7470da9 0x1ad433246558e0a) (w 0x1ad639f86b68ccb 0x19ea314c73f0c51 0x1d04310467b8e7e 0x19e63a086788c43)) (q (w 0x19b233fc7410cfd 0x1cec339466d8e76 0x1ade39d86ba8ce7 0x2a35dc73b0da1) (w 0x1c8410a400b8e42 0x1b2e39086ca842b 0x1b32315c6f90c55 0x1a9c33b46cd8df2)))) (q (q (q (w 0x18fe353863e8cef 0x7a334c6a70cd1 0xe2400f43dd87ba 0xe161c2801e8713) (w 0x7a353c7d9003d 0xdec00f46d19106 0xe1e1c3801e86f7 0x7a1c5c38b003d)) (q (w 0xf8c00f43d787ae 0x1be6405801e87c7 0x7a382c87b003d 0x215c00f470990de) (w 0x1c36445801e8e17 0x7a390c88f003d 0x20fc00f473390e6 0x1cde43f801e8e6b))) (q (q (w 0x7a39cc78f003d 0x1ec400f473b90ee 0x7600e83e4803f 0xf92009c01307c9) (w 0x6c428440198032 0x3260d780c887cb 0x1b42284c1a10d4d 0x1f6c1bd46a78fea)) (q (w 0xe2e0d8838a86f7 0x1412368c1a90da5 0x6a435d45058352 0x1b4e3e486f88d77) (w 0x1c2237cc7eb0e09 0x1f5438547058fbe 0x1c2e3fe870c8e13 0x1cca386c8010e41)))))) (q (q (q (q (q (w 0x1f4439a47218fc6 0x1cd63f787368e67 0x1cea39bc7830e71 0x1e9c00f47398fce) (w 0x1cee54882c4803f 0x1c22040c5470101 0x189a39fc10101ee 0x221a313c289050e)) (q (w 0x23640098019003a 0x40407b83848e83 0x79c2e1853681ef 0x1d4e34e82b68e8f) (w 0x157454a478f8eba 0xea453a47b184de 0x1f6623d847f08be 0x23b23efc3931195))) (q (q (w 0x9f451147e39226 0x202e1bc837304ee 0x2b241fc34b06ed 0xaba42bc25704c2) (w 0x11644fe486f806e 0x111c1e6487388b6 0x8fe11f847290ef 0x21fe262887b8242)) (q (w 0x145a345c68b0799 0x9042b948838366 0x180430182af0812 0x1252300c5a50b56) (w 0x26d4152488b89b6 0x2652447c99b12a2 0x265630386030476 0x88a4daca0714f5)))) (q (q (q (w 0x29d24fec27d04ee 0xccc1b74a0581c6 0x288e26a8158940f 0xf4a4d7c4df135d) (w 0x163a53dc43d088a 0x287a548c54b0a9a 0x177e2ef84ed08c2 0x192e079800b0c95)) (q (w 0x1c76366871d0ad1 0x13ea50fc4e507a5 0x12e426f89af127a 0x2a5e14682b6952b) (w 0x4444d54ab781c6 0x2aee26f84fa9573 0x23cc2364ac78972 0x1bf437d8951123a))) (q (q (w 0x85434f4ac989f6 0x12f455d4acb861e 0x1da40c787ae897b 0x2aee36183cc8ed3) (w 0x2b3627784ed0e81 0x4c00c801d0e11 0x2b462cd82b4959f 0x15e42ee84c11311)) (q (w 0x26bc308860f09ee 0x2b562ad858c95a7 0x2b5e04880870159 0x1fa2222c4450a01) (w 0x2b660d181a90a2a 0x144a502c0e71409 0xe0c43c88890aba 0x130c2804adb86fa))))) (q (q (q (q (w 0x2b7e2ea89e095bb 0xb441a282150d49 0x1a962a885ea868b 0x221a570c5d90bdd) (w 0x1832571c109021e 0x11aa572c24b049a 0x1842573c38106fa 0x1832574c24b049a)) (q (w 0x2b92575c5510a9a 0x92e125824915a2 0x2b82352c54b0d49 0x2a042f542f185e2) (w 0x11cc1cc887295a3 0x2a62570cae708da 0x15343054aed8642 0x8a42f64aef8aa2))) (q (q (w 0x2a042f642298ace 0x2bc601d83849503 0x8a62b38a110451 0x1be205ec0bd08d9) (w 0x159e009801d0032 0x2bc2508c6550235 0x21945674af18356 0x2b3e28885ea90cb)) (q (w 0x3ca579c4e50c1d 0x153c2894af58c92 0x17743064af78a96 0xeac35b86ce95f3) (w 0x13fc4fb83cc95f7 0x29560c78a5493ef 0x13fc38386570241 0x1944356836095fb)))) (q (q (q (w 0x20ce419812095ff 0x2c0626a84d30e81 0xf32581c5e10c09 0xf22582c653081a) (w 0x23842894b07872e 0x2c262bb860a91c3 0x1b32585c41309f5 0xaea586c4e509be)) (q (w 0x1b3a587c11f11fe 0x2b22588c4e509be 0x13bc4324ac9898a 0x98c1cf4b1389da) (w 0x65c50189ff0dda 0x27fe22489f68ddb 0x2c560d781ab055d 0x14da0a8c15101b5))) (q (q (w 0x214258bc4950b66 0x15743164b198986 0xc7c58a462d8986 0x23f415b47a78f4e) (w 0xca41b24b1b8d52 0x7c2180c3010aca 0xca629b853104be 0xf920ebc65103ad)) (q (w 0x254c23643e58aae 0xe2258fc4fb163b 0x24f43054b2188c6 0xd4c50e4b2389f6) (w 0x2c9604880ac943b 0x23c2593c4250b05 0x105427f4b298986 0x1cd2595c439078a))))))) (q (q (q (q (q (q (w 0x2d405b8091010a 0xf12596c18f01a2 0xeaa597c37f06fa 0x2cc61e683c500ca) (w 0x2ca585cb0b0a01 0xb1a015c0b50056 0x8c40de4b3383be 0x2cde1cd8472966b)) (q (w 0x17b259cc3b50a65 0x31c2334b3b85fa 0x16f424b85cc818f 0x2cfe22384f6967b) (w 0x1b125a0c18314c9 0x98404e46c582fe 0x291a130c16d02d6 0x2aec3d84a478b86))) (q (q (w 0x157454047b18896 0x1bec47d847a9577 0x4142474b4389f6 0x97c29781f2968b) (w 0x24c0b441f380ba 0x2d2630a85cc968f 0x12425a5c8fb11d9 0xeda5a6c1050b52)) (q (w 0x118c248848f0852 0x25b428044298b7a 0x29142f94b4f8b26 0x2d4e19387a896a3) (w 0x18125aac9511441 0x17744c44b578ada 0x184430784170af6 0x2d6647d891d08f2)))) (q (q (q (w 0xdba04ec09d02e1 0x18c29943238646 0x141c28e4b5b8a62 0x2d7e2ad8b5d8a82) (w 0x22aa52fc26314bd 0x2aa42f24b6183de 0x298a554c28f0b7e 0x2d6a189c31313fa)) (q (w 0x2d8e2dd85410a0e 0x2d962dd85410b95 0x2325b3c5790c15 0xf4c3ec80e501d2) (w 0x106420f4b698d9e 0x247447d8579074e 0x107e4c1858c8833 0x28e2189c3131405))) (q (q (w 0x2d2c3264a3980d6 0x2dae39e846e9697 0x7e42374b6d8726 0x137422e8b4283f3) (w 0x3ac23e4b6f8976 0x2dce28385b896e3 0x46a43fc17b10fd 0x130c573423f847e)) (q (w 0x2dd60c2811a95cf 0x244a5bbc4c508e5 0x22325bcc4e30676 0x2df647d8b7b9426) (w 0x21e45bfc57716c5 0x1d6c43e8ab30c22 0x138c3624b81881a 0xdf41c0846e8d8b))))) (q (q (q (q (w 0x2e164ce82a49707 0x2e1e16d831f0279 0x1bba5c4c5c10921 0x18e415247538ea6) (w 0x9a40ff88089717 0xcec4fd836303b6 0x195c0908061111a 0x1b8c0d986b30d3a)) (q (w 0xe040c2846f133e 0x18e438c4b8d86fa 0x2e460ca8372971f 0x2dda5c9c95316ed) (w 0xd825cac6ab12a2 0x111c5974b979636 0x21f42a28808965f 0x2e6e2de85cf1733))) (q (q (w 0x1bc25ceca3b10f9 0x17541c18381050a 0x2e862a38808973f 0x123a5d1c639054d) (w 0x12325d2c48b00b6 0x2ea60878ba7875e 0x1e325d5c5bd0b95 0x16f42e78497171a)) (q (w 0x2eac30a885510ea 0x26a45cf888c971b 0x2e7e1be838108de 0x173a4b5c5bd12d5) (w 0x10bc2c14bab8b7a 0x7b629b853103da 0x2cba5d6c10f0929 0xdf41c0886d1466)))) (q (q (q (w 0x289c1d08520975f 0x2ece29f8ada9763 0x144c5dac8f70b19 0xf145618ada976f) (w 0xdf41bf88790a7e 0xe041bf8b7a95b7 0x25c6271897096f7 0xdba5becb7d0d7d)) (q (w 0x16bc5d24bb9925a 0xa1436a45af8b4a 0x80412d8376974b 0x2e9e0818ba69777) (w 0x11ba5dec5070a41 0xcec15b4bbf970a 0x2f0e0758bc1850a 0x112e137844b0b25))) (q (q (w 0x2e725e2c5450b9d 0x2ecc43c4b999732 0x182c43e857716c6 0x1b9c37488f50eb6) (w 0x138c1c0837f08f2 0x222444685d510ea 0x2e025cccb990c2a 0x21b437586e9088e)) (q (w 0x138c1c0837f08f2 0x20f443a833b1703 0x21564468b9910aa 0x141c03080811011) (w 0x103443e8825078e 0x2b9c56d86df173e 0xdf4440837f10da 0x111c2f38875107a)))))) (q (q (q (q (q (w 0x2ebc43a4adb90ea 0x2e6601c83a095cf 0x2e760e48521144e 0x21b249fc93f0c21) (w 0x141c5ce8825171a 0x14f429f880910f2 0x2b6c444887d15ce 0x20f642a8871107a)) (q (w 0xd8242ac4db09fd 0x7a4102486d82fe 0x2b6e0bf8a569113 0x123a41ec83d1109) (w 0x79c1024ae788c2 0x2e7e2df85ce971b 0x22145d0883d110a 0x2ece07e883c975f))) (q (q (w 0x90439d83331701 0x2d74290887510e2 0x2ebc44084970a82 0x2234283883d1766) (w 0x2cba5c0c87d110a 0xe041bf853f16fa 0x2e6a5becb8110f2 0x2df44388885092e)) (q (w 0x79c1654b7d90ea 0x13c0288b4c9703 0xa0c1524b4d8b8a 0x2dec43a4b9b8592) (w 0x1034597887496f7 0x173a597cb7b0dd6 0x125c01c83a31742 0x16fc5be8b2f10e2)))) (q (q (q (w 0x2e344044871907a 0xe8c4748031165f 0x21f429e8b7d107a 0xec59743a390e2) (w 0x23a629e883d0062 0xb1414a82630445 0x1f6c0f381c50596 0x147c404883d1102)) (q (w 0x23a407b83a1080a 0x21f41d18b630a0e 0x16fc438853d10ea 0x22145be883d0fb6) (w 0x4ee09d82e88747 0x2c823edc9150571 0x1704246848f0766 0xecc0488972891b))) (q (q (w 0x21c612c8582891f 0x22060e48291055d 0xb1a474c27312f5 0x170452749738b86) (w 0x26224bdc5330a6a 0x752590c33f0682 0x141c3a34b2f8076 0x130c2ea8b2296f7)) (q (w 0x88c5148b029647 0x6400e87369607 0x1a4a3cec79d0026 0xb8409e4693817e) (w 0x3ac48a82b685c3 0x7fa5bec8fb11fa 0xa925d0c037005a 0xb840b546278c4e))))) (q (q (q (q (w 0x175418489d285c3 0x2dee2a18b7a93a7 0xc1c15182310be5 0x1fb2118c9031336) (w 0x1aa41af4baf8b76 0x694256833b11fa 0x2fc2844bb3834e 0xb1c0ef8319121e)) (q (w 0x1fcc0d085e51552 0x1fb25e3c5bf051e 0x4342844bc98a8a 0xc645e5c90f017e) (w 0x2f360d087f306a6 0x14241f282e31549 0x7040f281e70446 0x16fc14787f30342))) (q (q (w 0x16fc5e682cb0f8e 0xd4c18c82af121e 0x2a9614781a10fe6 0xabc55281c90f8d) (w 0x1fcc0d083530632 0x2f1c3e34aa5851e 0x3642844aa5954a 0x5e43d28bc7821a)) (q (w 0x2fc5e34bcd817e 0x2bfe57f811a978f 0x1e941818bcd01c2 0xccc55287fb178e) (w 0x8e40ff4aa99552 0x2f3611c8ba0978f 0x1fa2198c2c30662 0x2f3e0d1854711e2)))) (q (q (q (w 0xb1c5e8c1e70fd9 0xd5c2df828f0662 0x2fc5548509121e 0x1f1a198c7c7154a) (w 0x2cca284c4c3179e 0x2f2c1cf8aa98696 0x68419887d30f8e 0x6862df828f0fe6)) (q (w 0xa3c0d08bd10595 0x24620d0c7c70b7e 0x130c22b89350db2 0x173c24b87dd0fc2) (w 0x1e042df81a9034e 0x1fec3ff85d50342 0x17aa198c7e5154a 0x3543a587a50996))) (q (q (w 0x1fa42ae8ad90e2a 0x1fb4198853d0a82 0x1e043ff85d50fca 0x68655287fb0342) (w 0x262a198c3930a2d 0x68c19847f38226 0x2a963f4898b8352 0xb1250ec5c31439)) (q (w 0x1fda599c1df06a6 0x7ac4eb41a18342 0x259e4b3847a93af 0x172a5e5cbaf0b95) (w 0x1fdc3e38baf1792 0x123e038848e975f 0x2f262dc85290929 0x69c0d286990959)))))))) (q (q (q (q (q (q (q (w 0x296c260871c979f 0x125c3ee87811316 0x16343e385450b9e 0x138c27287e1088e) (w 0x1c0c3ae8611135e 0x1ca4256869b0d3a 0x69c0d28bcf0e2a 0x179c3f887d7041a)) (q (w 0x1f4c19d85bb0fca 0x6843e78baf0c2a 0x1b34350830e9317 0x1d741b189af02fe) (w 0x2ecc47e869d0d52 0x8340d381a5095a 0xa743f887d70426 0x1f3c19d87e50bce))) (q (q (w 0x2b642c3855f0342 0x2ebc2bc86150fa6 0x262c2bb8b630fd2 0x1a74256420d8fca) (w 0x18543e9820d0e32 0x6843e781a7034a 0x1ffc3f687f7175e 0x1fa42838b9c841b)) (q (w 0x8343f6853d0a7e 0x1a5c306420d8f8e 0x10141d042138676 0x1732350c031061f) (w 0x262e10685bd0c32 0x1e043ee81850249 0x1fec1ab898b092e 0x12b434d8703041a)))) (q (q (q (w 0x69c0d087cf0ffe 0x1fea092c7e5034a 0x28da0d0c20d0a12 0x17bc2f582eb0ab6) (w 0xc7c5178a6e8a13 0x1c0c52c817b0f4a 0x1f1c0e485090e9a 0x130c0d088f10fd2)) (q (w 0x68c24b87810fba 0x1ffc2ea81250fa6 0x173a092c20d0ff6 0x1f742de81250342) (w 0x17543ff41258fca 0x11b436c81a1926a 0x6a40d384c308ae 0x8343fd81250fc2))) (q (q (w 0x182a092c7dd0fca 0x24620d1c5d509c6 0x1124280420d8986 0x148420285528a13) (w 0x6545dc47a58a3e 0xc46188888091e3 0x1fda0bbc1770241 0x10ac5274125824a)) (q (w 0x1d443e5498b8a66 0x7a45274a37824a 0x1f2c343875095b3 0x6a40d381a1024a) (w 0x15ca0d0c7dd08ae 0x1fa20d3c40b0486 0x11120d4c7ed16f6 0x126c5cf42438982))))) (q (q (q (q (w 0xe941c981a8888b 0x27ec4aa846f0f9e 0x1a3c47e88fb1352 0x115c0d28a370d0e) (w 0x1ffc3e381250f96 0x2ebc30a87e50fa6 0x1f740d087fb0fee 0x6a62ed86d48343)) (q (w 0x8822b9c5c313ad 0x130c4da4751852a 0x6845d587e08f9f 0x14f42a38aa493af) (w 0x2bd45884aa58fba 0x13fc26087ff13f6 0x6142238a5b0236 0x275c24b87e50f02))) (q (q (w 0x1f5c0048007034a 0x1f8409287cb0fe2 0x1a1c47e87dd0342 0x2a9434787030caa) (w 0x1e34687150f8e 0x11cc1c68b5d0fd9 0x17ac2ad855d0fd2 0x1fec3f285d50986)) (q (w 0x2a945e586150ffe 0x26a434687150fba 0x1f4c31c874f0d1e 0x1fdc51b87c7000e) (w 0x2601d83a0800f 0x32409b85590b71 0xe8c3c6412583ee 0x6961c185048343)))) (q (q (q (w 0x1b421d1c3830d75 0x16ec5ad43838706 0x1aee2dd8b728a0b 0x123a368c5c50fe5) (w 0x54214448f821e 0x1c762a5871c8853 0x2af23c0c2731775 0x170c293478d82f6)) (q (w 0x8a611382288a4f 0x1ec2180c26d0601 0x13a420c47b18a7e 0x1f1e2e08bc88833) (w 0x2b223e5c5471739 0xf5422847d382f6 0x169c29c445188a6 0x10ec20c44538a6a))) (q (q (w 0x14d60e08aec8833 0x546006801502a1 0x14e625c84c107a5 0xacc04683831269) (w 0x11ec47583a901da 0x20f447d891d08f2 0x11b23ebc0070562 0xe4c1ca87d70db2)) (q (w 0x15741c147d788ae 0xd0411986f10d06 0x17ac2f782b305a2 0x1d3423d88eb15de) (w 0x1b644d488fb123a 0x1c22b87d708d6 0xace0dd82a68467 0x1f5e47e88fb0fb5)))))) (q (q (q (q (q (w 0x1f6e1538b8f0a2d 0x1cfa3eecb4b0235 0xb4c15a473f81ae 0x15745a847e185a2) (w 0x23142b347e5888e 0x1fa6072847a8acf 0x1fb603981e50409 0x13ae33f86f709d5)) (q (w 0x16741c8855f0a25 0x5cc0c6813c8def 0xa3415c413d82e2 0x5f43bc428d81da) (w 0x1fce0f485488fe3 0x1fde12482510b25 0x1c723fdc59916cd 0x1c762c685930456))) (q (q (w 0xcec1428b1b06bd 0xad402280f08fff 0x1efc30840f1856e 0xfcc2b08988856b) (w 0xfce00385170a2a 0x1c27384e91311 0x23160038ad28f7f 0x2a2fcc0070bf1)) (q (w 0x1c310400b800e 0x21ce00388728c43 0x29d2046c0070119 0x1c31549d7800e) (w 0x1a0600386808c57 0x19f2341c0070d05 0x1c314467d800e 0x19e600386788c53)))) (q (q (q (w 0x1f6210ac0070429 0x1c57047d9800e 0x192e003864a946f 0x2b2a4c4c0071311) (w 0x1c1a24a75800e 0x28160038a04868b 0x2da2552c00716b1 0x1c5904ac9800e)) (q (w 0x1e00386269597 0x221a313c547173d 0x7941034ad3819a 0x151c4604ae180e6) (w 0x16ec4244af58a8a 0x1dca58dcb9f0b9e 0x1e42590c79900f6 0x221a5a5c891092e))) (q (q (w 0x7725a8c0cd01a6 0x2e7a5acc62b0cea 0x242c1654b5b8a8a 0x79c2a1853296cf) (w 0x77c1114b698a0e 0x16942d885e10596 0x2e3e012890896e7 0x6660cc807b0259)) (q (w 0x2e763e0879f0ef2 0xad25d5c4e90c21 0x111c2c94baf888e 0x137425c8b1e9767) (w 0x2eee2dd88d49773 0x1ce25e4c0eb0fb9 0x22e400e80130032 0x2f3e04683d29797))))) (q (q (q (q (w 0x2f4621c83a70789 0xbe103802f0401 0x114c54fc1ad153d 0x7a41d9853697a7) (w 0x13743674bd58b82 0x77c4f24bd789c2 0x27962df82c50592 0x2e025ecc38f179d)) (q (w 0x16d41744b818b86 0x3ac15b4bdb8b5a 0x2428f4bdd850a 0x2f7e2e18b688013) (w 0x2eb25f0c051149d 0x9440ee4bad8766 0x2f96527853a97c7 0x8ce2ea84e30465))) (q (q (w 0x4725f3c0bf0259 0x15944c44be98cae 0x2fae07587d68acb 0x147a5f6c0eb08fd) (w 0x2cbc28e4bef8366 0xe8c36a4b2f8a3e 0x1b56076847a8747 0x155c2aa850511b1)) (q (w 0x15542a288d88aab 0x2aca2aac8b91032 0x4141624557874a 0xbb417c86829033) (w 0xce01981589173 0x233a46cc95f06bd 0x130c52845558aaa 0x257e0c28362919f)))) (q (q (q (w 0xeda5f8c5ab055d 0xe4c55f4bf380ba 0x2fde24b8b9e97eb 0x144a5fcc1db13f5) (w 0x138c27b4bfb8e2a 0x2b0c1e24bfd888e 0x157c4c44bff8a26 0x20cc1b24c018ac2)) (q (w 0x244c48a878e9067 0x17ac5358a688f1f 0x300e1c9846e922b 0x46a5f6c4e317d9) (w 0x2cd42894c0581c6 0xe4c44745178a2e 0x18a6314871a966b 0x1c6e2eb84a10bd5))) (q (q (w 0x301e07280e90119 0x17662ec82f50bd9 0x30265658a05056d 0x1652605c6790ce1) (w 0x10541e24c0d87d6 0x302c0ee4c0f8826 0xcf419b86809817 0x304e24c812c9823)) (q (w 0xce41ac82431311 0x305e01883a0982b 0x253a557c393155d 0x104c2c9494f8726) (w 0x1bd426844138836 0x115c60146cb8d96 0x2bb401b80da8deb 0x306619d860c95db))))))) (q (q (q (q (q (q (w 0x306e23e83bb0239 0x11ba60ec13502d1 0x23260dc4571836 0x1a7a60fc3d30752) (w 0x1a7e1868215842a 0x308617c81b70555 0x308e1ca83a7179d 0x14da53ec55514f9)) (q (w 0x27741b94c2583de 0x6b411149dd8c06 0xb2416583470696 0x153c49a4c278aaa) (w 0x105c2c64c298aa2 0x24402f44118822 0x1774168860e882f 0x1bcc1d3867a9857))) (q (q (w 0x692268c3f109a2 0x308a0d2c3a70d9a 0x303233dc38f0752 0x104c25086cb07ee) (w 0xa7e14f893487ef 0x104e0d781ad058d 0x752250c0ed152d 0x155411146f38ada)) (q (w 0x24b62aa892c8447 0x298a39dc5550e75 0x15540404a638aaa 0x28a62aa8a288103) (w 0x280218bc555062d 0x15541cf4a018aaa 0x249e2aa8926873f 0x26624edc55513b5)))) (q (q (q (w 0x155450149998aaa 0x2a5e2aa8aaa9407 0x4a18cc5550631 0x155440540138aaa) (w 0x26562aa89949017 0x624fec55513f9 0x155400e40198aaa 0x1bb62aa86ec803b)) (q (w 0x23a2189c5550625 0x155458148e98aaa 0x23c62aa88f09557 0x2f4a4f2c55513c9) (w 0x155454f4b038aaa 0x15562aa8b72953f 0x1e525b9c0f50e15 0xce43404bd3832a))) (q (q (w 0x13ae56584ea981b 0x30b6009801d0e65 0x1da40cb81910ec1 0x30be0c887b68ed3) (w 0x1e060e48781073d 0x24b4618c8e906dd 0x30d647483769867 0xde41b9834711d1)) (q (w 0x2a5c474883e986f 0x5c241fcc37062a 0xb8607d809905c2 0x165261cc59b0545) (w 0xe0a61dc26d0ac2 0x150c5de4c3d8d06 0xbb417c8680987f 0x3bc1d4847c9883))))) (q (q (q (q (w 0x6340c987609887 0x31160c687a88ec3 0x2642623c1c9187d 0x34c39c49918202) (w 0x4d41114c49819a 0x31365bd88609897 0x88a627c1c91531 0x2352628c35306a2)) (q (w 0x4d46184c5396f6 0x304e0398c129863 0x11e2191c2790645 0x134c4324c558cf6) (w 0x1ea406a880290cb 0x31660e08a9898af 0x299262dc1dd1461 0x6dc1514a65830e))) (q (q (w 0x112c0c542a385f2 0x112e00c8c2c8317 0x30b601482f91211 0x2f3a1a3c3470445) (w 0x314c3ef4bcf8736 0xa3c5c04c53874a 0x317e12781dc98bb 0x5b2146c28d0942)) (q (w 0x30ca029c16f00a6 0x24b40294c33826a 0x254460140539866 0x318e174822298c3) (w 0xcac18c8c51134d 0x319613c892c8657 0xd1a633cb9106f2 0xe545ec43478696)))) (q (q (q (w 0x2f6633b81dc8697 0xd2a634c34b08dd 0xfac1e24c6b86fa 0x31b62bd860c87d7) (w 0x31be0f485430409 0x2ef20d4c3830351 0x273c5b443838392 0x2ab25b4c5c316f6)) (q (w 0x2a0c1114bbd835a 0x249c6184a8398a2 0x31c6572835e9863 0xdca2c7c57b0b1d) (w 0x2e043f74c73952e 0x31344984c75835e 0x19e43518342989b 0x31e60ec820098ef))) (q (q (w 0x12e433d4c7b805e 0x31f611681be8cf7 0x2f8e5188be30c21 0xe4c1a5808d0351) (w 0x79c46641a9872a 0x3206139892698ff 0x30de0cd8c3713b6 0x320e0868107110d)) (q (w 0x14da642c1e7105d 0x20bc4c5c5451316 0x16fc086883508ea 0x273c2994c87906a) (w 0x322e2a28c898a6e 0x20ba646c1e70e69 0x26f429b4c8f8a8a 0x324e2a385ce9923)))))) (q (q (q (q (q (w 0xb1464ac263139d 0x29a453586e4992f 0x326e24d8b489933 0x316264ecaa9073d) (w 0x327e1a98c51062e 0x221c0f28c83058a 0x32863fc80d101b2 0x115c36284c51639)) (q (w 0x7045e38bf0963b 0x26440f282cb18a2 0x35c067888700e6 0x26463fc828f01fa) (w 0x25762ea830312b9 0x21bc18c8a1d11a1 0x238c3fc828f1906 0x318a50ec45712ba))) (q (q (w 0x3046288a7d134e 0x21bc54c80db0382 0x1fe41478a1d0656 0x1f044ae88e31322) (w 0x1ec2195cca108ae 0x23923d8c39300d6 0x327c163432b8656 0x16fc147831703be)) (q (w 0x6b464587ee9323 0x16fc4c8821b0362 0x314464682c6943b 0x70414785bf021a) (w 0x287454c8b15178f 0x287619580d101b2 0x179416581ad193d 0xcac2df828f143a)))) (q (q (q (w 0xf7458e8bca943b 0x7e00f83e307ae 0x318e05f810101ae 0x2f361618bcd18a1) (w 0x234c22b895d0f75 0x77c0f383191917 0x36c4878bcd058e 0x16fc14780bf18c6)) (q (w 0x36a631ca1d0656 0x318c00d801101fa 0x33c00f4c63943a 0x29f42dc401f81ae) (w 0x36c0e083e50186 0xc644878a99189e 0x6b40f2801f1916 0x318c62e8a610596))) (q (q (w 0x287419585bf051e 0x2fc06b870c803f 0x29f45e680da94fb 0x243c3864a7d817e) (w 0x16fc14782c714fa 0x79c46a4a7d817e 0xcac50e801f14fa 0x3408080da8657)) (q (w 0x20041954a7d817e 0xcae00f8a1d14fa 0x7c1958c5d11a9 0xcae06c8c82803f) (w 0x2fc450ec1c1068d 0x221c0f282cb058a 0xc7c06c832b01a2 0xcae14787f910ce))))) (q (q (q (q (w 0x3444c88bc71531 0x1e9c3ea499181b2 0x2a6450e87088f4f 0x2984165831703ca) (w 0x3643d389910bca 0x4fc19585bf01a2 0x246a195c01f051e 0x1b9446347a785d6)) (q (w 0x26a43a687a7189e 0x238c2ea84cf0ece 0x221c06b8aed11ca 0x219c3e080bf14fa) (w 0xd1c4d347a788ae 0x221a48dc31d073e 0x88c0f282e90182 0xd1c2d289a7058a))) (q (q (w 0x21bc54c81c1184e 0x1fe443387a71236 0x79c43040c1851e 0x36c4878bcd058e) (w 0x16fc147873f017e 0xa3c64e42e98182 0x173c2a287348e7f 0x1cfc48780db0246)) (q (w 0x16fc17480bf14fa 0x48c2e642e98182 0x104c58a80db06ce 0xba400d80110faa) (w 0x21aa174c0c10b7e 0x26a43a685ef0baa 0xc6443484cf0ece 0x88a1b3c45705d6)))) (q (q (w 0x7041f280c31536 0x243c54c8c4f0e12 0x179462e87af06ce 0xb2c0f281ad14c2) (w 0xd9e14780c10b7e 0xd9c39f8c59184d 0x16fc17482cb035a 0xa3c00f832b0182)) (w 0x3f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,6247244621162532862840330510188548),(4,8707908163813707972805),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,824258248953225301),(21,7674638256168252850309),(23,1044931881915957381),(25,8117414157133615939717),(41,4503172833691694953948736350560391),(49,1121523314164293729),(58,7674552683927042113669),(63,8412679153702109192276),(64,76171514145718916993065096),(69,9335097462319832473764),(70,1842008532686258180),(78,549707644132965457773498335366),(80,8560320698774472663204),(82,62870636653085369849487502),(83,186930197864530),(84,972861642219069576),(87,1711436586065240109),(88,1157564209166614592),(94,1531274456545288211),(99,119861130453143),(100,100067639189659),(111,1139547611433074881),(120,767606847874518221259964350482),(123,7268841412844082880644),(146,623996137076612135549507182747),(156,9224371956933029240979),(157,9224227824150620029075),(158,549711270910478341008260219022),(164,864776896871931929),(168,121506840641671),(187,1261023840260202504),(197,7464639820855740489601864830255128),(204,7969754634501483577489),(207,170976205807638),(208,548888),(209,14093884498193632993367),(210,262473515126851682402793218114),(211,15906668685),(212,567612091668704335176004077678471114014726),(222,1315079681447600132),(223,1315106069726666756),(230,1720444882952634419),(232,38385793097219529056239648),(234,810742502202318980),(235,1265547233580154912),(236,1026919682631049348),(238,161631296610310),(246,74357498236005669179801735),(248,819750800968704134),(249,131404995559591),(250,1035927981531652230),(251,1108009767241474203),(252,107606942218118060183298116),(262,1531292599292977237),(265,11474446838077608960055),(266,1427699359885410348),(271,229254349103186),(272,9224227824150620029085),(273,102266259734690),(276,114861087508177387602190381),(280,15385147558008279416877),(281,38388006895682650913808439),(287,3394583752916427022358),(289,1585320400853245984),(293,14094708658021262041135),(304,67102983767830900373586054),(326,11438305431822815879174),(333,837769598330101906),(335,124826092322162294972129317),(336,227799103071384261606997467148),(337,11363649248705133297709),(345,1387164214124494853),(346,38387453524886736060530736),(354,104465886920854),(358,2892057),(363,155039394127890),(366,1544788004810915872),(368,549711271537550547573542109319),(370,140754200363191),(371,113260906021007),(376,1711436584052072507),(384,563000535318634528),(391,15906414724),(392,1031430430090764457),(393,1153027618351849617),(395,851279847053607069),(396,1139514621721690274),(401,7121298991500185829533),(404,609136625549358428175966994566),(408,13134550210374361849892),(418,38085074315869460290191404),(419,869299743725289634),(421,262470492295739758674184388614),(445,80273342496835),(449,8560329707622390735017),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(463,869298644079460514),(464,13691822212),(465,15386372553602752987186),(469,1468220762757849094),(474,1121523314164293758),(475,126457663250566),(489,15053020595190753755202),(491,923326993851793540),(493,1044931881915940997),(494,932334193106534532),(496,562996686222671901),(497,986377388634980484),(501,12101532537847171039300),(505,484579704875981214396874133141171615416356),(507,61147003087371706902721048117766389788),(518,3481929),(520,1657384043480211527),(521,135252682399907),(523,7305658333200229924999),(524,227057674674255),(526,9445872513898734166197),(527,1724939137671037008),(532,9187514495383337353363),(546,1121523864926871704),(549,981897982156128310),(552,1712272),(553,1071984270166769830),(563,119861130453138),(564,454916894853079110),(568,227806659927749087301925576716),(580,6936768500367971418221),(582,69823657410009289765077124),(583,1040449722765156487),(585,37783433354957087375491120),(592,1396163717401862163),(593,12986944727088527310875),(595,968378385771675798),(596,124826092304153396034289690),(598,11437553318590417354790),(599,122609909481627),(601,1121500773102272665),(606,12987079838376621506589),(616,20605184107796781495978786224519790620),(629,17614218290707897049534109230584750124),(632,7896102784337878106254),(638,38385793119740276106379296),(642,9187550532977523703905),(644,1585320401322639377),(651,881501563393400308432514744324),(653,77380587629359780008001717),(659,576949881743031782161245421718),(666,9334921796642577686697),(668,123314344747336099095494722),(681,9298226493818341236872),(682,76473819180403598646591638),(683,1477290085963178064),(684,138555311210682),(690,2535571103424878000936832075251758),(691,1026940575633997924),(692,13429788191944442740780),(695,29319919505397767626555414),(697,8781695141208258961583),(698,138554371571884),(704,16040902830),(705,16040706222),(711,13577375654783513657391),(721,1909593318791725106),(724,116010759012502),(727,1130525566757953671),(748,1711436585125765173),(751,139102919516317),(754,1121500773102297238),(763,31435023104301719850500104),(764,1751936540138848260),(768,9445872512250003554485),(782,7600851279873414643848),(783,2810165),(784,1769950938648330244),(785,67102467358087024095707278),(786,1711436584052219964),(787,1121522215793647785),(788,1643872141999194156),(789,1823994134176776196),(790,126035128849273411945013316),(791,1062977070778040389),(792,13134568226422339821604),(793,117659019255903),(794,869298094457880736),(795,4503234732205480643327162018087054),(796,3547445),(797,1445708812874547232),(799,3350793),(802,4612235505416387600413),(803,1040450824827363480),(804,3252503),(805,25994340335139282386731012),(808,3449113),(810,3514649),(811,3547417),(812,3219739),(817,3514653),(818,3547421),(820,3350817),(822,3252517),(825,3252519),(827,3350823),(828,1769972931565568044),(829,2150175606465433851065698460647442),(830,1783483730447679532),(831,14499618272979467206722),(832,1819512527466643500),(833,1842030525603495980),(836,3210116313280386695193),(837,31435650392705808942235656),(840,238047958835236),(841,122056529305742),(843,3137847),(846,3547447),(847,307041168638452088749129302044),(848,15906414729),(850,208915598762076),(851,80273342496875),(857,3547457),(858,3187015),(859,3252551),(861,9224493560170953719986),(865,3023177),(866,106390158035979087915786269),(867,3514697),(869,2515281263158786803703400460992540),(870,14942340130748496445506),(871,14610298737421724516418),(872,968374537145360519),(873,92368775725188),(874,12617996332616565317651),(875,1945622115810689074),(877,26297162157928486757777430),(878,228704928890912),(880,19647332235247982129479712),(882,1711436586065633372),(884,3514711),(886,1153027619626958993),(888,1927607717301207090),(889,76473302878739515617616004),(890,186923755429973),(891,1603338648727216205),(892,1026900988382969956),(897,3514721),(898,80273342496852),(900,864771401797632064),(901,1134987379439861884),(902,80273342496894),(904,3394583760613008416790),(905,3449189),(906,3481957),(909,1711436585126060123),(910,61147003097275227364555517762478899266),(912,963850593599782998),(916,3481969),(917,972865490711134341),(920,1585320401322582033),(921,819735405523927094),(922,126453636186244),(923,684627416702812184),(924,80273342496864),(925,1040435979809554582),(926,12581165904211053658180),(927,74356059200793093166407842),(928,136354073264332),(930,1153060604975915181),(931,8560329705973257527465),(936,9224227824150620070045),(937,1544768760739938326),(944,88520953921552),(947,1531292598487629853),(948,88514981232656),(955,869299194305052817),(960,5192871331931180512407868379775136),(966,3579051200253008257049),(967,115759333124481663594061846),(974,981897982155882520),(978,76170886956420410062962824),(984,4612140928723358785553),(991,2576128491667288936085707345477676),(995,619042261483807790925434208406),(997,9335174023513497837737),(999,563003285440004149),(1001,38386973864499874327928857),(1003,15237433991081509568534),(1004,119998505593084561080893444),(1005,31435797993673398306619428),(1006,3468379745756368805910),(1007,125352781979717),(1008,1396149423549374502),(1009,38386863152510234679238678),(1010,4612140935322240778272),(1012,12617996332616565071891),(1014,8560113501852780404871),(1016,1116971878934913053),(1017,9150634524628783259783),(1019,1657381842846081063),(1021,1720444882952806479),(1023,38385793119740276307787798),(1029,77378373745326065200660625),(1036,968378385771577497),(1049,2398346971950310694920),(1054,1491011),(1055,77380587377132908953485472),(1062,176473763946518),(1066,1585389670891126816),(1067,7047444454062500708488),(1074,76472712479359561232523328),(1078,11806353092076257116189),(1079,103366241173637),(1080,16040706225),(1081,262468981064678267941168398340),(1083,1477237858892283912),(1085,3394583752916427022344),(1087,3579051193653321211912),(1088,1031427681311695017),(1089,13134824931601100324932),(1091,136349240836228),(1092,8560329674634894049415),(1093,9076766473646993752159),(1095,1878047778421571637),(1101,38388006954236043609112624),(1109,1121523316177813670),(1116,15089914069593136472110),(1122,4259921471595618310082185695367510372764729388),(1127,563003285440045109),(1132,1391648023146627120),(1134,2398355979149565435926),(1136,14056905430107817787460),(1140,869296994543542434),(1141,1720444885033271358),(1142,1540282755446382614),(1143,114860497212369227316109380),(1144,7121289985950399873177),(1145,1720444882952806462),(1146,3416421),(1147,3023205),(1148,169328817659957),(1149,3383639),(1150,3383607),(1151,2547993),(1152,2287643992258695602198),(1153,3416445),(1154,3121505),(1155,37783433354953239219109968),(1156,30225580658762184805892100),(1157,1071984270166614182),(1158,9224227824150620070042),(1160,1265563178176757782),(1161,12655038443398636167190),(1162,37783433354955438108090450),(1163,1396149973036736534),(1164,186923151450197),(1166,3383679),(1167,84122774044758),(1168,423388948346871830),(1169,37783433363966486458892368),(1170,1387144422915194909),(1171,869298643609600157),(1172,1157564209166024768),(1173,1157562001754161216),(1174,106115691282594),(1175,972883632652992648),(1176,12544812896396356763712),(1177,2531613),(1178,1860053722890649650),(1179,4612235508165166907452),(1180,1157562001888608320),(1181,2892119),(1182,3137889),(1183,38387453493361538668937248),(1184,188571949088836),(1185,3449141),(1186,1855536379099480096),(1187,1445708813008764960),(1188,141295700901952),(1189,871612556682188538033276715033),(1190,106115690905654),(1191,13134550210373489418276),(1192,3416405),(1193,2892117),(1194,12618144956902162473030),(1195,3579082728199984545824),(1196,6715317457704702353462),(1197,1860056472475123774),(1198,4686035991410395062301),(1199,11806353092076257017881),(1200,1720444885033402462),(1201,3449173),(1202,3136315825087020679204),(1203,115465033918161135642271766),(1204,1855538577518755910),(1205,136904768675993),(1206,3023201),(1207,14093884496543291547703),(1208,115457101809195093984813111),(1209,1040435979809603750),(1210,3137857),(1211,38387453479834795660148768),(1212,7010469897823791005838),(1213,71939646596776409689276550),(1214,8191061518541202309262),(1215,169328482099236),(1216,1139548157295566941),(1217,3137905),(1218,1121523866067984537),(1219,226505905651744),(1220,262470492037476332793191841836),(1221,616568497025439369822693802118),(1222,140754200232119),(1223,4686035991410395021341),(1225,9445872513898734067869),(1226,77380587498732848208527522),(1227,84118277095452),(1228,105015844151461),(1229,3416373),(1230,2793781),(1231,3136315825087154921508),(1232,12544812889799421239348),(1233,31435797993682746101760036),(1234,8781695141206178586793),(1235,855784546259771542),(1236,3514709),(1237,1107991623487602838),(1238,127554691555464),(1239,1720444883154198590),(1240,9335052421375286984858),(1241,153933775577093),(1242,563000536660934709),(1243,8560329678483520290951),(1244,8560158544446727987336),(1245,115465033918152339079282710),(1246,1107994922022486151),(1247,8560158541147924643976),(1248,85838345315539250143535116),(1249,968374537145335958),(1250,118208439959606),(1251,9445872482559699689625),(1252,1860016886029533206),(1253,3121461),(1254,4612235510911798231069),(1255,16040648878),(1256,1391681012522254396),(1257,14020097521897922011165),(1258,77682671352606235182931997),(1259,1787965337157812228),(1260,9445602264932722991264),(1261,77378373722804218773110941),(1262,7748514370367727743964418759712862),(1263,32644834489262066062721056),(1264,1711436586065633340),(1265,9076870067985174544455),(1266,75262642858011976906588310),(1267,1400688211777126460),(1268,107598382910851809831845897),(1269,169330361204789),(1270,999903580948381729),(1271,3449175),(1272,136904768807128),(1273,136904701681880),(1274,3449161),(1275,31435650401713008196976648),(1276,38387896201690914952200230),(1277,11437553318590417379366),(1278,869296994543485073),(1279,31435650401706408711168008),(1280,9298203974172413624516),(1281,1153027620096721041),(1282,14647012062339038109700),(1283,869298093987987519),(1284,9076843046387409543207),(1285,37783433305410893599178784),(1286,9335160511064878760114),(1287,1387141674270367780),(1288,235847391846422),(1289,12618144956902162448454),(1290,3394583759516047278088),(1291,209463139803218),(1292,1121531562716479640),(1293,1121531562715971671),(1295,1010197459362789713817104908354),(1296,1531277205324840989),(1297,76472122102460217629556876),(1298,11806488200064608370720),(1299,9335097462319832735908),(1300,1139514621251829917),(1301,9076843046387410583663),(1302,8560320698771720708229),(1303,124807187701924),(1304,1396149973036736550),(1305,180875367694404),(1306,3837305618385259249732),(1307,841831266974935055394060419076),(1308,1477237856945774609),(1309,140754200363239),(1310,2695479),(1311,38388006945228844220153904),(1312,1711437685778513980),(1313,193520556818464),(1314,1715924790516776992),(1315,1040432131183132807),(1316,1589806406750928928),(1317,1026926273861558336),(1318,1535780805556273184),(1319,117661570228358),(1320,563000536660975669),(1321,1540282755446382662),(1322,8191210148874046062737),(1323,2398355985748044693536),(1324,193520556802080),(1325,1585320401322909721),(1326,7674638256168252801159),(1327,1108016912255041711),(1328,1107986125795221654),(1329,1153027619291414685),(1330,1585320401457127441),(1331,186923755470933),(1332,1531279404817883218),(1333,3121493),(1334,4612235516961729716292),(1335,574473397570256365456716431445),(1336,1391681010508931132),(1337,4612235516961729716306),(1338,307041168527758110209454997532),(1339,169337474703413),(1340,3726679202636424151072),(1341,15053020599039849799746),(1343,1855551773201891413),(1344,940942028867007175288410374204),(1345,549700692219197857197966205078),(1346,1040435979809628310),(1347,1026919676791791668),(1348,3726679202636424069152),(1349,1026920776303419446),(1350,14020088513049064480837),(1351,999899734335553686),(1352,202317321011248),(1353,8412471972176331546709),(1354,4685909893919564873760),(1355,1139516821281816738),(1358,4686035992510107975709),(1359,1040433780048076967),(1360,17249042497),(1361,17248002113),(1362,562167573797991605099480959979389916266540),(1363,10470228103),(1364,9076667379610442653865),(1365,76473265944715673285705885),(1366,106115154362518),(1367,229254953140309),(1368,194069977014340),(1369,1477236208819634246),(1370,1135032458745126981),(1371,1396149973036507155),(1372,1108003718786638002),(1373,114861087508177387602346044),(1374,3579051200253008281629),(1375,436899747094626336),(1376,2531609),(1377,2924873),(1378,12545173125541533229092),(1379,12987079838376621940768),(1380,56826646987983072070380302455355416580),(1381,2576128490155799620174094440783916),(1382,136354408882380),(1383,114852565098902885035974693),(1384,940942028867007175288410570820),(1385,1116979029519417476),(1386,1657454962383061072),(1387,53199119357155448965890183),(1388,8523359645637123842215),(1389,29318849481640505531318301),(1390,12987070831176964505632),(1391,1711437685778587708),(1392,8560113505701406646407),(1393,136353871487108),(1394,1720444884831576111),(1395,9076798003793396162710),(1396,1720444882952527919),(1397,210015244607550),(1399,210015244607582),(1400,108312969494662),(1401,14093884496543492988990),(1402,136904835407972),(1403,1603340298196131908),(1404,1720444884026376251),(1405,262470492332633250670230126598),(1406,3579091732647238639624),(1407,2398355985746635202582),(1408,1139547059999326365),(1409,71939646596761015184359593),(1410,1265568675265019912),(1411,12101532542244747280389),(1412,1720506457818873950),(1413,1585320401323024416),(1414,122408425186410819356295234),(1415,18740379517029239962648584),(1416,119688342092277903713206338),(1417,1004420928095387712),(1418,12617949347),(1419,609136625549340423124380074134),(1420,9297978721614351212598),(1421,136904768684086),(1422,4685909891720541642781),(1423,3579091739247865643040),(1424,1035920832221872144),(1425,38388006954232195318456352),(1426,6493974569610130817159),(1427,16040730798),(1428,563005485268770852),(1429,106397573658627413702639648),(1430,69520909288624140833661064),(1431,71335183677961894102401192),(1432,812187197062818173496804802585),(1433,100617059377302),(1434,1878056575655444533),(1435,1531279404817883141),(1436,616568497283720817802066059390),(1437,14020088513050138124341),(1438,140754200223897),(1439,193520556818524),(1440,1585320401456799761),(1441,29319919527919614859411478),(1442,74357129233564152391721113),(1443,7010550965915685666961),(1444,1139547611432943809),(1445,1121515609998917656),(1446,7969961814377993674887),(1447,33249297399069380650074144),(1448,136349979189382),(1449,1139516821281767452),(1450,1878054376632369181),(1451,9335178527112722612397),(1452,2435177404754204606468),(1453,1121523315305275561),(1454,1121526065091354820),(1455,1121523316177797229),(1456,9187519006128649724039),(1457,1121527164602982497),(1458,140754200355045),(1459,74357719601440899416244374),(1460,1040457420286312617),(1461,32644834507279763442909252),(1462,3984965149814424248402),(1463,4612122917624860639254),(1464,12617964804669589348377),(1465,9297848146914723266684),(1466,1261061226339966998),(1467,1531277205324726301),(1468,103670074941846170930438166),(1469,1040457421293019305),(1470,15237433991081979469849),(1471,1121523316177100897),(1472,1040432131183288470),(1473,22817710147),(1474,187470759501874),(1475,8043649714781443809426),(1476,8523368657784919343254),(1477,238048294379570),(1478,8560329682331811217544),(1479,30225580658762184805916678),(1480,1153027620231151769),(1481,1589824000480542749),(1482,1445708812404686877),(1483,19647332235249081641074710),(1484,1671365),(1485,93096364764195256132927541),(1486,74961370570737653635022864),(1487,136904768684215),(1488,96768366002309),(1489,238047824592932),(1490,15385134050509878386741),(1491,8191327264457945718919),(1492,999917878962151559),(1493,14093884489945752133694),(1494,9076838537839242788999),(1495,38387453524888386267496496),(1496,9335097462319832400004),(1497,1657385142991986736),(1498,1607845547359404112),(1499,33249445004552116728627268),(1500,3579078225700204462112),(1501,16712130686),(1502,106115154337942),(1503,3136315825087490465842),(1504,11437553318590417379350),(1505,93696436884977388666396697),(1506,1121531562649387177),(1508,3468379745757912367129),(1509,119860593524832),(1511,17614319690375003757757909580850020358),(1512,12101532540046865457220),(1513,106113677393944),(1514,8560329705974398263431),(1515,119687567288493311217205314),(1516,224853215207430),(1517,1022421581635739802),(1518,11437373172956055117849),(1519,1071983720276615337),(1520,117661570228361),(1521,7748648080280028675760707540000774),(1522,609138438938087858917432672390),(1523,972865490711109768),(1524,238045945315336),(1525,15237433991081509568537),(1526,103367843486942513972305945),(1527,1062977070778040357),(1528,135802303979684),(1529,126457663250599),(1530,454916894853079072),(1531,1121523864993980569),(1532,11437733496661043765301),(1533,15680218908594258329668),(1534,1585336894333091927),(1535,32644834507279763107266628),(1536,269902968825080357342314709038),(1537,186923755413586),(1538,1261038134381191187),(1539,15089828501747556081668),(1540,36266966164659857396906763469619957039424327589892),(1541,3910970977696532979718),(1542,122105418783589787358388268),(1543,1477237858758156356),(1544,14905541226988472623148),(1545,74961296783766864744595591),(1546,32154218092819900227982226746381081798224321634348),(1547,13691822217),(1548,14093884496544365289527),(1549,103375702624076647056482326),(1550,7010605009111415439502),(1551,2150158273491163044394182490865668),(1552,1387164214929825837),(1553,17614096576441723279861470218716069894),(1554,74357498236005667501957255),(1555,9076667379610442629270),(1556,227056332455986),(1557,1720444882952626235),(1558,2028411816040262799992341643018246),(1559,106113677393948),(1560,477902285560816616055990624411),(1561,477901681024119832446565064859),(1562,77378373754334914192621728),(1563,77378373722800370482389145),(1564,1387176309222187044),(1565,13577272068142182965293),(1566,3911160158018880258092),(1567,1040457421158686884),(1568,14905446628856040955950),(1569,1540278906819895303),(1570,92369782513692),(1571,1040457421158785193),(1572,86321931534432),(1573,783720904035377307),(1574,841859075626503487026266521664),(1575,1031427681043259561),(1576,105015642783906),(1577,6752269508589658890309),(1578,56826646987983072070411830951483555858),(1579,92369244815388),(1581,93702597984902519279960070),(1583,161632437460998),(1584,229254953082962),(1586,869299743322611874),(1587,77378373745318368619266201),(1588,6896281735733863701920085933441030),(1589,32039855016569794759639046),(1590,1720444884831682607),(1591,8523427179288220205191),(1592,945882908765622169971961856047),(1593,77380587377136757579727008),(1594,100616656674966),(1595,32038895686787773938122796),(1596,574473093641755076055350427780),(1597,70126110063690805182537894),(1598,1315106070867517444),(1599,100616656707691),(1600,7121294490099581730973),(1601,136351724003460),(1602,824257699198066740),(1603,559604212754828319681210409012),(1604,9076843046387410387110),(1607,1121524412400869428),(1608,609136625549358419929361334407),(1609,1121531562515169449),(1610,16040648895),(1611,1076469724630794390),(1612,4612235513113439019090),(1613,9335174032858541465752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711032,get4 s2711032 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711032 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x812060c5b5190d 0x3740e1802d191e 0x30416380fd18a2 0x20d405f85bf0f9a) (w 0x30600f8c85003e 0x1d1a174cbe1040d 0xb142a2890b192a 0xcae2df82cb0b6a)) (q (w 0x30400f8835105e 0x1b7200fc01f190a 0x151451d40c192a2 0xf965bf882e86cf) (w 0x71404545cd8c16 0x3d407d88868f4f 0x1f042678c988fab 0x138c2618920921f))) (q (q (w 0x3ac06a879e9237 0x7c42788bb1236 0x243e22b85d5121e 0x1de2284c1870a11) (w 0x243c472499184fe 0x2d4049839e921f 0x11343bc827f06de 0x1b2a50ec7f9086e)) (q (w 0x3045344a7d8732 0x2a6e03988869533 0x2bb6262817f1531 0x2dfe22b80d50f82) (w 0x2f1e2718b7911d9 0x1e7c0758bcd91ca 0x2dfe42788bb16fe 0x15ec15e8bd90a71)))) (q (q (q (w 0xaf630881cd0af2 0x138c4768c610dcd 0x23925ecc45711ca 0x31764908c5989c6) (w 0x29725eccbd91175 0x10dc50e877906d2 0x1bf427d84f702fa 0x11b4443895100e6)) (q (w 0x33c06b84c509c6 0x35463387c111ca 0x2f64075879f032a 0x2dfc43383211176) (w 0x213c22b890f11c6 0x306a487c01f0ff2 0x254432a8a1d8dd2 0x234252ec6950d36))) (q (q (w 0x2dfe443807318de 0x2dfa631c45712b9 0x3ac3cf80cf01ae 0x22ec48d88e496ff) (w 0x2b5e0388ad6990b 0x7c4278b7f1909 0x2dfe48788c70392 0x3172642c56d0445)) (q (w 0x317606a87c1098a 0x2d040ff80710ef1 0x364111888703c2 0x1bec30287c10ada) (w 0x248447d84b7098a 0x1fe4474879f11da 0xabc14985b10622 0x219c62c81c90642))))) (q (q (q (q (w 0x213c45d8c5d179a 0x88a0f0c8e3118e 0x3042364bcd8116 0x22ec262845702fe) (w 0xe82060c0d50f82 0x15b430285230806 0xabc47880d70b62 0xc8418888e9145e)) (q (w 0x3ac3cf80c110ce 0x7245bf88e303c2 0x1fe4427890f118e 0x28bc5e640c1803e) (w 0x82412a83191102 0x6741b741e1840a 0x1b7c2cb8bfa8807 0x22062ae8a691932))) (q (q (w 0x1514469490f899e 0x8ce261823296ff 0x243e1c9890f0f6d 0xe4c26184571101) (w 0x243e06a8457121e 0x2f3603c80730e15 0x1dea5fdc4c517f9 0x5f449c88690dda)) (q (w 0x1bf45fd8a9902fe 0x1f0c2628a6912a2 0x243c3fe88bd01aa 0x1be2487c0c108ae) (w 0x31bc4244a9981ea 0x33c06b873300e6 0x232a62ec8470392 0x147a643c8b30466)))) (q (q (q (w 0xdac3c04c8b861e 0x21741048a2f032a 0x133c4ae807314de 0x17543f387b70e72) (w 0x23523c0c4570466 0x1e04386807318de 0x33c06b8c870a8e 0x30448780d518ba)) (q (w 0x7246434781803e 0x243c00f8c5d0f02 0x1c2c63788d28f03 0x7240678bcd01ae) (w 0x1e0648787811192 0x115c3dd8aed10c1 0x2bb441d490f916a 0x262a4aec7ad108a))) (q (q (w 0x31760f1820500e6 0x4a414888e906f1 0x2d2430a8b15055e 0x21c429841298642) (w 0x7a41c383dd0716 0x4ac4d68209040a 0x4a448785450b9e 0x4a606b80cf01aa)) (q (w 0x16ec5f88321121d 0x1cba094c0d50252 0x2224460490f8d66 0x1be4039888995ea) (w 0x4a609480cf01ae 0x172c30a80d512b9 0x257622b88490a8a 0x2c5630685770a65)))))) (q (q (q (q (q (w 0x23d455287251875 0x254c5fe4c3b8e1e 0x1f12643ca6918df 0x22d2646c94915da) (w 0x2fee46a87bb17f6 0x1ce419d81e91629 0x2c22647c8bf10ba 0x323c646850509c6)) (q (w 0x2fec2a285cb0c2a 0x1b644a8891d0dfa 0x268c23785970a06 0x25742f384570726) (w 0x18541998b9092bb 0x138c48e88610c1e 0x22d42cb86d9163a 0x268c2378bbb0f76))) (q (q (w 0x25742dd84570726 0x6cc06a80cf055a 0x3043c08129038e 0x24ec5094129803e) (w 0x11ca0e3c8cb17fa 0x2a5407689510696 0xcec0bf8b430dfa 0x232c42f84e317fa)) (q (w 0xea457a85cb0c2a 0x115c26281c7074e 0x71c06a87b8838f 0x16ec46041c79166) (w 0x4a442381c7838e 0x1e04060801f107a 0x7244d681e08253 0xab651383a083c3)))) (q (q (q (w 0x1e4039838b1761 0x151c0e480cf03c2 0x4a63c080c10252 0x1e060f182750401) (w 0x2aea49dc1db0409 0x26a43a686df0e2a 0x257622b839308de 0x2d6255dcae50b1d)) (q (w 0x2c2630680690af6 0x21225c8cbe90ddd 0x151458d4bb186ce 0x126c5fdc84917d3) (w 0x16ec5e24c8d88ea 0x138c4a088ec978b 0x22d43cc88d501d6 0x126c5e2839308ae))) (q (q (w 0x30400f8475191a 0x2f144604c8d8252 0x30423a8c8d0936 0x1a8428f4c8d8252) (w 0x151c28383830102 0xe418743838392 0x169c01cc5210a3e 0x151c0e48a19061f)) (q (w 0x4a40608475191a 0x4a613d8ad68183 0x2a922d3c0eb178d 0x158c2b246a19822) (w 0x24ee0d9893a8acb 0x286641582331071 0x208256bc367105d 0x30441b801f1432))))) (q (q (q (q (w 0x1cf639e846a9433 0xaf2646c90f06c5 0x111c19d8ab30752 0x20bc1b386151046) (w 0x2544206875b14d2 0x1b9c37586e90d3a 0x20f422b88ed0dde 0x20d450c801f1042)) (q (w 0x30441584e3105a 0x6e42cb83f2857b 0x2a944b7820f0416 0x2344d086d9123a) (w 0xaf407780ed0a72 0x138c22384b91876 0x208441584c10676 0x7c41e80c1105a))) (q (q (w 0x1afc5e841b988ae 0x6e464342bd8832 0xd9c30a8823057a 0x20d450c8457105e) (w 0x304543882d1056 0x1c720dcc0c11072 0x130425c8b630aee 0x1ca437d8bfd105e)) (q (w 0x142c41a86eb11f6 0x1d921f9c2bd088e 0x188c5d7819304de 0x208c21784330676) (w 0x78c2bb86150b06 0x3844558b6306ce 0x255447683a5105e 0x20e427188351042)))) (q (q (q (w 0x2d742bb8ad48e3b 0xe3441789a196c6 0x1c7437583f30e52 0x111c2f3883d1072) (w 0x7c3c381b9106a 0x6e6060882b1432 0x20840758bc71045 0xfcc30a8ad687e7)) (q (w 0x286441581b91072 0x7e00f80c1106a 0x2d62060c2510c19 0xe4c44041b98fee) (w 0x220613583628e3b 0x47a50cc04116b1 0xe845004aa5960a 0x2b5e56c853295ab))) (q (q (w 0x1cf256cca2f0071 0xcf4638473d8726 0xaac61081bb000e 0x1aac3aa86e30c72) (w 0x163a003c46f111e 0x19408e458f84d6 0x30ee55a846e960b 0x114a5b9c0fb16e5)) (q (w 0x79c1954c718aee 0x268c14f86d88657 0x301c1e9429f88de 0x2cee2c38b3a9347) (w 0x1aac3a7860d06be 0x1a1c4cd8639123a 0x321e142833b054a 0x323e0758a5d17b9))))))) (q (q (q (q (q (q (w 0x23ec32a89a91835 0x23e460dc6870d1e 0x32660f3898a992b 0x16c64ec5bf0a0e) (w 0x32861958798993f 0x2352651cc5113c9 0xbf46434ca58656 0x3ac64a4c878baa)) (q (w 0x329e19588d2992b 0xbf422b8a171481 0x130c38e4a178986 0x32a63608ab29483) (w 0x24924dec9bd070d 0x26761428a21133a 0xe1420280790aa5 0x16d414b85210a3e))) (q (q (w 0x9540fa4cab8fda 0x32be1048205195b 0x1eda658c1db0571 0xc244c74cb381a6) (w 0x9e41b58052931f 0x1e9628387a480a7 0x1ce42ea86451965 0x7c45f80fb01ea)) (q (w 0x25e402b81ec9967 0xda40298c3317b6 0x81c13c88e906d6 0x1724624812b03d2) (w 0x1edc0ca87e70b8e 0x22fc45a85d50c8a 0x2a8445d8cb310ba 0x1cc6244053803e)))) (q (q (q (w 0x19143db8053125e 0x32cc42e88bf0baa 0x23a2029c01f1542 0x25fa02bcba1052a) (w 0x306c2a182b91276 0x7b614288c714ba 0x2fc08a800d01b9 0x4562bc898881bb)) (q (w 0x1a7420c8acb17b9 0x1b8c36c84cd097e 0x2574539846f060e 0x175422b855d0726) (w 0x22d42818c988b8f 0x11d42ae839316d6 0x24ee45d85bf08ae 0x16fc49d8c931165))) (q (q (w 0x22d249dc8bb021a 0x3724aec8b313e6 0xa7423a849b1276 0x218206ec053003e) (w 0x6cc01c493b8656 0xd341918ca296d7 0x171c24d895c8647 0x1e5443a88bb08ea)) (q (w 0x1edc6178323108a 0x1f9c42e88bf131e 0x115c02980dd1176 0x238a029caa1003e) (w 0x14e55080531256 0xd1206ec2eb140d 0x1e946574345849e 0xd2c51a45c78396))))) (q (q (q (q (w 0x138426e87a588ee 0x246c3d1495d88ae 0x230248dc0e101fa 0x115c38e8af51956) (w 0x9e41b7823d0986 0x2ef40f389e50592 0x16fc556834d032a 0x68c2c28a72931f)) (q (w 0x161626184570baa 0x14c30b898f0c31 0x14c30b891b1942 0x171e2a385c69237) (w 0x6cc49a85e90551 0x156c2b1851f034a 0x23ec394847d0b1a 0x1b8c36c86df0c72))) (q (q (w 0x2d8c283857708da 0x1c7446588d515ea 0x130c00f8457088e 0x3b4077895c834b) (w 0x214c1428447034a 0x69600f84e309ba 0x2d8c48e85770345 0x2ff442488470df6)) (q (w 0x130c22b82330e3a 0x1bf42c284f68bd3 0x11b436c8951123a 0x2d7a2c2c4c308ae) (w 0x15dc235858d071a 0x1c045b189510e52 0x13dc46588d50dfa 0x6942f484470e3a)))) (q (q (q (w 0x14c261861708ae 0x30ea0d2c1a11236 0x17a6373895108ae 0x3d45e685c70e15) (w 0x23b407e85e901f6 0x138c3d0861701c2 0x14c55081a51292 0x15a42ee86288b8f)) (q (w 0x1634305822b15d2 0x2ff42bb84c11766 0x1bec3ad850b16c6 0x23ec37485e90e52) (w 0x234c22384e30dd6 0x13fc03381888457 0x254420686fd10ee 0x19a4046846f0dbe))) (q (q (w 0x130425c85391846 0x111c0d08457098a 0x6a42354189874e 0x62427b86fd12a2) (w 0x11e462180ed074e 0x115c223822b11da 0x214414284e30342 0x6944a485c7194e)) (q (w 0x185c0298aa1003e 0x6a62718584834b 0x157446585470889 0x25341b782eb0be6) (w 0x37447c45858562 0x65c2c2885317ba 0x6a4398877d04fe 0x1a7431c86fd0e9a)))))) (q (q (q (q (q (w 0x11b437189511352 0x45c22b84750986 0x8ae11588ec81bb 0x3744a484e301c2) (w 0x7c30b8619034a 0xc8a2c2c0531542 0x5ec52643238322 0xc8a2e3ca21098a)) (q (w 0x171c3e187fd0b0a 0x37422b894909c6 0x14c30b8619034a 0x8aa191c01f1542) (w 0x138c191885101d6 0x18640d280dd1292 0x185c0298aa1003e 0x1ac137883280a7))) (q (q (w 0x254c27b40dd8302 0x6a447241a588da 0x3262115c8e31176 0x161608683238b7e) (w 0xb922f4c36710c1 0x15142e845f38a8e 0x18a61b388d28c17 0x7c46a8a171169)) (q (w 0x17a4115805306ce 0x172a2f4c0530456 0x18a411546698a8e 0x17a62f4862980a6) (w 0x6546338c8114c5 0x20ce1b388b48e3b 0x290448dc22b00a6 0x19cc5eb494d88ae)))) (q (q (q (w 0x257601781d892a7 0x1ee24c5c5bb1315 0x263e42387eb186e 0x126c4c785f31761) (w 0x8cc3228af50ba2 0x14c00f85d508ea 0x246c4a6822b0bd2 0x19164a688cb0bd3)) (q (w 0x19142a38bbb0b95 0x14e2f4822b00a6 0x18a2115c36711a9 0xe94638405380a6) (w 0x79c556861a8bd3 0x18a63cf80fd11a2 0x15ec333818b06c5 0x310c5ac85f904d6))) (q (q (w 0x23ec39489fb0942 0x1b7c17d86b30d3a 0x2efc0dd86e30db2 0xe4c22b899f08de) (w 0x27fa0c5c33b050a 0x4b45ce8061030e 0x1f045e380e1031a 0x1916271879f163a)) (q (w 0x34c3738b550f81 0x115c07087d511da 0x246e51988768ccf 0x115c333892f00c2) (w 0x138c3228867129b 0x2b4a322c3930f3e 0x34c3ea812d00e6 0x25244ce87c1031a))))) (q (q (q (q (w 0x213c45d84990c8a 0x7c22b84750c52 0x18a63cf80530bce 0x2f7c5b482630589) (w 0x191607e88d103ce 0x103448480250791 0x11bc5df86df05f2 0x2f8a3eac285133e)) (q (w 0x23f44c7c91d0ce2 0xa9c1ca86870c42 0x279619d8285133e 0x23c24ffc3570c35) (w 0x14842fe856d03fa 0x2534497838d0a3a 0xf2a4a6c7f90cce 0x150c4a64a078082))) (q (q (w 0x27fc43388d10a0e 0x1e7c45d849909c6 0x14c31488c708ea 0x9bc1b1462991ca) (w 0xe3c365494d830e 0x115c4a8846f08da 0x139c27480530bce 0x11dc1a587d48d97)) (q (w 0x1b9c15b84a11886 0x13a427386cb0d2a 0xcec00f828508ae 0x1d6439487f68d97) (w 0xcec4fd8be316b2 0x281a3eac6210ce2 0xea437586db081a 0x3b43d246db9886)))) (q (q (q (w 0xd6427f47a581de 0x18e437d82b7054a 0x23b437788fb0d3a 0xbe40df49ff850a) (w 0x11b2503c2a5054e 0x23ec4d48a530cf6 0x19ac50386870d1e 0x29f42364a178bf2)) (q (w 0x266c4a8892508de 0x28d61cc8bce9467 0x11bc23684d108f9 0x266c4a886e9124a) (w 0x115c15b86950d36 0x1ca42ca44d1850a 0x1bf460a82b69483 0x254417c82ed0d3a))) (q (q (w 0xa142378bbf0dc6 0x29f60498222949b 0x25323a9c75311d9 0x251e2268187128e) (w 0x6ec34e8621131d 0x11bc4cf86e30db2 0x3b4077833b08ae 0x138c45d498f978e)) (q (w 0x2b4e2f389491543 0x167c2cd829f000d 0x163a003c289146a 0x275c1e9867d0abe) (w 0xbb431c82b3011a 0x11bc5df86e305f2 0x30b4153429f946a 0x5e4090458f854a)))))))) (q (q (q (q (q (q (q (w 0x110c03489a2946b 0x1b7c20683c50792 0x39422b834b08de 0x316445d49a388ee) (w 0x266c1ca8a0695d3 0x268a5aac95108de 0x1c9414f49a381d2 0xd9214fc0071466)) (q (w 0x15544864a3384da 0x269c13c88e91862 0x15561a6819106de 0x18d2486c1850fb9) (w 0x5d40c1877904fe 0xc341a082148c6b 0x244c4bf8c2b045a 0x290c31a884f192a))) (q (q (w 0x1ba431c86fb0eb6 0xc9c47686ef11f6 0x179c48688671292 0x85622b85c70f82) (w 0xc364a886fd1485 0x301c23c8a7b05b9 0x315216ec0270776 0xb74090864d11f6)) (q (w 0x11bc072888508ae 0x115c0c28bb9061a 0x1552186c21505bb 0x213c1868867064e) (w 0x1f0410a80e101d6 0x18a457488bb0b8e 0x1fe4029801f08ae 0x15561c98a4c861b)))) (q (q (q (w 0x34c0668c13110d 0x239458e87c108ea 0x2eac34b87d48b8f 0x12e429c8a7b0af2) (w 0x18a6046833b003e 0x2c743e0818d0b8d 0x30322e3c0e111ca 0x24b461a4913866a)) (q (w 0x6546338325062a 0x171c4d3c867064b 0x1fe402988bb17b2 0x13422e3c79f061a) (w 0x2daa268c4e70676 0x23444f285070a86 0x7c463888508ae 0x231c322884e96bf))) (q (q (w 0x2d7a322c79f0b8e 0x3b40778ae90b8e 0x239432288bb178e 0x1fe4029879f134e) (w 0xb7448645c7861a 0x171c16ec8bb18b2 0x1bbc31c88f88c8b 0x2f24476875306b2)) (q (w 0x23e21acc0eb050a 0xce44cd868305f2 0x1c443278539066a 0x6145ba84e11202) (w 0x1a7e116869e866b 0x112427c490d85a2 0x288426289510dfa 0x65c0c887790f82))))) (q (q (q (q (w 0x1fe441f817508ae 0x5ec388483f98b2 0x26441ba4711898a 0x1d4c0ba81830666) (w 0x1f041938c591792 0x213c14280eb0e22 0x191443388bb107e 0x7c22b830d0b8e)) (q (w 0xcac45a430d80a6 0x2f1445a45c781fa 0xc342e384750936 0xa7c09f86ca8b8f) (w 0x13a426880ed01de 0x171c42288bf09ce 0x179c18688751256 0xa7e22b801f00a6))) (q (q (w 0x1edc17d834b177d 0x134407780ed053e 0x139c274887508ae 0x171c422801f050a) (w 0x14c45f85e71256 0x141c156429f861a 0x2bd40d988b3187e 0x34c45a89e50316)) (q (w 0x3b4077887508ae 0xcec1ac87950fc6 0x62e45f85e71256 0x25bc1d385db0695) (w 0x1a1c47d891d14a6 0x1edc17d8925177e 0x1f8c07780ed0316 0x171c42282850676)))) (q (q (q (w 0x24ac43a88bf053e 0xc342f3801f08ae 0x3f4652418b80a6 0x138c42987a3053f) (w 0x23ec629847c855b 0x193c4a8846f0c9a 0x179c49c81850236 0x14c42982ad08ae)) (q (w 0x268c186818b09c6 0x138c44684dd09c2 0xab6186818b055a 0x179c49c84dd0aa9) (w 0x138c44682ad09c2 0x7c18680530316 0x2d5434a44e988ae 0x2343368673051a))) (q (q (w 0xe3c36d8bd707a6 0x29341428447072a 0x13842f3893909ba 0x62c271888d055a) (w 0x115c00f830d00a6 0x138422387a509d2 0x115c156888d09ba 0x2f12156c18b09c6)) (q (w 0x24ec41d44e98936 0x1cd457a8ae08aab 0x34c066839304f6 0x328c19587bb0ee6) (w 0x1e622e3c0fd18ea 0x11d4365c49b178a 0x21222e3c5c70db7 0x171c54584471342)))))) (q (q (q (q (q (w 0x2484262830d14ca 0x1bec37587290316 0x2544237838d11f6 0x115c15688ed0dce) (w 0x313464f832a8b8f 0x171c41d893110c2 0x11d447686e712a2 0x14c186861508ae)) (q (w 0x8dc3f645c7855a 0x1cc09685c915c2 0x63406980cd0e6a 0x31d41958ca30f76) (w 0x1e960c58b1d061a 0x1b6a3f6c13302b1 0x21c236dc30d0f4a 0x7645b188ab0762))) (q (q (w 0x7a41038205046e 0x1514066812b0e66 0x1eb4069884917f6 0xa7458e86db0f12) (w 0x3840c5830d003e 0x171c07085550b8e 0x8de029830d0c2a 0x1e8c429829f0619)) (q (w 0x3ec3844237846e 0x2684430429f81ea 0x11bc1c68931088e 0x1a744a887291782) (w 0x23b437786e70dd6 0x14c186861508ae 0x7c11b82ad0316 0x246c17c8b8e8aab)))) (q (q (q (w 0x2794142898f177e 0x3bc15680ed0316 0x7c0d082370aaa 0x87c34a45c788ae) (w 0x18a61ca87d50c52 0x62c22b84470b8e 0x3b407781a1055a 0x171e00f82370aaa)) (q (w 0x6cc34e8bf90409 0x1b6e237899f0dc6 0x1bf4529818917f9 0x62636c895111f6) (w 0x1064384c7230b19 0x2d741a585770ab6 0x24c41c684b916c6 0x21840c4846f08da))) (q (q (w 0x171c0d08457088e 0x18542aa80ef01da 0xab40c58053061a 0x14e427b4189846e) (w 0x103437e808d17a2 0x246c36f8951004a 0x3bc22b846f133e 0xd2e22389ff01da)) (q (w 0xd2c1ca8393142d 0x111c4ff80ef01da 0x8dc14281891272 0x179c00f84570342) (w 0xab40c5830d00a6 0x10645c18c688313 0x13fc37e86fb12a2 0x8de22b8bb9088e))))) (q (q (q (q (w 0x6143ee80e501d2 0x62c15681890aab 0x126c5e288d48317 0x45c186818b08ea) (w 0xe3461f418b8312 0x126c5e28860855b 0x18540c4811708ea 0x14e186818b00a6)) (q (w 0x6261c984571281 0x62e02988330619 0x1a822e3c05306cd 0x12e465186cd044a) (w 0x23b45fe80e10982 0x1b644a881890dfa 0x23041c9846f057a 0xd9c3f788490be6))) (q (q (w 0x138c029830d0342 0x138c2aa84570316 0x3b431442bd8316 0x111c5e3834b01de) (w 0x7c22b818b09c6 0x8ac15e82b1107a 0x13fa0c5c30d00a6 0xcd2115c58d12da)) (q (w 0xd64158883d08ae 0x126c4c642bd81d6 0xd2e26a8864866b 0xd9c43087ef0649) (w 0x14c1b3879900a6 0xdcc2a389308c53 0x18417581b3040a 0x47447c897f03b6)))) (q (q (q (w 0x195c31c89510572 0x1bbc37383330d3a 0x1f7423d875302ea 0x1a86075828508ae) (w 0x6445318c6506e5 0x138c3dd83271002 0x115c07586a10e22 0xd9c424836710c2)) (q (w 0xcd623a8117066a 0x1bbc301863914ed 0x115c490847b096e 0x18a419a88b48d43) (w 0xcd60298367003e 0x22ca314c2571329 0x11ba3d2c8b516ca 0x26a4509846d0cf6))) (q (q (w 0x115c343868f11f6 0x1eec5b287b88cf7 0x1f76496816c8fab 0x15fc21784330c45) (w 0x99427888aa9067 0x21962c1825f04c6 0x172c51d85bf1091 0x5d45a989dc90eb)) (q (w 0x2ff427f84b7098a 0x254448e86fd088e 0x115c1c9846f0db2 0x31bc236488d89c6) (w 0x156c520493188ae 0x12dc4ee86070eb2 0x66c13484471262 0x138c3ea8327138e))))))) (q (q (q (q (q (q (w 0x24ee26289308fab 0x1e14408888d0faa 0x1f5619a8807066a 0x1f563ea8335103d) (w 0x1472419c83310c9 0x4cc2b6808b15e2 0x10cc217897d1506 0x3f428385410afe)) (q (w 0x293c12f88aa90cb 0x2196432888d8b06 0x21940f78c9716c1 0x2c43ea486581fa) (w 0x11d464d40b1866a 0xdd2058c0b1022e 0x1dcc3f7832713fa 0x60c2f083330f76))) (q (q (w 0x1a843f1871102ea 0x138c22b80eb1792 0x1c4605f82ca8d43 0x31ca3eacb9111d9) (w 0xcd440a44138826 0xcd440380b10b76 0xcd62a088cc8163 0xcd43f1cb6d1185)) (q (w 0x153c2a584570b96 0xcd605888630c2a 0x2c419a85bb1199 0xcd62bf82228163) (w 0x2506058853d01bd 0x109421980750501 0x72c446820918ba 0x20cc093829f01f6)))) (q (q (q (w 0x1ebc23a82b1031a 0xc8a03acb630a0e 0x1d441d832b0202 0x14fc42f85070f4e) (w 0x11d44038bc51276 0x1e2c43080b10a7a 0x24e42e540759282 0x2c429e85e700ea)) (q (w 0x25fc287846e80eb 0x1bbc373863912a2 0x49e22b80eb11da 0x45c058853d1435) (w 0xef45b8407580ea 0x1b6432b88fb023a 0xa061c9846f0dc6 0x14f403a89290b95))) (q (q (w 0xc9440a40758162 0x18542dd87990fde 0x3ac140429f80ea 0x16ec05884571092) (w 0x2c614f80750b7e 0xc8415781c91029 0x18542d586a1105e 0x16ec2df88491776)) (q (w 0x2c42dd88c1116a 0x16ec4308075053e 0x25c111407580ea 0xa062bd89888163) (w 0xa7e28e86f30a41 0x1fe43cf83251035 0x1cc5a8432380ea 0x206c3e08667025a))))) (q (q (q (q (w 0x22ec24c81951276 0x1e7c23a832315a6 0x14fc463432380ea 0x1d419188e4864b) (w 0x26b447482068647 0x143e37e84f6877b 0x7b22b9c2590ae5 0x2a8409387d500c2)) (q (w 0x49e46b830d01d6 0x25ca0f6c0eb17b1 0xa3c0f38535068e 0x213c41f88ba8a6b) (w 0x25fc63e88f88b57 0x2c7a350c66b0ccf 0x49c46846ef898a 0x206c2d5832300ea))) (q (q (w 0x8da093c075106a 0x3a4072884f0c6a 0xc9c40d821501d6 0x2b4c45d893b0f82) (w 0xc8c03a88d7106a 0x72456c4127824e 0x231c0f68322842b 0x49c190853d042a)) (q (w 0x1d446b881b061a 0x7b429a884e83db 0x1fe4093881b11a2 0x1d4472412780ea) (w 0x1d603a8867024e 0x88a093c5c316cd 0x25d40e641ed8ea2 0xc360bc87b6846f)))) (q (q (q (w 0x114a191c1db0bd1 0xe94256857703b6 0x247450981cd0c22 0x1b8c36c869d11f6) (w 0x1cea29ac33b09c6 0x15ec08a45ab98a2 0x18d62f08c84822b 0x18142b68c5103d9)) (q (w 0x15ac26a85fe83db 0x1bce4198b628bff 0x1d462bb8b631091 0x1bd23eac1851791) (w 0x181a37ac6fd12a2 0x18d651486030c6a 0x28a411185710c0d 0xa7e1d0829e8c0f))) (q (q (w 0x10644b44833801a 0x1b241fc3a70876 0x18fc00386390566 0x14e4476803f0dc6) (w 0x62448d846f14ca 0x14fc1c986f5107e 0x24c425c84e308ae 0x6260c68864800f)) (q (w 0x155231fc0e1178d 0x18fc379455589c6 0x11d46228189100a 0x207c3e4807506ae) (w 0x6264088b630f52 0x205231fc26b1881 0x1e1400388130312 0x2c7440488170aaa)))))) (q (q (q (q (q (w 0x200c408881f00ea 0x62611b8a56800f 0x119a11bc0071035 0xa92065c0cb0962) (w 0x1aac48e899b039a 0xa920e6c35f0d52 0xd7e142833b11b2 0x26c04b826517c9)) (q (w 0x119e29f86f68137 0x2c5a258c38110e5 0x5417045558b82 0xb860ca8c66802b) (w 0x30022b2c54b0ac9 0x97404d46f58a96 0x9760c88c308137 0xfda146c0050519))) (q (q (w 0x63c09443f79522 0x561ef80148253 0x1bba0f6ca2903d9 0xfdc23946ef82fe) (w 0x204c63086fc8def 0x126c0c289f309fe 0x204422b84750f0a 0x1f243778c568f93)) (q (w 0x115c40884e3088e 0x207c40a829d00ea 0x14f40c54007800e 0xa1461482bc8ddf) (w 0x2dd4326883908ae 0xaf645f80eb00ea 0x16b42f087a70445 0x153c36b41ed83da)))) (q (q (q (w 0x2f74268869d0aa2 0xcec22b828506b2 0x3ac5e382b1107a 0x2e7c46f86ee86b3) (w 0x153c3f144d180ea 0x134236bc18b0a96 0x45c23a88530936 0x1bbe57b818a89a3)) (q (w 0x62a15ec2bd09a1 0x1d446f84d18a7e 0xcac0808c9c8f93 0x232c3d188d50fc7) (w 0x20fe3e4847510a6 0x2932432c7c9000d 0x138426e81cb055a 0x3ec07a89ff0e1a))) (q (q (w 0x1f140c686f301c2 0x235445f899d088e 0x11d441c88cb0f46 0x68403a835708ae) (w 0x1c15e883f0562 0x48207ac8df10ca 0x2c6a156c18100d6 0xaf608b84750936)) (q (w 0x115c29e85470dad 0xd641f9882a8daf 0xd5c2f382bd0562 0xcaa15ec0750dae) (w 0xd6642388c101fa 0x3f4651821703d9 0x2c7449887bb096e 0x1f8c3f780750dae))))) (q (q (q (q (w 0xd643f188b508ea 0x11d436b8b1b0936 0x1bca1f9c0750a7e 0x2994379c0e10ec2) (w 0x254447d86fd11da 0x138c1ab84750db2 0xd6c308483f908a 0x1bec3ad859109fe)) (q (w 0x1bac47d86e90e52 0xee45ae89550ab6 0x212441f846f071a 0x2c743a884e3088e) (w 0x126c1ac83f3108a 0x1b5c58d845708ea 0x23321adc53f00ea 0x212c5b688c30fc6))) (q (q (w 0x62c2a5854f0f36 0x1d422b847506b6 0x14fc377435b857a 0xe4c60186df0e2a) (w 0x1be21f9c07508ae 0x33403d81b31112 0x3b43b880d313ca 0x1d4c4a387b901de)) (q (w 0x115c4168285163a 0x30fa374c4e30676 0x29e22b8535014e 0xe542fc866b140d) (w 0x2334590867b0db6 0x3b44f281b3014e 0xa143a9894701de 0x138c19d81a108ae)))) (q (q (q (w 0x299436286f281df 0x1d6c4f7870311da 0x2d8c2bb86110eae 0x138c37480ef105e) (w 0x68436b835708ea 0x1b6a077c33b0562 0x289c1c683a10062 0x31aa29ac507187e)) (q (w 0x12846218a5309ce 0x1a1c47e88fb0832 0x6cc4cf82a70772 0x20ac45a82850a6a) (w 0x1b2c07788b3116e 0xaf436b845708ea 0xfcc03a835b0676 0x2bba077c00701ea))) (q (q (w 0x22dc5d284e30eaa 0x62c2a8854f1062 0xd6c03a845701de 0x126a077c00701ea) (w 0x72418785cf0256 0x1f2446540f583c2 0x2c6c1ac849a857b 0x230c0e3435988ea)) (q (w 0xd643ea86cb10f2 0xaf41f988b309c6 0x1d436b847501ea 0xb3a003c00701de) (w 0x1d2077c5a50b62 0x1c46b879f05ba 0x71e29f864481eb 0x234428387a70b55))))))))) (q (q (q (q (q (q (q (q (w 0x1fe407e853f118e 0x8dc322853d01ea 0x3d600388d700ea 0x1d446b81c7046d) (w 0x29c46841c7800e 0x3b433d82a70366 0x191429e8885178e 0x231c03a828511ae)) (q (w 0x22ec0e388e5000e 0x3d44278237106a 0x7c40d40a7800e 0x3b614e88d70a7e) (w 0x311c0f08a27182d 0x72429e88d10a0e 0x3b4463881b0c8a 0x1c03a80a711ae))) (q (q (w 0x1d60c48360800f 0x29e0bf81850efd 0x61c226863b1299 0x3d62bd897681db) (w 0x1a0a0c4c39317fd 0x20120e3c26d04d6 0x16b430142378676 0xb3e1318b68857b)) (q (w 0x1a0216ec9110235 0xb7207acc1101ea 0x3d2072c45f01ca 0x3d631f82ed05f2) (w 0x46a16ec0071019 0xd6627f82cd859a 0x6be0d781ad0595 0xd6e1b0863f06c5)))) (q (q (q (w 0x6bc2d543f39822 0x108c05a44a18b86 0xde229ac09502e2 0x11122d5c3730c52) (w 0x1c23a889d0a8a 0x173e2a282e4888b 0x88a222c44505b9 0x138c1ac460384ae)) (q (w 0x15dc4b34359888e 0x1bec22988fb123a 0x138c2b784ff074a 0xfcc07a8a328c53) (w 0x1c1c03486b30c56 0x61422384ff15fa 0x394425883d01d2 0xd6442984e3030a))) (q (q (w 0x211441d818510a6 0x2272072c4451042 0x18542e74359800e 0xb1c02b8c82888b) (w 0x79c2e1834d155a 0xd9a02bc4450ff2 0x15c42785cf8c2a 0x304202bc2dd01ca)) (q (w 0xe1c3a340e584da 0x70c5c6463b8716 0x434083863b18a2 0xb3e1678bde8c7f) (w 0x191617782ff0d01 0x3961b080e506c9 0x19ee17983050d01 0x1f6422e84670d9d))))) (q (q (q (q (w 0x82c62046c588f6 0x25ca072c3f301ca 0x15dc199853b0b6a 0x11fc4b388f3074a) (w 0x170c47d891d08f6 0x15dc4f184788417 0x1cda1f9c61111e6 0x434083875f00ee)) (q (w 0x18a416381870c7e 0x1e2c07084470b6a 0xcac3ca85850f46 0x79c3cf8545088a) (w 0x15c3c487830b86 0x2d6202bc47505ba 0xc8c4b342dd88be 0xb72191cbed0fae))) (q (q (w 0x2df43eb847b0682 0x3ac158883d11f6 0x224c0c2885885bb 0x111607580070236) (w 0x138c5f685e912cd 0x76c433885d0a8a 0x23ec48e82b91782 0x3ac222864d11fa)) (q (w 0x228202bc057050a 0xc8a02bc057000e 0x138c07588fb123a 0x1a743ae860e8647) (w 0x99c625816e888b 0xd62212c4250846 0x1c41380570b9e 0xd7a02bc007101a)))) (q (q (q (w 0x11fa1acc2f904da 0x1c3c845e98092 0x174c58a405780ae 0x307a2d2c5a50b5a) (w 0x18a61e683cb0722 0xdfe1bf838108f1 0x3ac3eb85e905b9 0x1a5c4dd42dd91f6)) (q (w 0x138c19d8bc116f2 0x139c22e847a88f3 0x1a5e22f86d48bd3 0xec429d843300bd) (w 0x1b5603c8a9a8d97 0x5c236bcbc51019 0x24c29a8169095e 0x1b6e0e082ae895f))) (q (q (w 0x1e62374ccb10a6d 0x1402375c7bb02f6 0x5a2377c4410992 0x9ac32242db85b6) (w 0xd8413689128de7 0xbe433c475186ca 0x191419c88808ea7 0x1b123e4c6cd0ea2)) (q (w 0x15342c646c5874e 0x11dc37447d58a96 0x31043a84477874a 0x1bbc3e446e98d9a) (w 0x1f5e496836e8ea3 0x113c1ff83fb0a39 0x1f660348b0687f7 0x1dda22fc45f0fd1)))))) (q (q (q (q (q (w 0x1b1423f477784fe 0x1f8e4d9862a8d8b 0x207a3f4c2590405 0xcfc3074237846e) (w 0xe4c31645dd8bba 0x111c3ea460f8a7e 0x1f5624185a88c5b 0x2e7c40b85451199)) (q (w 0x20fe42588d7092e 0x2262432c39315ed 0x2e044664873898a 0xa3c45488170222) (w 0x171463f82ca9103 0x23342a287469113 0x205c08888890b6a 0x18c466488991ae))) (q (q (w 0x233c431834d058a 0x23664f5846c911b 0x205c5998b691199 0x7b2476ca891186) (w 0x14fc0c441ed8a8e 0x7b20c4c54f0a96 0x62446188171666 0x23b425b84c50f7a)) (q (w 0x226444688db088e 0xe9441887f50222 0x10b4210802a8313 0x1745f986a713fa) (w 0xb1414b829500c6 0x218c088834d1356 0x5d40c181850eea 0x17143fa88890312)))) (q (q (q (w 0x1e6c45b888111ae 0xae42588a9107e 0x18320c4c5bf1355 0x18e448e874f1676) (w 0xa14152835f0d0e 0xfe404141ed8baa 0x153e26587e487f3 0x14cc298805d03e1)) (q (w 0xa944e585f080bb 0x28720f8c309099e 0x1d9a2f8c6551352 0x96c4ec4767970a) (w 0x1fd648785908fcb 0xd5241fc03f0241 0x1c414488184c6 0x1f41034889904e))) (q (q (w 0x1c407488d805e 0x1c45648ed901a 0x13942bc8610921f 0x48401384729223) (w 0x1bf44a887070cae 0x246e328811a9227 0x46c090803f146d 0xc41014929966e)) (q (w 0x14c2498c1cb0a42 0x24e62dd85070a82 0x4ea253c34d094d 0x12c209dc5e1062a) (w 0x11cc236803f004e 0x122a18ac11b0242 0x1c1249dc3870712 0x1c42049418986))))) (q (q (q (q (w 0x15a24b4c84312ab 0x14822b4c6830e3e 0x132c51f471f8a82 0x1cec131812692db) (w 0x20324b7c21703d6 0x3f644b80fd0656 0x15222a9c0310aa5 0x7fc10288e90622)) (q (w 0x25d62a286d28a93 0x5c008801b0fde 0x151c369498d92d6 0x6b400b898a931f) (w 0x26343f786d30362 0x4400d87830ff2 0xfc41f54783802e 0x1fbe22d80f087d7))) (q (q (w 0x221a3fcc45b08d9 0x1c0c42a498d892e 0x26466468bb290ab 0x143a4cac3a708fd) (w 0x9c2287c4c30c1e 0x143a138c6790d0a 0x2ac427b450f888e 0x267619f8af88d0b)) (q (w 0x23ba4cfc3410ac9 0xaca2b1c38f0ac6 0x6ec4cd88f50c62 0x187e30f8b708c63) (w 0x86c0d881ad1911 0x4400d89750b76 0x4400d8735002e 0x4400b8887002e)))) (q (q (q (w 0x263424840118036 0x5e0088389070e 0x5c0d6c5bd110d 0x2f2c0c2879d123e) (w 0x441eb83dd07c6 0x26343ce401788ea 0x159c4c78a008363 0x1c1452c86fd0c1e)) (q (w 0xf5c1ee80170716 0x441c2894107c6 0x151431d421b8e16 0x23be36980110e6a) (w 0x2dd248fc33b11b9 0xadc4a0c69b0caa 0xd843a88a750516 0x9ac48d86ad0dfe))) (q (q (w 0x86c2f3891f04da 0x38426f84e51202 0x1a9c26d84951796 0xf741c383e306f6) (w 0x5c008838907ae 0x1ccc386833b0b7a 0x1514298421b91de 0xe2c30885770e6a)) (q (w 0x2f2a145c011070e 0xa2c3ad87031486 0x1ccc19d86d30436 0xf741f185bd11de) (w 0x1c3400b801107ae 0x13342b14017910e 0xf5c00b81b08437 0x6c600883e307ba))))))) (q (q (q (q (q (q (w 0xe241c380ff0921 0xf741eb80170f3a 0x6b40d8801107c6 0x6c635a83aa802f) (w 0x14dc298825f0b05 0xa2c4ba88868517 0xf741c581ad070e 0x1b920d6c7350022)) (q (w 0x6dc61c437b8b32 0xa2a1ebc0af060e 0xe1c1c585bb0a8a 0xe1e39a801107ba) (w 0x183c65443dd8da6 0xf7444343e3888e 0x11f62cc847c87bb 0x158e2cc85970e79))) (q (q (w 0x10c57d46a78bd6 0x111c55988770822 0x1ad61c984c10972 0x1c3603980790e41) (w 0x187e22b861f11f1 0x24da10ac5470429 0x29c4154859b0b42 0x1cf618487668e6b)) (q (w 0xa3614689530d2d 0x1d4600384c311cd 0x254447a894f08d5 0x23be03889b68ecf) (w 0x24de05b84270159 0x9dc493494f833a 0x138421c856e84ef 0xddc11e892c89c3)))) (q (q (q (w 0x8f60cb8a0304fe 0x15be61382950445 0x1160328045023d 0x1c7a4a9c3090555) (w 0x95420b471f8a0e 0x12be04884f1095e 0x141c5dd8b391271 0xa140bc8a569273)) (q (w 0xcec1428a5692eb 0x18c5f089be931b 0x16ec14586190b06 0x282423f498f885e) (w 0x11fe07588fb17d6 0x200a4d1c5631229 0x11d444445f38be6 0x3fc0cc4889906e))) (q (q (w 0x1eac3c38765092e 0x6660bf8185030e 0x2d8c22985571059 0x2a924d3c827088e) (w 0x26ae2aa806101c2 0x2a1c1e0c3c11341 0x1ca40908b77071a 0x1bf4380865712a2)) (q (w 0x6642628a590e0e 0x20dc41785cf1046 0x1eac22388891052 0x125c5e249a1904e) (w 0x26b44d08786935b 0x26864448829105e 0x121c4b789cf024d 0x16d40888b80936f))))) (q (q (q (q (w 0x26ee0f389b70e8e 0x9a426d89ab040d 0x15dc29f8991127e 0x22ac229882d150e) (w 0x208c0cc88390a8a 0x26b43c388370b9e 0x111c4448829105e 0xcec4a082ba9357)) (q (w 0x13fc1218b109283 0x9b41358a74937f 0x1a744af83610fc2 0x1a41e349c78d66) (w 0x1adc5028c6b0756 0x1c1c3ae89bf1222 0x39c07189c70d92 0x111c41888251282))) (q (q (w 0x5ca4a0c33b152a 0x1f1c13182650192 0x1d744d385a5139e 0x151444488290d92) (w 0x173c41188210676 0x272e41c8837105e 0x11413589b316b1 0x195c4d9c95f156e)) (q (w 0x12044e586b30d3a 0x76c4d58485090e 0x26ec410833b1282 0x20e42a28825104e) (w 0x20dc2e788230332 0x20a441789ad0f0e 0x26ae4d0813f1112 0x1a7432b89b3138d)))) (q (q (q (w 0x66441888250d66 0x268409f89ad0f0e 0x208419d88891052 0x173c41189ab16b6) (w 0x26ce41c8837105e 0x123408781091275 0x166c53a8b969277 0x26ee19d8af90c1a)) (q (w 0x26ec0ed8577134d 0x281448f826d04d6 0x26fc49d89410042 0x1d7427f84db104e) (w 0x20844d986c90e0e 0x268409f89ab16b6 0x16f441888250f9a 0x208c0cc88390a8a))) (q (q (w 0x26b43c388370b9e 0x111c4448829105e 0x20de3368b108333 0x66641581991005) (w 0x154a444c27903b1 0x72c28f8521080a 0xe245ea882e880b 0xe263e685b308c6)) (q (w 0x1732290c10902d9 0x13dc41686fb123a 0x6642ea84c30a1e 0x17344164553888e) (w 0x1bec481891d0dca 0x17360cc85d50dfa 0x122248fc4e31241 0x183c36e44898366)))))) (q (q (q (q (q (w 0x25062df8ab88dbb 0x31ea2a9c553104d 0x2f1441749a1842e 0x26ae4018835134f) (w 0x18323c7c78f11d5 0xf960cc85d507ca 0xe240d681250a41 0x5ec2028bd50f56)) (q (w 0x20b452c850702ea 0x1c0c3c38803105e 0x16f424b853d0a7e 0x17ac41489230e9a) (w 0x130c11984db0c12 0x179c22388270aa6 0xccc15889ab0baa 0x6641a088250aca))) (q (q (w 0x6b641c833f106a 0x12ec26f85cd167d 0x2fb21c4c8350332 0x130c4134521874e) (w 0x1d6c38184f70b9b 0x15e421e84e512c2 0x6b2304c8350332 0x6b641c86090712)) (q (w 0xe2627180eb0f1d 0x1d341f286e51059 0x175436c89a9123a 0x167447046098332) (w 0x14fc53486e511c3 0x248e4168a870aba 0x24b404381c50489 0x1d943bb87ab04fe)))) (q (q (q (w 0x1cc42ad82eb02f6 0x1c0c2f585ef0a02 0xf943aa875b1206 0x125c3c388031246) (w 0x1f3422382331052 0x209c26186090baa 0x20e40d681991356 0x18dc0b841ad906a)) (q (w 0x18c5f983df085a 0x4442db82c5092a 0x154c26d8941069a 0x6b441085bf1072) (w 0xf5414541ad906a 0x10b6271855287cb 0x20d441c81ad1052 0x276c13b880a835b))) (q (q (w 0x6b60d6882a84ef 0x1402065c0cb0249 0x171424a4609859a 0x1944eb46378222) (w 0x17145a2476580d2 0x125c07f8ae68f57 0x166460c47cd8b7a 0x16dc16084949017)) (q (w 0xf3402183aa9247 0x10e427b49ab878a 0x222410249b389ca 0x150c5ea4889840e) (w 0xecc5c449bb8a0e 0xa5c08582ca937f 0x215c1aa49c78b8a 0x5ac0b88135125a))))) (q (q (q (q (w 0x27ac5104355831e 0x2544383863910af 0x240c54049cb8dfa 0x98c2c149d991ea) (w 0x141c2a187a693b7 0xd420383a08f4f 0xe4c2ae81f8806b 0x24ba0fcc8f512a2)) (q (w 0x8e4301492f81fe 0xd2460e460385b2 0x1f6a4eec18f13fa 0x2fc54249e38b3a) (w 0x170c06185b905c6 0xe24f2c28f0a0e 0x141c0f58223039e 0x1c4200dc9e50036))) (q (q (w 0x6e2e1801b051e 0x32420e7c1d30071 0xa3c28385c303de 0x74c31d86d283a7) (w 0x4428381cf0036 0x170c1d98c248037 0x7ae2308a0c83a7 0x7be2a185411035)) (q (w 0xf7c2c1401b8036 0x404523463b8ab2 0x34406c83dc8e23 0x148e01a852293cb) (w 0x2d72487c90f1139 0x1562203c40b080e 0x2662205c9cf043a 0x150449c4999852a)))) (q (q (q (w 0xadc62f82b89273 0x17e422d8c0293d7 0x27fe03280690cd6 0x94e475825312c1) (w 0x2cf2504c13502dd 0x8d41fc4a0d8c2a 0xfe627687cc846b 0x1b6a3e6c29d003d)) (q (w 0x444253431d863a 0x4ee1a4813a894f 0x15a2303c4d50c0d 0x6ac11e45698a96) (w 0x8f62e0893a8357 0x1d9a1d3c3a709c1 0x109c21244e18726 0xdf61be858e884b))) (q (q (w 0xf721bfc37f0d89 0x724645458f8026 0x482362c507188e 0x1d9e58886db8eca) (w 0x4840348a0516e9 0x130425c81850d9e 0x194602808c9277 0x145250bc12100d2)) (q (w 0x1d243898595044e 0x89e2ce874b0e52 0x2f4a50dc5d50dc9 0xc241524a1d822e) (w 0xb4c16882b69467 0x249c043815885a3 0x13aa169c34f125a 0x2dc45ee847b082a)))))))) (q (q (q (q (q (q (w 0x105607588fd11f6 0x160223dc7650cf9 0xebc0b8843504c6 0x1c44b4581821e) (w 0x6cc4bf4a3b914e 0x290e07f812c9483 0x29360c0826f1449 0x802538ca4f0515)) (q (w 0x2a060e4831111d2 0x5640b584ab09ad 0x10ac4db8be089af 0x242c5cf8747077a) (w 0x2a0e0f385b5052a 0x2aa45b4853f1191 0x16fc29e88d31506 0x293c02d84f0950b))) (q (q (w 0x273c215809b04c6 0xf540068ad48137 0x10ae283828b0652 0x171a278c34d0965) (w 0x234c40e88e311b6 0x234c5b288c88b8f 0xee42374a878a7e 0x1bec4a888fb14a6)) (q (w 0x252427184ff0dfa 0x186445e845706ae 0x111c2e388e3150e 0x2dfc47143b9917a) (w 0x2ff44a445c7903a 0x9fc2e382090356 0x25443bd86fd00f6 0x5fc510817d10d2)))) (q (q (q (w 0x1e841dc8457098a 0x5aa0d5c8bd103a 0xa2c0658b730866 0x141c202898f0136) (w 0x234c46485bb16c6 0x1c740298a850a7e 0x22f423a87fd11b6 0x32e0ba881d11c6)) (q (w 0x21a40c58619150d 0x20743d088db0196 0x1f0c1dc829d11c6 0x20744718b7f0356) (w 0x236c02985d08197 0x2f220d5c81d11c6 0xee652e868908ee 0x14fc46989f31191))) (q (q (w 0x238c23a849b0356 0x32e06585c7022e 0x1b120d5c1170935 0x23242e3c507080a) (w 0x66429e853f11a6 0x2074065801f11c6 0x3e438540cb91b6 0x2ad455f45d18206)) (q (w 0x25ac45e8547098a 0x1f0c44f80cb115e 0x1a260ba88e301aa 0x1ff622c845b18d5) (w 0x1a24096849711c5 0x35c06785d1179a 0x174644f80cb115e 0x1a2623987fd08d9))))) (q (q (q (q (w 0x20723fec28f1385 0x21344af45d18ba2 0x270e0e58038909b 0x285a529ca6b1435) (w 0x195c5ba4a5d8cae 0x662542ca590e0e 0x153a2e6c82b0b9a 0x200a181c17f0606)) (q (w 0x10b4415454f934e 0x20e42a784971052 0xcae2c2832a885b 0xf4a2a7c5531055) (w 0x61436e4553942e 0x66441381ad1046 0x161641587870b9a 0x1c0c55b82430ecd))) (q (q (w 0x1d743ad869d0cae 0x20c4410833b1832 0x6b44118185104a 0x173641581990baa) (w 0x15dc2e686190be5 0x153c2c2882d16c6 0x66441585e71072 0x6664138787035a)) (q (w 0x19f4135833912bd 0xc044898a85140a 0x240c17887070d66 0x6b60c28a590dfa) (w 0x666417842d0331 0xd942ca822d13d1 0x145a116c26d0ac2 0x300c03489ff0b3a)))) (q (q (q (w 0x18451a42f18242 0x13dc1f685ea8603 0x16843f743ed898e 0x153e595893a885b) (w 0x2c12178c17905e1 0x2b2c636458581ce 0x27fc0de45cd9312 0x6660cc8834837b)) (q (w 0x100422784230029 0x24403780b5015a 0x10062588a68802b 0x6621cfc39f0331) (w 0xc840cc43118622 0x1d9e1f88a8c8be7 0x1e1e47a88fb06fd 0x2a623f7c4c5113d))) (q (q (w 0x12bc37c40fb81f6 0x25e409a81330446 0x21c07d818f0fd6 0x211c4b888ca895f) (w 0x1fac4968c5110be 0x13bc27685669007 0x144055843489db 0x2ae13f881280a3)) (q (w 0x13402c84250169 0x3ac49044258df2 0x208600388c90986 0x249a051c0a313b9) (w 0xdbc0c7814f168e 0x63c49080e10146 0x21c3f58c5109b6 0x22cc00388c90986)))))) (q (q (q (q (q (w 0x22427688a5112a 0x13b44528821108e 0x225426d80891166 0x3842f288c68147) (w 0x61446781991686 0x211c62880a310be 0x136c04387eb1042 0x1c46484c308ae)) (q (w 0x22445984ed114a 0x1bc37c40a3912a 0x63c0b484af0266 0x1e5c07d808909da) (w 0x1be2037c0850146 0x28c3cb8091019a 0x87c3aa40a3810a 0x21c051806f1006))) (q (q (w 0x115c00388c90986 0x13b445288951166 0x10942b3406f8112 0x5c409b813313fa) (w 0x2240c7816f1412 0x21c496806f010a 0xa6411040a38fd6 0x88c49386f90bc6)) (q (w 0x25404980910ace 0x21c3f5892d0146 0x882051c0850112 0x178c09c829902ae) (w 0x2442b382230df2 0x21c3f580950126 0x4e603780850112 0x22944598bc71195)))) (q (q (q (w 0x1be4086810f108e 0x5bc0b8813301c2 0x2254042818f0272 0x4e6051885f00de) (w 0x43c3cb85a71149 0x17c0a7c8b301f6 0x95c02880b50842 0x217c111888104b6)) (q (w 0x1fac4658c51108e 0x2d62d388b280a3 0x14410e814f0c45 0x232c628884710be) (w 0x2d442f40518fd6 0x314442388950146 0x1fac04381391196 0x3ec0878797114a))) (q (q (w 0x1442b3813702d6 0x22540428089031e 0x21c09c80a300de 0x14434986f880a3) (w 0x1460378085031e 0x119417181530969 0x58c2b382230df2 0x14404a80930122)) (q (w 0x224042806f0272 0x2322028c7eb010e 0x56426988b3119e 0x24b4111885f05b2) (w 0x24c028818f0fd6 0x29fc244897e80df 0x28e34a88fd1336 0x11cc12887671311))))) (q (q (q (w 0x26a43a7860d15e6 0x1a1c3478639123a 0x156c53640b58baa 0x6cc48482450052) (w 0x28c407380b512fe 0x26d417a80a3056e 0x232c42385d5050a 0x233c42f827d069a)) (q (w 0x134c0aa88c91166 0x14443c88c3096e 0x3343cb83330172 0x127c44a80d10332) (w 0x31b44c44029844a 0x2d6475860d0836 0x217c07dc8cf1165 0xa44d882d31192))) (q (q (w 0x63c3f5856700de 0x30c0b380950266 0xa60688199112a 0x26a438189b30d11) (w 0x245c4bf80e70d1e 0x211c12280a30366 0x249c4fe84091196 0x24b41a482d3069a)) (q (w 0x230c46784c310be 0xccc028818f0fd6 0x28a4511406f8332 0xa4459806f1192) (w 0x33406888950f2e 0x4cc028818f0fd6 0x298126 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,16979255381),(4,8707908163813707972805),(5,1805979735667294212),(8,163),(9,119860593524869),(10,6493974575658317258887),(11,968354193227153473),(12,119860593524871),(13,127008962437301),(14,119860593524883),(15,6235476935654773530676),(20,68915819081415985340735588),(21,7181353014),(23,1044931881915957381),(25,8117414157133615939717),(26,1613965),(28,127558718603428),(34,1261029338288168967),(40,1026907036435193956),(41,9482387620504831451221),(43,1139537711398584407),(46,609138438975003871658447847592),(49,1121523314164293729),(55,20828684418353855460304693727208952346553180921881),(58,38386863053418398359134240),(63,8412679153702109192276),(64,76171514145718916993065096),(69,9335097462319832473764),(70,1842008532686258180),(77,74357756490422700509552800),(78,549707644132965457773498335366),(80,8560320698774472663204),(82,62870636653085369849487502),(83,702645111263600673),(84,972861642219069576),(85,1026926829792010340),(87,1711436586065240109),(88,837764099563708551),(90,519972560685230347577418159904106148741164),(94,1531274456545288211),(96,14093884496541143916583),(99,119861130453143),(100,100067639189659),(101,138546787311701),(110,35738154639377),(111,1139547611433074881),(114,122113314269300151913193504),(118,436899745752399889),(119,1130507972356915350),(120,767606847874518221259964350482),(122,1000293939048493144324409040928),(123,7268841412844082880644),(125,8412278302546263023669),(126,136901479833684),(138,314470321581096005162735452204),(146,623996137076612135549507182747),(147,8781695141205171814550),(148,779215654804922503),(157,1139516821147631763),(158,549711270910478341008260219022),(164,864776896871931929),(168,121506840641671),(187,1261023840260202504),(196,1121502422369714326),(197,6235476935654773530689),(204,1474612),(207,170976205807638),(208,548888),(209,14093884498193632993367),(210,3579091739247865643088),(211,15906668685),(212,572025878663061589),(213,14564376601),(214,2535563673064633013018261641945113),(215,135252212474006),(216,1751947539282190342),(220,911155303937126173494917251076),(222,56494238554698649290322469240568881156),(223,1315106069726666756),(227,1842030526073356337),(230,38386863053418398359134256),(231,1044961022799421573),(232,38385793097219529056239648),(233,8560329705974398378119),(234,810742502202318980),(235,1265547233580154912),(236,1026919682631049348),(238,161631296610310),(240,9335097462316812542088),(245,9335160511064878801074),(246,38388006751550968351350837),(247,15638257893),(248,37783433354946639397535773),(249,131404995559591),(250,1035927981531652230),(251,1108009767241474203),(252,1878069771070382165),(261,1022608294668062850242652594198),(262,1531292599292977237),(265,11474446838077608960055),(266,1121522213914583209),(269,1711554783766814797),(272,9224227824150620029085),(273,102266259734690),(275,115154169283443242308337709),(276,114861087508177387602190381),(277,33249445004549917436936224),(278,7464808244169688853605281725415433),(280,15385147558008279416877),(281,4686035998007800537143),(282,1207024624592855044),(283,100066832949311),(286,8523395679932774629508),(287,3394583752916427022358),(289,1585320400853245984),(293,14094708658021262041135),(297,1720444885033271343),(302,58337681342873122077122715),(304,67102983767830900373586054),(312,32038895664264827462058000),(315,77378373722796522057474193),(320,2576140874392338483305826174320684),(325,9076843046387410649286),(326,6937351639313341500753323632287763),(333,837769598330101906),(335,626467786025566779028117192836),(336,227799103071384261606997467148),(337,11363649248705133297709),(342,153935990169617),(345,1387164214124494853),(346,38387453524886736060530736),(350,1153060608063275196),(354,104465886920854),(358,194065949990934),(359,1040457420823257257),(360,1396149423549374486),(361,544751955003749634081444544657),(363,155039394127890),(365,7010614031154278482062),(366,124826276771591381934350340),(368,9445602263832808669337),(370,140754200363191),(371,113260906021007),(372,70125593671962976278880422),(376,3969995475882552868664083485722946913886773273),(384,1261083216572555289),(385,563005485268607005),(390,702614322790277145),(391,135805257162916),(392,1031430430090666036),(393,1153027618351849617),(394,6896712543703496560642099014533145),(395,851279847053607069),(396,1139514621721690274),(398,869294245831614633),(401,1022608598670229528097451335705),(402,16644866153),(404,609136625549358428175966994566),(405,9187519004480456024233),(408,13134550210374361849892),(410,8818584112559025389730),(418,38085074315869460290175015),(419,869299743725289634),(421,9335047910077265846336),(426,36889768707479620879916270182416351368),(428,571992890495377453),(429,122113314174702019548717088),(431,4685765761687045447728),(435,140754200354985),(445,1711436584656273491),(446,762601289891228060355339108358),(447,881516675039932465394288345092),(449,9298280536465791688873),(450,887298196832829572),(451,1121489225746792580),(452,38388006895679900456771609),(453,124804368744580),(463,869298643609600052),(464,13691822212),(465,15386372553602752987186),(467,436896997912608790),(469,1468220762757849094),(474,1121523314164293758),(475,126457663250566),(476,334876401347877404246840454769862118678550),(478,8560158547195238596744),(480,7464543298107294409678940698877961),(489,15053020595190753755202),(491,14020912673430744506413),(493,1044931881915940997),(494,9798992004),(496,562996686222671901),(497,563005485268770886),(498,9076843046387410641094),(501,1477237858623922246),(502,114860939934234693262360653),(505,63477573991950504935607605853692813374),(507,7464233774709171003056370552799260),(508,136903896260761),(509,1044961022799651022),(512,6896281739058667973788147650707460),(513,7121298999746992775313),(514,9298203974172413337733),(515,1121523316177870989),(517,1135045110847455431),(518,3481929),(520,1657384043480211527),(521,633901773748872709502720655520),(522,4605248179172709738345306038479912446600773657),(523,7305658333200229924999),(524,227057674674255),(526,9445872513898734166197),(527,1724939137671037008),(532,9187514495383337353363),(533,623996137298067665865927999656),(534,767606847874621819445362221080),(546,1400689311288639550),(549,981897982156128310),(552,1712272),(553,1071984270166769830),(559,1540282755445891091),(563,195719848419405),(564,454916894853079110),(568,227806659927749087301925576716),(571,51512574883901990418802218112551149618),(572,38386973832963681350492182),(573,262463237744553761984097697801),(574,1540298698364862486),(575,8377244302933689243461209767206937),(582,69823657410009289765077124),(583,1040449722765156487),(585,37783433354957087375491120),(592,127005875339414),(593,12986944727088527310875),(595,118210453495986),(596,124826092304153396034289690),(598,11437553318590417354790),(600,32039670540121858879045636),(601,1121500773102272665),(606,12987079838376621506589),(616,6235476934005506089025),(619,5111672356481666569127838394466444),(624,15385052987366524493860),(628,1121523315170943128),(629,17614218290707897049534109230584750124),(630,1026943325017047140),(632,1121502422369714329),(638,38385793119740276106379296),(642,9187550532977523703905),(644,1585320401322909713),(647,563005485268844629),(651,881501563393400308432514744324),(653,77380587629359780008001717),(656,103367843486942514576285721),(657,1062975421308764301),(659,576949881743031782161245421718),(666,62568921720526574835605640),(668,123314344747336099095494722),(676,5030607092461034819025519951233160),(679,263427634992138555839957357772039153323319419744813081),(681,5679337159514505195038023350485017),(682,70126220933327874010955926),(683,1477290085963178064),(684,138555311210682),(689,4538385488073689104469),(690,37782953658532082238308398),(691,1026940575633997924),(692,37480722248663321169739820),(695,74356059173766546995822742),(697,8560329707621518287023),(698,138554371571884),(704,569519521387300352600585650311),(705,16040706222),(706,153935319080967),(711,981897982155833478),(721,1909593318791725106),(722,115461677083684206663426110),(724,116010759012502),(725,77380587498735597725696160),(727,1130525566757953671),(739,9298203975272126390441),(742,519972560624343499849060016147181626384428),(743,1139547610426122409),(744,138550613057660),(748,1711436585125765173),(750,1720444882952609847),(751,139102919516317),(756,1540300897656692758),(760,1932092074602209302),(761,139101174472756),(763,31435023104301719850500104),(764,1751936540138848260),(767,9445872513899338244253),(768,9445872512250003554485),(769,105016045478050),(771,77380587431177754084917405),(772,3579082725447983898646),(773,1153058409308422313),(775,1878069770869022805),(782,7600851279873414643848),(783,26297272838395678129823769),(784,1769950938648330244),(785,67102467358087024095707278),(786,1711436584052219964),(787,1121522215793647785),(788,3657466509564609364549745593785629328673931268),(789,1823994134176776196),(790,202317321011297),(791,1062977070778040389),(792,15385071003414905135109),(793,117659019255903),(794,77380587539282836839481501),(795,999917328870719671),(796,3547445),(797,1135045110847193262),(799,574474000741979680196495859848),(802,14905446628856040898589),(803,1040450824827363480),(804,3252503),(805,25994340335139282386731012),(808,3449113),(810,3514649),(811,3547417),(812,3219739),(817,3514653),(818,3547421),(819,11364509455475548790788),(820,1153058410315161769),(822,3252517),(825,3252519),(827,3350823),(828,1769972931565568044),(829,14905446626656480772125),(830,1783483730447679532),(831,14499618272979467206722),(832,1819512527466643500),(833,1842030525603495980),(834,3579091739247865626692),(836,12544263402266236141574),(837,31435650392705808942235656),(840,238047958835236),(843,1540282755446136851),(846,3547447),(847,307041168638452088749129244700),(848,14316060564863114977284),(850,208915598762076),(851,114852565035854140124397653),(857,3547457),(858,500950144646211311687383373817160844091458),(859,3252551),(861,9224493560170953719986),(865,3023177),(866,8560329707621384003716),(867,3514697),(869,609136323133350497794323972231),(870,14942340130748496445506),(871,14610298737421724516418),(872,968374537145360519),(873,92368775725188),(874,1116985626589282441),(875,136904701575252),(877,14647975838707079127058),(878,4612140935322240983072),(880,19647332235247982129479712),(882,1711436586065633372),(884,435579043755355389315240166094248790573088),(885,1035913686403522593),(886,1153027619626958993),(887,1585320400316006429),(888,1927607717301207090),(889,14905446628856040923165),(890,32946955232168386186657838),(891,500952138812718588541389260574724058382364),(892,1026900988382969956),(897,3514721),(898,80273342496852),(900,1855543526864781392),(901,1134987379439861884),(902,7895967656007152246870),(904,1040432131183157383),(905,3449189),(906,3481957),(909,1711436585126060123),(910,9445602253386978402457),(911,1121523316177797284),(912,963850593599782998),(916,3481969),(917,972865490711134341),(920,1585320401322582033),(921,819735405523927094),(922,4612100396326377136164),(923,684627416702812184),(924,80273342496864),(925,1040435979809554582),(926,4612068869479248314397),(927,74356059200793093166407842),(928,136354073264332),(930,1153060604975915181),(931,8560329705973257527465),(936,567506885604466773),(937,118780872779648457616302126),(944,88520953921552),(946,1787965337627672585),(948,88514981232656),(955,869299194304995473),(960,8560329677933764706449),(961,1335320),(963,1032566818266047018599832535044),(966,3579051200253008257049),(967,38388006882169101574660118),(974,981897982155882520),(978,140754199281760),(979,1139537714687090857),(981,8191327264458147291289),(984,4612140928723358785553),(991,2576128491667288936085707345477676),(995,619042261483807790925434208406),(996,53171269989667405922270528087676682269),(997,9335174023513497837737),(998,6678482521300979605589),(999,563003285440004149),(1001,38386973864499874327928857),(1002,977399330800853158),(1003,7121289985950399873184),(1004,12101532542244747419653),(1005,31435797993673398306619428),(1006,67102504206532578171371670),(1007,125352781979717),(1008,1396149423549374502),(1009,122414069709917650558271494),(1010,1153027619224346784),(1012,72241877799447149084442760),(1014,8117414157133615882380),(1015,1134975282328608797),(1016,1116971878934913053),(1017,9150634524628783259783),(1018,1445715960773869616),(1019,1657381842846081063),(1020,186923151433747),(1021,1720444882952806479),(1022,968374537346662550),(1023,38385793119740276307787798),(1029,14093884489945483583543),(1036,968378385771577497),(1049,626467786025566779028117192839),(1051,88558502237201202464522306),(1054,1491011),(1055,1261025489527693319),(1062,29318849481633907052060694),(1066,1932166842198655008),(1067,102770058298488782059905053),(1074,1603340298196131925),(1078,11806353092076257116189),(1079,103366241173637),(1080,16040706225),(1081,58830382407709),(1082,140754200363062),(1083,1477237858892283912),(1085,3394583752916427022344),(1087,3579051193653321211912),(1089,13134824931601100324932),(1091,136349240836228),(1092,574473094121388434720839237764),(1093,9076766473646993752159),(1094,70124191552762044587573382),(1095,1878047778421571637),(1101,38388006954236043609112624),(1109,1121523316177813670),(1116,15089914069593136472110),(1122,4259921471595618310082185695367510372764729388),(1127,563003285440045109),(1132,12545173129390964834357),(1134,2398355979149565435926),(1136,14056905430107817664580),(1140,869296994543542434),(1141,1720444885033271358),(1142,16980295848),(1143,8560329678483520364679),(1144,7121289985950399873177),(1145,1720444882952806462),(1146,3416421),(1147,3023205),(1148,169328817659957),(1149,3383639),(1150,3383607),(1151,2547993),(1152,2287643992258695602198),(1153,3416445),(1154,3121505),(1155,37783433354953239219109968),(1156,30225580658762184805892100),(1157,1071984270166614182),(1158,307041168638461097597651427356),(1159,16980574422),(1160,1720444883154100286),(1161,13023815693936053395461),(1162,37783433354955438108090450),(1163,1396149973036736534),(1164,186923151450197),(1165,231449345335318),(1166,3383679),(1167,4685909894469455093782),(1169,74357129229051205103542439),(1170,1387144422915194909),(1171,869298643609600157),(1172,6896712543703828633564471602970649),(1173,1157562001754161216),(1174,106115691282594),(1175,972895729965277320),(1176,70126147164344535259332741),(1177,2531613),(1178,1860053722890649650),(1179,7637744768020833730696),(1180,1121527164602982526),(1181,46525130028078520911665808566995312665),(1182,3137889),(1183,38387453493361538668937248),(1184,1121514517668749490),(1185,3449141),(1186,1855536379099480096),(1187,436900845264027665),(1188,141295700901952),(1189,871612556682188538033276715033),(1190,1441205211435089937),(1191,62569032400989367489888392),(1192,3416405),(1193,1387177408263913501),(1194,139100435439670),(1195,3579082728199984545824),(1196,6715317457704702353462),(1197,1860056472475123774),(1198,574473093641755076055350427813),(1200,1720444885033402462),(1201,3449173),(1202,3136315825087020679204),(1203,115465033918161135642271766),(1204,139102583701558),(1205,136904768675993),(1206,314474552895314694600279851037),(1207,1044962119425319062),(1208,115457101809195093984813111),(1209,1040435979809603750),(1210,19647332235249081842376729),(1211,38387453479834795660148768),(1212,7010469897823791005838),(1213,71939646596776409689276550),(1214,8191061518541202309262),(1215,169328482099236),(1216,1139548157295566941),(1217,3137905),(1218,1121523866067984537),(1219,226505905651744),(1220,262470492037476332793191841836),(1221,75264155684703894810968198),(1222,4685765761687045447712),(1223,349852148927503762064610865043195544543329),(1224,33249297399054536035139616),(1225,9445872513898734067869),(1226,1540282755446333462),(1227,84118277095452),(1228,860288146155643045),(1229,3416373),(1230,1720444884026351671),(1231,2576175537620132838658997471363127),(1232,70126110063690805383864486),(1233,37782916828106975731163218),(1234,8781695141206178586793),(1236,3514709),(1237,99143944953957296569434180),(1238,1121523315238051993),(1239,1720444883154198590),(1240,9335052421375286984858),(1241,1585336894333091919),(1242,563000536660934709),(1243,70126220910809875941351590),(1244,8560158544446727987336),(1245,1040457422433755271),(1246,74356280534697629862477956),(1247,8523368657784918950023),(1248,85838345315539250143535116),(1249,1044961022799323269),(1250,118208439959606),(1251,118209782268051),(1252,1860016886029533206),(1253,13023838211936069525533),(1254,4612235510911798231069),(1255,16040648878),(1256,1391681012522254396),(1257,14020097521897922011165),(1258,77682671352606235182931997),(1259,1787965337157812228),(1260,126035128867289459990233148),(1261,16040706239),(1263,32644834489262066062721056),(1264,1711436586065633340),(1265,31435797926119403896061988),(1266,12147990662),(1267,1400688211777126460),(1269,11438305414230294315014),(1270,999903580948381729),(1271,3449175),(1272,136904768807128),(1273,136904701681880),(1274,3449161),(1275,31435650401713008196976648),(1276,38387896201690914952200230),(1277,11437553318590417379366),(1278,869296994543485073),(1279,102769504914180969685262345),(1280,9298203974172413624516),(1281,1153027620096721041),(1282,14647012062339038109700),(1283,93098061459261193252651012),(1284,8191210155471317213326),(1285,37783433305410893599178784),(1286,1139547609352380569),(1287,1387141674270367780),(1288,235847391846422),(1289,12618144956902162448454),(1290,3394583759516047278088),(1291,15090697696477651927065),(1292,2435177404754204631044),(1293,1711437685778587740),(1294,106113677860960),(1295,1010197459362789713817104908354),(1296,1531277205324840989),(1298,11806488200064608370720),(1299,9335097462319832735908),(1300,1139514621251829917),(1301,9076843046387410583663),(1302,8560320698771720708229),(1303,124807187701924),(1304,1396149973036736550),(1305,1387177408264028189),(1307,841831266974935055394060419076),(1308,1477237856945774609),(1309,16980426966),(1310,2695479),(1311,38388006945228844220153904),(1312,169335864090677),(1313,972895727750684808),(1314,1715924790516776992),(1315,1040432131183132807),(1316,1589806406750928928),(1317,1026926273861558336),(1318,11806488200064608182289),(1319,117661570228358),(1320,563000536660975669),(1321,1535797300311138396),(1322,8191210148874046062737),(1323,2398355985748044693536),(1324,193520556802080),(1325,1585320401322909721),(1326,15976722376367641198617),(1327,1108016912255041711),(1328,1107986125795221654),(1329,1153027619291414685),(1330,1585320401457127441),(1331,186923755470933),(1332,1531279404817883218),(1333,3121493),(1335,574473397570256365456716431445),(1336,74357498236005668575887494),(1337,4612235516961729716306),(1338,307041168527758110209454997532),(1339,169337474703413),(1340,3726679202636424151072),(1341,15053020599039849799746),(1342,837764099563724943),(1344,70126147015728496335175842),(1345,75264192600698496434462889),(1348,3726679202636424069152),(1351,999899734335553686),(1353,8412471972176331546709),(1354,4685909893919564873760),(1355,1139516821281816738),(1358,4686035992510107975709),(1359,1040433780048076967),(1361,17248002113),(1362,31435023095294520595759112),(1363,10470228103),(1365,76473265944715673285705885),(1367,229254953140309),(1369,1477236208819634246),(1370,1135032458745126981),(1371,1396149973036507155),(1373,115465993148859566548385839),(1374,3579051200253008281629),(1375,436899747094626336),(1376,2531609),(1377,2924873),(1378,12545173125541533229092),(1379,12987079838376621940768),(1380,56826646987983072070380302455355416580),(1381,2576128490155799620174094440783916),(1382,136354408882380),(1383,114852565098902885035974693),(1384,940942028867007175288410570820),(1386,9298203974172413624452),(1387,4990062092083231716643599101255849),(1389,29318849481640505531318301),(1390,12987070831176964505632),(1391,1711437685778587708),(1393,136353871487108),(1394,1720444884831576111),(1397,210015244607550),(1398,3726679198787932004381),(1400,108312969494662),(1406,3579091732647238639624),(1407,2398355985746635202582),(1408,1139547059999326365),(1409,71939646596761015184359593),(1410,153933305790471),(1412,63473212966826715842528976156623970310),(1413,1585320401323024416),(1414,122408425186410819356295234),(1415,18740379517029239962648584),(1416,119688342092277903713206338),(1417,1004420928095387712),(1420,9297978721614351212598),(1425,38388006954232195318456352),(1426,6493974569610130817159),(1427,16040730798),(1428,563005485268770852),(1429,106397573658627413702639648),(1430,69520909288624140833661064),(1431,71335183677961894102401192),(1432,812187197062818173496804802585),(1434,1878056575655444533),(1438,140754200223897),(1439,193520556818524),(1440,1585320401456799761),(1444,1139547611432943809),(1445,1121515609998917656),(1446,7969961814377993674887),(1447,33249297399069380650074144),(1448,136349979189382),(1451,9335178527112722612397),(1452,2435177404754204606468),(1454,1121526065091354820),(1457,1121527164602982497),(1458,140754200355045),(1463,4612122917624860639254),(1466,1261061226339966998),(1467,1531277205324726301),(1469,1040457421293019305),(1472,1040432131183288470),(1475,8043649714781443809426),(1477,238048294379570),(1481,1589824000480542749),(1482,1445708812404686877),(1484,1671365),(1485,93096364764195256132927541),(1487,136904768684215),(1489,238047824592932),(1490,15385134050509878386741),(1491,8191327264457945718919),(1492,999917878962151559),(1494,9076838537839242788999),(1495,38387453524888386267496496),(1497,1657385142991986736),(1498,1607845547359404112),(1499,33249445004552116728627268),(1504,11437553318590417379350),(1505,93696436884977388666396697),(1506,136904701575337),(1514,8560329705974398263431),(1517,1022421581635739802),(1518,11437373172956055117849),(1523,972865490711109768),(1524,1121523315305160758),(1527,1062977070778040357),(1528,135802303979684),(1530,454916894853079072),(1531,1121523864993980569),(1535,32644834507279763107266628),(1537,186923755413586),(1540,36266966164659857396906763469619957039424327589892),(1541,3910970977696532979718),(1543,1477237858758156356),(1544,14905541226988472623148),(1548,14093884496544365289527),(1552,1387164214929825837),(1556,227056332455986),(1566,3911160158018880258092),(1568,14905446628856040955950),(1569,1540278906819895303),(1570,92369782513692),(1571,1040457421158785193),(1575,1031427681043259561),(1576,105015642783906),(1581,93702597984902519279960070),(1584,229254953082962),(1585,4686035992510108016669),(1589,32039855016569794759639046),(1590,1720444884831682607),(1595,32038895686787773938122796),(1596,574473093641755076055350427780),(1598,1315106070867517444),(1601,136351724003460),(1603,572025876515315765),(1604,9076843046387410387110),(1607,3210116308882340356121),(1609,1121531562515169449),(1622,1035927981732978822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711032 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b426b80071149 0x22540c7816b00a2 0x232412b806e8147 0xff426a88b30166) (w 0x63c02881550146 0x61457e406f912a 0x2cc03084371166 0xb4c301885f015a)) (q (w 0x3443cb806f02b2 0xa40b584db019a 0x4cc028818f0fd6 0x6145248a5a8053) (w 0xa605f802880df 0x66446480fb1129 0x5a404983171452 0x4cc0c787eb017e))) (q (q (w 0x2fc0b440a38052 0x28c42f89270126 0xa4099818f0fd6 0x233c1b7885e8147) (w 0x2b2a056c8c91166 0x2b2061c8f30ff6 0x2324467885f0156 0x159c44a84d51166)) (q (w 0x5a42558199012a 0x2fc0ac80d102da 0x63c09980290146 0x24b4504402980a2) (w 0x25ca028c9fd04fa 0xf72051c1e7059e 0x166450540ab937e 0x1bf44a883091442)))) (q (q (q (w 0x1802056c4c30a02 0x2d2419086150a36 0x22bc065889e817f 0x4de261846c81f7) (w 0xd1209cc27f0411 0xc1c48f82b91852 0xa1447c80eb17ba 0x18e434e84570986)) (q (w 0x53e10686d90dc6 0x2b2a0a9c8ed01f5 0x2b040bb415589ca 0x281458841579466) (w 0x59e12d81f482c7 0x5a20b5cb0b1251 0xf720fac16d0862 0xb12085c1130216))) (q (q (w 0x2622027c04f009a 0x17443d0421f8bb2 0x130c26587b284af 0x26c442a868e84fb) (w 0x16e414180c9054e 0x15ac2fa85fb0896 0x10cc05242cf8332 0x29610b8b270b06)) (q (w 0x874169c29b03d5 0xca432389cf0896 0x141c14f800f001a 0x85c59742d992d2) (w 0xf542b582e38b06 0x37a16cc50705b2 0x255a190c5410b76 0xd1625b85fb0c5e))))) (q (q (q (q (w 0x16e416782990669 0x6cc0e5873308c6 0x1f445ae871f0bea 0x1e24190883b030a) (w 0xb645ea87a7088e 0x27cc282849716ca 0x25a42a085070b76 0xcd62b58b98859f)) (q (w 0x22341fd818f0165 0x78c2bf825904ca 0x1e343d683351556 0xd14167838d006a) (w 0xb6422387a717aa 0x14143e885bb16ca 0x61442085410a0e 0x125c3c483211076))) (q (q (w 0x2012167c9f312d2 0x211416785070f96 0xb662a086c4859f 0xe941de80611429) (w 0x160c145821d03c6 0xe3422384c30b76 0x211428283a107aa 0xb3c420840510a2)) (q (w 0x20ea190c5410a0e 0x6644228851119e 0x1504283840505b2 0x27b216cc2cf1082) (w 0x1c0c4218501090e 0x1d3426d84e304ca 0x241c2c1828b13b6 0x17542ad83d50bd6)))) (q (q (q (w 0xc844298b5d1402 0x2104261844705b2 0xb3c42889f30b76 0x150428388450a0a) (w 0xb663fa8364859f 0x85c1d083d50b05 0xee28e8b2f0076 0x1e42167c2cf1009)) (q (w 0x18645b240fd81fa 0x2cba19ac3570643 0x254456243458aea 0xd9639787250c72) (w 0x189c5bd89b70655 0xef62a0850703ce 0x12820f9c1f3136d 0xff62fa86bb0906))) (q (q (w 0x2d94578851f0116 0x3c4f9849b03a6 0xcd41de801b053e 0xff2045c5070a82) (w 0x248c0458b5d0ada 0x14dc14583d5085e 0x27cc5b2849b03e6 0x150428385050b76)) (q (w 0x22e16783bd066a 0x2e7c24b83bd11d9 0xb3c19a85410116 0xb3c1de88068117) (w 0x2a0c051408b8116 0x31c0c440a38a82 0x86431d85b91282 0x160c1ea83df068a)))))) (q (q (q (q (q (w 0x28c00d85bb14be 0x2d9430a85070a0a 0x3453840c78a82 0x280412081d507aa) (w 0x141c2dd8b5d0e3e 0xafc09e41898a82 0x10bc21985370582 0x85c2c189cf07be)) (q (w 0x6c2dd839d068a 0x18542a085070a0a 0xa5414b80a316ca 0xf544b78582827b) (w 0x62409e8ad501ee 0x27cc008801b0936 0x185428385050146 0x3de063854116ca))) (q (q (w 0x14dc145842f1245 0x28c06380f703e6 0x16ec282808b13e6 0x22e16785410a0e) (w 0x2042009c39d0025 0x1c451408b8116 0xb3c1de808a8147 0x1d1c243832a8117)) (q (w 0x16ec16382c50b6a 0x31e2a28b9f03ce 0x41c31f802d0715 0x442da8b81021a) (w 0x273c3a38545018e 0x3de2a280c704c6 0x41c31f802d1379 0x16ec2a280c70022)))) (q (q (q (w 0x3dc4d281271216 0x299a063c54503ce 0x41e26180f794a6 0x22c42388531082) (w 0x49e0638851108a 0x4f65338a6b0d4d 0x6262ae853f1345 0x1b0443b41d588ae)) (q (w 0x14fc03483970c62 0x21040c5884283e7 0x7520c5c84b092e 0x11d424d41d58986) (w 0xafe06389548433 0x5e06880d9002d 0x31b2160cb0d01c9 0x300c6208c110b32))) (q (q (w 0x266c4a8888f1842 0x2c3435486ab123a 0x111c4ab84c10582 0x18aa167c1850726) (w 0x25440728c0308b6 0x1bf403280690d66 0xb3c27f89f70e0e 0xe4c0c284470a7e)) (q (w 0x20f40cc8853059f 0x1e242e7883b1096 0x1ad2195c08b108e 0x1b1c39286050ab6) (w 0x255c38b88f5096e 0x140c51781b30662 0xcb400b8bd50b5a 0xe4c3c687ad0656))))) (q (q (q (q (w 0x61415f88431082 0x14fc223818b0f12 0x211409385cf1076 0x211c425883d0a8a) (w 0x31e5f480c70116 0xe9426d84550915 0x130c1f1850f0312 0x62e2618188824f)) (q (w 0x201215fc41f0345 0x434523432b818e 0x4f2086c28f13ca 0x1ed219ac55d099e) (w 0x2aa1a2c7b3000e 0xa5c29340ab8216 0xb3a055c10b0156 0x204c406881f1012))) (q (q (w 0xe7626186dc859f 0x136c1d284550c6d 0x204c28783e30316 0x104a1dec81d101a) (w 0x201c30a834d0322 0x1ea40868199059e 0x44425082170f1a 0xef4223880d0726)) (q (w 0x1242086c8130b76 0x12cc16285b700c6 0x18e08284970b76 0x1eac055815f0e55) (w 0x311439540ab820a 0x118c3888aed07ba 0x18c05585b708aa 0x2074506880717ee)))) (q (q (q (w 0x16ec0828497024e 0x204c086878501fa 0xac19580c70116 0xe4c470406388ea) (w 0x157426186a70316 0x49c47340ab8f2e 0x4362ae896c81fb 0x23b440e81d51019)) (q (w 0x31c0458813101e 0x18e063881100c6 0x32c045c8cf029d 0x171c46540c7800e) (w 0x1c46f87cd0a7e 0x32a0a7c8b10a8a 0xb3e3a8800714a2 0x6541ea809b0515))) (q (q (w 0x141c49c840515aa 0xb3c435818b1196 0x53c0cc88bf0936 0x1c06584570b76) (w 0x207c5e285451162 0xb3e00782d2829f 0x160c19483d51065 0x232a169c507139e)) (q (w 0x53c2dd80fd13e6 0x67444640fd917e 0xa2c438836f076a 0x101456a83d513b6) (w 0x16ec28389391376 0x124a194c545029e 0x232c29f855d0ac6 0x21ac17587c50652))))))) (q (q (q (q (q (q (w 0x125c46787cf07c2 0x53c47384c301fa 0x111c40f8063050a 0x1c0c2a7432b917e) (w 0x1c9c396865713ea 0x614158883d0e5e 0x1e0406e877c877b 0x18140d982eb1452)) (q (w 0x141428185ad0fb6 0x2ecc2ca85770ab6 0x1e3425b87c5077a 0x20041c9853f12ae) (w 0x111c2a2828511be 0x26b43d1818500c6 0x3762e7886b029e 0xab403083550ef9))) (q (q (w 0x12142068655078e 0x1a3434783a5090e 0x78c132897f1156 0x2aac1c680350366) (w 0x15144008b5d0a3e 0x18c15885cf10d6 0x141c0a789ad0f46 0xd640f87a71272)) (q (w 0x48419c80e308f5 0x1acc32b836316ea 0xb6439782ed05f2 0x111c158883d0b22) (w 0xd43e242ad830a 0xe344ab878d096e 0x15dc156855b16ba 0x237c06e88cb1272)))) (q (q (q (w 0x1e8c0c28063088e 0x21ac45f814f135a 0x2f1440f832b0b9e 0x1b1c35a4035903e) (w 0x255c28983bd0e2e 0x232c3ef85030a7e 0xac441e8b630a0a 0x15140a7847511be)) (q (w 0x6142238063103e 0x255c1de858c81bb 0x61422383930a7e 0x276c52a8582855b) (w 0x13fc070840f09b6 0x19543818b751276 0x61446f82b1107a 0xe8216cc4c50f8a))) (q (q (w 0x1c7c51383b51262 0x25fc20781b30516 0xb64358868f0dd2 0x20f42dd84c10972) (w 0x9a440f85450562 0xd4137877d04d6 0x233c4738185088e 0x15dc15688cb0a0e)) (q (w 0xcae03188df01ba 0xe3431c8a410e3d 0xcac52d89570e0e 0x3742bb82ad1196) (w 0x614223806311be 0xe345ae87de81bb 0x80c0308aa48657 0x19f40f182b3140a))))) (q (q (q (q (w 0x6cc17685830ad2 0x1ba44bf82a5081e 0x20f416c86b10d1e 0x233c14288df0562) (w 0x6144ab84b90982 0x1b042ab42d9888e 0xc6c1978b351606 0x232c2d6860505d6)) (q (w 0x1f1416c8b630a0a 0xcac4ab878d096e 0x239c06e855b0b16 0x207c2a288cf030a) (w 0x9b4135806304d2 0x111c01a826f0efa 0xd44d687a2806b 0xd645f881f029e))) (q (q (w 0x232c29f855d0279 0x1f3c3e282eb0652 0x3f4261849707c2 0x21ac2e788e7117e) (w 0x18c142814f006a 0x26b440f4035903e 0x6cc51740dd829e 0x232c1c38b2917aa)) (q (w 0xc7c10a80d901a2 0x22fc0a7886b1292 0x16ec01a81990b96 0x255a07ec81f0a8a) (w 0x114c2bb82ad1302 0xecc46587df0b5a 0xcb44dd81e917aa 0x237c30c8447002e)))) (q (q (q (w 0xd40cc85cb029e 0xd5c40f85450b76 0x22fc07e818500c6 0x20207ec0dd0f46) (w 0x1b1462387cb0062 0x207c040c5410a0e 0x232a01ac0350332 0x5ec262803517ea)) (q (w 0x3743d180fd0f8a 0x80201ac8a1117e 0x2b4206ec1e304e6 0x3f62ae88f51206) (w 0x23ec206828d0c51 0x1934329839111fa 0xe9c5b7811f154a 0x4f607582b1107a))) (q (q (w 0x78c3c0827512b9 0x15dc384414f842e 0x18c2dd850508fe 0x1c943c38722842b) (w 0xab64ca8ac8851b 0x240c11485d904e1 0x93415686e711ea 0x7cc14685950b1a)) (q (w 0x27aa0f9c55d0a7e 0x1b3433a811b11fe 0xe9c14282b1107a 0x2862114c06501d6) (w 0x2a8c2e5424d849e 0x18a2138c5450b76 0x284c28983bb072e 0x1774479853f0dea)))))) (q (q (q (q (q (w 0x22542818697135e 0x23d447d891d13ea 0x1bec37f8b630a0a 0x15dc2bd85790dfa) (w 0xac441e893f09fe 0x18c19d84471132 0x2d8c0ec428d89c6 0x4a410283b110e2)) (q (w 0x4a60f4841711de 0x11e407080d30e0a 0x35403d80cd0332 0x5fc0c383450ed6) (w 0xd44498b4b051a 0x1e4444f8bc5135a 0x7662a2806304e2 0x101404d83e515a9))) (q (q (w 0x15142dd850716c6 0x87e057821e84e3 0x247449a82270185 0x1414281821f0e86) (w 0xafc2bb857b0af2 0x14fc48384bb098e 0xa14158883d088e 0x157427185d500c6)) (q (w 0x22641388895044f 0x224401a81990336 0x227c3c885451126 0xa360ec88590b9e) (w 0x173c44f8899044d 0x6642a288591126 0x35414642ad806a 0x1fa146c791135a)))) (q (q (q (w 0x224c2e7889f0706 0x2d8c156889480ff 0x1d0c48e81a30aee 0xd403f819913a6) (w 0x227c14687b31122 0x76442c88930b9e 0x1fe2a28791130a 0x1e4c0ecc2330069)) (q (w 0x1fc2e780fb00c6 0x7660ec8062851b 0x14fc47042ad80fe 0x62c1c9855d1436) (w 0xd40ca8271114a 0xab42e780fb0986 0xa3403f85cf01f6 0x133c38e87b684e3))) (q (q (w 0x115c29f891500a6 0x22cc2ae88b70baa 0xd43ca807f0022 0xa2c04d8ad6851b) (w 0x101456a8a1d07aa 0x16ec3ca828d0a0e 0x9c445185cf01f6 0x134445942718a8a)) (q (w 0x186445b807f16ca 0x9c42f388a310ba 0xd419d81ec851b 0x22f20f6c2fd00c6) (w 0x28e03f828d0146 0x29440cc428d855a 0x1ed2156c85b0986 0xe0c452830301aa))))) (q (q (q (q (w 0xa3442d82ad0bce 0xa36051827100fe 0x7860f080cf0e19 0x19c02189510801) (w 0x1a2c37e855f0af2 0x142454489df169e 0x61c1c9853f088e 0x3541a2406784de)) (q (w 0x5fc4ab426f898a 0xe4c13780d5068a 0x1c22381e1114a 0x9be4ea8ada83c3) (w 0x34c344803d0e41 0x1a4437187071366 0x1ec45482050366 0x34c39042ad800e))) (q (q (w 0x1db406682ad03d2 0xa14137834501da 0xcec2a281e10332 0x9c442d8063006a) (w 0x3ec051800706ce 0x1c82156c07f051a 0x1ec06981230252 0x281a091c545019a)) (q (w 0x3c421680031806 0x266c4a8866f0c92 0x1aac5868b1111fa 0x1db44a689470d52) (w 0x9bc1a288a90246 0x2f140f08199050a 0xcec158883d0a8a 0x9c442d8063006a)))) (q (q (q (w 0xa3407d800706ce 0x28c03f82ad0982 0x28e17c81148007 0x25c43aa89510419) (w 0xe00184e881e3 0x1e54055c53f0155 0x15144b580810f2e 0x255a08ac07f0006)) (q (w 0xe4c2478017014e 0xd4033875f088e 0x1e543cd80810f2e 0xc2a2896b00fe) (w 0x156c5da833080cf 0x28bc2bb86050366 0x2f5422985ad0a06 0xcb400b83b303d2))) (q (q (w 0x19c25b84c50efe 0x4543d084470a7e 0x25ac04087950f2e 0x19e001807f0a8a) (w 0x28a4197825918f1 0x15dc5db855b0c0a 0x2f5422985ad0a06 0x151400683b303d2)) (q (w 0x53c446400d8a16 0x4560f1854504b2 0xd84091c4f50c21 0x1b2435f86b3123a) (w 0x114c094c3a5078a 0xcec0f18545022a 0x161c1af411580c6 0xbac5148035022a)))))))) (q (q (q (q (q (q (q (w 0x18c0cc85ad0c0a 0x4562ad8447096e 0x28a40f181290a6d 0x11c0dc412985d6) (w 0x27ec0dd845b1566 0x2e944fa87291782 0x1d5c3ac869d0d22 0x174c60c875d0eaa)) (q (w 0x20f419d81290c0a 0xe4c25b87830562 0x4a20a7c53f088e 0x15142dd85050aee) (w 0x1d72094c0630676 0x83660c81e18d22 0x18140a785d30a1a 0x45428281290aee))) (q (q (w 0x15142dd855b006a 0x14fc006850b00c6 0x13143bf8393088e 0x66425b84c30f42) (w 0xc3c1806700fe 0x1c8c48e8c18801b 0x4565db858d0b2e 0xeac34e80471781)) (q (w 0x1ae42898bff0e32 0x15e4282867f0a06 0xac441e81150aee 0x3429f844700c6) (w 0x66423a85450726 0x12e4260879b00ce 0x36001807f006a 0x1b82023c5df0f39)))) (q (q (q (w 0x289c0b481b302ea 0x1cdc3ce81090266 0x9942bf89310bbe 0x28a40f1825904c6) (w 0x26ec283878305d6 0x6cc0f085a4822b 0xcec2b58a270c0a 0x160c0f180470a0e)) (q (w 0x11e142833b022a 0x1aa43ae812301c9 0x76c4fd88fd0d3a 0x103c1d686cd1156) (w 0x1e5c5b18577008e 0x1dfc01a833b001a 0x131426084b90f42 0x1514158883d0986))) (q (q (w 0x19c0cc800300fe 0x1e5425b879b00c6 0xbf44da807e801b 0x11e00680670332) (w 0x4562f082990d75 0x48e3ae880b08d5 0x14cc2bb86910dc6 0x2bc42318115153e)) (q (w 0x289c5ae81b3071a 0x151403185bb0ad6 0x3403f80670332 0x1e9c00189bb0a0e) (w 0x4a602387a1006a 0x32406284db02e5 0x1e743ae81eb0c22 0x9942bf85770d22))))) (q (q (q (q (w 0x2a7c111853304c6 0x72c39b8463022a 0x151415885bb0366 0xc4dd85070332) (w 0x1e0c01a833b0f4e 0x3c1d0414f80c6 0x88c3f48532801f 0x2d8c3ca41e1953e)) (q (w 0x11ac2cc8c190aee 0x1a5434e89510eba 0x87464481db13f6 0x3c39b803103c2) (w 0x4a40a7871f071a 0x141c4dd87a7006a 0x1e0c00185450b76 0x18c033819900fe))) (q (q (w 0x3e02387a1001a 0x1a5434e89510245 0xe4c342403193f6 0x3840ed8554808f) (w 0x12c2091cbc113f6 0x119c0dd88770086 0x23d4270840d14d2 0x48c34a869912a2)) (q (w 0xe9402384db09ca 0xe4c29f844708d2 0x1fc0078797006a 0x1e6c03180670332) (w 0x15140018795001a 0x21c429789a0801b 0x26b4006400f939e 0x2ac3cb400d8006)))) (q (q (q (w 0x1e542e787a100fe 0x5c2023c00d0f16 0x14bc132888d032e 0x21c44ed8487090a) (w 0x2b541ea828b0b06 0x141c4dd8b63080a 0x1e542a285bb008e 0x2f14006878b0b9e)) (q (w 0x3c145400d8006 0x11e29f81f8801f 0xe00189ad0019 0x2042006c10307b9) (w 0xc3c240678006 0x2ae2c1805c80ff 0x622006c00d0919 0x1d2438985130b3a))) (q (q (w 0x3407c848c8247 0x4a60018806801b 0x2e1c1ee804b02d1 0x3fc395892f019e) (w 0x1d3c56f404b832a 0x66414282a50c72 0xfe41b782eb0096 0x12e24b8063032a)) (q (w 0x23ac3aa860f1019 0x3fc395800d09b6 0xccc0a7c011032a 0x62603384970006) (w 0x12ec2638903043d 0x265c392854d0af2 0x4342ca889b147e 0x436223855d0baa)))))) (q (q (q (q (q (w 0x4342618447147d 0x3426d82690aba 0x3fc0a7872b0682 0x20f40c4804b032a) (w 0x125c00880030562 0x261429e806700c6 0x125c4f980031026 0xc506881d006a)) (q (w 0x12c00181528097 0xc407410d8252 0x19a025c04b029f 0x626001880d03b2) (w 0x12e094810d0096 0xac42dd857f05a5 0x1e12086c54100c6 0x204a025c0030096))) (q (q (w 0x28438f41298006 0x53e0c4814e8143 0xd5c03f86191679 0x1fe0a785e70096) (w 0x1504001896b0f09 0x1fc0a941298252 0x2072094c1290006 0x20320a7c07f0006)) (q (w 0x5fc55e41898726 0x27ec3fb88c4832f 0x1a7448e87290dfa 0x1b8c36c86df12a2) (w 0x40c4df845508de 0x34369835909b6 0x35406680d30332 0xd411b81970f52)))) (q (q (q (w 0x20340c484470a7e 0x18c158883d102e 0x19c09487830006 0x53c00188ed0096) (w 0x3424b8152801b 0xc3c2807f0006 0x3609981728007 0x21c42c182650165)) (q (w 0x19e1d984528097 0x207200cc0190b1d 0x20444068813024e 0x136c06c823c80ff) (w 0x2ce0018185127e 0x103455b87650799 0x1b3c326865311fa 0x1ea405985791276))) (q (q (w 0x131426084b9088e 0x203440982370726 0x20f44088817100e 0xac45e280030022) (w 0x2ce03185410a7a 0x1384394822d0379 0x1a2c359895111ea 0x1c1c37e87011226)) (q (w 0x6240c28a5b088e 0x20f44088807101a 0x204c29e80b30562 0x6645e280630a82) (w 0x2072059c0350006 0x203440988ed03aa 0x2cc094c80f1022 0x62059c541178a))))) (q (q (q (q (w 0x48c50d4019803a 0x1c542d1401d8aba 0x10441e241238a26 0x53e39286c10876) (w 0x1720a9c4c30359 0x1aec2058559043a 0xf7456a829307b2 0x18c158842b0a0e)) (q (w 0x14fc409405d8b76 0x2ce05989f0832f 0x1b3c0d6c579127d 0x2f1403f41bd9622) (w 0x4a42dd89f3017e 0x6645e280b313e6 0x150428380a080ff 0x2ce0d580028143))) (q (q (w 0x20440840bf80fe 0xc3458741298332 0x39c0328049002e 0xd419d8003007a) (w 0x30620d5c0630332 0x145c2cb85031456 0x1d7408e806913fe 0x1a6c34e88f50caa)) (q (w 0xac441e82bb0d2a 0xe9419d853f0726 0x78644589f883b3 0x300c2d0859908aa) (w 0xe9419d81d901c2 0x1edc32b830083b3 0x21c400b875d040e 0x136c217848f0c22)))) (q (q (q (w 0xd419d80e10aaa 0x28e43b780630332 0xe9422985770006 0x84c15b41f98a8a) (w 0x11bc19d85a10b32 0x76c229857703f2 0x18c1c985bb03b2 0x151401a853f0006)) (q (w 0x166c58441d9874a 0x20f415d82b7023a 0xaba116cab70562 0xc64141859f1106) (w 0x7e40ed81e3095a 0x195c48e8715045a 0x1b8c36c86df0d3a 0xc1c987e703b2))) (q (q (w 0x66401a833b0a7e 0x1eda0d5c1ab00c6 0x1b2432b839305e2 0x76636088f512a2) (w 0x2f542818883145d 0x23d40ec832d002e 0xe4c158883d0d82 0x151429f800300c6)) (q (w 0x1f8c37941d98332 0x195c1b18361156e 0x5e437186b30d3a 0xac441e87b71806) (w 0x123c00b4179916e 0x110c21d84b102f2 0xf2455987d900ca 0x76451c81ab0ede))))))) (q (q (q (q (q (q (w 0x14fc40880350676 0x22dc0cc800300c6 0x22cc449839310ba 0x123c4f240178252) (w 0x1ec43b7819902f3 0xcd43db88110006 0x22cc00b88bd0a7e 0x2fc094889310ba)) (q (w 0x2fe2a28810802f 0x14ca094c3671021 0x86204dc5370136 0x6ae03f8003022e) (w 0x204413f88ef13c9 0x11c3608a390ede 0xc2dd85cb1256 0x14fc449839306ae))) (q (q (w 0x2fe05f80170332 0x4a429f83351255 0x5c1ab80bf0f6e 0x73c02e40bf9126) (w 0x17621584810766 0x141c2a080810c2a 0x228c05f88b30f4a 0x18c15885bb0356)) (q (w 0x5e0cc801700fe 0xac42dd805d0935 0x1fc001811700c6 0x2d9430a85410a0e) (w 0x130c00e405d8332 0x172c30a8035103a 0x761c980170b76 0xe7449687451039)))) (q (q (q (w 0x644531818306e6 0x1bb43d48763063e 0x17241c984470f1a 0x20344098197003a) (w 0x5c03f800300ba 0xc5200ec1990022 0x1762618b230af2 0x17427284df07a5)) (q (w 0x25444818a170436 0x2b7438386fd0cae 0x17622382b1107a 0x60c3d981790ed5) (w 0x2ed428a408182f6 0x28bc22981b30aee 0x7a45ea83b30a06 0xc7c06880d907ba))) (q (q (w 0x9f45228a1a817f 0x14fc2ae8081017e 0x20644a889f088e 0x2fe01a8107002d) (w 0x1f0c094c4470f19 0x5c0018393017e 0x55406140bf8b9e 0x24742368459016a)) (q (w 0x1bec18582f712a2 0x2b74505838f0dfa 0x1754261817b0f1a 0x230c46487b9088e) (w 0x18c158883d017e 0x45c24d83830102 0x5c2a285cf006a 0x206001819900fe))))) (q (q (q (q (w 0x24b41b7822111d1 0x16d418e80b58322 0x3641ee8bd50b5a 0x126c040831f01a2) (w 0x4403f8003022e 0x7600e81990a8a 0x175c4834081900e 0x29d205fc4dd0976)) (q (w 0x9ac1368589133a 0x1acc4fa8a251662 0xf4c38386ff071e 0x285c52c806f0d7a) (w 0x2a54158883d1276 0xcec4888447030a 0x1f8407381dc80df 0xf4c4c4867705a2))) (q (q (w 0xd84121826b04da 0x195c3588707144a 0x2474488806f0caa 0x2a54158883d11fa) (w 0x13fa037c1850676 0x1bec50b8243143e 0x2a54223806f0c9a 0xac441e8817101a)) (q (w 0x18c001833b030a 0x179c4038155802e 0x20320bcc01d027e 0x61440b881d00ba) (w 0x6ac00b81790102 0x54a02ec0630006 0xd2040c2b1107a 0x7a4033405d80ba)))) (q (q (q (w 0x19e2a285050716 0x155432684db12b5 0x81c030804d0242 0x126a026c1e90766) (w 0x1f1a0a9c9e517aa 0x38402f4179821e 0x7f443888dd0866 0xabc19d804d04d2)) (q (w 0x126c30c832d006a 0x16d4295852913ca 0x45c031857702a6 0x6642e5801d00fe) (w 0x61402e85450b76 0x126a026c003002e 0x45c06c80d100ce 0x5c03f81990006))) (q (q (w 0x13602e804d00cf 0x544589843302dd 0x181426a834b029a 0x156c2ae8869065a) (w 0x16b42818577176e 0x292c4f2815300ce 0x217c223853f10b2 0xc08b804d10b6)) (q (w 0x6ac00e801700fe 0x13602e85450332 0xc08b850702a5 0x1742a2819900fe) (w 0x10bc0bc404d809a 0x16b4131858313ca 0x54c24d85b30b6a 0xc08b854500ce)))))) (q (q (q (q (q (w 0x136026807f0332 0x203404081550069 0x126c23a8807102e 0x4fc00b807f022e) (w 0x18c00e8003009a 0x204c1c683c0809b 0x1ca40908a6708e6 0x1bf4380865712a2)) (q (w 0x5242238a590e0e 0x1ea400b84c5003a 0x1764068003009a 0x1d944328b1109f5) (w 0x11041e187150dfa 0x255c36f895101c6 0x20f4533823f10f6 0x261a033c3930562))) (q (q (w 0x216c03fc32309c6 0x12f427287c8829b 0x1aa437d86ef09fe 0x1a2a0a8c2b1107a) (w 0x13241c8867d0eca 0x1f24136826b05de 0xac441e8a2510da 0x244447e8ab70a7e)) (q (w 0x111c0a8891d135e 0xe5c50241538676 0x1d940aacb31023e 0x1c0c37786cf0d6e) (w 0x1ab435889f50ca2 0x2adc48889af02a6 0x111c0a888fd123a 0x1fc45288a90a7e)))) (q (q (q (w 0x5e619d82b1107a 0x5340bc807f0f69 0x24ec52d407f8292 0x193435f86fb1656) (w 0x1ee403783930a7e 0xac441e87b30f7a 0x5444398a5a80df 0x5520a6c4470df6)) (q (w 0x1adc3b289f50ca2 0x54c367853f0d5a 0x1bbc2628899112a 0x111c158883d14b6) (w 0x26bc48888fd156e 0x54619d814d123a 0x246c32280e70fc5 0x9ac57582b1107a))) (q (q (w 0x1acc32b8a2510da 0x2adc0a887070dfe 0xcec0a688fd123a 0x18642f3814900de) (w 0x172c01a807f08ea 0x13402e85450b76 0x18c0018017003a 0x2164525812880df)) (q (w 0x5c001806f0f5e 0x1f2a00bc04d003a 0x7430c80170a0e 0x15142dd81990b96) (w 0x15e42b2401780ba 0x17ac4cf860c803b 0xac441e874d0eb6 0x24744d4899d0baa))))) (q (q (q (q (w 0x267401a404d8db2 0xa7a02ec57700c6 0x13140b5406f859e 0xbec4ba407f82f6) (w 0x6ec39481b88253 0x5361b086e10d5e 0x54612482511321 0x2d720a9c3f11661)) (q (w 0x262a085070012 0x21c4145825f05d1 0x12140b941558b06 0x160c4ed828b04ca) (w 0x16ec064829b018a 0x18c00b829d0562 0x2d8c2a085070166 0x4cc3c687ae818b))) (q (q (w 0x5cc1068859088e 0x12141ee86bb0ba6 0x26ec1328481090e 0x160c4ed828b0b9e) (w 0x6cc1c68013006a 0x15ac0508b5d05c6 0x16ec06281eb0032 0x5c14e800300c6)) (q (w 0x15042838b630aee 0x135400c40138166 0x343db40c589a6 0x121c242812907ba) (w 0xa2c132833b1262 0x25ec01a887113b6 0x26ec54f885d0446 0x18c2dd85cf0f4e)))) (q (q (q (w 0x442a085070006 0x3600b80b30026 0x2aa009c06f0031 0x4c2b58b2f042e) (w 0x18c15885bb001a 0x141c0598017053a 0x16ec055400d8a82 0x150428380630562)) (q (w 0x4a43db4013843a 0x12d442e80c50676 0xa2c2c1848516c6 0x16ec23081f7006a) (w 0x141c00b800300c6 0x173c2f0821d0a82 0x1be059800d0026 0x72c1c284630229))) (q (q (w 0x642b580a116ba 0x3400989bb00de 0xf72006c0110166 0x4344dd84631386) (w 0xc08b86470a62 0x2cc2a085070b76 0x4e0068017053a 0x5bc34d81751421)) (q (w 0x125416f80e10572 0x178400981f70d76 0x97c21784330446 0x22ac298856d03b6) (w 0x341ea86470012 0x16ec28385410022 0x18c00b8285022e 0x54a004c0b30006))))))))) (q (q (q (q (q (q (q (q (w 0x13fc16089110d7a 0x1aa43ae868314b2 0xbe4135840d0e06 0x1a6c47e869d05da) (w 0x27ec27e81d10d32 0x111c14282b1107a 0x302a006c33b030a 0xa8c022836105da)) (q (w 0x23f44cd86550d52 0x1d4a009c6950d36 0x7740a6867105da 0x4c5e08ab701ce) (w 0x61419d800d02a2 0xac441e85cf10b2 0x5c14e8057050a 0x22640318003022e))) (q (q (w 0x2444a853f088e 0xaca006c80d1126 0x1d94009c1211582 0x6f407180e713ae) (w 0xa14158883d1202 0x19c25c84c1088e 0x4e0348012808b 0x15840db83650b19)) (q (w 0x1be367867d0af2 0x1954032869b13d5 0x19cc502811b154a 0xcfc1a0801300de) (w 0x19c26084b9008a 0x111c14282b1107a 0x318434a40458a7e 0x28144eb89eb08b6)))) (q (q (q (w 0x1be158883d0ce6 0x2c12055c9e312c9 0x2cd4502806f0c9e 0xcfc1a0869f0cfa) (w 0x6dc14282b1107a 0x245c51e83cc8167 0x12c2064c0e700ca 0x1d74601891108ce)) (q (w 0x1a5434e895111ea 0xf3436187f6821b 0xadc518811916b2 0x2cc064810d156e) (w 0x111c3c682b1107a 0xa1429f80ab008a 0x14fc022c0ab0376 0x218c42f8a4b0167))) (q (q (w 0x15f449f40c9850a 0x2c44367867d0872 0x18b447b8864821b 0x1304502810d0a7e) (w 0xac441e80670026 0xbe41768a951202 0xa140c2833b14ae 0x195435882c0822b)) (q (w 0x4343b2812115fa 0xcec0c282b1107a 0x255a0a6c44701c6 0x111c0a684c1071e) (w 0xbb417c81151186 0xcec52b8901152a 0x3260648285030a 0x205c40981890089))))) (q (q (q (q (w 0x65c0648357050a 0x3406485cf008b 0xc00b85e70012 0x1ca437b40c980c6) (w 0x9ac35586af12a2 0x18ac33e80e501ea 0xbb407180e7140a 0xac441e8a571202)) (q (w 0x3d619d8129050a 0x16641fb898318d9 0x14fc1c98c0308e6 0x176c22186ce822b) (w 0x31b460787f7140a 0x103439484ad1782 0x1b6436f869d123a 0xac441e81150dc6))) (q (q (w 0x14fc1c980ab0376 0x45619d8129050a 0x19434d86550239 0x20f4502806f1782) (w 0x300a037c2850562 0x1d54367895108b2 0xad430884430876 0xd7433e857b022a)) (q (w 0xcec158883d05da 0x2ac0dd81b701ea 0x3d61c9853f050a 0x2f0455b80e716b1) (w 0xd7c34a826b095a 0xcec03780f5166a 0x2ac2e781bb10ba 0x22dc1c9853f1022)))) (q (q (q (w 0x20f400680c91166 0x18c00b82850562 0xd400485e70006 0x295a006c6d70013) (w 0xcec01a40c985da 0x45600489f281eb 0x76c60582471911 0x5c5e280448253)) (q (w 0x3400485e700c6 0x204401a81150006 0x5a2004c009178a 0x2f1440e400d84ca) (w 0x17541098bc0808b 0x23f423b847e822b 0xa1430f88f90d0e 0x197416b89cc82a3))) (q (q (w 0x38c07380230016 0x48408d89c10286 0x132c34786550cc6 0xac441e8a330612) (w 0x5ec00b8063050a 0x1c0c4a541538006 0x5a600186551352 0x20743bd85450271)) (q (w 0x24001806100d6 0xe3438f8ab48273 0x21a40d9813910fe 0x5a4347892512fe) (w 0x5ec0a9889f098a 0xc0048063050a 0xb5462d4139802e 0x8d40a281310422)))))) (q (q (q (q (q (w 0x1884321865b0ce2 0x11640f88395140a 0x133c39e84730b32 0x47407180e71126) (w 0xc24158883d02ae 0x198c32a868711fa 0x22f4519868f1352 0x5c14280090272)) (q (w 0x28c20a2c00300c6 0x4c410882d516b2 0x46450281430cb6 0xc24158883d01ce) (w 0x1a3c331868711fa 0x245a08cc2851466 0x9c08c82b9049a 0x1cf4239845908b6))) (q (q (w 0x23f4158883d099e 0x28cc34789a90d0e 0xc0318017050a 0x4e445e81451126) (w 0x15e456541198012 0xbb417c810c8273 0x19c52b8a950982 0xac441e833b00de)) (q (w 0x19e14281850026 0xd2022c0090089 0x2446d88c900ce 0x21a40318003002e) (w 0x2cc01a40678012 0x232455a806706ae 0x227c46d8063050a 0x19e00b80030012)))) (q (q (q (w 0xf542c189db0019 0x1c2c56a81330212 0x141c00489bb080a 0x5b2006c1910a82) (w 0x121c24289db024a 0x141c21586470902 0xac42dd8191001a 0xa74001811700c6)) (q (w 0x1142a08009002e 0xc2006c06716c6 0x4a40a68c6b0982 0x38c07382ed09ca) (w 0x240454a8a57127e 0x16ec01a833b06b2 0x61400b8063050a 0x3443484470006))) (q (q (w 0x141c2a08b630aee 0x236c3e1889f00ce 0xb3456e400d8012 0x11600483208063) (w 0x62a033c38f1595 0x299c4d4874d06f6 0x130c467804510be 0x11642c800d002e)) (q (w 0xbf452b80f500c5 0x18c1428045030a 0x5c08c800d0006 0x204c093880c808b) (w 0x1be5e2800d0b76 0x8c423986a500cd 0xa14158883d0986 0x5ba033c90312a2))))) (q (q (q (q (w 0x2ce3d9825d0322 0x258419984df00ce 0x1a5434e875d0c1a 0x9740b940678baa) (w 0x152c33e40f58f66 0x130c3e78a73060e 0xf740108a0501ea 0xcfc24a845508c6)) (q (w 0x28c407083330682 0x14dc0ed80670572 0x191c21784330afe 0x20f45ea800f081e) (w 0xa1414e81170562 0x3e2bb80110baa 0x199c4bf8acf08e5 0x193c4cd89511206))) (q (q (w 0x19b40008041023a 0x230a000c67d1816 0x1f3c183800101ee 0xcfc05985d50986) (w 0xadc15c83330682 0x15fc2aa806701c2 0xa14207842f0866 0x372000c5770022)) (q (w 0x21c410b804192ba 0x14a429580010b06 0xc03185bb001e 0x1bc0068017053a) (w 0x102000c545006a 0x3e10b81e304e6 0x14fc1e58ac30a29 0x10644a855d088e)))) (q (q (q (w 0x1a9407389b318d5 0x1d3c22c811d08e6 0x24d432a89a90e06 0xa9c343868f0c72) (w 0x8040d980410986 0x18403e80b904fe 0xa7408b888907ba 0x272020c5d5050a)) (q (w 0xbc13f836906da 0x121c24283b30082 0xa740078453074a 0x1060e183da805f) (w 0x27e408484db04c1 0x10437c80290266 0x64413c836f0666 0x16b400887b9016a))) (q (q (w 0x1f3c17581070b6a 0x782014c5d5050a 0xdbc1ee83330212 0x64405a82790082) (w 0x7a401487b3124e 0xa1401781db0a5a 0xa7400780110baa 0x140c2d985b50b5a)) (q (w 0x824030811c8053 0x56c5ed402f8386 0x2a7c4968a7706de 0x1a6c4cd8655005e) (w 0x42415c83dd0d2a 0xa14277849501c2 0x7a40ed85b30022 0x2f6c0b08434805f))))))) (q (q (q (q (q (q (w 0xda4474836b08a2 0x13bc017849504fe 0x16cc014864708a6 0x45c2dd80010a0a) (w 0x5c2a2801100de 0xc01a800d00c6 0x2a4c406400186ce 0x600680350002)) (q (w 0x5d4090806b0ed1 0xec28f402986ae 0x15042838017053a 0x6cc5d1874e805f) (w 0x17542ad8a6f0bd6 0x18c1428035005e 0x5c5b185410a0e 0xa41b7402f8986))) (q (q (w 0x1a3c4ed88710caa 0xbac56a82a707aa 0x29bc3e784050366 0x130c01a802f0baa) (w 0x340048063050a 0x15042838003002e 0x982006c00116c6 0xfec145804b090a)) (q (w 0x101c0c881090266 0x10141ee8ad507aa 0x1ecc40689bb178a 0x141c00485bb001a) (w 0x1140008b630a82 0x302436740018232 0x1a540a781b70376 0x11c05584cd097e)))) (q (q (q (w 0xd429f855d01ee 0x18c14282b1107a 0xc00b8009117a 0x364598393116e) (w 0x195401481330fb9 0x121c24282a70d1e 0x28414581b3038a 0x101439c8ad507aa)) (q (w 0x26ec0088bc50f6e 0x2403182850b76 0x15042838003002e 0x364498811001a) (w 0x18c42e8c870069 0x3400b8009117a 0x5a000c1190002 0x4407400d83da))) (q (q (w 0xc08b84e88053 0xa601480018002 0x17dc32680491391 0xbe0738065023e) (w 0xa1400982290279 0xd201dc0eb16de 0x106014854d057e 0xe4452c80fd0df9)) (q (w 0xea022c53f098e 0xa400b80630082 0x114223853f0aba 0x175c20a403b8006) (w 0xf5c4f083910b32 0x19344cd890313b2 0x1574158883d0c9e 0x116075811b0a7e))))) (q (q (q (q (w 0x23f415c824f1815 0x14480811b0c9a 0x10ec10f4005850a 0x310c017847d08ce) (w 0x93c38d8b590752 0x23ec5ee82b906fe 0x193447a890311fa 0x3ac158883d0c9e)) (q (w 0xa14009853f0aba 0xc1c17a80050236 0x3ac01d88b7008a 0x5c03180030052) (w 0xc8c27189448027 0xc0318545006a 0x111c045880d0052 0xc0148063002e))) (q (q (w 0x15041dc880c805f 0xa142dd88130a0e 0xc01480eb002e 0xc1c33c403b80c6) (w 0x266c48e88f900ba 0x19c408d864f0c9a 0x262c299803d13d6 0x2f7415c81db049e)) (q (w 0x11d400b82850b76 0x18c001802901d6 0x3ac0cf85070a8a 0xec001802900c6) (w 0xbc45b88b30026 0x10cc50440138026 0xccc4c780a5153e 0x19a413f809b02aa)))) (q (q (q (w 0x1ef443187750712 0x6140c18b63006a 0x141c2a088b702f6 0x18c2dd88c3102e) (w 0xa423a80090006 0x27bc290402f82ea 0x1d5c05784bb1312 0x1bec27b83ed067e)) (q (w 0xe241a081a30e86 0x20f42ea832309c6 0x15dc01a84470562 0x5c017854116c6) (w 0xc009802900c6 0x249c19987768077 0x151401a800f0712 0x204c3dc885f0ee2))) (q (q (w 0x5ec0c281830076 0x440318017053a 0x3e00180290026 0x2f0c08a858713cd) (w 0x175407582fd0ffe 0x3e00788b28077 0xc1c17a83411879 0x17c40a88c8f0de2)) (q (w 0x1754075828508ae 0xf4000880c807b 0xa403180170b76 0xd42a085070006) (w 0xee01d80348003 0x4c0178001001d 0x10411380348003 0x15740148017088e)))))) (q (q (q (q (q (w 0x14c305400f8a7e 0x45c45b88930936 0x14fc001802908ea 0xbe000800f0002) (w 0x204422386330429 0xa423a8003005e 0xbe000853f0aba 0x1c5a01ec4c703e5)) (q (w 0x62440685130be2 0x18c001802901d6 0x140c000853f0aba 0xea41f54041805e) (w 0x286c1a08c0b1312 0x2f7415c83d70bb2 0x18e420c86c70e96 0x1c5c38a845d0d3a))) (q (q (w 0x144c09187190e1e 0x3ac14282b1107a 0x1162ea853f0aba 0x1efc394875d1575) (w 0x2f743c786990d3a 0x2d413c836f0666 0xc2418382f50f6e 0x3ac158883d05d6)) (q (w 0x11e2ea88b70022 0x283c22e81b709d5 0x106449a82dd17ba 0x1d3c3a1869d0c72) (w 0xe441cb804715be 0x20f401a85d5008a 0x5c03182850562 0xc014801302ea)))) (q (q (q (w 0x16d42d6853f0aba 0x3c45b802f0a06 0x2172017c0010082 0x18c007802f0076) (w 0x400b80290006 0x138c01e8906801f 0x157422380bf0baa 0x344088183006a)) (q (w 0x20f40078545102e 0x5c03180eb0562 0x400180290026 0xa423a800901f6) (w 0xe18f81988003 0x882004c0011029 0x3618f82910692 0x276a007c86f0331))) (q (q (w 0x3540cc4013885e 0x15ec5728592802f 0xbe0e081988053 0x66201ac2af0331) (w 0x3440cc403b81b2 0x1060678198807b 0x662022c0d70331 0xa440cc4047851e)) (q (w 0x12e0e481988093 0x662029c32d0331 0x26e40cc405d9326 0x18e18b819880c3) (w 0x662033c3190331 0x28bc0cc406f94c2 0x22e376819880fb 0x66204dcb2d0331))))) (q (q (q (q (w 0x2fc40cc409d883a 0x29639f81988143 0x662055cc4f0331 0xa7402b40b38a92) (w 0x2d6362819880af 0x66205cc9e50331 0x1ff40cc401b8036 0x33e5408198817f)) (q (w 0x662068c5d10331 0x340cc40d584ae 0x9c0128ac4801b 0x366000889681af) (w 0x1ac0bb40dd913a 0x1e00380ca80d7 0x32e11182950591 0x3d64cd895111b1))) (q (q (w 0x22b407dc001114d 0x4260be80ac81fb 0x259a086c4b11805 0x24fa08ac8fb123a) (w 0x21b208cc185088e 0xc5208ecb950676 0x1a08fc47307d2 0x254418a40f181e2)) (q (w 0x178400641238cae 0x13140bf8abe801b 0x26004881a824b 0x22094c40f0031) (w 0x15c468413d84e6 0x5360008a3a828b 0x5620a7c1930029 0x3045184151834e)))) (q (q (q (w 0x3061a088fd123a 0x221a0a9c233000d 0x556004807700e2 0x220abc1c50011) (w 0x79c00440ab8156 0xc4454f80ce82b7 0x39c2fc40cf8a86 0x184067416181c6)) (q (w 0x2c6442040cf8a86 0x9f43f787c282d3 0x5be4ac884082d7 0x1c1c0b086390d41) (w 0xac441e85010062 0x11340be85008063 0x1ee03d800882e7 0x6340fa82e712f1))) (q (q (w 0xf541ef84d882ef 0xe641cd816282f3 0x824004416395fe 0x62e01780088313) (w 0x64e02280410e71 0x4b40cbc0730011 0x151c00441038206 0x125c0ca81028333)) (q (w 0x67e0f480088207 0x22ea0d1c04b0011 0x40e0c980fd0206 0x7fa0b5c01702d5) (w 0x23c401780610fe6 0x52030c0730022 0x148c122401584fe 0x184017856d00fa)))))))) (q (q (q (q (w 0xbe2f9801111e2 0x44608127112d 0x231a030c5bd092e 0x18444e88e501ee) (w 0xf72030c0fd0206 0x324a039c72b00e6 0xe7a093c4970b7a 0x2cc0ca82e10fca)) (q (w 0x49c30b86d5019e 0x179c03080410096 0xf72025c0fd0022 0xc4402288e9005e) (w 0x1fc2017c0410022 0x5c1ee87c1002a 0x1bf42808175008a 0x111c01788c7155e))) (q (q (w 0x3445068041113a 0x5607e81030096 0x227426280170f81 0x3f400a816b141a) (w 0x11244ab40158206 0x54004402f8726 0x12e0ff8008802b 0x2352030c1e30011)) (q (w 0x235c00f40b38002 0x33e00088b4803f 0x206a052c0a50011 0x234429e8325016a) (w 0x7c00440b5808a 0x7e06e8015016a 0x8cc424804709e1 0x11d451d80d1112e)))) (q (w 0x7c00088b5002a 0x5600f800111aa 0x33c00081a911a9 0x24bc2148072803f) (w 0x125c000819501fe 0xe7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,106115556941876),(2,2150079035656319741799238767656979),(3,8322211925),(4,168),(5,1805979735667294212),(6,1139516821147459636),(7,103366039478324),(8,163),(9,16040845503),(10,12953264180),(11,10537345076),(12,14631420108),(13,127008962437172),(14,314474553006017673191443873838),(15,136897586978901),(20,115465993148859566279753775),(21,7181353014),(23,3726679202636423757841),(24,170157800778038081394164535987384625602564),(25,8117414157133615939717),(26,103366039732276),(28,127558718603428),(29,10537181236),(30,10537295924),(32,10268860468),(34,10268745780),(35,12282388532),(36,12550823988),(37,96768164659336),(38,844313494799583576927473614903),(39,104465886683271),(40,549703714644382321117173522574),(41,139100905775156),(43,1139537709519003701),(46,9445872513898733871156),(48,15503581351),(49,851275997957562420),(51,1139514621251829812),(53,153933574250513),(55,1107986125392363572),(57,1121514517668634777),(58,38386863053418398359134240),(61,10268844169),(62,124807187562548),(63,7140250064340820585500926894383129),(64,37782843009596685596155929),(69,1153027618351751220),(70,1842008532686258180),(77,69520909266095696530964532),(78,9445872513898734166068),(80,135802303840308),(81,21103746043022036781409315179368759349),(82,9076667382909312974900),(83,702645111263600673),(84,972861642219069576),(85,125906699345972),(86,37782510914157413711216669),(87,1711436586065240109),(88,837764099563708551),(89,2039934),(92,10537189428),(94,1531274456545288211),(95,968374536339898420),(96,15237582629110666403887),(97,63473212927221098099349964316182241324),(98,139103053660317),(99,3579060210200169848857),(100,2398355985198288879648),(101,74355948493302104738513046),(103,2039904),(106,138546787024920),(107,12545173125540526235653),(108,2039892),(110,84),(111,1139547611433074881),(114,122113314269300151913193504),(118,436899745752399889),(119,1130507972356915350),(120,4685909891720541642807),(122,1878051627853119541),(123,572025878931538005),(125,16711860310),(126,1753174),(131,572025878931578965),(132,37782510914157413711192081),(133,118209782145156),(134,841831266974903526348243910660),(138,15237582622516214161430),(140,38387453493361537662304281),(142,314466089565865017625304031261),(143,6896712543703496560643748416192537),(145,8783315832413866104264515744170009),(146,436895897663053853),(148,14631403599),(155,1531292599292960850),(156,2576140874392338474293129160089644),(157,1139516821147631763),(158,12953460911),(162,1139547055367839797),(164,864776896871931929),(166,16980582614),(167,792719306593017991),(168,71637267518359673010102426),(169,572010484829167671),(170,136349240926345),(171,15369347237),(173,15503646887),(176,14351864157159685283844),(177,95042366040471626455577920363799373042387783174586393),(179,1035932929870848134),(180,1135007168165814326),(183,819740900598718518),(185,1585320401322614801),(187,57430138351365318950174864),(188,14832754844),(196,127555161325704),(197,11611185204),(203,10268778631),(204,16712016101),(207,15503515783),(208,548888),(209,15369281588),(210,3579091739247865643088),(211,15906668685),(212,572025878663061589),(214,38386973864497126689980448),(215,135252212474006),(216,1751947539282190342),(222,65799361919845607571282826844671819808),(223,1315106069726666756),(227,1842030526073356337),(230,38386863053418398359134256),(233,8560329705974398378119),(234,563005485268787285),(235,1265547233580154912),(247,15638257893),(261,1022608294668062850242652594198),(273,102266259734690),(277,33249445004549917436936224),(286,8523395679932774629508),(289,1585320400853245984),(293,14094708658021262041135),(297,1720444885033271343),(315,77378373722796522057474193),(320,2576140874392338483305826174320684),(336,227799103071384261606997467148),(345,1387164214124494853),(350,1153060608063275196),(352,53171695959888906963146080612969259040),(354,104465886920854),(363,155039394127890),(365,7010614031154278482062),(370,140754200363191),(391,135805257162916),(393,1153027618351849617),(394,6896712543703496560642099014533145),(402,16644866153),(408,13134550210374361849892),(419,869299743725289634),(428,571992890495377453),(429,122113314174702019548717088),(446,762601289891228060355339108358),(465,15386372553602752987186),(475,126457663250566),(489,15053020595190753755202),(494,9798992004),(505,63477573991950504935607605853692813374),(513,7121298999746992775313),(518,3481929),(523,7305658333200229924999),(524,227057674674255),(532,9187514495383337353363),(546,1400689311288639550),(552,1712272),(559,1540282755445891091),(568,227806659927749087301925576716),(592,127005875339414),(593,12986944727088527310875),(595,118210453495986),(596,124826092304153396034289690),(600,32039670540121858879045636),(666,62568921720526574835605640),(668,123314344747336099095494722),(681,5679337159514505195038023350485017),(692,37480722248663321169739820),(695,74356059173766546995822742),(697,8560329707621518287023),(704,569519521387300352600585650311),(705,16040706222),(706,153935319080967),(724,116010759012502),(725,77380587498735597725696160),(727,1130525566757953671),(742,519972560624343499849060016147181626384428),(750,1720444882952609847),(751,139102919516317),(756,1540300897656692758),(761,139101174472756),(764,1751936540138848260),(767,9445872513899338244253),(769,105016045478050),(771,77380587431177754084917405),(772,3579082725447983898646),(782,7600851279873414643848),(784,1769950938648330244),(785,67102467358087024095707278),(786,1711436584052219964),(789,1823994134176776196),(790,202317321011297),(794,77380587539282836839481501),(796,3547445),(804,3252503),(805,25994340335139282386731012),(808,3449113),(810,3514649),(811,3547417),(812,3219739),(818,3547421),(819,11364509455475548790788),(822,3252517),(829,14905446626656480772125),(830,1783483730447679532),(832,1819512527466643500),(834,3579091739247865626692),(846,3547447),(848,14316060564863114977284),(857,3547457),(859,3252551),(869,609136323133350497794323972231),(870,14942340130748496445506),(871,14610298737421724516418),(872,968374537145360519),(877,14647975838707079127058),(882,1711436586065633372),(885,1035913686403522593),(890,32946955232168386186657838),(897,3514721),(906,3481957),(916,3481969),(917,972865490711134341),(920,1585320401322582033),(922,4612100396326377136164),(925,1040435979809554582),(928,136354073264332),(944,88520953921552),(946,1787965337627672585),(966,3579051200253008257049),(967,38388006882169101574660118),(1001,38386973864499874327928857),(1002,977399330800853158),(1003,7121289985950399873184),(1014,8117414157133615882380),(1020,186923151433747),(1021,1720444882952806479),(1036,968378385771577497),(1051,88558502237201202464522306),(1054,1491011),(1055,1261025489527693319),(1062,29318849481633907052060694),(1067,102770058298488782059905053),(1082,140754200363062),(1083,1477237858892283912),(1095,1878047778421571637),(1116,15089914069593136472110),(1127,563003285440045109),(1134,2398355979149565435926),(1141,1720444885033271358),(1144,7121289985950399873177),(1145,1720444882952806462),(1148,169328817659957),(1149,3383639),(1150,3383607),(1153,3416445),(1154,3121505),(1156,30225580658762184805892100),(1158,307041168638461097597651427356),(1159,16980574422),(1160,1720444883154100286),(1161,13023815693936053395461),(1163,1396149973036736534),(1164,186923151450197),(1166,3383679),(1171,869298643609600157),(1172,6896712543703828633564471602970649),(1174,106115691282594),(1177,2531613),(1179,7637744768020833730696),(1182,3137889),(1183,38387453493361538668937248),(1185,3449141),(1190,1441205211435089937),(1191,62569032400989367489888392),(1192,3416405),(1193,1387177408263913501),(1195,3579082728199984545824),(1200,1720444885033402462),(1201,3449173),(1205,136904768675993),(1211,38387453479834795660148768),(1214,8191061518541202309262),(1215,169328482099236),(1217,3137905),(1220,262470492037476332793191841836),(1222,4685765761687045447712),(1224,33249297399054536035139616),(1228,860288146155643045),(1229,3416373),(1236,3514709),(1237,99143944953957296569434180),(1241,1585336894333091919),(1250,118208439959606),(1251,118209782268051),(1253,13023838211936069525533),(1256,1391681012522254396),(1257,14020097521897922011165),(1259,1787965337157812228),(1261,16040706239),(1281,1153027620096721041),(1282,14647012062339038109700),(1285,37783433305410893599178784),(1291,15090697696477651927065),(1293,1711437685778587740),(1296,1531277205324840989),(1298,11806488200064608370720),(1300,1139514621251829917),(1302,8560320698771720708229),(1304,1396149973036736550),(1307,841831266974935055394060419076),(1313,972895727750684808),(1318,11806488200064608182289),(1319,117661570228358),(1323,2398355985748044693536),(1324,193520556802080),(1325,1585320401322909721),(1326,15976722376367641198617),(1329,1153027619291414685),(1330,1585320401457127441),(1331,186923755470933),(1337,4612235516961729716306),(1338,307041168527758110209454997532),(1340,3726679202636424151072),(1341,15053020599039849799746),(1342,837764099563724943),(1348,3726679202636424069152),(1351,999899734335553686),(1354,4685909893919564873760),(1355,1139516821281816738),(1358,4686035992510107975709),(1363,10470228103),(1365,76473265944715673285705885),(1369,1477236208819634246),(1374,3579051200253008281629),(1376,2531609),(1379,12987079838376621940768),(1382,136354408882380),(1390,12987070831176964505632),(1391,1711437685778587708),(1393,136353871487108),(1406,3579091732647238639624),(1407,2398355985746635202582),(1408,1139547059999326365),(1414,122408425186410819356295234),(1416,119688342092277903713206338),(1426,6493974569610130817159),(1439,193520556818524),(1440,1585320401456799761),(1446,7969961814377993674887),(1448,136349979189382),(1451,9335178527112722612397),(1467,1531277205324726301),(1477,238048294379570),(1481,1589824000480542749),(1485,93096364764195256132927541),(1487,136904768684215),(1491,8191327264457945718919),(1492,999917878962151559),(1494,9076838537839242788999),(1495,38387453524888386267496496),(1523,972865490711109768),(1527,1062977070778040357),(1530,454916894853079072),(1531,1121523864993980569),(1537,186923755413586),(1544,14905541226988472623148),(1548,14093884496544365289527),(1576,105015642783906),(1585,4686035992510108016669),(1595,32038895686787773938122796),(1598,1315106070867517444),(1601,136351724003460),(1604,9076843046387410387110),(1622,1035927981732978822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711032 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x125c00080f90851 0x3f40398008816b 0x1ca00fc01f00e7 0x234a00fc01f000e) (w 0x7c06e40738002 0x3461028008803f 0x3e6265817b1415 0xf72081c445122d)) (q (w 0x1b4400441278082 0x6143b7416b808e 0x61c3ca41938ebe 0x79400441818302) (w 0x6de10180088357 0x2ea209dc2990275 0x6040c941b989de 0x64e54e80068303))) (q (q (w 0x15ba0e0c19d04ed 0x318c00341af835e 0x1460c880508387 0x160200ec57b0039) (w 0x61442641c58132 0x30e1c080c28393 0x220e7c2790011 0x9fc00441d184f6)) (q (w 0x76e13a800883b3 0x220eec1fb0011 0x1dc004407980f2 0x1c6038800880ef) (w 0x220efc1df0011 0x80400441cb8396 0x26103800883c3 0x14da002c0e30009)))) (q (q (q (w 0x249a0f1c5c302b6 0x2714162836f03be 0x7961588111069a 0x79e03c89c707b9) (w 0x18aa0f4c1d903c9 0x75c09041eb8ff2 0xefc25141d78672 0xfc005865d0262)) (q (w 0x10fc041400b8176 0x2c588820f09f2 0x2ddc51083f50962 0x23e4320868f1352) (w 0xfc32585f913ae 0x272c07a864f0242 0x24cc47c400b8176 0xfc005864b028e))) (q (q (w 0x2ec07a864f0242 0xa842d084708017 0x8e01280270046 0x19844b1894310ad) (w 0x484011800b0286 0x184a005c0f50c9e 0x199c128892909ca 0x24744b189431462)) (q (w 0xd0432f866111fa 0x1e341fa81bc8047 0x19ec1a0808d14f6 0xd0454a89d70c56) (w 0x9617983050cfa 0x247451882510c25 0xc5437186d90d3a 0x4c41e883cf094a))))) (q (q (q (q (w 0x196c01180250282 0xbcc182867d0682 0x20c04f84f88047 0x1402012c6431622) (w 0x1bf40a0802507de 0x11b437189510cca 0x484011859905ae 0x184a011c65b060a)) (q (w 0xe642cc82511622 0x2ddc5108a311212 0x254447e891d054e 0x8c327864d1336) (w 0x58433e866b0682 0x38c0738285140a 0x2332011c30505e6 0x2a012c8d70002))) (q (q (w 0x2182005c17b0046 0x7e0008799003e 0xd1c527805b0e75 0x320c162402383c6) (w 0x2fbc15440278356 0x231c2ad850703de 0x16e2ea8adf0bda 0x2f9c096810107b9)) (q (w 0xccc2da83f28107 0x82c07082c50596 0x247447d85c302b6 0x27e06683dc811b) (w 0x2ee0d581130589 0x4140968b4d013d 0xa24153409f8e56 0x38e0cc896a819b)))) (q (q (q (w 0x79a07ac199173d 0x32b4068410182b6 0x266400441138312 0xf72004c2c50596) (w 0x5c409981350162 0x33c45d40b182da 0x65c03c81268263 0x5060388b24824f)) (q (w 0x782004c00901a1 0x88a0a1c2c70c06 0x744122416d839e 0x147a0f1c157010e) (w 0xf720f3c56d02ae 0x6220f6c19700f2 0xf4a0f8c23b0482 0x16bc1ee41c7838e))) (q (q (w 0x1ec069808283e7 0x7d606983dc8107 0x78a0fbc07707b9 0x189409b41e38ada) (w 0x4de26189511206 0x7e616186030095 0x113a0fdc1d90805 0x2dc49b824507fe)) (q (w 0x40400440b7810e 0x141c0e9815b020a 0x7b4096400983de 0x7bc0d180388203) (w 0x43c20b412d8a0e 0x7f61d9819f00e2 0x7da01cc07d0071 0x67430e41f780e2)))))) (q (q (q (q (q (w 0x7fe35b89aa833b 0xebc0d587d50929 0x31f406642018b8a 0x2c44086866d0eca) (w 0x33603280d709ca 0x23c101c5710489 0x816008832711e2 0x2ec164829703e9)) (q (w 0x306401540bb8b8a 0x6ba0fac5510a9a 0x6be0e7813d0222 0xdbc103c1df152d) (w 0x31445cd42099032 0x82e008822505f2 0x826008834d0411 0x3224111813502ed))) (q (q (w 0x23c449681d9027a 0x44283832703ce 0x79e12d862282ef 0x836152890d054d) (w 0x2392064c2870191 0x15e408c420f8166 0x82c4c4411989ca 0x2644355857b1336)) (q (w 0x39636681c701ca 0x71c07280e111b9 0x21f40c280c90232 0x2c342bc822a8417) (w 0x8942ad8c111312 0x77c51482230c0a 0xb2416285b1052a 0x4419e83370666)))) (q (q (q (w 0x1c1c16084fe8423 0x46c32a86570d62 0x21f4105821101c2 0x3860c284470002) (w 0x12844c882250501 0x32408c820b038e 0x22140888211030a 0xac2e2818501c2)) (q (w 0x38622384750562 0x3920d6c4e50359 0x130425c81ad0192 0x14442b440e5888e) (w 0x9ac2c6888f0556 0x18e4394835d04da 0x1d743aa8759175e 0x82e22389110af2))) (q (q (w 0x2ebc0e6857b1171 0x12e41058539038e 0x20a0e6c4f50982 0x43cc8773092e) (w 0x84e0ba81870417 0xac401585c501ca 0x39608881a108ea 0x12dc07282130421)) (q (w 0xac2e284c10972 0x68422384750562 0x8045d340e58222 0x181c566874116a2) (w 0x177c05d835306a2 0x444072879f0c36 0x12e41ab84b701c2 0x2ee008820f0982))))) (q (q (q (q (w 0x18144c485710251 0x77c1118a29044a 0xb2416285b1052a 0x441998337067a) (w 0x25dc21e81c681c3 0x32403a80a3127e 0x4442ef80e080eb 0x1ec24b8a428147)) (q (w 0x3863be87a3031a 0x3fc24b80b50201 0x15ec4c840e5831a 0x7d2080c1c71312) (w 0x2122094c62d1306 0xd64100c84f0002 0x20f408c80c90202 0xcec1004119830a))) (q (q (w 0x63452141198232 0x39607287888403 0x6b406483590201 0x40622384c10972) (w 0x17741768b8b0eb9 0x40427a8285039a 0x396072884e8203 0x130408c883d0202)) (q (w 0xcec07241018972 0x83c09481190202 0x130425c85e708ea 0x254406b40bb8176) (w 0x75c3558a051336 0x71c4c4835b0392 0x130425c86cd0d9e 0x61452b82f90192)))) (q (q (q (w 0x139403a40c9850a 0x61426084b90192 0x194441f40c98676 0x2bfc14486ad01e6) (w 0x17fa06bca5706c2 0x213c3a0811101de 0x22e44c680e58bbe 0x221446b81ad0a72)) (q (w 0x3be1ab861b088e 0x276c077833b01c9 0x18429b8533075a 0x12dc472861b0c6a) (w 0xc94283853d06ae 0x4405d88d10b82 0x4430d863481cb 0x1e7c03d861c81df))) (q (q (w 0xeb412c82650ef2 0x14cc0ba8187030a 0x91c03080e50a6e 0x234428385c101de) (w 0x14f41ab84b7064a 0xacc50240e58176 0xa1432b86390236 0x324071879881df)) (q (w 0x429f88cd1182 0x212441e80b30193 0x33409040f38002 0x1ab44cd89510ca2) (w 0x192416080d70d56 0x130425c81bd00ea 0x1e6405184470056 0x130425c84b710fa))))))) (q (q (q (q (q (q (w 0x235423a82b10056 0x429e80f317ee 0xae05d80e50b7a 0x4064820b1091) (w 0x61c0c280e10342 0x2ec072802b02ea 0x131444e402b81ba 0x1eea03ac02b0f82)) (q (w 0xac06e8001098a 0x130c44e402b80ea 0xac051c8e300eb 0x3260cc85ca8177) (w 0x1ce03984c301b9 0x32a015c02b0176 0x33a05dc01118a2 0xcbc0f140cb8056))) (q (q (w 0xf7401b80b6819b 0x5640a0813303ee 0x21c0e8832f031e 0x72c51681b6806f) (w 0x74c64483dd0ae6 0x56c2e281ef0a0e 0x2de04283dc810f 0x22ea04fc105013d)) (q (w 0x2182015c02b0196 0x6442d540cb8002 0x13143dd8011064e 0x185400084b701ba) (w 0x445a802b0196 0x234c26188968197 0xd0431c820c819f 0xa1427f893f0e0e)))) (q (q (q (w 0x624038816681af 0xbac0d981fb03c2 0x1c60ec88f912fe 0x406580731169) (w 0x21c0ad89c680e7 0x88c54b8b56810f 0xb142d8829503be 0x441a68111094e)) (q (w 0x3860ad88d08197 0x8450b8ac10ccd 0x2c3411e85390cde 0x4426084db09ca) (w 0x1c1c52e85388043 0x8406b84ff0af2 0x221446b802b11a2 0x111c28584c50bce))) (q (q (w 0x3340ec87d68043 0x127401081830ef2 0xac4338191064e 0x227426287c10f3e) (w 0x8600880731176 0x12dc01080cb109d 0x86039802b10ce 0x231c19283931355)) (q (w 0x4d40a886048197 0x1b2406540cd8bc2 0x139458886b701de 0x235c23a84f309ea) (w 0x32e46384c1110a 0x15e438380ef0d9d 0x1fb2072c0d709fe 0x6743a081f70112))))) (q (q (q (q (w 0x234403082670afe 0x24b406682230126 0x64419384b7006e 0x76445d84c50f82) (w 0x60c00888670ef2 0x177c065844701ca 0x12e42f3888511ae 0xac26287c10982)) (q (w 0x5b2044c8c71176 0x4440f280cd151e 0x4419384db0322 0x300c3fd810c8197) (w 0x1a40328951123a 0x13fc57e86fd0df6 0x231c44e88d7088e 0x60c0f4877880cb))) (q (q (w 0x213c065806502ea 0x1f0426084b70112 0x219c45d889d098a 0x1cc3cf80210056) (w 0x23aa010c07311ca 0x247405789610272 0x175437e86fb1206 0x22ec01080a280cb)) (q (w 0x6440f2402180e6 0x1ce2e08bac80d3 0x5da044c66d0ccd 0x28e0f785c101fe) (w 0x8444e84c50f82 0x2c2057c02b10ce 0x6410281cf06d2 0x177c07f819b038a)))) (q (q (q (w 0x4f455540cb8022 0x442b58205039e 0x1440a58140819b 0x32c213845112fa) (w 0x16ac0668acd0e82 0x177c07f819b064e 0x1460088b5101a6 0x2c4555856b1599)) (q (w 0x55c478892d027a 0xc9c07f80d300a2 0x227426287c10336 0xac43388bb096e) (w 0x238c05780110042 0x5940ac40519176 0x16cc3028073034e 0x25c2c1853b0b5a))) (q (q (w 0x67c1d9805f0132 0x12dc07f8b510256 0xac433819b064e 0x13143e085c10042) (w 0x238c02888d1113a 0x65c5a840519176 0x13143e080510402 0x1d445d8021113a)) (q (w 0x8408b801f1176 0x2c08d40218056 0x5ec38389130cae 0x235c010847514b2) (w 0x2e472817b110a 0x213c0438bf5118d 0x84468889d0016 0x1e7c3e088bb02f6)))))) (q (q (q (q (q (w 0x21403b894e8017 0x2540b88ae30057 0x1a82028c1d90322 0x58431c8951146e) (w 0x1bf448984e501ce 0x140406b86090e0e 0x15e41c7812280e7 0x1cc4ab87070dfa)) (q (w 0x4d453e407394b2 0x1440198077033a 0x24b40ec8191047a 0x83447940338022) (w 0x1bec0608639123a 0x69427b85990e0e 0xdc0194051850a 0x127403981830ef2))) (q (q (w 0x136c4688327110a 0x1e7c44e844700a2 0xd5c005813f0bce 0xce01088d71176) (w 0x60c3bc81d90055 0xcc039823d1602 0x111c02884db093a 0xd5c44288d70042)) (q (w 0x227445d85e7027e 0x44468879f0016 0x4f405d402b91ca 0x6bc0344033839e) (w 0x14642780378b8a 0x19f2015c00b0056 0x195c06080050db6 0x1c1c37d82f5060e)))) (q (q (q (w 0x17542238a591416 0x240c50d8030800b 0xc656e86fd1226 0x1644288d70009) (w 0x140c183130ef1 0x238c00580210c2e 0x443cf88bb0056 0x16005805111ca)) (q (w 0xd34162820706e1 0x23e2005c0110222 0xc1c33e402b93a2 0x16841be405185ea) (w 0x299c090803f017a 0x22744ab811b08da 0x1bf432b863912a2 0x842238a5b0e0e))) (q (q (w 0x1445d8867030a 0x21c46840058f3e 0x1441ca8088807f 0x266c4a880c108e6) (w 0x1754015864f0c9a 0x11cc1ca81ea80d3 0x1a3c06089a90d02 0x4411140738d0e)) (q (w 0x1de008892c80eb 0x28a2042c01114c5 0x4403140878022 0x226008892680c7) (w 0x2a5a04ac0111405 0x4403340af8022 0x2c600888f080cf 0x180a05dc0110381))))) (q (q (q (q (w 0x4404540bd8022 0x8e00880228117 0x292060c01103f1 0x440a140a58022) (w 0x30c41b81be8023 0xa141548147045e 0x30c27285cc8197 0x1164065830505e6)) (q (w 0x254448e846d0b32 0x1bf437d86390cca 0x14041ca838f0e0e 0x59a061c44712ae) (w 0x12c0c480cb83de 0x2c61b780b102ae 0xd3c04985350c39 0x3fc0a780b1015e))) (q (q (w 0x5f43bc807b03b2 0x8442780c302ea 0x1f04002888511ae 0x822057c50b1176) (w 0x171408281950066 0x2bc4724033800a 0x2be433889d0066 0x6ec03681b10c79)) (q (w 0xa437a40438086 0xaa428c859705e6 0x26cc26f80430662 0x221423a84f702e6) (w 0x18e41428005022e 0x1c5436c891d0dc6 0x2acc4a886fd0e52 0x1b7c2068877088e)))) (q (q (q (w 0xe4c192802114ce 0x213c05788e5118e 0x219c3e0889d0066 0xfc06540299176) (w 0x3dc30b88c706ee 0x12c0c480ad02ea 0x8418487350366 0x1de40ec800500f6)) (q (w 0x22ec47184470212 0x1de40ec814f11ca 0x219c002889d0212 0xa447187c1088e) (w 0x5fc4c640299176 0xa43e088e505f6 0x2a2444e40339176 0x4c29d403f874a))) (q (q (w 0x16a42da803f092a 0x56c46382c50596 0xcc42781050012 0x1f040bf80050042) (w 0x23442e088bb0052 0x4e03b83728013 0x21409e81cf0112 0x67c36540298c2e)) (q (w 0x16cc23181ed16a2 0x2b343a083ad092a 0x1446885c10012 0x2c4420681fe8067) (w 0x299c34286df09ca 0xc941c9803307ce 0x11d42ef80a3118e 0x234446b88850042)))))))) (q (q (q (q (q (q (q (w 0x22740048867088e 0x22ec01488e5000a 0x1400488670336 0x14ea014c00501fe) (w 0x3140438583057a 0x67c02f8099012e 0x17040958b510766 0x241ab861b11a2)) (q (w 0x238a019c029000a 0x22ec44e8033119e 0x7f43bc40338052 0x213c5a8833b01da) (w 0x2394019818d013e 0x234400480050042 0x1407f88bb0052 0xe4c3758956800b))) (q (q (w 0x230444b8009888e 0x1dbc17580948053 0x195c31c806b054a 0x1edc4598a670dc6) (w 0xa1401487951126 0xb12014c6150002 0x4441a6800b03ba 0x211400488468017)) (q (w 0x4014800b1082 0x16f430a85cb0192 0x4a004c00110c2 0x2e0428191039e) (w 0x443083270c2a 0xb043fd40098012 0x7d43cc846d062a 0x1acc32b8951123a)))) (q (q (q (w 0xe3c38386fd0df6 0x111c43e89570a02 0xa606c80048027 0x4e3cc81850025) (w 0x84014800108ea 0x1400088b5000a 0x4010800911aa 0x2b44694009800a)) (q (w 0x422386eb0f76 0x140008897000a 0xc401b88488053 0xc1c0394031888e) (w 0xac2c2807105ea 0x1dcc01b884900d2 0x23040cc80310306 0x233446981070baa))) (q (q (w 0x21f43cc800110c2 0x840148001112e 0x17545054029800a 0x227c0c2844705fa) (w 0x4009402b8f22 0x8423a80290056 0x445a8009000a 0x1400088d5000a)) (q (w 0x80409287ba8013 0x7c44b88c10726 0x38c24b81170002 0x1400480b503da) (w 0x160028001116a 0x16a004c1370df9 0x15dc08a87430d0e 0x224030809304ce))))) (q (q (q (q (w 0x1de40ec837505d6 0x1941998b410322 0x221414280eb0f1e 0x22b446884e311ae) (w 0x1bec5a04013800a 0x213c05d808d0ef2 0x131c26587c10026 0x15c47186170976)) (q (w 0x22b447284e311a2 0x8a009c79f000a 0x322429982170afe 0x141c0f785c302b6) (w 0x219c00988ba8043 0x22b40a288e28027 0x233c45d4023800a 0x4c014c023113a))) (q (q (w 0x86010884e8027 0x1d244b189191139 0x4c00288ad0bde 0xae47280230baa) (w 0x7420c804d0041 0x246453988c70db2 0xbd444e845701ee 0x1445688850056)) (q (w 0x239401185d50026 0x254a00ec8d110ce 0x1964310812f036a 0x3a41a18c770d46) (w 0x23ac12982d501d6 0x247425485e908be 0x1d3c3a1863911f6 0x139c2ea88d7110a)))) (q (q (q (w 0xae00288ad08ba 0xd0437383a300a1 0xa1407581030bd2 0x8422e84e70baa) (w 0xac50d85ef118e 0x1754009879f11ae 0x239446888670046 0xa400288ad003a)) (q (w 0x238c002890e8027 0x274c4828b3e803b 0x4f404440218996 0x1f04005c0850016) (w 0x179c27186170042 0x1d2010c005115a 0x844724023839e 0x227200ec867003a))) (q (q (w 0x239400288ad02a6 0x13fc04686fa8043 0xa622384e302fe 0x1de43b084990105) (w 0x138c04686fb14ca 0xa43e088ad11a2 0x239400e801311a2 0x144568021109e)) (q (w 0x1445340139176 0x21aa00ec0130002 0x70c46a40218326 0x53444f4029912e) (w 0x1400980fb000e 0x31c07a88488057 0x445a88971182 0x1408b849b0026)))))) (q (q (q (q (q (w 0x75444b4031803a 0x740188033916a 0x7c00980010056 0x186443a401d8026) (w 0x66446a835701e2 0x444b80331182 0xac00e85e70026 0x1600280fd0262)) (q (w 0x37a009c13d0045 0x7600285f30142 0x13a011c07d0a3d 0x6ac0f080d1017a) (w 0xf7403c81128057 0x1409688d08063 0x8e40f880228067 0x8e00281a30312))) (q (q (w 0x154a006c0050019 0x19443818243158e 0xde0c286ad0d62 0x2af201cc0050071) (w 0x14c292877f071a 0x32422380390bfa 0x3540d1819901c6 0x1400380fd0b7a)) (q (w 0x140201fc03301ba 0xbac004c4470012 0xcc0d181990072 0x37401f80050986) (w 0x68c0cc8038807f 0xb6c03a4039800a 0x2f412a805500b2 0x65c0c4802301a2)))) (q (q (q (w 0x66401c80410062 0xcc0ba80010346 0x622011c03f000a 0x18c0ed803d03ee) (w 0x140d181990072 0xfc01180a70302 0x7e019801f0066 0x24740fa8911006d)) (q (w 0x61419d83610d52 0x1c01c88d505d6 0x444b80250102 0x8e00f8033107a) (w 0x149452c838d1725 0x14c2fe87ad02de 0x8c420801f030a 0x68c18785cb0072))) (q (q (w 0x9600280330332 0x9442881690011 0x614019803905d6 0x8e011801f1082) (w 0x2626181490011 0x234c3dd85d501f1 0x218400e8003088e 0x66401c82eb0166)) (q (w 0xcc01180010346 0xd200ec005003e 0x1401d401f800a 0x9600280468047) (w 0x17ca018c0050091 0x1402e4035800a 0xee00280628073 0x1ba01fc00500cd))))) (q (q (q (q (w 0x1401e4043800a 0x11e0028a74807b 0x3a024c0050135 0x1404e400f800a) (w 0x10600280408097 0x5a022c0050089 0x1400d4017800a 0x13600280be8037)) (q (w 0xa027c0050115 0x1405c4003800a 0x14e00281a280a3 0x62a00ac0050029) (w 0x140934055800a 0x16600280aa80af 0x29202dc00502d5 0x740984005800a))) (q (q (w 0x11402083dc803b 0x77c01f86188083 0x460cc82e50022 0xca016c02d0181) (w 0x16402980250022 0x4600e85c506ae 0xec0288353004d 0x1640e187c10046)) (q (w 0x44456801d01ba 0xa43dd402791ca 0x664015805101fa 0x14c00d8011004e) (w 0x42a008c01d00b2 0x77c02182c7005a 0x217200dc5c5004a 0x6c01f88690012)))) (q (q (q (w 0x104028878b10b2 0x14c2e2805b000a 0x4400e805905d6 0x14401087ae8013) (w 0x664002802b10b6 0x2406e80330b7e 0x14c02c82eb0022 0x47c2804005803a)) (q (w 0x2632686d90df6 0x1f04262817f14f1 0x231c44e8447002e 0x46002879f1176) (w 0x6e0bf84c5005d 0x7627f893d0bb9 0x8601c802303e5 0x2c040dc80b7126d))) (q (q (w 0x63c00e84db0042 0x9ac3bc804702aa 0xd844a6826904da 0x6b401b803d06c6) (w 0x41c223861b11c6 0x235c41e813f093a 0x213c08b833b118e 0x7600288bb030a)) (q (w 0x1f4c0c281630239 0x1c0c03f40218676 0x1ab435889510ca2 0xe6409240238d56) (w 0x8c1b1824b1312 0x247401082ef05fe 0x1f4c272800911fa 0x2a5400e87c1098a))))))) (q (q (q (q (w 0x22ec19d8011030a 0x227442788d7118e 0x264338005107a 0x132008c05b00a1) (w 0x22b4004811101c2 0x64403b836e8013 0x3c06d40038006 0xd400a80310276)) (q (w 0x1d343818730801f 0x132c02786e50ef2 0x231c30b800b0f82 0x238c2ea80150f3e) (w 0x7600480051176 0xc04780550405 0x177c0dc80130032 0x14400a849d001a))) (q (q (w 0x7400488ad006a 0x111c1c9878c8007 0x1e7c45d88c7113a 0xc3e08009002a) (w 0x44604003800a 0x79c20b4009800a 0x187421084230a6a 0x7dc0c780910092)) (q (w 0x2894087877304d2 0x111c0d68037149a 0x1e6444b833b030a 0x20f400088cd1092) (w 0xf402880170022 0x4430800301f6 0x3fc054400d8006 0x125c00d80570ee6)))) (q (q (q (w 0x43cc87bb112e 0x3400180fb0012 0x225c2628a788023 0x440c284470f76) (w 0x3400180090002 0x22d4001800110c2 0x234a004c0030002 0x37406788c101ee)) (q (w 0x22d400280030002 0xeda002c0030002 0x2a9c025849502f2 0x15400f85b10b6e) (w 0xde403b815d02be 0x2c007801306e2 0xd42de80150002 0x2400180050c2a))) (w 0x372000c00301f6 0x372001c001000e 0x4c400080030352 0x41e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h20 h28 h36 h44 h51 h56 h58 h59 h64 h74 h79 h92 h100 h106 h112 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4016 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),(R u101 Z1935 101),(R Z3206 u122 122)⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,(R Z1232 u120 120),Z2198,Z3524⟩,⟨Z546,Z1515,(R (R Z2461 u44 44) u64 64),Z3761⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R (R Z2854 u120 120) u127 127),Z3920⟩⟩,⟨⟨⟨Z35,Z4034,Z35,Z35⟩,(R u85 Z1073 85),(R u101 Z1985 101),Z3319⟩,⟨⟨Z379,(R (R Z4123 u106 106) u127 127),Z379,Z379⟩,(R (R Z1309 u10 10) u28 28),(R u37 Z2278 37),Z3603⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1539,(R Z2591 u122 122),Z3823⟩,⟨Z830,(R (R Z1760 u100 100) u106 106),(R u57 Z2928 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4054 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u36 Z2022 36),Z3372⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4141 u51 51),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1381,Z2340,Z3653⟩,⟨(R Z693 u10 10),Z1571,Z2675,Z3868⟩,⟨Z920,(R u36 Z1834 36),(R u121 Z3039 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z4072 u51 51),Z141,Z141⟩,(R u85 Z1169 85),(R u121 Z2102 121),Z3454⟩,⟨⟨Z512,(R Z4161 u127 127),Z512,Z512⟩,(R u85 Z1487 85),Z2387,Z3713⟩,⟨(R u79 Z761 79),(R (R Z1629 u28 28) u64 64),(R u56 Z2766 56),Z3896⟩,⟨Z968,(R u101 Z1896 101),(R u121 Z3138 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4020 u20 20),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1041 u92 92),(R u101 Z1939 101),Z3231⟩,⟨⟨Z288,Z4099,Z288,Z288⟩,(R u57 Z1245 57),Z2214,Z3564⟩,⟨(R u79 Z551 79),Z1519,Z2537,Z3769⟩,⟨(R Z798 u15 15),(R u101 (R u65 Z1703 65) 101),(R u56 Z2866 56),Z3924⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z3323⟩,⟨⟨Z389,Z4127,Z389,Z389⟩,(R (R Z1313 u10 10) u58 58),Z2299,Z3614⟩,⟨(R u74 Z604 74),Z1543,Z2632,Z3829⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1774 36),(R u121 Z2937 121),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u51 51),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u36 Z2029 36),Z3425⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1390 u92 92),Z2344,Z3660⟩,⟨(R u74 Z698 74),(R u79 Z1582 79),(R (R Z2694 u100 100) u120 120),Z3876⟩,⟨Z924,(R (R u36 Z1842 36) u44 44),Z3095,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4077,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1182,Z2122,Z3475⟩,⟨Z521,Z1496,Z2399,Z3719⟩,⟨(R u79 Z771 79),Z1641,Z2778,Z3903⟩,⟨Z972,(R u37 Z1906 37),Z3167,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4025 u20 20) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1050 21),(R u37 Z1959 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z331 79),(R Z4114 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1268 121),Z2220,Z3570⟩,⟨(R u79 Z557 79),Z1527,Z2560,Z3776⟩,⟨(R u79 Z806 79),(R u36 Z1724 36),(R (R u56 Z2883 56) u64 64),(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1999 101),Z3331⟩,⟨⟨Z402,(R Z4132 u127 127),Z402,Z402⟩,Z1341,(R u101 Z2320 101),Z3618⟩,⟨(R (R Z644 u5 5) u15 15),Z1550,Z2641,Z3833⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,(R u121 Z2941 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3434⟩,⟨⟨(R u74 Z491 74),(R (R Z4151 u51 51) u60 60),(R u74 Z491 74),(R u74 Z491 74)⟩,(R u21 Z1449 21),Z2353,Z3666⟩,⟨(R u74 Z710 74),(R u79 Z1591 79),(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨Z928,(R u37 Z1879 37),(R (R Z3104 u92 92) u122 122),Z3986⟩⟩,⟨⟨⟨Z173,Z4083,Z173,Z173⟩,(R Z1203 u20 20),(R (R Z2142 u10 10) u58 58),Z3500⟩,⟨(R Z534 u15 15),Z1504,(R (R Z2429 u112 112) u127 127),Z3733⟩,⟨(R u79 Z775 79),(R Z1654 u92 92),Z2799,Z3910⟩,⟨Z983,(R u37 Z1910 37),(R Z3183 u58 58),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4029 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨⟨(R u79 Z344 79),(R Z4118 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1280 121),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3577⟩,⟨Z570,Z1533,(R Z2567 u58 58),Z3783⟩,⟨Z814,Z1729,(R u57 Z2924 57),(R Z3933 u51 51)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4049 u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1104 85),(R u36 Z2016 36),Z3339⟩,⟨⟨Z406,(R Z4136 u112 112),Z406,Z406⟩,(R (R Z1365 u28 28) u59 59),Z2330,Z3644⟩,⟨Z651,Z1558,Z2645,Z3841⟩,⟨Z902,(R u36 Z1821 36),(R (R u121 Z2945 121) u122 122),Z3953⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4068 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),Z3443⟩,⟨⟨(R u74 Z502 74),(R Z4157 u60 60),(R u74 Z502 74),(R u74 Z502 74)⟩,(R u85 Z1475 85),(R (R Z2377 u106 106) u112 112),Z3707⟩,⟨Z721,Z1609,(R u101 (R u85 Z2746 85) 101),Z3884⟩,⟨Z934,(R u101 Z1891 101),(R u57 Z3112 57),Z3990⟩⟩,⟨⟨⟨Z181,Z4087,Z181,Z181⟩,Z1219,(R (R Z2191 u44 44) u59 59),Z3517⟩,⟨Z542,Z1511,(R Z2457 u44 44),Z3756⟩,⟨Z789,(R Z1658 u92 92),(R u56 Z2814 56),(R Z3915 u60 60)⟩,⟨Z1018,(R u37 Z1915 37),Z3188,(R Z4012 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4017 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u101 Z1936 101),(R Z3207 u122 122)⟩,⟨⟨(R Z270 u5 5),Z4093,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1235,Z2200,Z3525⟩,⟨Z547,Z1516,Z2488,Z3762⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R (R Z2856 u120 120) u127 127),Z3921⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4035,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z3320⟩,⟨⟨Z382,(R Z4124 u112 112),Z382,Z382⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2285 37),Z3608⟩,⟨(R u74 Z595 74),Z1540,(R Z2592 u122 122),Z3826⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1762 u100 100) u106 106),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R u56 (R u36 Z2023 36) 56),Z3375⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4142,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1384,Z2341,Z3654⟩,⟨(R Z694 u10 10),(R Z1574 u15 15),Z2677,Z3873⟩,⟨Z921,(R u36 Z1837 36),(R u121 Z3040 121),Z3959⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4073,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1170 85),(R u121 Z2106 121),Z3456⟩,⟨⟨Z515,(R Z4165 u60 60),Z515,Z515⟩,(R u85 Z1488 85),Z2388,Z3715⟩,⟨(R u79 Z764 79),(R (R Z1631 u28 28) u64 64),(R u56 Z2767 56),(R Z3900 u20 20)⟩,⟨Z969,(R u101 Z1898 101),(R u121 Z3150 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4021 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z289,Z4100,Z289,Z289⟩,(R u57 Z1248 57),Z2217,Z3566⟩,⟨Z554,Z1520,Z2541,Z3773⟩,⟨(R Z799 u15 15),(R u101 (R u65 Z1704 65) 101),(R u56 Z2872 56),Z3925⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4041 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1996 101),Z3325⟩,⟨⟨Z392,Z4128,Z392,Z392⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u101 Z2304 101),Z3615⟩,⟨(R u74 Z606 74),Z1544,Z2633,Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1791 u51 51),(R u121 Z2938 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),(R u56 (R u36 Z2030 36) 56),Z3427⟩,⟨⟨(R u65 Z450 65),(R Z4147 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1391 u92 92),Z2345,Z3661⟩,⟨(R u74 Z702 74),Z1584,(R u37 (R u21 Z2710 21) 37),Z3877⟩,⟨Z925,(R (R u36 Z1843 36) u44 44),(R (R Z3100 u92 92) u122 122),Z3983⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4078 u127 127),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u56 Z1191 56),(R (R Z2138 u44 44) u58 58),Z3488⟩,⟨Z522,Z1500,(R Z2406 u15 15),Z3721⟩,⟨(R u79 Z772 79),Z1647,Z2796,(R Z3907 u106 106)⟩,⟨Z980,(R u37 Z1907 37),(R (R Z3179 u58 58) u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4026 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1053 21),(R u37 Z1960 37),(R Z3237 u59 59)⟩,⟨⟨(R u79 Z334 79),(R (R Z4115 u106 106) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1271 121),Z2221,Z3572⟩,⟨Z558,Z1529,(R Z2562 u58 58),Z3778⟩,⟨(R u79 Z808 79),(R u36 Z1726 36),(R (R u56 Z2884 56) u64 64),Z3930⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4045,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u21 Z1085 21),(R u101 Z2000 101),Z3333⟩,⟨⟨Z403,(R Z4133 u112 112),Z403,Z403⟩,Z1353,(R u101 Z2322 101),Z3619⟩,⟨(R u79 Z645 79),Z1553,Z2642,Z3835⟩,⟨Z883,Z1811,(R u121 Z2942 121),(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4064 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1144 21),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3436⟩,⟨⟨(R u74 Z496 74),(R Z4152 u51 51),(R u74 Z496 74),(R u74 Z496 74)⟩,(R u21 Z1452 21),Z2365,Z3668⟩,⟨(R u74 Z715 74),(R u79 Z1596 79),(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),Z3105,Z3987⟩⟩,⟨⟨⟨Z175,Z4084,Z175,Z175⟩,Z1213,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3501⟩,⟨(R Z538 u15 15),Z1506,Z2437,Z3742⟩,⟨(R u79 Z776 79),(R Z1655 u92 92),(R Z2802 u120 120),(R Z3911 u51 51)⟩,⟨Z985,(R u37 Z1911 37),(R (R Z3184 u58 58) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4031 u20 20) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u37 Z1972 37),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨⟨(R u79 Z346 79),(R Z4119 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1282,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3578⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1536,Z2580,Z3810⟩,⟨Z815,Z1732,(R u57 Z2925 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R u56 (R u36 Z2017 36) 56),Z3341⟩,⟨⟨(R u1 Z417 1),(R (R Z4138 u60 60) u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3645⟩,⟨(R u79 Z656 79),Z1560,Z2646,Z3854⟩,⟨Z903,(R u36 Z1822 36),(R u121 Z3027 121),(R Z3954 u51 51)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4069,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R u57 Z2074 57),Z3445⟩,⟨⟨(R (R u74 Z507 74) u106 106),Z4158,(R (R u74 Z507 74) u106 106),(R (R u74 Z507 74) u106 106)⟩,(R u85 Z1481 85),Z2382,Z3708⟩,⟨(R u79 Z751 79),Z1614,Z2753,Z3885⟩,⟨Z936,(R u101 Z1892 101),(R u57 Z3117 57),Z3991⟩⟩,⟨⟨⟨Z184,Z4088,Z184,Z184⟩,Z1220,(R (R Z2193 u44 44) u59 59),Z3519⟩,⟨(R u79 Z543 79),Z1512,(R (R Z2458 u44 44) u64 64),Z3758⟩,⟨Z790,Z1659,(R u56 Z2815 56),Z3916⟩,⟨Z1022,(R u101 Z1932 101),Z3198,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4018 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1039 u92 92),(R u101 Z1937 101),(R Z3209 u122 122)⟩,⟨⟨Z284,(R Z4097 u60 60),Z284,Z284⟩,(R u57 Z1239 57),Z2201,Z3546⟩,⟨Z548,Z1517,(R Z2511 u51 51),Z3763⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u56 Z2862 56),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u101 Z1987 101),Z3321⟩,⟨⟨Z384,Z4125,Z384,Z384⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u37 Z2291 37),Z3610⟩,⟨Z598,Z1541,(R Z2593 u122 122),Z3827⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R u121 Z2935 121),Z3941⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4056 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,(R u56 Z2025 56),Z3395⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1388 u92 92),Z2342,Z3656⟩,⟨(R Z696 u10 10),(R Z1577 u15 15),Z2682,Z3874⟩,⟨Z922,(R (R u36 Z1839 36) u44 44),(R u121 Z3041 121),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4074,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1171 85),(R u121 Z2109 121),Z3458⟩,⟨⟨Z516,(R (R Z4166 u60 60) u127 127),Z516,Z516⟩,(R u85 Z1490 85),Z2390,Z3716⟩,⟨(R u79 Z765 79),(R (R Z1632 u28 28) u64 64),(R u56 Z2768 56),Z3901⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),(R Z3155 u127 127),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4023 u20 20) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1045 21),Z1957,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z292,(R Z4101 u127 127),Z292,Z292⟩,(R u57 Z1251 57),Z2218,Z3568⟩,⟨(R u79 Z555 79),Z1524,Z2548,Z3774⟩,⟨(R u79 Z804 79),Z1712,(R (R u56 Z2880 56) u64 64),Z3926⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4042,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u21 Z1081 21),(R u101 Z1997 101),Z3327⟩,⟨⟨Z400,(R Z4130 u60 60),Z400,Z400⟩,(R u74 Z1331 74),(R u101 Z2316 101),Z3616⟩,⟨(R Z616 u92 92),Z1545,Z2636,Z3831⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,(R u121 Z2939 121),Z3945⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),(R u56 Z2031 56),Z3432⟩,⟨⟨(R u74 Z486 74),(R Z4148 u51 51),(R u74 Z486 74),(R u74 Z486 74)⟩,(R Z1392 u92 92),Z2346,Z3663⟩,⟨(R u74 Z704 74),(R u79 Z1585 79),(R u37 (R u21 Z2716 21) 37),Z3878⟩,⟨Z926,(R (R u36 Z1844 36) u44 44),(R (R Z3101 u92 92) u122 122),Z3984⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4081 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u56 Z1197 56),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3491⟩,⟨Z528,Z1501,(R u79 Z2421 79),Z3722⟩,⟨(R u79 Z773 79),Z1652,Z2797,Z3908⟩,⟨Z981,(R u37 Z1908 37),(R (R Z3180 u58 58) u64 64),(R Z4003 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4027 u20 20) u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),Z3303⟩,⟨⟨(R u79 Z335 79),(R Z4116 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1274 121),Z2222,Z3574⟩,⟨Z562,Z1530,(R Z2563 u58 58),Z3780⟩,⟨(R u79 Z809 79),(R u36 Z1727 36),(R (R u56 Z2885 56) u64 64),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4047 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1086 21),Z2009,Z3335⟩,⟨⟨Z404,(R (R Z4134 u51 51) u112 112),Z404,Z404⟩,(R (R Z1363 u28 28) u59 59),Z2325,Z3620⟩,⟨(R u79 Z647 79),Z1554,Z2643,Z3839⟩,⟨Z900,(R Z1813 u100 100),(R u121 Z2943 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4065,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1156 85),Z2064,Z3437⟩,⟨⟨(R u74 Z497 74),(R (R Z4153 u51 51) u127 127),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u21 Z1461 21),Z2375,Z3670⟩,⟨(R u74 Z716 74),(R Z1601 u127 127),(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨Z930,(R u101 Z1889 101),(R u57 Z3106 57),Z3988⟩⟩,⟨⟨⟨Z178,(R Z4085 u112 112),Z178,Z178⟩,Z1214,Z2170,Z3505⟩,⟨(R u79 Z539 79),Z1507,Z2439,Z3746⟩,⟨Z777,Z1656,(R Z2803 u120 120),Z3912⟩,⟨Z988,(R u37 Z1912 37),Z3186,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4032 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u37 Z1974 37),Z3317⟩,⟨⟨(R Z349 u69 69),(R (R Z4121 u60 60) u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3579⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1537,(R Z2588 u122 122),Z3816⟩,⟨Z817,Z1757,(R u57 Z2926 57),Z3935⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,(R u85 Z1107 85),(R u56 Z2019 56),Z3351⟩,⟨⟨(R u1 Z421 1),(R Z4139 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1367 u59 59),Z2333,Z3651⟩,⟨(R Z669 u69 69),Z1562,Z2647,Z3861⟩,⟨(R Z904 u20 20),(R u36 Z1828 36),(R u121 Z3028 121),Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R u57 Z2076 57),Z3446⟩,⟨⟨(R (R u74 Z509 74) u106 106),Z4159,(R (R u74 Z509 74) u106 106),(R (R u74 Z509 74) u106 106)⟩,(R u85 Z1482 85),Z2383,Z3710⟩,⟨(R u79 Z756 79),Z1620,(R u56 Z2764 56),Z3886⟩,⟨(R (R Z959 u20 20) u51 51),(R u101 Z1894 101),(R u57 Z3118 57),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4089 u51 51),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1222,(R (R Z2194 u44 44) u59 59),Z3521⟩,⟨(R u79 Z544 79),Z1513,(R Z2459 u64 64),Z3759⟩,⟨Z792,(R u37 (R u1 Z1666 1) 37),Z2826,(R Z3917 u127 127)⟩,⟨Z1027,(R u101 Z1933 101),Z3199,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4019 u20 20),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1040 u92 92),(R u101 Z1938 101),(R Z3210 u122 122)⟩,⟨⟨Z287,(R Z4098 u60 60),Z287,Z287⟩,(R u57 Z1242 57),Z2205,Z3563⟩,⟨(R u79 Z550 79),Z1518,(R u121 Z2516 121),Z3764⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R u56 Z2863 56),Z3923⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4039 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z3322⟩,⟨⟨Z387,(R Z4126 u51 51),Z387,Z387⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u37 Z2296 37),Z3613⟩,⟨Z600,Z1542,Z2630,Z3828⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),(R u121 Z2936 121),Z3942⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u56 (R u36 Z2028 36) 56),Z3424⟩,⟨⟨(R u65 Z447 65),(R Z4145 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1389 u92 92),Z2343,Z3658⟩,⟨(R Z697 u10 10),Z1580,Z2688,Z3875⟩,⟨Z923,(R (R u36 Z1840 36) u44 44),Z3084,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4076 u60 60),(R u36 Z154 36),(R u36 Z154 36)⟩,Z1180,(R Z2112 u106 106),Z3469⟩,⟨⟨Z520,(R Z4167 u127 127),Z520,Z520⟩,(R u85 Z1493 85),Z2394,Z3718⟩,⟨(R u79 Z770 79),Z1636,Z2771,Z3902⟩,⟨Z971,Z1905,Z3158,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4024 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1046 21),Z1958,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z293,(R Z4102 u127 127),Z293,Z293⟩,(R u121 Z1265 121),Z2219,Z3569⟩,⟨(R u79 Z556 79),Z1525,Z2557,Z3775⟩,⟨(R u79 Z805 79),(R u36 Z1723 36),(R (R u56 Z2881 56) u64 64),Z3927⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4043 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1082 21),(R u101 Z1998 101),Z3328⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2317 101),Z3617⟩,⟨(R (R Z639 u5 5) u15 15),Z1546,Z2639,Z3832⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,(R u121 Z2940 121),Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4062 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3433⟩,⟨⟨(R u74 Z488 74),(R Z4149 u51 51),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1393,Z2348,Z3665⟩,⟨Z705,(R u79 Z1587 79),(R u37 (R u21 Z2719 21) 37),Z3879⟩,⟨Z927,(R u37 Z1875 37),(R (R Z3102 u92 92) u122 122),Z3985⟩⟩,⟨⟨⟨Z172,(R Z4082 u106 106),Z172,Z172⟩,(R u56 Z1202 56),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3495⟩,⟨Z532,Z1503,(R u79 Z2426 79),Z3724⟩,⟨(R u79 Z774 79),(R Z1653 u92 92),Z2798,(R Z3909 u112 112)⟩,⟨Z982,(R u37 Z1909 37),(R (R Z3181 u58 58) u64 64),(R Z4004 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4028 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),(R u37 Z1970 37),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z4117 u51 51) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1277 121),Z2259,Z3575⟩,⟨Z565,Z1532,(R Z2565 u58 58),Z3782⟩,⟨(R u79 Z811 79),(R u36 Z1728 36),(R u57 Z2923 57),Z3932⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4048,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1103 85),Z2011,Z3337⟩,⟨⟨Z405,(R Z4135 u112 112),Z405,Z405⟩,(R (R Z1364 u28 28) u59 59),Z2329,Z3642⟩,⟨(R u79 Z648 79),Z1557,Z2644,Z3840⟩,⟨Z901,(R Z1814 u100 100),(R u121 Z2944 121),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4066,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1157 85),(R u57 Z2067 57),Z3439⟩,⟨⟨(R u74 Z499 74),(R Z4156 u60 60),(R u74 Z499 74),(R u74 Z499 74)⟩,(R u21 Z1467 21),(R (R Z2376 u106 106) u112 112),Z3680⟩,⟨Z717,Z1606,(R u101 (R u85 Z2745 85) 101),Z3883⟩,⟨Z932,(R u101 Z1890 101),(R u57 Z3111 57),Z3989⟩⟩,⟨⟨⟨Z179,(R Z4086 u112 112),Z179,Z179⟩,Z1216,Z2188,Z3506⟩,⟨Z541,Z1510,(R (R Z2456 u44 44) u64 64),Z3752⟩,⟨Z788,(R Z1657 u92 92),Z2806,Z3913⟩,⟨Z1016,(R u37 Z1913 37),Z3187,(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4033 u20 20) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),Z1983,Z3318⟩,⟨⟨Z366,(R Z4122 u106 106),Z366,Z366⟩,Z1293,Z2276,Z3602⟩,⟨(R (R Z590 u28 28) u44 44),Z1538,(R Z2589 u122 122),Z3817⟩,⟨(R Z829 u112 112),(R (R Z1759 u100 100) u106 106),(R u57 Z2927 57),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4052,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),Z2020,Z3359⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4140 u112 112) u127 127),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1378,Z2335,Z3652⟩,⟨Z671,Z1566,(R u56 (R u36 Z2659 36) 56),Z3866⟩,⟨(R Z906 u20 20),(R u36 Z1831 36),(R u121 Z3029 121),Z3956⟩⟩,⟨⟨⟨Z139,Z4071,Z139,Z139⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z3451⟩,⟨⟨(R (R u74 Z511 74) u106 106),(R Z4160 u127 127),(R (R u74 Z511 74) u106 106),(R (R u74 Z511 74) u106 106)⟩,(R u85 Z1484 85),Z2385,Z3712⟩,⟨(R u79 Z760 79),(R (R Z1628 u28 28) u64 64),(R u56 Z2765 56),Z3895⟩,⟨Z967,(R u101 Z1895 101),(R u121 Z3137 121),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4090 u51 51),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1225,(R (R Z2195 u44 44) u59 59),Z3522⟩,⟨(R u79 Z545 79),Z1514,(R (R Z2460 u44 44) u64 64),Z3760⟩,⟨Z793,(R u37 (R u1 Z1672 1) 37),Z2851,Z3918⟩,⟨(R Z1036 u92 92),(R u101 Z1934 101),(R Z3205 u122 122),(R Z4015 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
