import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2715667 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644276252) (lf 155655) (lf 155655)) (lf 125906229436549) (lf 16040730831) (lf 2097401)) (node (node (lf 24740957921293) (lf 2031683) (lf 24740957921293) (lf 24740957921293)) (lf 12819243183) (lf 136904298930391) (lf 3293443)) (node (lf 117108257235091) (lf 12819341499) (lf 17114587355) (lf 3506487)) (node (lf 1270064576834265106) (lf 1026937276964839618) (lf 893035) (lf 3211631))) (node (node (node (lf 4630683653) (lf 12215189558) (lf 4630683653) (lf 4630683653)) (lf 127005875298439) (lf 14027448465) (lf 9372081034554964132026)) (node (node (lf 11745222791) (lf 125358687682646) (lf 11745222791) (lf 11745222791)) (lf 11879686289) (lf 8255135771) (lf 3277077)) (node (lf 7822230220957683957892) (lf 1135011022429913260) (lf 123710025179297) (lf 3490121)) (node (lf 88521223348365) (lf 1035941177349128326) (lf 15906676909) (lf 3506557))) (node (node (node (lf 2617434119) (lf 116560312827956) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 1744981) (lf 2089087)) (node (node (lf 1812127763) (lf 16644866148) (lf 1812127763) (lf 1812127763)) (lf 169328347856932) (lf 139103322218701) (lf 3391773)) (node (lf 12282175639) (lf 12819292335) (lf 1053968771944571074) (lf 3408215)) (node (lf 999887088542466190) (lf 1794253) (lf 17114718415) (lf 15771762704))) (node (node (node (lf 1677795335) (lf 126456051843126) (lf 1677795335) (lf 1677795335)) (lf 12684992677) (lf 1540282755446358086) (lf 141304359002337)) (node (node (lf 46731190509587) (lf 139654889193596) (lf 46731190509587) (lf 46731190509587)) (lf 1396149973036711974) (lf 69825498701903) (lf 3309867)) (node (lf 153933305790472) (lf 1614019) (lf 1892455) (lf 3375461)) (node (lf 319523) (lf 14832771277) (lf 140753327751344) (lf 10201423896)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 16040845519) (lf 2056315)) (node (node (lf 86321394720901) (lf 17046683715) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 123709622493337) (lf 3449251)) (node (lf 86321931657349) (lf 16845889723) (lf 17114587343) (lf 3350935)) (node (lf 12550627475) (lf 5839118407) (lf 1941739) (lf 3482023))) (node (node (node (lf 13221568645) (lf 14362673238) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 1728595) (lf 25502392442)) (node (node (lf 44533509398541) (lf 16644751446) (lf 44533509398541) (lf 44533509398541)) (lf 3959857203) (lf 16846151899) (lf 3277079)) (node (lf 30238247673863) (lf 1564735) (lf 141302345474257) (lf 3244363)) (node (lf 8117288054694580748428) (lf 5436399625) (lf 139104127590605) (lf 3408255))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 1925307) (lf 1531270608053633044) (lf 1720444884026638398)) (node (node (lf 12013707411) (lf 15772467302) (lf 12013707411) (lf 12013707411)) (lf 169328347742228) (lf 121510330736797) (lf 3178789)) (node (lf 118209782161559) (lf 1144019321196298414) (lf 59930162274341) (lf 3539287)) (node (lf 999903581216882830) (lf 1925327) (lf 140203773452463) (lf 85772107743256))) (node (node (node (lf 9739988966106397196292) (lf 138550679928886) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906349229) (lf 119311441748167) (lf 17249050873)) (node (lf 46731190542357) (lf 11437260579116744491030) (lf 12913288357382577635406) (lf 3309873)) (node (lf 119307280507017) (lf 1613893) (lf 13208337187768711561254) (lf 3506533)) (node (lf 55528894341157) (lf 13758931085) (lf 811091) (lf 139648178307096)))) (node (node (node (node (lf 106662426886276) (lf 14362001443) (lf 106662426886276) (lf 106662426886276)) (lf 10847144907794593103878) (lf 1712209) (lf 8523833435)) (node (node (lf 112710479126669) (lf 125358553464916) (lf 112710479126669) (lf 112710479126669)) (lf 3288719377) (lf 1008925627905638552) (lf 3383707)) (node (lf 117108257235077) (lf 103916399665309) (lf 193520556818512) (lf 3473729)) (node (lf 1286173) (lf 6912794631) (lf 1941613) (lf 3252619))) (node (node (node (lf 11074183301) (lf 1376363) (lf 11074183301) (lf 11074183301)) (lf 96768366002340) (lf 6107619411) (lf 141304224653501)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 139103322218715) (lf 3424537)) (node (lf 47832446984199) (lf 8523341879) (lf 9445746397716005191840) (lf 3391821)) (node (lf 12819112087) (lf 1477237857751449668) (lf 1957999) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 138550545711156) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 990910679573217476) (lf 141304358887615)) (node (node (lf 12013756563) (lf 2031723) (lf 12013756563) (lf 12013756563)) (lf 103366241173668) (lf 8265136760400524181660) (lf 3211559)) (node (lf 12282159239) (lf 21475344432) (lf 13134568224772871192612) (lf 3408225)) (node (lf 10805780625) (lf 1679437) (lf 17248936145) (lf 100065759117336))) (node (node (node (lf 84122371432581) (lf 14362001475) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 999917878962176198) (lf 1157564759124410592)) (node (lf 29139004465157) (lf 104465887019158) (lf 123710025162959) (lf 3424565)) (node (lf 720660063086346376) (lf 5704818693) (lf 131407143297191) (lf 3424615)) (node (lf 99517413531813) (lf 5436465223) (lf 2056419) (lf 100066027552796)))) (node (node (node (node (lf 2483101701) (lf 2031651) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 53331750395921) (lf 16980598971)) (node (node (lf 1216014783430647814) (lf 16644735060) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879702697) (lf 6376087635) (lf 3211535)) (node (lf 117110136348821) (lf 139100905971885) (lf 23623114832) (lf 3375433)) (node (lf 156132597465100) (lf 118211393151111) (lf 13429720636300764741676) (lf 3375485))) (node (node (node (lf 1105927) (lf 17047027838) (lf 1105927) (lf 1105927)) (lf 96768365985928) (lf 14295916691) (lf 1153060609606910140)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 139103053766813) (lf 3244315)) (node (lf 10268893331) (lf 11732696719070832541742) (lf 1859683) (lf 3473749)) (node (lf 10403111055) (lf 1477237857751433224) (lf 13503584176538449985582) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 116560447045686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234829) (lf 990910679573102740) (lf 1153061708313116862)) (node (node (lf 15944596496403) (lf 17046683755) (lf 15944596496403) (lf 15944596496403)) (lf 103366241058964) (lf 53332690034775) (lf 3162411)) (node (lf 1253401) (lf 565315) (lf 129757741858980) (lf 3514795)) (node (lf 123705863938201) (lf 7315497029) (lf 140753462198448) (lf 117657945423896))) (node (node (node (lf 684626317392527492) (lf 15302418532) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449468967) (lf 999917328870719638) (lf 3219847)) (node (lf 83418980732527781374738436) (lf 1531963) (lf 15101321423) (lf 3359031)) (node (lf 972865490711134344) (lf 125908377247941) (lf 130857387475110) (lf 3342697)) (node (lf 125906229469349) (lf 7449731143) (lf 1859763) (lf 123155772080156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 810742502202318980) (lf 14966972615) (lf 17181909208)) (node (node (lf 42333143965709) (lf 2031811) (lf 42333143965709) (lf 42333143965709)) (lf 12819226791) (lf 123709622509721) (lf 3326211)) (node (lf 99516339626131) (lf 12685107355) (lf 140202699579599) (lf 3522871)) (node (lf 10537361555) (lf 954875284410613892) (lf 909419) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1376323) (lf 9463472261) (lf 9463472261)) (lf 819750800968704134) (lf 15101206733) (lf 2072701)) (node (node (lf 13892706439) (lf 126458199326806) (lf 13892706439) (lf 13892706439)) (lf 11879653521) (lf 14967087323) (lf 3293461)) (node (lf 1237015) (lf 1135011022429913244) (lf 123709890961617) (lf 3539273)) (node (lf 103914654638229) (lf 7047012421) (lf 16980484301) (lf 3539325))) (node (node (node (lf 4764917767) (lf 117659824472116) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 186922681647172) (lf 1720444884832075870)) (node (node (lf 5570224147) (lf 138553766936676) (lf 5570224147) (lf 5570224147)) (lf 169328347856916) (lf 123709890863261) (lf 3440925)) (node (lf 14429659287) (lf 140200551833775) (lf 1876069) (lf 3424599)) (node (lf 999903581619568790) (lf 1925325) (lf 17114718383) (lf 16644177936))) (node (node (node (lf 13745036271621) (lf 12214689846) (lf 13745036271621) (lf 13745036271621)) (lf 11611185293) (lf 1540282755446358038) (lf 17249067257)) (node (lf 46732801122323) (lf 1396149973036711958) (lf 69825364451415) (lf 3326251)) (node (lf 153933305774088) (lf 1630403) (lf 61029808136231) (lf 3391845)) (node (lf 417827) (lf 15906513101) (lf 1007715) (lf 15771828248)))) (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 14966972559) (lf 8523849851)) (node (node (lf 95117487743109) (lf 17047249022) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 136903762026649) (lf 3482023)) (node (lf 99516339658901) (lf 12550824091) (lf 9371954918371161194702) (lf 3375425)) (node (lf 14698111123) (lf 6912860231) (lf 1958123) (lf 3359091))) (node (node (node (lf 10000375941) (lf 15033761888) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 5839167571) (lf 208915598884972)) (node (node (lf 44533509398537) (lf 138552827412566) (lf 44533509398537) (lf 44533509398537)) (lf 3557187603) (lf 14967070875) (lf 3326231)) (node (lf 47830433718279) (lf 4228341815) (lf 141302345441441) (lf 3260747)) (node (lf 8117414157133615939732) (lf 7047094341) (lf 139104127590573) (lf 3441023))) (node (node (node (lf 11208302727) (lf 12080472116) (lf 11208302727) (lf 11208302727)) (lf 128655344124076) (lf 186922681532436) (lf 14093884496544365527102)) (node (node (lf 14161191059) (lf 16644882534) (lf 14161191059) (lf 14161191059)) (lf 103915996995749) (lf 139103053717661) (lf 3227941)) (node (lf 12282159251) (lf 21475344432) (lf 13134568226422340206660) (lf 3211615)) (node (lf 10805813401) (lf 1794243) (lf 9372022478413690945710) (lf 10200834072))) (node (node (node (lf 84122371432583) (lf 139650191573046) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 119311441748119) (lf 141304224751841)) (node (lf 29138736029701) (lf 105015642841255) (lf 123710025195735) (lf 3326257)) (node (lf 119307817394325) (lf 5704884293) (lf 13208364209916567142438) (lf 3539301)) (node (lf 55528894275589) (lf 15906611405) (lf 811059) (lf 10469269532)))) (node (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 6510223439) (lf 8523833403)) (node (node (lf 112711552868493) (lf 126458065109076) (lf 112711552868493) (lf 112711552868493)) (lf 3288702993) (lf 1117012018962530456) (lf 3211529)) (node (lf 117110136316053) (lf 139100906021045) (lf 23623114846) (lf 3506497)) (node (lf 1279038238836817932) (lf 56630687948871) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 13221666949) (lf 1925288) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 5839151123) (lf 141304224522429)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 123709890977949) (lf 3473689)) (node (lf 10256632912558071889926) (lf 8523341871) (lf 9445746397716005126304) (lf 3375445)) (node (lf 14966595735) (lf 1477224662940811272) (lf 69826438291535) (lf 11275468816))) (node (node (node (lf 11208417415) (lf 139650057355316) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 990910679573217428) (lf 1153061709118554334)) (node (node (lf 14161240211) (lf 2031851) (lf 14161240211) (lf 14161240211)) (lf 103366241173652) (lf 9298167940976811278492) (lf 3227943)) (node (lf 14429642887) (lf 21475344432) (lf 13134568226422339960868) (lf 3440993)) (node (lf 15100813465) (lf 5436448837) (lf 17248936113) (lf 10201096216))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 999917878962176150) (lf 3162371)) (node (lf 46731190509573) (lf 100617260679318) (lf 140202833862871) (lf 3473717)) (node (lf 7969714099905612644488) (lf 6778560517) (lf 130857387704518) (lf 3457383)) (node (lf 95119098552453) (lf 6376005711) (lf 2056403) (lf 13087506460)))) (node (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 6510223377) (lf 17114816731)) (node (node (lf 9731956871) (lf 138552693194836) (lf 9731956871) (lf 9731956871)) (lf 11879702673) (lf 8255168603) (lf 3457297)) (node (lf 117110136283269) (lf 139100905971869) (lf 123710025212121) (lf 3408201)) (node (lf 88521223397525) (lf 127008023044231) (lf 13429788191944845393964) (lf 3391869))) (node (node (node (lf 1543577607) (lf 100067638165556) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 14698602707) (lf 1153060609606779068)) (node (node (lf 7674638256168252833928) (lf 139653010145376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 837769598330101906) (lf 123709890928845) (lf 3277083)) (node (lf 100615582834835) (lf 12819325111) (lf 6913040483) (lf 3490133)) (node (lf 12819062935) (lf 12175328519692063703106) (lf 17114718439) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 1761367) (lf 1148555359906676926)) (node (node (lf 29138736029715) (lf 17047576702) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 69825498701915) (lf 3195179)) (node (lf 13745439023113) (lf 581699) (lf 125909249589412) (lf 3539297)) (node (lf 123705863938193) (lf 7315496973) (lf 130857723101360) (lf 123155503644696))) (node (node (node (lf 756688309476966532) (lf 15436636262) (lf 756688309476966532) (lf 756688309476966532)) (lf 4228243471) (lf 123709622509781) (lf 3227907)) (node (lf 83418980840616371454885892) (lf 4228341787) (lf 17114603743) (lf 3408183)) (node (lf 972865490711117960) (lf 117111747289221) (lf 1071983720075411622) (lf 3178861)) (node (lf 125905424130181) (lf 7449862223) (lf 1728691) (lf 125354795368476))))) (node (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 1026919682631073957) (lf 16040714439) (lf 2040024)) (node (node (lf 42334217805837) (lf 16912449603) (lf 42334217805837) (lf 42334217805837)) (lf 11745419407) (lf 136903762043033) (lf 3350935)) (node (lf 117108525670547) (lf 16845873339) (lf 14967038159) (lf 3391803)) (node (lf 12550643867) (lf 1026932878448541828) (lf 876643) (lf 3309935))) (node (node (node (lf 10000343173) (lf 1597608) (lf 10000343173) (lf 10000343173)) (lf 1035923583082487942) (lf 14027432081) (lf 208915598884972)) (node (node (lf 13892968591) (lf 14362173526) (lf 13892968591) (lf 13892968591)) (lf 1466419) (lf 16846135515) (lf 3162391)) (node (lf 30238247673875) (lf 1135011022429847708) (lf 141302345474265) (lf 3162443)) (node (lf 121508719763613) (lf 4765294601) (lf 16980484269) (lf 3359103))) (node (node (node (lf 4765048839) (lf 123157382692916) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 186922681647124) (lf 1720444884832075838)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 139103322218653) (lf 3490077)) (node (lf 100615582834823) (lf 17114325175) (lf 59930162520101) (lf 3473751)) (node (lf 999903581619568782) (lf 1695939) (lf 16040714415) (lf 138548129792016))) (node (node (node (lf 1677795333) (lf 15772074038) (lf 1677795333) (lf 1677795333)) (lf 15906218149) (lf 1540278906820018198) (lf 141304358969569)) (node (lf 15944596496389) (lf 1396146124410372118) (lf 69825364418639) (lf 3178801)) (node (lf 84122774184073) (lf 1728707) (lf 13208364209916567371846) (lf 3424613)) (node (lf 811043) (lf 14832738501) (lf 1007699) (lf 16644243480)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 16040714383) (lf 8389615707)) (node (node (lf 112709673787525) (lf 117661971955796) (lf 112709673787525) (lf 112709673787525)) (lf 16040452239) (lf 136904298930329) (lf 3514795)) (node (lf 117108525703317) (lf 16845856923) (lf 1843297) (lf 3408193)) (node (lf 14698373275) (lf 6912925767) (lf 1925347) (lf 3391859))) (node (node (node (lf 11074117765) (lf 15302197348) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 6107603027) (lf 25502392428)) (node (node (lf 10035244958226898321416) (lf 139652339056726) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3959873587) (lf 9224371956933029675162) (lf 3375385)) (node (lf 47832447000599) (lf 8523341883) (lf 9445746397716005191888) (lf 3293515)) (node (lf 8117414157133615890572) (lf 5436383241) (lf 139104127393965) (lf 3506559))) (node (node (node (lf 13355786375) (lf 15772057652) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 119311307530437) (lf 141304358985967)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 103915996995733) (lf 139103053652125) (lf 3309861)) (node (lf 14429642899) (lf 21475344432) (lf 13134568226422340206628) (lf 3318163)) (node (lf 10805813393) (lf 1925339) (lf 17248936173) (lf 11275534360))) (node (node (node (lf 92918464454791) (lf 14227767363) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 122610110881991) (lf 17249050849)) (node (lf 46730922074117) (lf 105015642742935) (lf 140202833862875) (lf 3375413)) (node (lf 119307280490633) (lf 6778626117) (lf 13208364209366475784230) (lf 3359079)) (node (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 679987) (lf 11275567132)))) (node (node (node (node (lf 872488965) (lf 15435874339) (lf 872488965) (lf 872488965)) (lf 96218610196615) (lf 6510223437) (lf 17114833147)) (node (node (lf 95118293049477) (lf 14227955796) (lf 95118293049477) (lf 95118293049477)) (lf 1369121227842879504) (lf 1117015867454570648) (lf 3178765)) (node (lf 99516339626117) (lf 139100906021021) (lf 193520556818512) (lf 3522881)) (node (lf 156132597514260) (lf 56630687883271) (lf 68726792429613) (lf 3187075))) (node (node (node (lf 13221798021) (lf 2031784) (lf 13221798021) (lf 13221798021)) (lf 92919873962120) (lf 14430150867) (lf 139104127525053)) (node (node (lf 7674638247921714299016) (lf 15772418144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 139103053766869) (lf 3490073)) (node (lf 10256777027746147745798) (lf 69823216705591) (lf 9445746397715736690848) (lf 3391829)) (node (lf 14966595727) (lf 1477237857080344584) (lf 69826438291503) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 3020201997) (lf 972894631594852500) (lf 1153061709118554302)) (node (node (lf 7748434236364146507923) (lf 16912449643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517749035156) (lf 9298154428528259072156) (lf 3309863)) (node (lf 14429905047) (lf 2621488) (lf 130307497435301) (lf 3473761)) (node (lf 15100813457) (lf 7315529805) (lf 17248919729) (lf 13087473688))) (node (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 972895731106496662) (lf 3187075)) (node (lf 46732801187861) (lf 104465886920854) (lf 15101321431) (lf 3506485)) (node (lf 972865490711134356) (lf 55531042086981) (lf 130857387704486) (lf 3506535)) (node (lf 125905692598437) (lf 7449747535) (lf 2056371) (lf 116558702215196)))) (node (node (node (node (lf 2483134469) (lf 17046683683) (lf 2483134469) (lf 2483134469)) (lf 127004935774343) (lf 15101206735) (lf 17114816699)) (node (node (lf 11745239183) (lf 139652204838996) (lf 11745239183) (lf 11745239183)) (lf 97318390276241) (lf 6376087579) (lf 3178773)) (node (lf 6641530511650192507012) (lf 139100905906333) (lf 123710025179345) (lf 3424585)) (node (lf 86322065875085) (lf 1035945575865442498) (lf 16980484325) (lf 3416479))) (node (node (node (lf 2617319431) (lf 12080144436) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 14430134419) (lf 1139548160517701820)) (node (node (lf 1204243) (lf 15301697636) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 139103322218709) (lf 3293467)) (node (lf 118207768879251) (lf 140200551866551) (lf 106993846205060452603936802) (lf 3539285)) (node (lf 14966546583) (lf 1695949) (lf 16040911055) (lf 117657408552976))) (node (node (node (lf 13745036271623) (lf 123157516910646) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 52232641470487) (lf 141304359002361)) (node (node (lf 46730922074131) (lf 16913465468) (lf 46730922074131) (lf 46730922074131)) (lf 34638307680279) (lf 53332690001999) (lf 3244331)) (node (lf 153933305790484) (lf 680003) (lf 1062975421309026468) (lf 3228003)) (node (lf 123705863905425) (lf 12249124497688531337228) (lf 1153052362329948336) (lf 125354526933016))) (node (node (node (lf 1155085) (lf 1597547) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 136903762043093) (lf 3252619)) (node (lf 86321931657363) (lf 8254873627) (lf 140202699612375) (lf 3424567)) (node (lf 1269787) (lf 125907840311429) (lf 7047274597) (lf 3309933)) (node (lf 99517413499013) (lf 14027448519) (lf 137454121795762) (lf 126454307012636))))) (node (node (node (node (node (lf 1204357) (lf 1376291) (lf 1204357) (lf 1204357)) (lf 1026919682631049348) (lf 13893165199) (lf 17181909208)) (node (node (lf 9887797121270329483268) (lf 16913031292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 136904298930389) (lf 3416479)) (node (lf 117110136283283) (lf 12819325083) (lf 17114587351) (lf 3277119)) (node (lf 14698127515) (lf 1630279) (lf 1007723) (lf 3342703))) (node (node (node (lf 11074084997) (lf 14228455508) (lf 11074084997) (lf 11074084997)) (lf 1035927981531652230) (lf 15101206673) (lf 208915598884972)) (node (node (lf 927837190414786694) (lf 15772336214) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691421747) (lf 14832853147) (lf 3211543)) (node (lf 47830433718291) (lf 1135011022027194524) (lf 123709890961569) (lf 3195211)) (node (lf 6936696433977169445004) (lf 7047094343) (lf 15906480301) (lf 3383707))) (node (node (node (lf 9597689991) (lf 125356405981236) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 1531270608053633044) (lf 1720444884831944766)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 139103053717709) (lf 3522845)) (node (lf 118207768879239) (lf 17114325167) (lf 59930430971973) (lf 3490135)) (node (lf 999903581619536014) (lf 1794255) (lf 140203773452495) (lf 139647641436176))) (node (node (node (lf 1677860873) (lf 16644489270) (lf 1677860873) (lf 1677860873)) (lf 12684992653) (lf 1540282755446259734) (lf 17249067233)) (node (lf 29139004497941) (lf 1396149973036613654) (lf 12913288357932669026382) (lf 3211569)) (node (lf 119307280507029) (lf 1859779) (lf 13208364209916567371814) (lf 3457381)) (node (lf 1351717) (lf 15906480325) (lf 1007667) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 10846928735012479320070) (lf 8781650092566125265038) (lf 8389615675)) (node (node (lf 95118293082253) (lf 123159530176596) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 1117015867454570708) (lf 3547567)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 193520556818512) (lf 3440961)) (node (lf 981886983818403986) (lf 5839052807) (lf 2056427) (lf 3506547))) (node (node (node (lf 13221601413) (lf 15436415078) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 5704933395) (lf 141304224768221)) (node (node (lf 10035389090457605734408) (lf 125359358771296) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3691405331) (lf 123709890978005) (lf 3408153)) (node (lf 47832446984211) (lf 4228309039) (lf 8302034753247350751392) (lf 3342667)) (node (lf 10805797015) (lf 7047094281) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 11208351879) (lf 16644472884) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 119311307415701) (lf 141304358887647)) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 103915996881045) (lf 9298167940976811344076) (lf 3326245)) (node (lf 118209782145171) (lf 2621502) (lf 13134550210374361710628) (lf 3375457)) (node (lf 15100813469) (lf 1053962173398220994) (lf 16040960177) (lf 98966247473176))) (node (node (node (lf 92919001325703) (lf 14228676692) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 119311441649815) (lf 17249018081)) (node (lf 46732801155093) (lf 104465887019174) (lf 15101321435) (lf 3391797)) (node (lf 119307817394313) (lf 6778691653) (lf 127008828350631) (lf 3408231)) (node (lf 10773348923200854310916) (lf 1695823) (lf 1666398938913718322) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 1925155) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 5436448785) (lf 16980599003)) (node (node (lf 918828892453707908) (lf 15772319828) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318524493969) (lf 1117015867454554264) (lf 3244301)) (node (lf 117108525670533) (lf 103915996946589) (lf 193520556818512) (lf 3547567)) (node (lf 156132597514252) (lf 127008023109831) (lf 68726792233005) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 16912810108) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96768366002312) (lf 14698586323) (lf 1153060609606910172)) (node (node (lf 7674638256168252850316) (lf 16644833376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 121510733455517) (lf 3522841)) (node (lf 10256777044238822162438) (lf 69823216672815) (lf 9445746396616225063072) (lf 3424597)) (node (lf 14966841505) (lf 1477237857751449608) (lf 13503516619794991923246) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 990909030104334484) (lf 1153061709118423230)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 1826911) (lf 3326247)) (node (lf 118209782145159) (lf 1597507) (lf 129757741859012) (lf 3490145)) (node (lf 88521223381137) (lf 5436448781) (lf 140753462198480) (lf 116558433779736))) (node (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 999917878962077846) (lf 3195139)) (node (lf 46732801122309) (lf 855784546461073558) (lf 140202833862863) (lf 3522869)) (node (lf 972861642219094152) (lf 55531042021381) (lf 127008761233574) (lf 3539303)) (node (lf 99517145063557) (lf 6375989319) (lf 1859795) (lf 117658213859356)))) (node (node (node (node (lf 2483200005) (lf 12080971828) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 123709085573265) (lf 16846119099)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 11879686313) (lf 6107586587) (lf 3227925)) (node (lf 7822122132367603810436) (lf 851282596235411612) (lf 141302345490649) (lf 3457353)) (node (lf 103914386186389) (lf 963883583311200390) (lf 15906676941) (lf 3441021))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 8043744303020015894674) (lf 1153060608667254972)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 29140480991253) (lf 123709890928797) (lf 3326235)) (node (lf 10268893319) (lf 17114325179) (lf 15504023779) (lf 3359063)) (node (lf 855771900466610318) (lf 1679555) (lf 16040911023) (lf 123154966773776))) (node (node (node (lf 1140924423) (lf 125356540198966) (lf 1140924423) (lf 1140924423)) (lf 15906250925) (lf 52232641372183) (lf 17249067261)) (node (node (lf 29139004465171) (lf 17047683198) (lf 29139004465171) (lf 29139004465171)) (lf 34638307581975) (lf 69825498701911) (lf 3260715)) (node (lf 1261021641035644936) (lf 811075) (lf 129757741613220) (lf 3342691)) (node (lf 303139) (lf 14027432133) (lf 140753461969072) (lf 126454038577176))) (node (node (node (lf 15944059559941) (lf 1925315) (lf 15944059559941) (lf 15944059559941)) (lf 11879702695) (lf 119311441764505) (lf 3260675)) (node (lf 99516071190675) (lf 11585104751532957909018) (lf 14967070935) (lf 3473719)) (node (lf 1270064574820999186) (lf 125908377182341) (lf 197919140266084) (lf 3342701)) (node (lf 125906229502117) (lf 14966989007) (lf 17181909208) (lf 10469859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1182471c38d08c1 0x1d4a472c39309ba 0xb62473c6b10f26 0x23a608a81fd062e) (w 0xb62475c2b105e1 0x191a476c11503ee 0x10ac23148ef8c16 0x98413181a691e3)) (q (w 0x18942f2844291e7 0x23de2f2864691eb 0x119a47cc79d0ec5 0x23ee35686910e7e) (w 0x3bc16148fd82c2 0x1cfa480c2a711ff 0x241638c89038f4e 0x1ab4483c7a70df1))) (q (q (w 0xa9c0ae82e31213 0x1e743cd490b81de 0x1894487c751121b 0x164c489c5131223) (w 0x19d436481ee922b 0x29a48bc0030ce6 0x17e42ba4919851a 0x2476096815c9237)) (q (w 0xe1248fc5f30ca5 0x1144229859d0066 0x248621b86170c6e 0x118c491c9030d59) (w 0x191c2f382e2924b 0x1a343d58701124f 0x24a63a187470d12 0xb8a495c5ed08c5)))) (q (q (q (w 0x185431b492d854e 0x24c62158444925f 0x42499c14308e5 0x1e9249ac0ff021e) (w 0x24e63cc89378f4e 0x24ee09c813f0021 0x17b449ec0e70585 0xae415b818e927f)) (q (w 0x250e0e981789283 0x1b024a2c53b0ac9 0x25263a889478f3a 0x1cca4a5c11308a5) (w 0x1b0a4a6c73f0f4e 0x17ba4a7c6f10f26 0x1ccc3c5c6910f16 0x254e3ce870c92a3))) (q (q (w 0x1e5c39346c18d82 0x255e30a863a92ab 0x1e944acc7a70e9d 0x111a4aec51712b7) (w 0xd1c125495f929a 0x258e3c986f092c3 0x1c4c34687570a2d 0x1d124b3c34b12cb)) (q (w 0x1caa4b4c7730f12 0x25ae1dd86bb0f06 0xbd24b6c9070dd9 0x17a42a7496f868a) (w 0x25ce1a282f092e3 0x1d444bac79d0e69 0x14444ac873e92ef 0x1a1c3a8851892b3))))) (q (q (q (q (w 0x1e9432449798e6a 0x1a44376497b8d22 0x25fe3ac875692fb 0x254c37749818e26) (w 0x6021a5c34b1307 0x190a17ec4a105fa 0x1e4c39b44a18c16 0x66422486c3130b)) (q (w 0x1a3437a82c48893 0x13d423946c38e76 0x26262f28642930f 0x19124c5c1f90ab5) (w 0x185431c498d8c16 0x26461588972931f 0x7c40fc88bf0495 0x265619886469327))) (q (q (w 0x87402c49978c16 0x266e3d3870a9333 0xd4a4cec66112ad 0x1a9c099499f8e16) (w 0x1a9e483870a8267 0x6fa4d0c35305c2 0x7c412549a38396 0x269e0e58170934b)) (q (w 0xb124d4c1cb0381 0x44c40f49ab854e 0x167431f49ad904e 0x26c63538352935f) (w 0x1cb2362c68d0d89 0x8f41dd86e10e9a 0x162c2e1824a9367 0x26de10c82f2936b)))) (q (q (q (w 0x41c4dcc2b505a5 0x26f608380109377 0x1b8a4dfc1f105b1 0x114a371c23d0d0a) (w 0x23dc23049c1886a 0x271610c82f49387 0x24ca4e3c31b0c75 0x72c0b949338a0e)) (q (w 0x272e26584529393 0x1aaa4e6c2b105a5 0x96c12546ab8d0a 0x27463ce86ee939f) (w 0x18fa441c8830021 0x275626689d38b46 0x1cec4ebc7590de9 0x1b0e361844693b3))) (q (q (w 0x1e2439c49db854e 0x153c22389dd8ece 0x27860c180d493bf 0x279608289e38572) (w 0xbd24f3c31b05a5 0xcf412549e98426 0x27ae4cd87a4867b 0x1cea4f6c9790895)) (q (w 0x197430049ef8eb2 0x27ce27a847693e3 0x191a4fac7a70ed9 0x17ec17949f78c22) (w 0x27ee30b84ac93f3 0x111a4fec4c10a59 0x1b8411e49ff8bda 0x280625e899c8dc3)))))) (q (q (q (q (q (w 0x280e0e984fb0a69 0x271a502c21d046d 0xa7c2f04a07898a 0x23dc2314a098b4a) (w 0x50c439893a9417 0x279e15889e69277 0x21ac0a2813b0021 0x1a9c1a74a0d9116)) (q (w 0x1a4437c82e4941f 0x258e4b1879e9423 0x284e07386290586 0x18a250ac7930f3d) (w 0x46c4de496392c6 0x182c33188ac937b 0x86c4144a178c52 0x286e2d785da9433))) (q (q (w 0x18a417089070f31 0xb8250ec60b0662 0x1c2c1a74a1f8662 0xcc450782e09443) (w 0x254e4a9879a9447 0x35c0bb4a25869e 0x28a6084817a944f 0x142a515c6631139)) (q (w 0x6fc20184ab8956 0x187c2fe450b838e 0x28be2f682c2945b 0x1a343d587471385) (w 0xb8437e87010d12 0x1d0a4e1c33109be 0x11843d58a318f26 0x270c2f385ed132a)))) (q (q (q (w 0x1e4c38e49c389be 0xedc519c7530e3b 0x194a51bc517146b 0x1e4c37e4a398c2a) (w 0x191c17086fd8f56 0x28f63c8867a9477 0x92a51fc0030dba 0x270c3e84a418632)) (q (w 0xc4c5204a438436 0xc51e87289483 0xc243104a3d8776 0x291615c85fd05e2) (w 0x17f406a830d0c41 0x290c3e64a47856a 0x181423e87d90412 0x1e6c3144a43870e))) (q (q (w 0x243c3144a498d0e 0xb52526c5191497 0xa9c16049a5934a 0x29462f1854c949f) (w 0x1fa2529c2b105a9 0x18045218a558cc6 0x295e26f84609487 0x296639a879d0e35)) (q (w 0x116c52dc4910c09 0x297e521850d14bb 0x12b2530c0730471 0x92a531c1870972) (w 0xa9c1704a658566 0xc5418e824a94cf 0x29ae4ad864694d3 0x71c0e083070691))))) (q (q (q (q (w 0x1a0e342868294db 0x1f72342c2b501a9 0x262e1b4836f1316 0x7e42ac85d50471) (w 0x198c50e87e894df 0x29ce3e78a71854e 0x187c52380d713d9 0x17f43f181f10496)) (q (w 0xc141684a75856a 0xa7c12582b30bfa 0x29d40084a778472 0x11a42378a7703ee) (w 0x198c53887cf0c0a 0x1f8c02b820906c6 0x29c63e887d70fce 0x1e6c22185e50c51))) (q (q (w 0x1c6c53ac6870e6a 0xe1c538805b0766 0x29ca538c7d70fce 0x1f9c1048a711316) (w 0xb824c5c7d10fae 0x152a538c4430bda 0x1cd43b184430bd2 0x9d41a847638d0e)) (q (w 0x1c9c33c87810b6e 0x23bc32284db0776 0x1a4434387a50e1a 0x164431287990f36) (w 0x1fa42ed83310c16 0x106c3d886630546 0x262c20884150826 0x158410d82170fa2)))) (q (q (q (w 0x1f4c3f0856f0ae2 0x19e652187e70fb2 0xb4c19d82610495 0x262e15888eb05aa) (w 0x1f32521c46f0c09 0x19e652f86690cf2 0x1d1a52fc9030f31 0x29e63808a738eb2)) (q (w 0x444dcc1031371 0xadc1254a7b91da 0x29fe08a89e694fb 0x1a44540c74f0a25) (w 0x2a162308a838e7e 0xcc45334a878856 0x2a2e07a84449513 0x18a233cc6790c01))) (q (q (w 0x243c28c4a8d8c16 0x2a464c0834e951f 0x25dc2894a938a26 0x2a5e1b1839e952b) (w 0x18a254cc42b08c1 0x260c1a74a9b944a 0xf3a54ec2c31307 0x177c2ec83fd0b4e)) (q (w 0x292c2894a9f86c6 0x177c12f85d69497 0x2a8e0e680b89543 0x2a962eb8aa10b5d) (w 0x189a553c61d0495 0xa9c50e495392a6 0x2aae53c82e49553 0x137c09682a708ce))))))) (q (q (q (q (q (q (w 0x1c863ac8720955b 0x58235bc68f0d6d 0xdbc2254aaf8246 0x2ace1b784429563) (w 0x1e7a3f7c0e90fdd 0x18942258ab5930a 0x15642ad859106d2 0x18a42f28444956f)) (q (w 0x1a343cf873b1573 0x1bc637886f50d12 0x19ee33e867b0005 0x19f634487370889) (w 0x18a4161879f0bda 0x1abc0b1473b8de2 0x11144a68a569577 0x6140e14abd8856))) (q (q (w 0x33c06981c8957f 0x29c2560c6210bfa 0x1a4434486f90e6e 0xe0a538c7990f3e) (w 0x15642ed803507be 0x28b621d8a2c9587 0x16842cf824b079e 0xdbc4234ac58b12)) (q (w 0x2b26077873a958f 0x1b8c3c34acb903e 0x2b3e5118820959b 0x1044568c5910bb5) (w 0x2b5628c862515a7 0x1a1c34487510f3e 0x2b3a56bc7350e6e 0x2b52567c4430bda)))) (q (q (q (w 0x19da56cc74f0f32 0x16dc00187810f2e 0x78c09484e10b06 0xb8417389950c8a) (w 0x2b761b7885e95b7 0x2b7e1a98a490e19 0x2b64570c28f06a5 0x182c56f4ae38e16)) (q (w 0x1e6c3ab8ad495bf 0x1c3438986870d1a 0x20ec10d881e8d1b 0xa3c346834e95ab) (w 0xbc2346c60b15be 0x2082572c21f14fa 0x11bc572883b03f2 0x1684302855b0b12))) (q (q (w 0x2b9e1b4856f0aae 0x2b1c56e8a4311d5 0x1a34194833115ce 0x1a3630585711592) (w 0x87c57282eb1589 0x20ea175c5890b42 0x92c22582b301de 0x17542d08ac515ae)) (q (w 0x8a45614a4390ca 0x85c52185570ab2 0x2b0c2ab4a438882 0xd8c52188209587) (w 0xe5c305856f0ae2 0x9fc11482229487 0x18942c885591586 0xd8c521833114e2))))) (q (q (q (q (w 0x15bc2b880570412 0x2912521c4410c16 0x441c183c10786 0xbac2ab8559006a) (w 0x181423784691486 0xe5c2b7805706c6 0x1a3432086230882 0x176c2088a4c85d7)) (q (w 0x163c184824a9487 0x81415885fd11d6 0x291606b844a840b 0xb42102c25b0409) (w 0x106c3da425b8562 0x1a243cf86289587 0x2b9e2258ac58e6e 0x96c57380ef103d))) (q (q (w 0xc242fe4ae784ba 0x87c1258ae5056e 0x290c1028ae71066 0x15bc2b8846f08d2) (w 0x1c0a102c21f0436 0x182c56547038d1e 0xa3c38683529597 0x110c39a8ad70d0e)) (q (w 0x1a4437c82e10bda 0x86c41d833115c6 0x1a342b882091596 0x29da565c60b1592) (w 0x4253bc229045a 0xb4c4768ae7856a 0x219453b8a4295d3 0xcc453886289487)))) (q (q (q (w 0x182c10482171486 0x9fc56b8ace9487 0x11a41028a430446 0x15c1048acb0c0a) (w 0x1a34305856f0ae2 0x85c125420585d6 0x208418b831108d3 0x1fc42a881e705b2)) (q (w 0x87c4c54a4390be 0x2b54302846f1486 0x3a437c8765143e 0x1a242f485ed01ae) (w 0x1e7c221844b0d22 0x17543128ad715b2 0x2b2410285890b22 0x15c4104868d05d6))) (q (q (w 0x81630586010cf2 0x1bda175c0ef1355 0x28fc11e468d8d1e 0x1bde2c886248d1f) (w 0x156c01483e70705 0x28fe0fc8a6f0ab2 0x20e2521ca330a31 0xd8c51f8a718cc6)) (q (w 0x2b2e37882c294ef 0x2b240778acf8bce 0x214a56ac81f1593 0x29dc5648ad98cc6) (w 0x110433c856f040a 0x2b2433c4a778c02 0x1b7636e823c95d7 0x1892576cab50889)))))) (q (q (q (q (q (w 0x1ccc3cc84450bca 0x16442f1854a95df 0x20e415185db15ae 0x1abc3b38163075e) (w 0x106c343868b0f8e 0x27b439a87390822 0x198c462836f0896 0x1ca41dd468b8ae2)) (q (w 0x19e4102868a8e53 0x92a345ca770c02 0x2ba453bc3170622 0xb4c0fb8ae695af) (w 0x198c46d4ae785b2 0x29dc331880495d3 0xc144d24af195d2 0x2b9a4d2c58f0bea))) (q (q (w 0x15c1b1821715e2 0x2bce20d87c695e3 0x2bd628c8a330761 0x3a406b8af114e1) (w 0x2bac345820515b2 0x2382102c6790c02 0x12b2345c6630cd2 0x186c2808aeb830e)) (q (w 0x2bde345860095e3 0x1aba57cc6630c01 0x1c6a57dc6ef0f3a 0xc41694afd91f2) (w 0x1ee013807a95ff 0x1802580c26105a5 0x26c450f4b038cd2 0x1e2438f49b18662)))) (q (q (q (w 0x1fba359c6b30e3f 0x34415d47ef81de 0x287c2f3899481a3 0xc3a15dc6f90f4a) (w 0x19c3d94b05830a 0x2c264738518960f 0x16ac2ac4b0b82c6 0x2c3e1b48446961b)) (q (w 0x291a588c5e70c8d 0x4421e818b018e 0xa0c56d81c90026 0x179c320826f050a) (w 0xb9c0918a1f055e 0x1aba523c3310412 0x58c2238b1392ea 0x110a58ac0ed00ca))) (q (q (w 0x1c3458bc6870e6a 0x2c5456d827506a6 0x88c51f88c306de 0xabc4288645148e) (w 0x299c26b85e70bda 0x1be43d282bb143e 0x235c22082090ac2 0xaee4348331110a)) (q (w 0x19ce33a86730005 0xd8c15d86911441 0x21a4198856f00ae 0x20da15dc60115ee) (w 0x81458182bb0436 0x33c2fe42058cf2 0x19d648186ec8577 0x4b448e892308c9))))) (q (q (q (q (w 0x2aac23249238856 0x2aae09682a7148f 0x119a543c4df150d 0x163c5534adb8246) (w 0x1114589815c954f 0x2c562868a5a95ef 0x241c5714b198882 0x2b8e4568331143e)) (q (w 0x88a102c2051631 0x1e6c50b4ad795ae 0x1a4439f8464942f 0x20e258cc4450e66) (w 0x1e4c3584b1b8436 0x57458ec70f0d63 0x137c5418a56963f 0x112c1d685189643))) (q (q (w 0x185432a4b2382c6 0x2c9e2158a56964b 0x9f42db832d1599 0x58a566c6430c8e) (w 0x266c39f4b2980ca 0xff41cf499b86aa 0x42595c3630bbe 0x17ec15a84570052)) (q (w 0x7c412e82d50472 0x42596c9bd15ce 0xb542fe81f70872 0x134c5968a65137a) (w 0xef41e383c915ae 0x18144d2847d073e 0x15bc10d821715ce 0x29961b18057137a)))) (q (q (q (w 0x196c2148b211071 0x92c18283010bfa 0xac452982d304c2 0x15c402b83870446) (w 0x265256bc8330ade 0x1a263a186890f56 0x5840338aa30f65 0x1cfc3a1c6910d5a)) (q (w 0x1d0c37c4aa3825a 0x2a8c23285ed05ca 0xe1c16a807b064a 0x20840968363137a) (w 0x137c344846680f7 0x17d432d88390c16 0x101c41b838700f6 0xd8c1cf840307fa))) (q (q (w 0x1ee4148821025a 0x137c344ca8308cd 0x17d432d88390e87 0x2084096807b05a6) (w 0x914141827f043e 0xe7c2018ad7047e 0xe1c302847d1052 0x26f433c85710412)) (q (w 0x1434532836300ae 0x17b4172407b9606 0xdfc2ad49bd88ca 0x2a0e2f6846494cb) (w 0x1be637c873f1379 0xad400882011435 0x5824dec2d305b2 0x2a6a50dc355163a)))))))) (q (q (q (q (q (q (q (w 0x28ac551c60b0662 0x1804413821b10b2 0x2c0c102807b1136 0x85c53b8a7a80f7) (w 0x1a1c3cd862494f7 0x2cb61a2865a95af 0x2b4a597c0eb02c5 0x145c569c627051e)) (q (w 0x1c2c3a7879906aa 0x198c554889c9663 0x2cd65078a669667 0x209c10d8b3310b1) (w 0x82444d88410c02 0x81603d8b03040a 0x814599c47d0c09 0x22ac5568868966f))) (q (q (w 0x2ce602b8a96955b 0x2c0c59b8aa91559 0x2cee1c382090cf2 0x61431080d10bf9) (w 0xf1c20384030392 0xca450987f11672 0x23bc21485ed0246 0x1cfc3d28a5708ce)) (q (w 0x216c26f8b310d22 0x2ab43058b3b10ca 0x8241c38641166e 0x2c0c33c856f0ae2) (w 0x179c3144aad80f6 0x1bbc3cd8b318586 0x1bbe3a886878d0e 0x2cde556866310d5)))) (q (q (q (w 0x2ce61b18b33073d 0xa3c5684b3b80ae 0x1c2c3cc83550c4e 0x4b42f286f90d22) (w 0xe5c33188ad1556 0x8241c38b3b07fa 0x2cdc55682050ae2 0x275c16146798cf2)) (q (w 0x1a2a348c15d0d6a 0x119a33ccaad0cf2 0x1acc0b046f992b2 0x275e15080b68d67) (w 0x20da556c37f08b1 0x19e4568c21b1606 0x188412085ae966f 0x2cee2c786630bb6))) (q (q (w 0x2cf641484df1071 0xe5c3a885130cc6 0x18a43058a70967f 0x2cdc59f879d0f36) (w 0x10e415c85fc8f37 0x2cde3058a4a94e3 0x4144f04b3f89be 0x279621c89e49683)) (q (w 0x1e6e03d879b103d 0x2b625a1c33f0cb5 0x19e4421883b1386 0xe1c104879b0436) (w 0x2ce4300839700f6 0x2cc203dc057040a 0x1812102c7a10dea 0x1e6e03d86798916))))) (q (q (q (q (w 0x1c62069c0d3087d 0x12143024b318f4e 0x2e25a2c07b1673 0x61c0d54b4780ee) (w 0x270c59c88aa9693 0x1a2c43483870412 0x270e5688b0300f6 0x1802568c403038d)) (q (w 0x72c0ba49c39386 0x2b2e07a8aca9697 0x20a24c1c9830581 0x86c3028b4d890a) (w 0x34c2fe4b4f80f6 0x70418380d10c42 0x2b8a069c3630a16 0x824242885b054e))) (q (q (w 0x18a2285c60b0c0a 0x1cfc3d38ae38f32 0x142a5a8c60b164e 0x15c41c38b51169e) (w 0x270a285c9c300f6 0x2d3e4e1860b1496 0x22325a8c43508e5 0x137c3cd8b539672)) (q (w 0x142e03d850b169e 0x48c40281cb01a5 0xe1c1048a471596 0x10ac46d82bd0c46) (w 0x21ac153889d115a 0x100c2038b1b0a1a 0x1814242839f078e 0x15c1b1850b0cf2)))) (q (q (q (w 0x34e4e1807b0ade 0x13a41dd89550e95 0x142e181832089d3 0x7023cdc61d1685) (w 0x1c4c1aa49558306 0x1d5e28c87570eb2 0xba61748a7908c9 0x2b62069c66301a5)) (q (w 0x19e44208387150e 0x34c5a2884300f6 0x29e6130832481a7 0x22344e18b3f1455) (w 0x2b6603d8679168a 0x88c0fe827f1379 0xb4c15a82b10022 0x20a24decae705b2))) (q (q (w 0x1e4c39b84430856 0x18b42ad879f06d2 0xb2c2ed85910b5e 0x80459d47378c46) (w 0x188c008843f0bfa 0x2b9e49a82d50cf2 0x1cdc57386631581 0x91413f8283042e)) (q (w 0x101c1e3856f047e 0x100c1fe89bd15b2 0x2d141cf83c9077a 0x188c069807b126a) (w 0x270c1b180570ae2 0x2b061518b468e6f 0x2b0411181411315 0x146420d87bd03a2)))))) (q (q (q (q (q (w 0x285e50b879d0ea2 0x17f457280cf087d 0x98412583050602 0x15bc1b182b114a6) (w 0x29b40e887c695cb 0x119428c81230836 0x1cd43ce87410ea2 0x2a1c462836f0886)) (q (w 0x28fc3318a170856 0x2b6439b8ae50446 0x100c1fe8407137a 0xe7c1e483bd078e) (w 0x2d1433c80d3126a 0x15bc02b8363070e 0x270c311807b0ae2 0xc8c120832680f7))) (q (q (w 0x1ee03d860081a7 0x22b444e842b1555 0x21ac3028481090e 0xe1c10488390436) (w 0x1562111c07b1176 0x1234302432387ce 0x22ec11187e9064f 0xff4297422380f6)) (q (w 0x20140748922873f 0x20e410d8a7b10d6 0x120424388ad113a 0x214c19387e90c0a) (w 0x15c1b183870446 0x88e03d88bb11b6 0x18b4297cab50885 0x156239ac36f0adf)))) (q (q (q (w 0x2c7c1aa47378b22 0x24d621a84549247 0x88e30086630445 0xbc23d3c7a70ec1) (w 0x2b1449849bd8282 0xf8c2ec49c381ea 0xe5c2484a178bbe 0x15942f1864a947f)) (q (w 0x11942f485648c97 0x2aae07487f094f7 0x180a56cc0e91261 0x12043014ae5890e) (w 0x2c6e04e80b895cf 0x180258fc7930f55 0x14fc2bb4b3b8cde 0x296652c83b89687))) (q (q (w 0x189c50aca150ec9 0x96c1808324968b 0x96a5a3c031022a 0x220a57fc2b115fe) (w 0x148423a4b4f829e 0x2534222452188f2 0x195a5abc8f116ab 0x2bb43144b5989f6)) (q (w 0x11925adc60b15db 0x3a45ad4b5d92d2 0x15402b82f296bf 0x16cc2da89b296c3) (w 0x241648283b496c7 0x159a5b2c53f0ae9 0x12c0bc4b678412 0x10ac1c68b1896d3))))) (q (q (q (q (w 0x1d643ba85689633 0x119417487470bd6 0x1d963c987648e8f 0x1e924eec9dd0a95) (w 0x164431c47a592fa 0x2c7e58f877092fb 0x14d23b9c7890ee5 0x13c429a4b6b89ea)) (q (w 0x130c29b4b6d883a 0x2dc64a6844296df 0x1d9a5b9c3870af5 0x940ba47678f12) (w 0x19bc3034b7582f2 0xb4c1808a7896ef 0x42c16c4a7985aa 0x17d44be855296f3))) (q (q (w 0x154e16c82d303ce 0x6aa4bec47b16a1 0x167431c4b7b830a 0x153c3d3873e96fb) (w 0x14ec1c6836f08ca 0x1e9e14089ce8e7f 0x11524e7c0d70889 0x17c432a4b7f8226)) (q (w 0x2e0e2fc82d09703 0x2dfa5c2c5f905a9 0x1a0c0014b7f886a 0xb601680ba8d07) (w 0x2e25c3c09d038d 0xd0c19e4b898136 0x2e2e1228324867b 0xbba5c6c20105a9)))) (q (q (q (w 0xa0c1794b8f850e 0x92c5c8c2b111d6 0x14ec2b34b938c32 0x2c0658082d4972b) (w 0x71a38ac7170e29 0xa161a082f5050a 0x2ea5cbc33d11d5 0x14ec2b44b99884e)) (q (w 0x2e444c54b9b871a 0x2e761c683b49317 0x17f25afc42b16bd 0x10ac3a34b9f8196) (w 0x2cc41da4ba1871a 0x2e6c1b7876d8eda 0x2c002811e9663 0x2e9602982ee9747))) (q (q (w 0x114a3b8c7930ee1 0x14fc2b94793897a 0x2d5e2158b56974f 0x11525d4c5b10af5) (w 0x170c5534bab8052 0x25ca5d6c6590cae 0x2ec61588baf8282 0x16ec3cd89611759)) (q (w 0x92c19f865692c3 0xdbc4614bb3954e 0x24662068918976b 0x172a310c58f0c41) (w 0xd8c1ce45cb8b16 0xe861b183a0873b 0xe022a0c3670a81 0xd9421f438186c2))))))) (q (q (q (q (q (q (w 0xe0e1b08382887f 0x16ba1c2c3610709 0xc2c06845af8b12 0xc2e23f8b7e81a3) (w 0x16622cdc5810b35 0x78410745998b02 0x8460f08210841f 0x16e20f6c1df03d9)) (q (w 0x160c2db45b98b06 0x14f62c2853c8b6f 0x2e6a0f7c1df03dd 0x19ac5724b7f8afa) (w 0x2a7e1218a9e95cb 0x2d8a490c3cb1241 0x77c48b4b638b06 0x1a063408002922f))) (q (q (w 0xa33bc6770005 0x1b6411e40038cfe 0x1b6636d823c8cff 0xbfa11ec6df0479) (w 0x1c941dd42ff8e0a 0x1b7e39383ba8db7 0xeea382c72b0775 0x1cbc1dd47258e5a)) (q (w 0xf7639883dc8777 0x14f2393c75d0a79 0x1e342f7453d8ebe 0x17be3c785ee8e57) (w 0xf7217fc79d05fd 0x1e7439543dd8f3a 0x1a6e3c4869a8e57 0x1b1a35ac7590d69)))) (q (q (q (w 0x1e5435246c78e2e 0x19fe3ca867e8d4b 0x19da36dc7950db5 0x1e5c36c46778f2e) (w 0x1b7e3cb86de8db3 0x1b2a34fc7910d3d 0x1e4436946cb8f22 0x1c5e3c887268da7)) (q (w 0x8f2001c7830005 0x1e0c382423d8f06 0x1a8e3a686a28e0b 0x1a0235ec74d0d79) (w 0x1d3439246818e9a 0x1b3e38486ce8e4b 0x1b5a35fc7090d7d 0x1c2437546d78e12))) (q (q (w 0x1c2643f80108dd7 0x421e2c3c50021 0xd84008436586ca 0x1c9e406801086c3) (w 0x42396c87d0021 0xd8c008435786ae 0xd9e1b3801086c7 0x421dfc3bf0021)) (q (w 0x209400843cb8796 0x1cc643c80108e5f 0x423a6c86f0021 0x222c0084759910e) (w 0x1d7e43980108ebb 0x423c1c8570021 0x1f54008478990f6 0x1e3e43b80108f1b))))) (q (q (q (q (w 0x423c8c83f0021 0x1fcc00847958f72 0x3e00783ce8023 0xf3a004c009079d) (w 0x79429e400d801a 0x14f60f28716879f 0x1cfa38bc3c11241 0xaa4347473f8afa)) (q (w 0x3c441468f8556 0x1e5e4698009001a 0x1e760a2813b1105 0xb8a3dcc21b0aed) (w 0x1fce3d787d58e06 0x178430c829f063d 0xc7e2ce863f0c6e 0xc92406ca7905dd))) (q (q (w 0x20962ac82b30b42 0x7e45c282d905aa 0x167c21185d6907f 0x2c0419282d290af) (w 0x21ce2fa861d10df 0x7e443bc2b505a9 0x21ee19e82f090f3 0x21f608081110e5d)) (q (w 0x176243fc38d1091 0xe3c33d48878b76 0x222e23184670866 0xdb4041841707b9) (w 0xdbc46243dd8b26 0x24860fb82d4882f 0x8641b24b9b8562 0x10742964bb793f2)))) (q (q (q (w 0x11225ddc4f71773 0x23c203fc37700fe 0x86c2ba4bbd9252 0xb425dfc53f0b76) (w 0x10b451e4bc18062 0x3a42254a3d885e 0x2f1607489ec9787 0x58c5e3cb130895)) (q (w 0xee25e5c0e91793 0x79c2a74a439486 0x2f3e26b8478979b 0x27444ba89ff0585) (w 0x1cee567873a93ff 0x23aa567c6150cad 0x49433d4bd182aa 0x27de26d89f697a7))) (q (q (w 0x5fa5eac1030e99 0x17d431e417f8182 0x2f661598b0497af 0x185c27f843b14c5) (w 0x10f40a680d494c7 0x2f6e0818183056a 0x2f7609b80030d51 0x27dc5efc95b0a25)) (q (w 0xabc1714be189b6 0x144a5f2c12517c7 0x23dc2224be789b6 0x1d443a78975126e) (w 0x13f43cb4be98a26 0x2fb62f682e297d7 0x18ea350c0030d41 0x46c2294bef87d6)))))) (q (q (q (q (q (w 0x141427f879697e3 0x2fd606c868097e7 0x1d725fbc0890175 0x2fe646d8009001a) (w 0x249a5e9c12917a5 0xbc1c24927926e 0x4640d6845707d2 0x2ff62c3862497f7)) (q (w 0x220a5ffc60f0c51 0x2d3a600c14d02a6 0x9d43224b4f82ae 0xd642214c0384e6) (w 0x35c0b14c0586ba 0x1b6c3bd859a980f 0x197c51c459b8b02 0x302e1a28ace9813))) (q (q (w 0x2b3a606c6ab0775 0xa1c5204c0f8cbe 0x9c41734c118b16 0x16045fe4c1384e6) (w 0x30562ca862c97fb 0x15a207dc6a101f5 0x9c45ca46a18086 0xdd451e4c1784ea)) (q (w 0x306660284450896 0x306e1fb83fb0ac9 0x195a350c0410d41 0x307630a83450a0e) (w 0x177a60fc50711c1 0x14ec2a54c218b76 0xb5c2fa863a9847 0x161c2c18642984b)))) (q (q (q (w 0xcb43098646984f 0x1a8629d86a09853 0x18da615c43508ad 0xfd43214c2d8b22) (w 0x189a617c4e10a2e 0xcb41a74c318b2a 0x30d601a83609867 0xee261bc53b0f15)) (q (w 0x29446184c398836 0x30c2224a518b2a 0x3439840c381ba 0x18b261dc009001e) (w 0x16ec32d4c3d84a6 0x31061b48c2a987f 0x115a621c11b0eb1 0x191a622c4350232))) (q (q (w 0x55417b4c478652 0x16042c2854a9893 0x11541f284d28b0b 0x31362d2898e9897) (w 0x108405b4c4f8632 0xe5c2074c51813e 0x141404f84210b7a 0x314e32f8956881f)) (q (w 0x3156392877d0b31 0x15d262bc7870b6d 0x313a62cc5bf043e 0x343af4c5b8cbe) (w 0x3176453800f0012 0x28ce28b8a330771 0x196a19cc7070671 0x2d3c23947078be2))))) (q (q (q (q (w 0x28d651a851898bf 0xda435b8c071855 0x301e28b8a330eb6 0x110a614cc291365) (w 0x1c3c1a74c61885a 0x2c740b14c638d62 0x133425c8796963b 0x319e30c863c98cb)) (q (w 0xed2493c907124d 0x24dc3234c6986e6 0x31b630b879698d7 0x92a637c76f0ad1) (w 0x18642bb8573050e 0x18fc31d85a50be2 0x31ce4ea879698e3 0x114c22a83e50709))) (q (q (w 0x31de003810718eb 0x18e2512ca251519 0x2f7c4774c798c32 0x31f61f9851298f7) (w 0x2b3c51c828b1765 0x16fc2bc4c4f989e 0x3206302846f18ff 0x92c52085a50c71)) (q (w 0x32160068c349907 0xf94643c0090709 0x15d2644c45308aa 0x198c2dd86530be2) (w 0x194c2f885729917 0x322c2dd807b191b 0x1c0c3bb4c8b8cc6 0x32461a38bac991f)))) (q (q (q (w 0x1c924a9c953069d 0xb9a649c4e109b6 0x1ca2484c1611212 0x2fa264ac4e109b6) (w 0x3c5fc4c9781d2 0x141c44e4bf991b6 0x10d423e84529933 0x26064c085129937)) (q (w 0x3276334831b13a9 0x196a64fc15512e5 0x106c5194ca1880a 0x58c47385169947) (w 0x11e42fb8576994b 0x46408d8010994f 0x1c2c48382e29953 0x32a60838ca89957))) (q (q (w 0x1502493c331124d 0x249c4cf45418b1a 0x25dc222499f8662 0xb4a657c513195b) (w 0x10f41b24bc19782 0x144c4ad86429963 0x327e1588c9e9967 0x24ba65ac5c11549)) (q (w 0x195265bc5a3098e 0xb4a65cc5c3068e 0x2c265dc11914ee 0x198c2ff4cbd8136) (w 0x30e60338c388bff 0x152a60bcc1706a5 0x92a65fc36d0b26 0x176c3cd829f0532))))))))) (q (q (q (q (q (q (q (q (w 0x330e1f383849983 0x3302662cc1b0a2d 0xdd447a4cc18b76 0x23d648689750b26) (w 0xb8263ecc7d0a31 0xb92663c32f0416 0x1a045e98cc9841a 0x1592665c6e10dba)) (q (w 0x3314666c3f507e2 0xeb61d68162998b 0x2da3c0c7810b71 0xd52667c0b90046) (w 0x84c1774cd18526 0x335627e847099a7 0x112a66bc25703d9 0x159a66cc37701da))) (q (q (w 0x18242f1865b0b62 0x88c2ba4cdb8c52 0x145a111c6410ae6 0x8c04b4cdd8836) (w 0xb4a04bc0b70172 0xa240534cdf8216 0x13bc670c1c30382 0x19ac3014ce3878e)) (q (w 0x339e332860299cb 0x18da674c48d19c9 0xff454b4ceb8b3a 0x120c0a1898699db) (w 0x33c62468ce699df 0x118a5d4cba90c91 0x1452679c74f1206 0x17942314515921e)))) (q (q (q (w 0x33ce6798512921f 0x29263058a490f51 0x17945254cf591de 0x1d444ba8a8b19ef) (w 0x1c40bd4cf98a26 0x33f648188f099f7 0x11d267fc6690c05 0xe82680c14913f2)) (q (w 0x10f423a84730806 0x5d4024817a9a07 0x292c2f28cf29a0b 0x34265c2855a9a0f) (w 0x196a547ca8f0c59 0x23c05d4d0b9232 0x343e4ba8a8a9a1b 0x238a685c5f51a15))) (q (q (w 0x15625b8c36f16e2 0x15d2688c5a103fe 0x156203dc57300f6 0xe345434d138a7e) (w 0x345e1d585689a2b 0x3466084807102e1 0x2e3a68dc53f0aad 0x10d423a4b8f8516)) (q (w 0x347e081872e9a3b 0x348608d81070e5d 0x23aa5a1c2211685 0x2f0a5d2c2b1174a) (w 0x29ac2894d2386de 0x349e29f807a9a4b 0x15a2694c2570b35 0x2e3c5534d2b92d2))))) (q (q (q (q (w 0x34b619e86590cae 0x15f4697c36f13bd 0x5f40ca4d318a76 0x240c4fa8a7a9a67) (w 0x34d667e86ac94f7 0x191269bc4bd0c7d 0x45468f4d39963e 0x6cc0de81a89a3f)) (q (w 0x13642188cf28367 0x34ee61e8354837b 0xb8269ec4990889 0x119269fc1e103c6) (w 0x14fc2fe4d41825a 0x351615382c29a87 0x351e228803308a5 0x3a46a4cbc702b9))) (q (q (w 0x28a603a8a289a97 0xb6416982b51869 0xcc44944d4d88ae 0x198c4444d4f89be) (w 0x14be2978a8c9aa3 0xb0a6a9c4df0a25 0x170c32c4d5593b2 0x196414681c69aaf)) (q (w 0x252e244894a851b 0x19b46acc4270a65 0x357634a80869ab7 0xb62052c0a5038d) (w 0x16ec3294d5f83f2 0x10d423f89329ac3 0xe7e278839e9267 0x358e2e084f70cb1)))) (q (q (q (w 0xb0a501c6671405 0x13e40524d6581ea 0x17042848658814b 0x35a6265863c9acf) (w 0x1d226b5c6cb03dd 0x240c59347d58faa 0x121422188710e66 0x35b61ac835d06b6)) (q (w 0x1daa6b7c6151971 0x100c23a4d718d1a 0x11f42394d7388e6 0xb0c4a781949aeb) (w 0x74403b8170929f 0x35e632e8ace9aef 0x35ee22983e508a9 0xd3a625cc4b08a5))) (q (q (w 0x198c48f4d7d9956 0xc341838656923f 0x35fe3328600861b 0x11ca6c0c1d50a69) (w 0x11da6c1c47100aa 0x361e0a98d858732 0x362621a847d1b05 0x2dda6c5c15308f1)) (q (w 0x16742ac4d8d8902 0x364602984749b1f 0x22126c9c1cf0a61 0x29cc3d68669132e) (w 0xd741ad84df14ae 0x13e42964d519aa2 0x16742d183849b2b 0x366603381609b2f)))))) (q (q (q (q (q (w 0x5c26cdc4df132d 0x10f406a4d9d827e 0x367e09e80ff056a 0x114a6d0c4f30a59) (w 0x167463c4da38872 0x369614085dc98f3 0x156a6c2c1471b09 0x13ac4fd4da78a7e)) (q (w 0x35566aa844693f7 0xf8c22885f30c6d 0xcc417143e387be 0x4b46d5c2a71b53) (w 0x360627d8d809b5b 0x22026d7c43b1b05 0x27441604db19676 0x25743244db383ce))) (q (q (w 0x21d46a8860092bb 0x2ea6a8c8551b62 0x2df26d8c4250122 0x21c26dac6150636) (w 0xd3a6a8cd511666 0x198c4448db78662 0x1cf438a88550c02 0x21566a8886d180a)) (q (w 0x30162f084010bb1 0x313a6a8c65f1add 0x79c2af4c4f8cbe 0x36e62e285d89adf) (w 0x11c26ddc5c10bbd 0x11fc4e04dbd8742 0x215444049c18226 0x10ec27f847290ab)))) (q (q (q (w 0x370621d84729b7f 0x18da6e1c71506a9 0x371630a859d0cbe 0x222215fc2bf0e55) (w 0x21b43028d6d15f2 0x21d26b6c8810cf2 0x35b64408d6d064e 0xbca6e3c4bd08a1)) (q (w 0x44c16a4dc98436 0x37360e981749b97 0x373e014803302ed 0x3406025804d1a01) (w 0xb526e8c2a50585 0x294a6e9c1f901fe 0x113c2ad4dd583f2 0xef420e8cb49baf))) (q (q (w 0x24ac1724cb58cce 0x24007874c9bb3 0x2f626edc897001a 0x2a9c53b8bd9867e) (w 0x3776150829b0496 0x11dc239839b1961 0xe6c04d89989963 0x7e415982d09333)) (q (w 0x16fc14c85d89bbf 0x8da6f0c63f14d2 0x15e26f1c2170532 0xcdc4d94de58b76) (w 0x182c4894de7866a 0x80e01a82029227 0x83a6f4c55704c2 0x83e2b2856904f2))))) (q (q (q (q (w 0x32ca6f5c53f0f71 0x29a46334cb38c16 0x3dc3414c678496 0x3c3c64ded81c6) (w 0x37be3f18009001a 0x37c621c81070d09 0x27ee258843b13f5 0x2c926f9c307031d)) (q (w 0x24ac1714df5867a 0x37de4818907025a 0x9a46fcc3010495 0xbd26fdc63b0c6e) (w 0x941174dfd8282 0x1a3c1614dff8062 0x335621d8cd48d1f 0x7024e4c13f1391))) (q (q (w 0x123c0ba4df39be6 0x7cc14e82329c03 0x120c23b4e0380e6 0x35ac36e4e058292) (w 0xb0412b862c9ad7 0x282a703c90d13a2 0xb02704c33109be 0x23c20efc1df03c6)) (q (w 0x10ac26f85ef14e6 0x262a2f7c1e503c6 0x10ac39f4e0b902e 0x2dfc4b484668e7f) (w 0x1d3c6a94e0d871a 0x35c0918e0a9c1f 0x206a705c16302c2 0x1c9a708cb03167e)))) (q (q (q (w 0x290457f82d3018a 0x23ac5d282ef0426 0x2e32709c2b1102e 0x5443934e15821e) (w 0x2bfc15882d3018a 0x385e40b83411482 0x15045cfc309173d 0x86410d824b0e4e)) (q (w 0x3866158881703e2 0x2bfc70b82f3100e 0xd0452082d105a6 0x201a70bc2b1102e) (w 0x29041688e1703f2 0x385e15888170682 0x384e70b8e13100d 0x3140a881150e4d))) (q (q (w 0x386e631815c9c2f 0x2e9419480d70246 0x387e12e8dfe9c3b 0x157a5a3c2ed168e) (w 0x11ac2fe85410baa 0x20540918b191022 0x8e412e8325060a 0xbbc10d86050c02)) (q (w 0x2bfc06b82b1168e 0x203c01280310066 0x31470e87270236 0x11ae4038e171c26) (w 0x382a5a3cb5d0ad1 0x1c3c11b86b100b6 0xca4180834f0f4e 0x2d76158881705de))))))) (q (q (q (q (q (q (w 0x1c9c4d285410575 0x2d7402982130436 0xb4c4038dd503ee 0xaee158846b14a6) (w 0x120440e8b5f1021 0x25cc40e446b8cca 0x199615d82b11c22 0x2f0c28c83871a2d)) (q (w 0x27d44c2897f08f2 0x1e643cf87a109ae 0x198c40e8a8d17d2 0x11ac40986651022) (w 0x32c40786050c02 0x206c0f281e1020e 0x29e406b87eb0652 0x2e4440b88eb14ee))) (q (q (w 0xbcc10d88151c26 0x8e2235c2b10576 0x8642358727004a 0xac453b8a7905e6) (w 0x92c130825d1c26 0xaec5c888eb0602 0x3862235c807102e 0x68405a466583f2)) (q (w 0x199440340b58172 0x11ac57f82d305a2 0xaec4758b9105e6 0xe342b441a18562) (w 0x6845d887ca8577 0x68419387ca88d7 0x1ccc06b89308ccb 0x10ac091878b1316)))) (q (q (q (w 0x121440788110bde 0x205c0f186050cf2 0x182c0d087cb03ca 0x384c40d846b103a) (w 0x153a0d0c6651026 0x46c490446b86de 0x19960ab89b68bdf 0x8d2393c4f31c09)) (q (w 0xbd23f5c1f7004a 0x2062403c2130682 0x87c5b241a18342 0x205e4c48462902b) (w 0xb92490c5fb05a9 0x16ec5924989825a 0x2666036899896bb 0x34fa5afcb031031))) (q (q (w 0x19125b2c3530d4e 0x182c50f83310dfa 0x68440581e303c2 0xe0a68bcb5f1036) (w 0x38160148d3f87ce 0x182c5b28ad30a31 0x206c68b85b10662 0x25fc37d890d16be)) (q (w 0x2be440e8a1f0e02 0x7840f181a11016 0x2b4c6c6881295a7 0x2d961c38bce95a7) (w 0x1caa5e7c0d7156d 0x7960f281e30856 0x7860f181e11311 0x78e30584df0c85))))) (q (q (q (q (w 0x137c0f287a91329 0x1804331881d0c16 0x2b4c40881a11016 0x2d7c40d8b3b1026) (w 0x79433c880e83cb 0x382457c881c83cb 0x1c043818a730f5e 0x7943e5812d03c2)) (q (w 0x2b4c4088b3b1026 0x14620d0c1a11016 0x85c63f41e18836 0x1f2e091847883cb) (w 0x2a5a0d0c1a11031 0x5c2405c575080a 0x2022407c14500de 0x8e20d0c1a103be))) (q (q (w 0x88a0efc07503e6 0x27bc22242238b76 0x204621588098dea 0x14da409c44114b9) (w 0x1844395498987fe 0xfc42f28a5694bb 0xadc5824ad3985e 0x2d7e2088516960b)) (q (w 0x18a43d1868d0341 0x198c40d881d0c16 0x2d2a0d0c6010cd2 0x68440c481b8286) (w 0x206602d8a268343 0x18fa40ec0350705 0x108c2f04a278b4a 0x11ec3c94b4b8b46)))) (q (q (q (w 0x35b43e94793886a 0x14f61af853c8fa7 0x35d21afc35f079d 0x197c5ae43cf886a) (w 0x2eee3338bba96bb 0x36d21f1c3e107c5 0x54c4cc4c7f8cbe 0x1c5e25a87169333)) (q (w 0x340a439c61510e5 0xf2465a4d038016 0x1fe079807e996b 0x374a528c24f14a1) (w 0x10e463b4d17856a 0x6840728bf498ef 0x32160078c8497eb 0x1e2a15fc2bf088d))) (q (q (w 0x4bc16e868306be 0x118c477838f071a 0x2154481893708c2 0xdc457181a105b6) (w 0x110a16ec42b06de 0xb7621582dd158a 0x110a1afc1eb0589 0x2966215836f14b2)) (q (w 0x3562562c6611471 0xa842f04ae38cce 0x276416442a18b4a 0x12e44e34d59888a) (w 0x240c6ec49c78c2e 0xf9440e4d6d920e 0x10cc09384649aeb 0x35c42a74db5871a)))))) (q (q (q (q (q (w 0x124c2984dd3858a 0x34d669a815c9bb3 0x2bb62f385ed15d9 0x14ec705c38d0ac9) (w 0x30ee45f8c3a9c23 0x384e2d283190c7d 0x8d270bc12708c5 0x48270cc06f0432)) (q (w 0x139a090c00b000a 0x1192273c6df0e96 0x323c172474b871a 0x10ec23c4e1d96fe) (w 0x7240e5818e9c43 0xabc1724e23838e 0x43c67d42af825e 0x4f407f817499f7))) (q (q (w 0x38360918e0c827b 0x389628485010f2d 0x8ba713c5c90cb5 0x4e43c74e29842a) (w 0x26242984e2b827e 0x38b632e8a389313 0x38be21184c30a65 0xd32718c47b1b8d)) (q (w 0xcc41538cab9956 0xa241338df89c67 0x70c4d481a90356 0xb8402081348513) (w 0x21e463b413585c6 0x13423b4879820e 0x7540e04c778092 0x23fe15488fe9bf3)))) (q (q (q (w 0x2b3271ac6611815 0x6845b14acd8342 0x19ce0d0867296c7 0x19da001c1a10005) (w 0x68451e46778342 0x1a0e0d08682947b 0x1a0233dc1a10cf5 0x68437046818342)) (q (w 0x1b8e0d086e28dc3 0x19fa36ec1a10db9 0x68436c467f8342 0x8f60d0823c8db3) (w 0x3062445c1a11115 0x6845ee4c198342 0x30a60d08c2897bb 0x3ea4d9c1a11365))) (q (q (w 0x6845e940fb8342 0x332e0d08cca97a7 0x1a3a6f3c1a11bcd 0x6846f6468f8342) (w 0x6860d08d6a9bdb 0x35ae3f2847f1151 0x35ac23e848b0fb1 0x38de07e88829ad7)) (q (w 0x38e60378219046d 0x38ee44684850fad 0x220a71ec6691135 0x84271fc0fd0212) (w 0x1b82720c6810daa 0x1b240f74e438d02 0x391e58187e69c8b 0x1f1271dcd6b1c75))))) (q (q (q (q (w 0x172c2ed4e498836 0x393638a834e9c97 0x84c1254e4f8f5e 0x39462fa861905e6) (w 0x1f0c0eb807702f1 0x3392729c8010fca 0x13646574ce58902 0x220c03781789cab)) (q (w 0x34ba72bca290f3a 0x343c74d2f8a76 0x396645a800f0012 0xfc472dc6830775) (w 0x841ba80bf0086 0x110c23088f10a1e 0x25d4518897f088a 0x10ac3d487ab0f5a))) (q (q (w 0x12e46f743f189be 0xe241d84e5d899a 0x9c1184e5f8826 0x179c5654e61846e) (w 0x9a40d64e639386 0x11a42bc4e6584d6 0x2d460a48b509ccf 0x39a665883a108ed)) (q (w 0xb04161801f122d 0x4ce33b81329cd7 0x39b610e839b0aed 0x39be26e84d90e51) (w 0xbc453ec21314f9 0x29f443d4e7185ea 0xdac72d4a7d85ea 0xa9c09682e29ce7)))) (q (q (q (w 0x155c40e85589ceb 0xf0e2c685890786 0x15ca73bc04d152d 0x16342c5857500ae) (w 0x362e1cd8d8a9cf3 0xb7273dc14905e5 0x2aca16ec60b09be 0x3140bd4e7d92ea)) (q (w 0x2ccc1e14e7f82f2 0x3a0e088817a9d03 0x2b6a742c12d08cd 0xe0a56dc2f7070e) (w 0x79c2ac4e878066 0xb942f68d409d13 0x156410185569d17 0x3a3608481708407))) (q (q (w 0x388a747c12f08c5 0x388e0058053009e 0x5e25b4c05316d1 0x4b44cf4e918292) (w 0x353c233499f89be 0x12fc2994e9389be 0x162c03d88d29d2b 0x156274bc8b50b1a)) (q (w 0x92412388bf1326 0x35024c9c58d0b12 0x120454b4e9997da 0x234c73c85730c0a) (w 0x3a5c2c683c90b16 0x38c621a8e308793 0x39e625e84351a8d 0x7b274bc9f908e5)))))))) (q (q (q (q (q (q (q (w 0x2be44694e9b803e 0x3a7e59d88d29d3b 0x1f0661c82a30f81 0x1c3c38e857d06de) (w 0xf24464828f06a6 0x34544534ea18662 0x22d41e488c9090a 0x3a841e188be9d47)) (q (w 0x225c45a8ea30fc6 0x1c3c38e87c08787 0x1f061e488c90afa 0xd4c194815505e9) (w 0x3a0445f836f0f82 0x219444b828f0922 0x234c74e88db0786 0xf0e74f88b502b2))) (q (q (w 0x225c1e18ea30fc5 0x3a7c74e88db11a6 0x48c4cd84668787 0x238a3e0c28f05ea) (w 0x266e481893711ee 0x1f0419483530e16 0x137c1c6899f10ca 0x11f424588a70fc6)) (q (w 0xa3c74f88b50786 0x236c46983c91192 0x19bc45a43c39d3a 0x234c1e186048f83) (w 0x267e4868a8c8787 0xbca56fc33115bd 0x42c1924e818282 0x92412182d105aa)))) (q (q (q (w 0x111457689509d3b 0xca409182f692a3 0xf0e1e188329d3f 0x3642750c34516b1) (w 0x8a42ac4d9180ae 0x3a8e1e1858d0b12 0xc92752c0570741 0x32c38481151606)) (q (w 0xac412d8a530bfa 0x91c2c78243044e 0x8a41e4858d0492 0x388a2c6c3c311a6) (w 0x47c1988be909ae 0x27c418d88db0692 0x234c1e68249048e 0x86443280050016))) (q (q (w 0xf0c22080d70b1a 0x229c28381c08017 0x248c551812d11b6 0xc943f181a3033e) (w 0x90c00588d71d3a 0x14c114828f0492 0x163410c8865009e 0x2e16680d70786)) (q (w 0x229c3f1812d1245 0x2c44b8b330cf2 0x86443288d3051e 0x2e06b83c30b1a) (w 0x225c096857d1741 0x229c24684870fc6 0xf244648ae70c0e 0x236c19889930412))))) (q (q (q (q (w 0x86443288d31afe 0x234c33783c30b1a 0x82414789a0833f 0xa942c6821910ca) (w 0x67c45a800b05a2 0x2ba2005c3c30452 0x2194300800b0662 0x234c1e1858d0432)) (q (w 0xa3c4d88ae88017 0x163410c88650412 0x2c16a8601054a 0x2e46983c30452) (w 0x67e5bf8dc30eed 0x22fa121cb3911a5 0x90c4538ea3033e 0x8241e488c9051e))) (q (q (w 0x180446942438786 0x2b2458188d6848f 0x2ccc44b800b109a 0x2e12187e311a6) (w 0xf24464828f033d 0x3a8c45f83c30412 0x2e419800b114e 0xb4a0cfca0f1ce9)) (q (w 0x19a412342438226 0x24ac3f986488493 0x137c09683311a9e 0xf0e3318246859b) (w 0x83e10786810da9 0xf2628c899f0ea1 0x16242c585db0822 0x92446b88db0016)))) (q (q (q (w 0x2e12387c10786 0x3a4c49585631475 0xcc416684df1a9e 0x17a47054247825a) (w 0x1eac518877111c6 0x27fa124c4df03c6 0x2bf41d842cd81de 0x43426943c38a96)) (q (w 0xd521e6c45108aa 0x24ac3f945899302 0xcc409689971252 0x163655a8ab28b17) (w 0xe822c7c96d0581 0xdbc223460780a2 0x1f0626f8e848e13 0x152a3f1c12502b9))) (q (q (w 0x190a3f9c54f19ae 0x27fa419c4e10b66 0x3182426c0ef06de 0x19fc3bd486586de) (w 0xae40a58b408ef7 0x19dc37348978872 0x229e14a806500c2 0x19ea061c0c317b9)) (q (w 0x4ac34148b58866 0xf474548bf824e 0x272a01fc12d007e 0xca41a748c9892a) (w 0x236e0aa897c91af 0x248e199832d0dc1 0x2ab215dc2090575 0x42c7004929822e)))))) (q (q (q (q (q (w 0x166e5f3859a92db 0x19ea4c0c0751d19 0xcac36e49938262 0x26c624781789343) (w 0x9f613b827d0acd 0x1aa609a80030d51 0x8ba4f8c0290705 0x25c251dc20903ce)) (q (w 0x3dc33d497186de 0x2e00588d2955b 0x281a469c4fb1c69 0xdd42214a078cda) (w 0x2ba627d8ae295cf 0xd145a0c6670cb1 0x19125d0c5bb09f6 0xe940af4be98662))) (q (q (w 0xe96215844708ca 0xb22630c2010e5d 0x18546754cd783d2 0xdc41c48e5a9b87) (w 0x2e4e0058b929c47 0xbc271ac2210aed 0xeea623c609188e 0x192432383f90c22)) (q (w 0x3a1604d805887f3 0xcf2745c5bb174d 0x9ec04c433d8016 0xdac1c78e228133) (w 0x14fc2dd857484f7 0x3a762f885569c47 0x2f8a562c5c91589 0x2c1254be3825e)))) (q (q (q (w 0x262e005898a8497 0x29da534c00b14d1 0x2c5524a778016 0x25860058960954b) (w 0x29023d3c00b0f4d 0x2c5d94a418016 0x2e5e0058b969767 0x2243dc00b10f5)) (q (w 0x2c00640098016 0x3e005800e801b 0x31c2627c00b189d 0x2c6414c718016) (w 0x32260058c889907 0x32ea643c00b190d 0x2c6604cbb8016 0x34b60058d2c9983))) (q (q (w 0x37d26fdc00b1bf5 0x2c6f04df58016 0x37760058ddc9bc3 0xa22633c00b18cd) (w 0x2c64242898016 0x39c60058e70990b 0x11a2733c00b1ccd 0x2c53e44698016)) (q (w 0x2e0058e5094fb 0x4ca728c2ad0f15 0x394205fc7d3017e 0x243c841338c1e) (w 0x3a8e0a882f49ca3 0x1d62753c32f0dc1 0xd141774ea9801e 0x8c42d88b669d57))))) (q (q (q (q (w 0x3ab64a6874a96cf 0x3942684c1f91a11 0x1562728c00f001a 0x39aa757c1f50b42) (w 0x16842af4eb19c0e 0x29f275ac1f51d67 0x3ade0a08a7d868a 0xd144b985f50cad)) (q (w 0x306c2734eb98282 0x8e224dc5e30936 0x71a273c38300ea 0xd144b98d771a16) (w 0x1cba60dc80f0282 0x2eca685c009001e 0xd1c6ab4ebb9972 0x92a75eca411aaf))) (q (q (w 0x37cc0e34ebf868e 0x196a6f9c13f0146 0x26d62fa82b3136a 0xda760cab30fb9) (w 0x72c60d40378112 0x3b0e2f382c09837 0x3aa6004800d1d51 0xb04735824f0699)) (q (w 0x1f6c07788449d8b 0x3b0e76186289d8f 0x157a764c5c31481 0xe3c2324ecb8b3a) (w 0x153a767c1311d9b 0x3af46af4ed18a76 0xa361a3828c9da7 0x1fbc3e480f50f9d)))) (q (q (q (w 0x389e1a38e269dab 0x3b5e0e581d30ff1 0x35c22d84411c01 0x380276cc50d0282) (w 0x3af46294edb8396 0x7e46d34ebd8cbe 0xcf453b89be9dbb 0x123c51449bf8686)) (q (w 0x3b8604e80b09dbf 0x255e3308a6912ad 0x21fa02ec05d02c1 0x37ea771c3871bd6) (w 0x198430a86570686 0x27160a289c49dcb 0x3b9e14c829f0495 0x6ac04781850495))) (q (q (w 0x3802774ca69035a 0x7e412d4eeb8282 0xd0419d824a9ddb 0x26c603789b09ddf) (w 0x337c778c5f5140d 0x3dc05f4cdf8636 0x25b60e5896c9de7 0x290477385c30bb9)) (q (w 0x18dc31c83e10626 0x96a77ac6150b46 0x28402c4ef783e2 0x2aac3e84ef9842a) (w 0x3bee0c182889557 0x1f2408181150f19 0x2fe02180be8f93 0x3bca77ec1e90581))))))) (q (q (q (q (q (q (w 0xa344ab4eff81de 0x2b144ab4f01898a 0x198427d8f00958b 0x2b162628ac49e03) (w 0x3722685c00d1a15 0x2dec1254f038562 0x17e43dc4b7b94d2 0x9dc1084f059b92)) (q (w 0x3c261578be31e0f 0xb4a785c21b05dd 0x25d43844ef19de2 0x3a8e10c8ea29e1b) (w 0x27a2187c30f0495 0xc64787ca411dde 0x36760378d9c9e23 0x39ca77dc1391df5))) (q (q (w 0x5443c7437186e2 0xe344584e738296 0x2c047398f0e9e27 0x3c561588b9b139a) (w 0x3c5e06e80ed0d05 0x3a8c4f4814b0f19 0x27345808a411dde 0x3c6615887e71736)) (q (w 0x37f21acc35906e1 0xa041174dfd9dde 0x87411a4f1b9482 0x3b8e7718ac69e3b) (w 0x35c07a8ed702e1 0x3c8620e85329e3f 0x2afc1254f238cda 0x3c9e75a8f259dde)))) (q (q (q (w 0x1182601cc030699 0x3a72794c38d120a 0x1e9a74ecceb0b3a 0x271470c8e390676) (w 0x3cb627283709e57 0x2732772c4c51dc9 0x16344604f2f94ee 0x12344278dd5151a)) (q (w 0x37360a08dcc9e63 0x3732406c2b11019 0x5044c54f339e62 0x334a799cf33108a) (w 0xb4c5808a771dde 0x52c4414cd38562 0x25a45bf4f3582a2 0x2cec42749698e96))) (q (q (w 0x3ce606b8cd31e6f 0x1f92405c80b0aed 0x1e2279dc80101d2 0x82410d873112d2) (w 0x7dc09181510296 0x3754529898b101a 0x3ccc3118f391daa 0x3ce621580d709be)) (q (w 0x1f6c66980e90ff1 0x10ac7998f39108a 0x2142799c4df01ae 0x334c4278f399606) (w 0x211478a88b89e7b 0x52c07480109e2b 0x3a8c4de88eb1e32 0x2c0416a8eef03ee))))) (q (q (q (q (w 0x214279fc0d70562 0x3cfc4278ed519d2 0x137c7998f3d1e2a 0x35fc4294f1581ae) (w 0x3cba799ccd3109e 0x237c4df82ef0426 0x3cbe59d89bf8562 0x213c4298c1b1025)) (q (w 0x306e26b8cd31e66 0xbbc117825d0679 0x237c5d88f3a9e7b 0x201407487e89e7f) (w 0xb6c4c58a0d1e83 0x198c6964f4381ae 0x294c58081f71e86 0x135c06b82b11e7e))) (q (q (w 0x3b543318eb89a5b 0x306c696884f10a6 0x306e06b84d71e2a 0x2372696c0d719a5) (w 0x149c2a58c47185a 0x23e43d68f310a56 0x1d04539817102ee 0xdbc794846100b6)) (q (w 0x232c29d82b1071a 0x230421581411e06 0x2fc54245279baa 0x3cc29388b719e6) (w 0x34b44008f3b01d2 0x35c60d82db0856 0x2e940a58010817f 0x4ec67487588023)))) (q (q (q (w 0x2ed42a74527828a 0x14ae2f18b031186 0x3c6419480e90021 0x2a34293852b0c8e) (w 0x294c0fb81e71baa 0x29cc3d68d2d121a 0x48c478874111f2 0x22e2008c0d71316)) (q (w 0xd0417745279aa6 0x149c52082130a57 0x24343a78011151a 0x48c47887411206) (w 0xac405f82d31316 0x3cdc008cc1b01ae 0x149e0918cf2817f 0x149c782887f150d))) (q (q (w 0x149e2158a87070e 0x16c51b8ee31465 0x354a616c1cb02e2 0x149c4224c4792fe) (w 0x460088c1b017e 0xd0c7978cf31175 0x84c5c882ef0246 0xac421582d314ee)) (q (w 0x17f40678364817f 0xbbc10d85278a82 0x21cc5cb833d174a 0x294c58081f71e86) (w 0x35c1588dd5017e 0x2e5e06b8f32817f 0x5046bb8ac31859 0x204c5cb884501ae)))))) (q (q (q (q (q (w 0x4405f884f172e 0x33c442748139836 0x39dc78e4ac39daa 0x37ac0fa85c7152e) (w 0x238c56388491a4e 0x29f44ba89030886 0x144c0a087510e9e 0x204c76a8ac3108a)) (q (w 0x4405f884f10a6 0x46215845b1836 0xd047778a771ded 0x86479a82f5017f) (w 0x334c08181151106 0x10ac6568d529027 0x254630589509587 0x23741698b011e1d))) (q (q (w 0x3c0c465853b12a2 0x375446082b11e6a 0x3c6a4a8c42b1736 0x26dc4414b97859e) (w 0xac40a0810f01fe 0xdd404184489837 0x84c7738dfe8107 0x3cd45e08a410626)) (q (w 0x10ac5ad88dd0562 0x2e4c4f4830e8893 0x47c0f880c71dde 0x11247888bc104b6) (w 0x237460d82b10882 0x204c4a8842b16b6 0x3cd417940c78022 0x40c08a88830432)))) (q (q (q (w 0xc3e06382b1137e 0xac44b98b9b1e69 0x27d43d08cda8893 0x2d5c39989ef09ae) (w 0x10ac52088dd088a 0x84c10d88cb1782 0x47c1a282ef0412 0xac42208123018a)) (q (w 0xc3c5d8844912e6 0xac400880c711be 0x84c05f82ee818f 0x1e22187c2b114ee) (w 0x1cc4177821b1a5e 0x79c21581511dde 0x96c77681f10562 0x334c0818115061e))) (q (q (w 0x2fc475430f8022 0x28fc54b40bf861e 0xc3e30285790cd6 0x11261588b011ddd) (w 0x84c10d89a50a4d 0x11245d282ef0a4f 0x375452982d303ee 0x19ac75444498562)) (q (w 0x180c5618b5b1cb2 0x59c1e583bf078a 0x3142158145021e 0xbb470f8eee9027) (w 0x26962158b5a92a3 0x2b0c4dfcb3b1171 0x84c5208bb1934a 0x47c57f895105de))))) (q (q (q (q (w 0x110422480c51026 0x2fc06382b10022 0x39646748ea88893 0xefc1e28ac316b6) (w 0x10ac08780ff0796 0x32c5c985fc9027 0x3bb408f81f10a82 0x2ec45208aff04b6)) (q (w 0xbcc10c898b1026 0x11042248f031722 0x2fc06382b10022 0xd9c1b285fc8893) (w 0x4ec0a288731027 0x283615882db141a 0x2e4e4628d2f119d 0x2e3c5c9830f0c01))) (q (q (w 0xbbc406833d1482 0x3754215845b0882 0x79c1588b0105a6 0x149c52981f7141a) (w 0x7dc15882d31baa 0x1e9c11b430f94a6 0x2e9410c80490602 0xac452982d3061e)) (q (w 0x59479e875c861f 0xb3c06282b1021e 0x5944a8811e82cb 0x7c419e4165818a) (w 0x59457f825b0eba 0x59606282b105de 0x233a293cb190f11 0x35fc248480d9632)))) (q (q (q (w 0x2034220845b0c0a 0x3140918527021e 0x4418781650436 0x110406380bf0892) (w 0x140a2811e82cb 0x11041878165018a 0x112405f80c70022 0xb4c5208a78818f)) (q (w 0x159c13a823c82cb 0x2ffc17e85e30d76 0x1e841a881950c52 0x27bc38a86c713ea) (w 0x233c222873d0e66 0xca4215880511c2 0x2f41a2830f849a 0x1ccc3048c368a4f))) (q (q (w 0x15742fe8c3b15da 0xd843c48759088a 0xd9c1e583bf078a 0xbcc10c842b176e) (w 0xc3c093880c8abb 0x157408783450fd2 0x290412582690a4e 0x82478182cf0602)) (q (w 0x23ac5c882f302ca 0x2e7c3ae430f8562 0x7c42a08a7d0496 0xc3c57f825b1dda) (w 0x2e44179821902ca 0x11240638f0311d6 0x2fe1588011017e 0x3982063c095034d)))))))))) (q (q (q (q (q (q (w 0x2cec42241658532 0xa7c73b8236861f 0x1ee414584050496 0xadc2fc82f51236) (w 0x2c0c427444985e6 0x178c29c8ab68a4f 0xc3a406c5690abb 0x2be4429430f9586)) (q (w 0x213c008830f12a3 0x7d45864011817e 0xc3e03387c2817f 0x220a506c58d1519) (w 0x265a55bc139027e 0x137c4788a730f5a 0x2e4e2158a0c971f 0x1e5a5cfc5bf0ae9))) (q (q (w 0x38bc20e8bb18966 0x199c5dbc5350a62 0x92c5538bd89837 0x2c4e589891c97b3) (w 0x8e2616c42b088e 0x34ac6a04c378532 0xe3424d8a989877 0x199c3048d611196)) (q (w 0x1d043b787a10c52 0x1cd453a89ef0b26 0x1434215836f1566 0x1112656c8df09f6) (w 0x3cec3f28b139626 0x21546564cd38856 0x232a656cb930022 0x26cc660832f182e)))) (q (q (q (w 0x2ffc26b84d90822 0x1e8472f85130a32 0x1c3438d87510ede 0x27bc2c885950b26) (w 0xdbc559873514ea 0xa441a84cc18856 0x32b466088b699b7 0x219c42a8b9311be)) (q (w 0x13e46394cad8022 0x29044e94c738c2e 0x13e4277809d0f2e 0x356c33684271582) (w 0x2b0627c879693a7 0x281c3368c731bb1 0x281e0e788dd0636 0x232c39f8a3b12d1))) (q (q (w 0x28ee14c842b1bc6 0x232c2df8b2b1ccd 0x3fc16a81e70e7e 0x1d40378883056a) (w 0x290418982991476 0x13e47914a3b88b6 0x185c2d187971657 0x384c51d863b0c7e)) (q (w 0x220a639c1d30cda 0x3fc08782cf1c52 0x62c6714cc182e2 0x338c5a5879699c7) (w 0x330403a806f1106 0x19b40e98a410532 0x168c3cb4ce391ba 0x338c31d863f0c2e))))) (q (q (q (q (w 0x74c46e866d1656 0xacc11482d099c7 0x399c2ef85791476 0xe1c46585bd1412) (w 0x1ccc48184650e96 0x13043cb841d1566 0x10ac3368c730962 0x23744e98ce28453)) (q (w 0x17142ee49d383a6 0x28ee52086350532 0x3fc0878df31105 0x107451d855318e7) (w 0x12c4260879709f2 0x74c66f866d13a6 0x1d9c114812311ba 0x10ac1b78ab30e72))) (q (q (w 0x2bda2a9c8b711ba 0x281a66fc7e51e76 0x1f940968cdf098a 0x10ac22088b70aa6) (w 0x154e46e845b10ce 0xc6c4b688ed156d 0x237c26b8c4e940f 0x338e2158cf309be)) (q (w 0x3fc087806f1105 0x25e2660ce011982 0x7443e18ab30836 0x10ac52082991982) (w 0x25e6220845b0a1a 0x1a0c4ba8ae707f1 0xfc459080f30ea2 0x2b0c6a98be109be)))) (q (q (q (w 0x3aea1f8c42b0662 0x25e462984d10a02 0x48c32f8c5b1dea 0x4c41f888df0c2a) (w 0x281c4008ce3025e 0xfc6220845b0a1a 0xfe626f8d4f11e1 0xc6c5ec84d71aad)) (q (w 0x197c62d8cdf19e6 0x4b41fc88df0856 0x21542a983f10fca 0x2aca1f8c8dd10ce) (w 0x154e21584d19d5a 0xfc60088cad07e1 0x15641f3829909cd 0xb645c28d0914ee))) (q (q (w 0x1d1a273c1f90216 0x13ec5a04747871a 0x232c3a3833111be 0x82423482870506) (w 0xc4418b82990462 0x12c441474794ee 0x3b9c08182390462 0x1d1c6ef82d911da)) (q (w 0x29cc1d2474783f2 0x1bec38089750d6a 0x25e61c688ca874b 0x1bc4818f1d08ca) (w 0x43c4e788830e66 0x1104273883f140f 0x345c31181f90856 0x232c0378f1c89cf)))))) (q (q (q (w 0x35c0878b191106 0xb545c2882495cf 0x2302412c62303f2 0x1d1c66944e789ce) (w 0x2304433842b09ce 0x1d444144e7916e 0xec23a3cd9d02e2 0xfec24d837107aa)) (q (w 0x18b42f1860d1c16 0xe34230838d0c52 0x1c7c3d08f1d1196 0x2d6c037890313ea) (w 0x220c399873913de 0x1d1c06b810f139e 0x4c43f281d31a2e 0x139c091812d025e))) (w 0x219c42a842b116e 0x1fdc8c103f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(5,9335183005420361162902),(6,119860593524871),(7,119860593524883),(8,55314591724304939516338228),(22,62870636617056572025143429),(27,59243416400319521383055493),(31,103374594950219900188172295),(46,1261021641035620359),(61,1121527164602957921),(63,3726625153939578953733),(65,30528513261099419873476625),(75,515044718053547161499015979150),(76,1216014784571498502),(82,8301967182757513920662),(90,62870636581021727692275848),(95,1139536614974136489),(97,6896232216620433909786073026838532),(99,56825896815999337094086789),(104,100067639189659),(105,138551150149788),(125,207993875794555023565875363844),(144,954862087519248519),(153,15237573608719084118071),(154,767606847874518221259964350482),(158,7969961813278951940243),(178,96218610188421),(191,1270064574820999191),(207,391847256133115929),(208,32040223829836485148057604),(217,8228238735114278961292),(222,53332421566486),(239,792728653515661445),(240,23623114769),(241,14093884498193632993367),(242,127006881996969),(246,1315079681447600132),(247,1315106069726666756),(257,8707894651362471149736),(258,235303877386260),(263,59485062437019034444379789088444694532),(264,1324114368627269638),(273,140204444541154),(276,42041865961407397902295326062438686742),(286,1806001728584532012),(289,959370086871089305),(291,38387896242242555199545369),(292,38388006954236044213231703),(293,12483674284),(301,103366375415972),(317,262470492369558261266127536146),(318,13208337187768711503919),(322,999899734335553686),(324,549711874266452900061037904020),(326,9445881505701805949078),(336,1153060606787821713),(343,1396163716931960851),(349,13208620915095327490135),(351,8458606640825314068308624958464037),(358,1878047778421514265),(366,4686035998007800537143),(372,215426352397781691466688806934),(373,11363577185613537116185),(382,155039394127890),(383,15385134030717125541914),(389,968391031027835033),(390,1153061707239088283),(391,136349105725449),(399,633901773121805018081938186396),(401,1031448573240713380),(403,16711950489),(412,14757962747159199006766),(414,140200551833772),(421,20737146928),(427,80273342496835),(428,32039855016569794759639046),(431,11363649242107861958661),(432,108311694327940),(433,109411205955716),(434,116008275722372),(435,124804368744580),(440,262470492295739758674184388614),(448,125358554316997),(449,116561924366468),(450,125358017388676),(462,126458200178887),(463,68010194893611054185111712),(464,126457663250566),(466,11474266673745844420628),(470,1261052430515380244),(477,15053020595190753755202),(479,112709740839044),(481,32644834507279763107266628),(482,113809252466820),(484,69827377766480),(485,120406322233476),(486,5111721883152247919017177722159257),(487,1121518367436087446),(494,15385147562957692182545),(497,9445872495206566863053),(504,5030485767080862629690033281081396),(508,4685909891720541560854),(509,337590351594009662368850018580435235954773),(519,127008023109777),(523,1144039658134085701),(543,981902380739747986),(548,8523359632990726832278),(564,1040433780048076967),(565,13134550210374361849892),(592,1720444885033402462),(597,9371954918370892693659),(616,3800484190580992786454),(628,311992929939422362203222278210),(645,1135011022027194523),(650,209463475421264),(656,8302003222551192674454),(659,16980017204),(661,100617260753062),(663,572025877857714244),(670,218259904036963),(672,15436906723),(681,463926292795531286),(686,8449347444823984611348),(695,563009332754137156),(706,1603340298196131908),(708,6510329904),(709,4686035996358532849689),(710,209463743782994),(711,170977615298596),(716,1639370194458083372),(717,7139722654736088710972879837610028),(727,1135037413527748780),(731,1648378493358686254),(732,1648386740299874350),(741,1144045712428351662),(759,959366238378991749),(767,17114800344),(771,126457663250575),(784,1144052860663316666),(805,7748766872050519959116362566647870),(818,968374537145360519),(825,1751936540138848260),(826,2810165),(827,1769950938648330244),(828,16711852185),(829,1787965337157812228),(830,231452902572052),(831,1751958533056086060),(832,1823994134176776196),(833,1842008532686258180),(834,7748447747163028619411),(835,229256563433492),(836,436900846740488214),(837,141303955308668),(838,3547445),(839,6247244621162274576897000062631940),(840,238718269719232532),(845,3481873),(847,3252501),(848,13208337187768912502791),(849,3318037),(850,3186967),(851,2629943),(852,51509329287318229683920247373133037572),(853,3350807),(856,3449113),(857,180871340670984),(858,3514649),(859,3547417),(862,3318043),(863,3350811),(864,2629917),(865,25692699239112873404039188),(866,3514653),(867,3547421),(869,3252517),(871,3350821),(873,3252519),(875,3350823),(876,1769972931565568044),(877,14352044320389790793794),(878,1783483730447679532),(879,14499618272979467206722),(880,1819512527466643500),(881,1842030525603495980),(885,3350833),(887,194072191344660),(888,169882935795732),(891,208923115102330),(892,3579091736498750930966),(894,3137847),(897,3547447),(898,14794766178158820032578),(899,1148548762098712766),(900,1531279404348096532),(906,3547457),(907,1153060607526371541),(910,3449161),(911,3481929),(912,3514697),(914,14942340130748496445506),(915,9408852905718818726041),(916,14610298737421724516418),(917,1878068121400131634),(918,80273342496875),(919,92368775725188),(920,1026900988382969956),(922,563009333827903570),(923,125909249327213),(925,68725181423636),(927,3800484190580992409622),(929,572010484829044758),(931,74959636536263985746575506),(933,1540287703248683030),(934,954843394345042004),(939,6510215216),(940,1134987379439861884),(942,1143994578694602878),(943,963850593599782998),(945,15385071003414905397316),(946,3449189),(947,3481957),(950,1616849445528829960),(952,3449191),(953,3481959),(957,1643872141999194156),(960,1765480330611507246),(961,819735405523927094),(964,1035908187637710950),(965,1860053722890649650),(966,684627416702812184),(967,1008886589873487968),(968,810728206269186100),(969,1139534415213011092),(970,657604719426961424),(971,136354073264332),(973,140203706269883),(974,1116993323170717828),(978,3137845),(979,105015844151461),(988,1040455772025577641),(992,103367843486942513972305945),(996,6678405983748827086872),(997,999917328870719511),(1001,548888),(1002,1544768760739938326),(1009,1261038133911388179),(1013,815244452427899013),(1015,810733700538114069),(1017,881501563393400308432514744324),(1027,100617059377302),(1028,169880251416596),(1029,1040455773099180166),(1030,59487597889256337199826822023860240404),(1031,6752269527285920596103),(1032,169880385658900),(1033,1125997773176488068),(1034,1071983720276615343),(1035,115465033918161135642271766),(1036,972861642218053641),(1037,972895727549358228),(1038,116561924366501),(1042,69217976857441834219241597),(1049,14093884496543895789647),(1055,9298190436981426847892),(1062,1878056575655387161),(1066,1491011),(1067,1153052361860325581),(1074,186923755462741),(1079,9297996782198053896340),(1081,1148555905836744852),(1083,99516809379987),(1084,972894629648474259),(1085,1148518522240204950),(1086,959359089875525766),(1087,1035926876180766772),(1089,136349240836228),(1091,1153061708178972848),(1093,119998505593084561080893444),(1099,117110270566547),(1107,163422896224259102404061036553),(1114,14647106653327127003140),(1119,15089828501747556081668),(1124,5132063715691100230139965900783764),(1129,140204712927415),(1131,2621631),(1133,1013431976379195575),(1137,1540287703718486098),(1138,12618036870511105556559),(1139,2892057),(1140,99517413433477),(1141,104465887043734),(1142,846776247090651269),(1143,1720444885033271358),(1144,1540282755446382614),(1145,6383316631413488566420),(1146,1878069770868924493),(1147,1720444882952806462),(1148,3416421),(1149,1265563178176659478),(1150,3468379737509561810952),(1151,1387155418434150425),(1152,1387155418165714969),(1153,3383639),(1154,1544791851490902024),(1155,3383607),(1156,2287643984011888607240),(1157,3136225745947647483926),(1158,3416445),(1159,1540298698834763798),(1160,194072191909996),(1161,572025879401341022),(1162,4612235513113774637133),(1163,30225580658762184805892100),(1164,131401304367238),(1165,130857387319462),(1166,1261055728110739476),(1167,1148554810150863059),(1168,116010624778388),(1169,1819524075560099884),(1170,1265563178176757782),(1171,1860056471401062422),(1172,8449599696438547423365),(1173,1540282755446104086),(1174,1396149973036736534),(1175,1153061709319864540),(1176,186922815889428),(1177,140202162692249),(1178,972895731307806868),(1179,3383679),(1180,3137917),(1181,84122774044758),(1182,1387137825643929625),(1183,1387154318519672857),(1184,981885336094474395),(1185,1013428673683046536),(1186,13208364209916567396422),(1187,3416349),(1188,2892061),(1189,8302025742199402438809),(1190,2810197),(1191,238718269987700756),(1192,136901278285876),(1193,68727664902206),(1194,8191075030989150511246),(1195,9408979012007419560093),(1196,188572754493520),(1197,3137889),(1198,4685968444013859700798),(1199,1544781406935744532),(1200,1153061707843354796),(1201,20737663098),(1202,176478126587984),(1203,436900846270660656),(1204,3800484190580791099414),(1205,10441334576763365851202),(1206,614085967227608361768779456662),(1207,140200014823574),(1208,13134550210373489418276),(1209,140200014921878),(1210,3416405),(1211,2892117),(1212,136354877595719),(1213,1860056472475123774),(1214,1013431976379195542),(1215,3514721),(1216,6235720159176139391109),(1217,34088417640484),(1218,3449173),(1219,1013428677844287638),(1220,9445746396616225054880),(1221,100617461874836),(1222,1720444885033402430),(1223,1153061709319864508),(1224,140200014946454),(1225,119989097627488584571437060),(1226,1720444884831944759),(1227,1720444885033271351),(1228,1040449722765156487),(1229,15237582618667923464254),(1230,1148557008301686972),(1231,27985436797),(1232,14610298722576773791788),(1233,7010469897823791005838),(1234,572025877991956500),(1235,707149264204234888),(1236,8191061518541202309262),(1237,1387138925356941332),(1238,756688860037677108),(1239,1153060608197492924),(1240,5030592243528567645568295047970951),(1241,262470492037476332793191841836),(1242,9408839381174900383916),(1243,824256599686299783),(1244,103366241001619),(1245,117110606307475),(1246,104465887019161),(1247,138555176222816),(1248,990910129817165977),(1249,4612235505416387600413),(1250,855784545856987271),(1251,1153060607526084765),(1252,7969700589106596216967),(1253,9335025395928627650708),(1254,103366375415956),(1255,186926976639058),(1256,3416373),(1257,614086269680284576124801040508),(1258,1153060606586618013),(1259,7674624745369370738828),(1260,2793781),(1261,25692699239113973116993556),(1262,12581165904211053658180),(1263,257522057164249056065618214932),(1264,7748434238013413949587),(1265,7748456756011550802067),(1266,959367336481177747),(1267,1139511323186667668),(1268,855784546259771542),(1269,3137857),(1270,436895898468384788),(1271,3514709),(1272,116561924366473),(1273,1013428677844189334),(1274,3383655),(1275,1720444883154198590),(1276,116010759012502),(1277,1139534415481462938),(1278,77380587521269540660576461),(1279,1878047778421514260),(1280,1148557008301629628),(1281,1148541614534819993),(1282,1040428282288341127),(1283,337590185197108903074220353151216724361238),(1284,1153060606787821737),(1285,115465033918152339079282710),(1286,572025878931480658),(1287,2547774),(1288,1860016886029533206),(1289,4612235486722340921369),(1290,3121509),(1291,140753461944496),(1292,1040449173949046870),(1293,26389956968456),(1294,572025875844186150),(1295,1396185707164614694),(1296,3375166),(1297,69822679760934),(1298,8523849790),(1299,1153060607593250989),(1300,7969754636151019479173),(1301,1157562007659987028),(1302,1017933926738911410),(1303,169330361147412),(1304,3449175),(1305,3837359668177857445896),(1306,468427692929761288),(1307,3837359668177857462280),(1308,1153061709319880926),(1309,633901772826603069157905178793),(1310,262468981064678267941168398340),(1311,69823731201487537983512728),(1312,139100905971886),(1313,468427692929744904),(1314,186926976639044),(1315,26297162157928486757777430),(1316,25703735421),(1317,68727664812126),(1318,68727664812112),(1319,169328482099236),(1320,114861087508177387602190381),(1321,100617461989524),(1322,1157562003633455128),(1323,12618144956902162448454),(1324,3837377678728411873288),(1325,1121519466880598168),(1326,15385156568508619440178),(1327,3121495),(1328,792726454156796037),(1329,139102919516317),(1330,1031448573777313925),(1331,1396149973036736550),(1332,139100905914525),(1333,1589840495638200382),(1334,76774980719648480066453646),(1335,9482657902458339401864),(1336,1126024165952250003),(1337,3514711),(1338,229256563695684),(1339,103915996954781),(1340,9298019300196190748820),(1341,124825649627337670324174870),(1342,1148518521837527190),(1343,1139511323186667653),(1344,27649646686),(1345,1540278906014556182),(1346,436900846740586566),(1347,572010484829167686),(1348,1396185707164639270),(1349,1531270608053510173),(1350,25502408829),(1351,68726725288016),(1352,2891838),(1353,6510329918),(1354,22884917342),(1355,117661570228358),(1356,1540282755446382662),(1357,8389607486),(1358,34088417640468),(1359,9445804942310728138925),(1360,140753461969069),(1361,8523849783),(1362,9445868003702574022860),(1363,140204578291884),(1364,572025875844210726),(1365,6715317487940734992405),(1366,119989023840511190087385094),(1367,153941761531912),(1368,186923755413524),(1369,186923755413586),(1370,3121493),(1371,136349710737540),(1372,1711554783766814740),(1373,228700096462856),(1374,4685909891720541683732),(1375,8191210155471317213334),(1376,1117016417613070540),(1377,572010484829167636),(1378,9408979015306290380957),(1379,1026919676791791668),(1380,68725181423641),(1381,562996686222671901),(1382,945824577910286286126261583916),(1383,1153061709319749822),(1384,7637848367305944383630),(1385,945892588104301574292467490895),(1386,810740300292726809),(1387,229256563998828),(1388,1531271707766267929),(1389,846811137941312940441556729943),(1390,1026920776303419446),(1391,69827377422384),(1392,21476286526),(1393,9408852909568585629841),(1394,139104932864213),(1395,41209739403943957894802289203029385238),(1396,1148541614802862225),(1397,9224371956933029675165),(1398,68725181407252),(1399,1855551773201834004),(1400,1148538865957093533),(1401,1143993478645817425),(1402,468427692929761348),(1403,382851049981132820),(1404,2089209),(1405,2531609),(1406,2924873),(1407,103366375415941),(1408,99517749108884),(1409,2072825),(1410,9224227824150620070045),(1411,92368640614409),(1412,18858385488),(1413,436893145997934600),(1414,1139536614974136484),(1415,1531332180906229780),(1416,1720444882952634419),(1417,3210116319877456404500),(1418,1121513969187749985),(1419,229253879316548),(1421,7674638264415596716168),(1422,176473294143496),(1423,3137895),(1424,572010484829143110),(1425,106398017173118717551386644),(1426,1153061709319880894),(1427,12618144956902162473030),(1428,153933305774085),(1429,1139534415548506272),(1430,1148555359906676919),(1431,1261037034399662085),(1432,257522661737848336671119294472),(1433,16711868629),(1434,34088551882790),(1435,69827377766494),(1436,16711868569),(1437,2040033),(1438,1144031964371361887),(1439,69827377766487),(1441,1040457421293019271),(1442,196271215165548),(1443,257522661627167870579594543126),(1444,8117553784115428565140),(1445,1153060607928934576),(1446,1121515615502409814),(1447,1117010917370028164),(1448,8191327264458348617881),(1449,1121512865716158548),(1450,188571949088788),(1451,423386199433068564),(1452,1153061709118447806),(1453,572025877857714196),(1454,140204712976574),(1455,193528073035870),(1456,109413689344135),(1457,314470321470415540720478142508),(1458,968389378672681031),(1459,886437307940069363370683064418),(1460,972869339471618183),(1461,9445746394417134698656),(1462,9445746394417134690464),(1463,77379554463061318959366301),(1464,3800484194429417726034),(1465,1071983720075149383),(1466,972865490711134341),(1467,16711950552),(1468,846776246755106969),(1469,76472675441738631404036244),(1470,1153060609606852796),(1471,1612345298226176038),(1472,1153061708313157822),(1473,124807187701924),(1474,124806717800596),(1475,8191210148874247389329),(1476,7674638256168252801159),(1477,1135011021691650204),(1478,1031423832416747653),(1479,38388006895679902000275478),(1480,100617462079638),(1481,572025878931497045),(1482,13208364209916567396390),(1483,626455393059973521956687487112),(1484,8301827554674377588872),(1485,824258248953725061),(1486,12101532543345400250376),(1487,127008761045158),(1488,140203236532407),(1489,954848893111279751),(1490,104465887043719),(1491,130857387729094),(1492,945856013818933400168695578686),(1493,7969952822021810364549),(1494,1153061707239112876),(1495,140200014921881),(1496,9150598491985956929693),(1497,1153061707238981804),(1498,1135032458745126981),(1499,77380403053828803564667037),(1500,9445746397716005191887),(1501,1148541614803321039),(1502,38386863152510234679238678),(1503,1148544913941913769),(1504,103366241173637),(1505,1531270607113789465),(1506,3579051200253008257049),(1507,154487088513044),(1508,382843353399721992),(1509,382843353668198408),(1510,13134824931601100324932),(1511,69219341839931097863897173),(1512,118210252169397),(1513,14647012062339038109700),(1514,64079746868077093224218708),(1515,1139540462862303411),(1516,9408686253839297642653),(1517,118209647976595),(1518,25994340335139282386731012),(1519,25703489630),(1520,69825498669118),(1521,1396163717401862163),(1522,1396149973036507155),(1523,193522570109019),(1524,1720444884832075831),(1525,9408956492909435797708),(1526,1396161518378606614),(1527,9445872513899875115196),(1528,8117540287063797440645),(1529,136354408882380),(1530,14942159953224739758086),(1531,62870636594536924620849285),(1532,1144034165945630846),(1533,564567156693471044646867304605),(1534,25502392427),(1535,25502392379),(1536,136353871487108),(1537,14094753694022032146479),(1538,140753327743152),(1539,4462662491399397460933783316537352),(1540,140204713033950),(1541,1153061709319749815),(1542,10293760624173689438274),(1543,140204712902846),(1544,1139542110049312935),(1545,1396146124343336982),(1546,208915598712877),(1547,108210667240147478123102255),(1548,841831266974903526344485814276),(1549,77078171598925146270990493),(1550,1153061709319692471),(1551,1135029716073300092),(1552,1153061707843240112),(1553,13134568226422474448964),(1554,77380587498732848476881044),(1555,210015244607582),(1556,63473212927221098099327446318045315116),(1557,990910129817288852),(1558,3210116312180875010068),(1559,14094897809210108289103),(1560,1711436586065633325),(1561,21475876923),(1562,108312969494662),(1563,96218610172040),(1564,12101532540045589946385),(1565,2109625644049759195788039638269977),(1566,208915598286893),(1567,1148555359436914878),(1568,990910129816895557),(1569,76170185763930494244798588),(1570,8117535783463230546077),(1571,235853767778391),(1572,968378385771675814),(1573,623989487689483388551901184148),(1574,1153061709319471277),(1575,140204712902837),(1576,932341890627543180),(1578,269902968788186869195566759980),(1579,1837529677708247086),(1580,127008761110703),(1581,140204712566957),(1582,981902380337037398),(1583,74961592143371466979074180),(1584,8449424029661579591814),(1585,2302014),(1586,1139547059999326365),(1587,9335115471767049961629),(1588,12101532542244747280389),(1589,1860056473280430142),(1590,1139548711078707404),(1591,15348159500319019548710),(1592,9445872503453373743292),(1593,5030587292977151910264283260461205),(1594,8412688192243149996164),(1595,999917878961578119),(1596,1153060608197230779),(1597,572025878663118910),(1598,23623114831),(1599,1148557008569802909),(1600,9187518998430524686487),(1601,9445872513896452366510),(1602,981897982156251301),(1603,1026940575633998021),(1604,68916815471344631917691028),(1605,1148554809681100897),(1606,9445881514501657575622),(1607,2941239),(1608,1153061707238989996),(1609,122408425186410819356295234),(1610,119688342092277903713206338),(1611,38386973864499874327928857),(1612,1004420928631717972),(1613,1121517267924459668),(1614,1139547608681193629),(1615,140202162446517),(1616,9408965499558397796542),(1617,3837359668177051721736),(1618,3579091732646768836616),(1619,8523395679381877997718),(1620,959366236432547868),(1621,279253416822571030),(1623,436900846606368788),(1624,8523395679932774531204),(1625,572025879535558750),(1626,1148556458747240655),(1627,1153061709319676109),(1628,140754603163823),(1629,959366238379032733),(1630,6493974569610130817159),(1631,13134644787616005505101),(1633,130307430326404),(1634,108211847831768195333365839),(1635,1396172513025081391),(1636,11437445226701466550279),(1637,3456759802610970293228846808983953707041439748),(1638,13208337187768711651407),(1639,7674638256168252850309),(1640,21475205137),(1641,9150287705670530277431),(1642,1148538315999994054),(1643,1387164214124453908),(1644,1531279404347629573),(1645,175926021578769),(1646,193520556818449),(1647,9150287705670396035094),(1648,67102983767830900373586054),(1650,139104932864215),(1651,140204444491992),(1652,139104932864153),(1653,1153060609606852828),(1654,117661771554950),(1655,123709488251033),(1656,140204444491929),(1657,436900846740586518),(1658,69827377741886),(1659,68725987065939),(1660,4612122919273994035229),(1661,7969808679346279424133),(1662,1860038328989687830),(1663,16980582616),(1664,7969961814377993674887),(1665,1035946675980648595),(1666,972865490711117959),(1667,563003286044205078),(1669,119860593524904),(1670,62870636653085369849487496),(1671,1878047779361038365),(1672,125909249466541),(1673,129757876101284),(1674,572013784035156053),(1675,1031423831812808851),(1676,5903665252851260727429),(1677,129757876101316),(1678,972895731307823254),(1679,815243902068105350),(1680,959366237707739270),(1681,1531279404347662361),(1682,572024229395677246),(1683,1121527164602982497),(1684,37480722203628425615786021),(1688,3800484189481279455252),(1689,156141053255700),(1690,3468379745755899019284),(1691,9445872506202488479932),(1692,1616862093402554430),(1693,208928685137965),(1694,1531276106215890964),(1695,130306356584580),(1696,12617964804669589348377),(1697,1126026915805282482),(1698,169328482099220),(1699,990910679573217413),(1700,382843353399738388),(1701,382843353668198422),(1702,66498779337639292866560134),(1703,12655038445049581330454),(1704,17114833071),(1705,193522570109015),(1706,3136315825087020679188),(1707,140754602934447),(1708,382851051860295700),(1709,9335065933273747423377),(1710,14315015698960621871108),(1711,1031427680908943508),(1712,1153061709118496990),(1713,1153061707440578750),(1714,1387155418031472669),(1715,140754602811582),(1716,9335178530960543547549),(1717,119311306506264),(1718,15237433991081509568534),(1719,129757741613093),(1720,2924853),(1721,972895731106570390),(1722,121510263562405),(1723,761192459732680849),(1724,1148557009912316094),(1725,972894631594926228),(1726,34088551858198),(1728,9445881507353825247377),(1729,999917878962176135),(1730,8191327264457945718919),(1731,999917878962151559),(1732,1121518367436087431),(1733,1040453574143393927),(1734,16711950551),(1735,139103590695076),(1736,972895731106242695),(1737,9445746397716005191837),(1738,9445746396616225063119),(1739,139104127328388),(1740,153933305790481),(1741,14093884498192760496183),(1742,761196308224704647),(1743,968373436022988947),(1744,77380661308244735987212496),(1745,990910679572709523),(1746,9445804952206936891567),(1747,127008962543780),(1748,1396185707164614678),(1749,1396185707164639254),(1750,11437553330685045284889),(1751,999919528296767623),(1752,7563957791726800871560),(1753,229259247788082),(1754,1540287703248216083),(1755,21475876919),(1756,1153051260871901359),(1757,1153061706299728048),(1758,69521425955105635693084806),(1759,120411020517526),(1760,999919528296767638),(1761,1153061709319807196),(1762,140204712960220),(1763,9335065929974743187652),(1764,1040432131183288470),(1765,959366238378950809),(1766,1013428675696337044),(1767,972885831676248197),(1768,169336803598356),(1769,257522057164172478927826354196),(1770,1031424932129874068),(1771,8449626718586067517589),(1772,5192910944804581875748044407046296),(1773,981901280825409620),(1774,1148517422661345425),(1775,1031427681311695017),(1776,77380587570814084632092829),(1777,127005338443912),(1778,140203236311206),(1779,2576128490155799620174094440783916),(1780,71335072983966311997833381),(1781,1040457421293019305),(1782,15089819494550180372486),(1783,981897982155882520),(1784,959366236768223379),(1786,9445881522748464226476),(1787,15237433991081979469849),(1788,8302034716959037333646),(1789,9445872513898734149806),(1790,100616858026137),(1792,614085967227608350223638904980),(1793,779215655408902277),(1794,130306356584585),(1795,1878069767647412269),(1796,115465033918153988346667030),(1797,13208364209916567371863),(1798,5571380636553549897766),(1799,226507918942295),(1800,13208364209916567396439),(1801,1153060607593193645),(1802,1031423832416788613),(1803,12617996332616565071891),(1804,824251651548455047),(1805,34086538362900),(1806,31133566489222998084861974),(1808,999919528229519510),(1809,140203236565158),(1810,140204377366732),(1811,1148555359436914863),(1813,1008890439305035872),(1814,1148557009912447198),(1815,9445746397714998100125),(1816,1139534415213011140),(1817,571987392802979862),(1818,1040455772025577607),(1819,9150292209824074612868),(1820,824255500174696583),(1821,1121515609998917656),(1822,1157562007659970644),(1823,1116979029519540358),(1824,30830043577577798159613956),(1825,262463237744553761983627837444),(1826,1747451633954234372),(1827,136899399221272),(1828,1134986279256858705),(1829,76775497444674020832575662),(1830,3547198),(1831,3137598),(1832,981897982156111924),(1833,74961370570737653635022864),(1834,3579078225700204462100),(1835,614083548232077333611588821138),(1837,262470492037476332790507159556),(1838,9335047910074916995096),(1839,12101532540046865457220),(1840,96768366002309),(1841,562997787881807901),(1842,8744747577974843482260),(1843,8781690619463803961513),(1844,67103352950438941372235908),(1845,762601289780493551067883257862),(1846,1040455773166313607),(1847,119687567288493311217205314),(1848,855784546058444950),(1849,1008906931979452512),(1850,11437373172956055117849),(1851,117661570228361),(1852,9335065929974877429893),(1853,968374537145335961),(1854,229254953082962),(1855,972865490711109768),(1856,100617260679321),(1857,7969952794534355206277),(1858,7305658333200229924999),(1859,116561924366485),(1860,129757741858853),(1861,140203236565190),(1862,5903665252851260653701),(1863,12617996332616565317651),(1864,7969961814378463568008),(1865,4685909891719534927894),(1866,77379554490085665703985309),(1867,8191327264456335212694),(1868,846844681832268996679970267158),(1869,1315079681447600149),(1870,1153060608197492932),(1871,824256599484260375),(1872,1153061709118447799),(1873,104465886945415),(1874,126457663250599),(1875,14905446627756328017964),(1876,1135026966690889852),(1877,140200014921894),(1879,125909249401001),(1880,8458527413569567870073961086861318),(1881,125907236135076),(1882,125907236135081),(1883,1148518521837527193),(1884,1153061707239055513),(1885,1153061709118423212),(1886,1148557008100360373),(1887,140200551858348),(1888,12544812874406124208152),(1889,1711537191580508196),(1890,6491133674458315069748234611212294),(1891,8264952076524132671509),(1892,1148557009240957109),(1893,139103590449316),(1894,1540278906819624967),(1895,1540278906819895303),(1896,13134550211474074664996),(1897,633902378470199081027878854804),(1898,810733705034899477),(1899,88520954478620),(1900,614073573745443193296905740309),(1901,614085967227608348574371463316),(1902,1040457421158785193),(1903,5030592243528567645568295316430981),(1904,6494042131851214160008),(1906,9408979012007553851549),(1907,12483698857),(1908,76472675441732034132869265),(1909,614085967227608362868492411028),(1910,1031427681043259561),(1911,12819292332),(1912,9335065914579432480916),(1913,25691666153874806527926278),(1914,9445881522746249617577),(1916,7305698876042572267655),(1917,67103500276666613709832339),(1918,1387164214124494893),(1919,3136189716049103593478),(1920,9408979012003392888982),(1921,1040432131384615062),(1923,1324114369768120326),(1924,93702598165064096694820870),(1925,1040435979809603753),(1926,1878056575655624724),(1928,9334903782244068171926),(1929,1035951066040688711),(1931,15089819494548301324294),(1934,1040424433662099591),(1935,46246947236024010383204373),(1936,9445746397716005118112),(1937,9335065933273747808416),(1938,67102135280663800793243798),(1939,4645221503857792689093037645865110),(1940,31435871762645741942112264),(1941,100616656593031),(1942,21103644603739338064692769609220243462),(1946,136351724003460),(1947,15100969012),(1948,136901278269492),(1949,1116978479696093205),(1952,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715667,get4 s2715667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c24dcedf156d 0x209416c44e792da 0xcbc570482583f2 0xf6c12c89b30472) (w 0x1e840cc8bff0c5a 0x27bc03787150d8e 0x43c4e788830e7a 0x33cc26e882501ae)) (q (w 0x345c2738801037a 0x14340fc845b0882 0xd1c4da44e78856 0xb6416a8a77062e) (w 0x2bdc67980d709ae 0x237c27387e519a6 0x139e0fc842b171e 0xf6c17e84dd12d5))) (q (q (w 0x65428986290c5a 0x1b1c3a887a10332 0x395439e897513de 0x200441280d7139e) (w 0x4b409787e512da 0xfec28684e70246 0x219c42a842b0882 0xfc4460801108b6)) (q (w 0xcc41d282e287f7 0x42c15288df0fca 0xb64168899d01ae 0x33aa1d2c4c50636) (w 0x2e146c744e78cda 0x281c460882583f2 0x345c46e81f90856 0x10ac66f496b9182)))) (q (q (q (w 0x7e443383a512d6 0x2de21d2c8dd1182 0x18c42ac496b8636 0x7e416c8b851da6) (w 0x345c0fc8ae68c63 0x137c31888de92db 0x10ac4b68cf309ae 0x237c63f8cde8c63)) (q (w 0x2374460842b07f2 0x219c1d288b70c62 0xe721d2c8dd1182 0x28477c8b9715a2) (w 0x71a1ceca41042a 0x28411786318502 0x16ac28f824b042a 0x1e5a4b6c63d0c76))) (q (q (w 0x12c4260851b18e6 0x377c16885f512da 0x1bc78e8943073a 0x74c3a3810f1106) (w 0xe760fc896b1a2e 0x377c4b5cb0d0495 0x8542b48a410a72 0x232c22f82350412)) (q (w 0x27d43a88f1d0a26 0x220c399897500de 0x209406b810f088a 0xe7445b8d170856) (w 0x1f940fc845b0246 0xfec46e83a5025a 0x4443383f11182 0x377c5c1896a873b))))) (q (q (q (q (w 0x8d411c827f1482 0xfc62c68628874b 0xfee037813f1285 0x21aa2c6c3270739) (w 0x1d461b482595f2 0x25ae57c88ba9287 0x25b62a785e307e1 0x1e524ceca7717b1)) (q (w 0x106c11c806f00ee 0x974009801914b2 0x9bc367824b03da 0x164c2a789b30776) (w 0x178c306860f0b2a 0xacc15a83f10e6a 0x4442a82d905aa 0x10ac55987390ece))) (q (q (w 0xdbc53a871b1cbe 0x8e4037875c8f2b 0x1f1a4dacaf91dce 0x5b411c8af90546) (w 0x6452c841b0c0a 0xeec2ca86cf03da 0x18342a58cbf0a9e 0x21543ca83f10bc6)) (q (w 0x1ce43b3839d0022 0x1c6c72f842b1566 0x25b22a5c36f14ea 0x1ce43b3854b03ce) (w 0x10ac1b7896b1566 0x152e2c68b93073a 0x1e5603a806f0eb1 0x354c4b6caf911c1)))) (q (q (q (w 0x22e455989750ea2 0xe74215858d0a96 0xda42c8856e8a97 0x7e45c2855b0ab2) (w 0x15be085842b10be 0x18022c6c1390e61 0x2e143c7807514de 0x72c0fc8d171b3a)) (q (w 0x273e16e810b115e 0xc4415a89431369 0x42c16c82d514ee 0x26d657c88c49287) (w 0xc9c4e7894303f2 0x152c1ce80110ade 0x8241c6880c8adf 0x27d478e823510c2))) (q (q (w 0x11143c1873300de 0x345c41f80d7021e 0x2036215885f03f2 0x250e45782dd1369) (w 0x23124e7c83f064e 0x1562503c42b16b6 0xaec4674ad19a7e 0x1d740378f1d046a)) (q (w 0x1ccc4fa855d15f2 0xc9c4a189a5088a 0x273c06b80ff021e 0x152c2b7880d0856) (w 0x5d215dc011073a 0x281a2aecd9d0b1a 0x33c40e9855d01ae 0x7e40fb8943091a)))))) (q (q (q (q (q (w 0x442b7880d0576 0xb6215dc54b073a 0x29ba2aec10b14ee 0x27d430085690a72) (w 0x23341c684450e66 0x35c08787591e3a 0x82413f855d107e 0x345c3ca8239046a)) (q (w 0x152c15d88c303f2 0x39ba15dc39d0856 0x2c0c15d454b8cf6 0x25dc55942bb873a) (w 0xe922c6cd530adf 0x2cec1ce43a583f2 0xe7422d844114b6 0x38142ac42bb8576))) (q (q (w 0x14fc76e860114de 0xcc69f439d83f2 0x92a406c55b0ab2 0xb4c16c82b303e2) (w 0x5824bbca771287 0x4b41fc49cf807e 0x213c1938844940f 0x2b9c16e895095cf)) (q (w 0xaec79b4ae78f9e 0x44573883a961b 0x4615d884f10a2 0x440ac8b0d14b5) (w 0xaec427845b0882 0x21464ee84428023 0xaec4278b030021 0x2acc4a68ece8023)))) (q (q (q (w 0x1e8431242bb8856 0x110c42889ef0bc6 0x24124a6c59306ea 0x3902482cecf071e) (w 0x18545ac49dd807a 0x2c366488bb295cf 0x29cc3b987ad0c95 0x13942d984610e8a)) (q (w 0x107451d464b8726 0x1d403783669477 0x7e468b83a51b1e 0x135c6b088ca874b) (w 0x232c29f880c9633 0x130c5d84b41871a 0x13b427b87968987 0x154c58c88f096f3))) (q (q (w 0x10ac55987331206 0x2e3e14c85de9633 0x2e7a428c36f10a1 0x18645cbc24b08d2) (w 0x25d415f4bb18be2 0x10ac3a5873f0e82 0x220a15fc53b06de 0xa7c15c8e391cc2)) (q (w 0x86c0a08dfd1b92 0xb8c58b86fa97b3 0x1122629c2a70662 0x7ac4ed44498436) (w 0x199c5c988de93b7 0x10ac6294b939182 0x1a3c1998c0298a7 0x1a341648cd703d6))))) (q (q (q (q (w 0x27fc38687a90e7a 0x2adc0bc4c03888e 0x27bc3d0862c98ff 0x2e4c46e4c919516) (w 0x4ac030815e9727 0xdbc4268c030d5e 0x111a0afc60b0856 0x16c42bc4c03976a)) (q (w 0x2e4e3378b92995b 0x3bba660cefb0e8d 0x220c4e28e1903ea 0x50466080fd0212) (w 0x4260ec85250a3e 0x42472b80fd1b99 0x182c4e1880103b2 0x1f9456480108213))) (q (q (w 0x23745c980110212 0x334e33388de8213 0x24ac16141098212 0x1ca43a5853c99c7) (w 0x1394271872b14e6 0x2ef437d870106d6 0xa9c21582e318a6 0x3bea29ec3310c16)) (q (w 0x5d43a385250a3e 0x35c39d451f839e 0x4b43f2851f0a4b 0x2004440853d0246) (w 0x3ac228fc2a71596 0x147c669472b93a2 0x68228fc0110a86 0xb8c1608bff065e)))) (q (q (q (w 0x1c0c346890d1c0e 0x68615387490e82 0x314e38a868d1d89 0x314c669c7a31519) (w 0xcc429e8131025e 0x147c433453d854e 0x4265c988dd0212 0x39c228fc21b1015)) (q (w 0x19bc0844b939dde 0x4fc09c875c8213 0x1c6c72f83ba99e3 0xaec53a860d1bda) (w 0x10ac4a6836f07e2 0xb042a4862c8577 0xa9c4e8890d14ea 0x23c4022854a9a13))) (q (q (w 0x1bec3a082e508ca 0x1cec07180f71a12 0x48c0a08867054e 0x2b243f288810856) (w 0x86c5bf88ca808b 0x1dbc4b7854b8412 0x2304684c36f14ea 0x34b615d873a9a57)) (q (w 0x25340228d2b10ce 0x19c4440842b1182 0x42445b801111ba 0xe1c7458978808b) (w 0x3dc0d0c1a108ca 0x48c0a088670e76 0x150c56487e50856 0x16c38d8b9c92f3))))))) (q (q (q (q (q (q (w 0x7d41b4823914ea 0x29f4465829f1d6a 0x110476d4b9d977e 0x2efe06b880108b6) (w 0x219c153873b1596 0x1f940228979173a 0x4446e86711592 0x297c47840458212)) (q (w 0x36cc11c4979951a 0x38cc171828f0df6 0x1e3c153833100ea 0x21aa52fc85d1176) (w 0x2312695c85f141a 0x34ac16e873b0576 0x137c4bc4d2b8856 0x4e46958a5e92f3))) (q (q (w 0x443318141027e 0x42409181590fa6 0xafc4584a5f808a 0x22bc45d84490c16) (w 0x154c46742bf88b6 0xafc4bc88c50892 0x283445d42bf88b6 0x2dfa506c42b115e)) (q (w 0x233c4d98e0b04f2 0x1c6c3b784491cbe 0x18343078a750b2a 0xdbc39a85e30c16) (w 0x10ac4a6845b07e2 0x1e7c779867c929b 0x10ac5438a8d0086 0x5643e9894c8cfb)))) (q (q (q (w 0xafc506867d118a 0xafe0ac801105b6 0x5643e98d2b0021 0x297c08482bf141a) (w 0x22ea15fc0450cc6 0x44084887502be 0x2e520afc0450cc6 0x57c3ed494d9a72)) (q (w 0x42415e8ec7115e 0x25e20afc2bf0022 0xb6c52a867d8cfa 0x1f42506c0111592) (w 0x2b243e98a0d1a5a 0x57c56487dd0022 0x57e0228011057e 0x2dc215fc0f51585))) (q (q (w 0x11244668a0d8856 0x116c47084df0282 0x57c46181091172 0x30a252fc0450cc6) (w 0x397c2878279082a 0x287c77e864913ee 0x1a3449b871f0ea2 0x1ccc39c89750e06)) (q (w 0x10ac1b78ab30e7a 0x137c00882a7110a 0x42445c88e10662 0x57c52f88691186) (w 0x241401e8a4694bf 0x27646b24905871e 0xa9c5b8ca8b13b3 0x1143318a5e9853))))) (q (q (q (q (w 0x1abc4ba8c0294bf 0x10ac077812302ba 0x57c52f87e70022 0xdbc4af88e29807) (w 0x137c466895f8856 0x230c22d88e10892 0x297c3f3801101de 0x300c084815f1172)) (q (w 0x21a2601c0450cc6 0x10ac0778c031626 0x57c52f87e70022 0x11040a0849082bf) (w 0x11452fc60508b6 0xa147934c038212 0x118422184d706d2 0x1e7c0e58903130a))) (q (q (w 0x1fe42158a8d0f32 0x124430589c3071a 0x110445d84491162 0x1e3a142c60508b6) (w 0x72c4b989810572 0x17e439b8c909a57 0x386469589730ff2 0x442158a7d03ea)) (q (w 0x110460182850922 0x57c302801108b6 0x31ba142c109008a 0x8c453a85390412) (w 0x16840fa83690ab2 0xe345c9829f1d6a 0x1cde22d8449119e 0x1cda601c1cb1301)))) (q (q (q (w 0x1140af8a5f15f2 0x2b2416d867d0212 0x22ea142c011050a 0x442a1853d0cc6) (w 0x57c022810910ba 0x89a39bc28510aa 0x8d461b85d31a4e 0x1d7403a81fb0472)) (q (w 0x89a52fc13f0272 0x8e411a8c3784fe 0x57c3318a5e98df 0x1cdc4bc8285008a) (w 0x1144bc8a550246 0x48c00887371592 0x297e33e886a92f3 0x104648cc530f5d))) (q (q (w 0x2aa41fc83311b36 0x34ae39d80e3054e 0x28d43a8838f0e55 0x1f1c02d841b0a32) (w 0x20140e58d7702e2 0x1cec06b80e31a56 0x10ac52f82a71852 0x350a395cac910aa)) (q (w 0x3440c38183087e 0x193432881cb0386 0x198c39540d18c9e 0x295221fc0110a86) (w 0x25e421f87d11a56 0xa1442a87371592 0x57c2a180450022 0x8e402d8f28850b)))))) (q (q (q (q (q (w 0xa7c75a81f506d2 0x238426f8b93087f 0x2332326c6631172 0x116c0a0864d0892) (w 0xa14084815f0856 0x5443ac464d808a 0x1934248464f8296 0x11422d84410c0a)) (q (w 0x198c470464d8212 0x110a328c12307f2 0x25d43d689f706e2 0x4bc098874114e6) (w 0xcc47498b270c96 0x1ea21b8c38d0856 0x346c3248369162e 0x23842e684df0662))) (q (q (w 0x110469385b101a2 0x30a440182bd08b6 0x1140af86510856 0x42445c864d10d2) (w 0x1a2a068c2850022 0x221406888cd06e2 0x42445c864d10d2 0x2c4a022c045050a)) (q (w 0x21a402287e701de 0x4421582850c9a 0x34615c8882808b 0x2af2084c77b0b31) (w 0x2a54545415f871a 0xcec7738236850b 0x3f444189c50432 0x22dc0ec898102e2)))) (q (q (q (w 0x246475a8aa48c9b 0x3bec4d483830a46 0x60c07e81d91c5e 0x147473285e08ca3) (w 0x8b477786510a36 0x5d406a89f905e2 0x220c15c80fd0306 0x1104326806f00ee)) (q (w 0x200445b81d91302 0x237430581411386 0x14f2116c011008a 0x219c305842b07e2) (w 0x4446e8881045a 0x146e27d8eb8845b 0x8b446f88b7008a 0x2a5c2b9451d8fca))) (q (q (w 0x35842dd8cb50be2 0x116c2a185531196 0x8e414f89608a7b 0x14f446081fb18de) (w 0x13ec55b813f00ea 0x237c45b80450246 0x14f63f2851d045a 0x1942326c33f157d)) (q (w 0x35c3a38d771b3a 0x3ad4460836f1aaa 0x10ac22089810706 0x194645b81d91c5e) (w 0x61c395c41d0f2d 0x76471782890a66 0x92c3288c1a8e6f 0x76427d828d0c9a))))) (q (q (q (q (w 0x8b446f8045116e 0x219c6148801054e 0x1f9421580110a3a 0x684460422d8a7a) (w 0xb7439d88df0576 0x50455b88670026 0x44440842b0246 0x237c16e867c8027)) (q (w 0x34245ce88c08343 0x30a45df873a8577 0x4421582bb10ce 0x440d080130a1a) (w 0x24e46cd40138fca 0x4c11641a1951a 0x2b2446e401391ba 0x14da009c0110026))) (q (q (w 0x1e5c261822d8846 0xaee5db84ef09f2 0xd3a16ec14110cd 0x54428f451d963a) (w 0x11430080128a3f 0x1161b78d548027 0x6a229ec4fb1b25 0x7cc7774651830e)) (q (w 0xe541c98e5a8cfb 0x26040688dc88e8f 0x1dee1c38cac81a3 0x4c49cc66d116d) (w 0x257c40c8f2892f3 0x206626f836f0856 0x232a52ac65f11bd 0x50440c8a5f97b2)))) (q (q (q (w 0x110422d850d091e 0x1f94009897914aa 0x394c02d8ca29033 0xfe409181cb02f2) (w 0x137c3f282bf1002 0x1d046878800954b 0x48c55b88f11452 0x1bc71b4abd8856)) (q (w 0x28a455b81791c02 0x123c61488010396 0x219c4bc850d1453 0x10ac22d84411032) (w 0x256240cc7e50022 0x232c72988e30836 0x10ac0a08bd9057e 0x1f9433688b709be))) (q (q (w 0x110422d866d091e 0x641da4abf94aa 0x2e763368012962f 0x232c1b4859d1a35) (w 0x22dc4408371154a 0x2afc4338b9d091e 0x206400880131182 0xeda1b8c44108b6)) (q (w 0x1984514403d807a 0x2afc433837111be 0x44215845b0882 0x220a1b8c7e50026) (w 0x38044c080fd1e56 0x1f0a330c1410396 0x206602d80771946 0x1d14523871f0079)))))))) (q (q (q (q (q (q (q (w 0x111201ececf071e 0x28a617186fb12ea 0x37b4341837713b5 0xa7414b824a93b7) (w 0x1f563ea88f0954b 0x1d2c1c38deb1195 0x137c52a4abf88ca 0x1d0252ac01312f2)) (q (w 0x2e7621588f11e1a 0x2a560778a951261 0x441b8897914aa 0x257e4af88ca86e3) (w 0x58c59383a90a2d 0x25d435b89030ea2 0x237c222873d0e66 0x25e6077842b0cbe))) (q (q (w 0x131426b81411981 0x13444654a5583b2 0x4c21588df158a 0x134640088b709ae) (w 0xcc41718e7d0df5 0x295443382a709a2 0x10ac06b80f51002 0x22dc3f280130022)) (q (w 0x240c3a58a5e89a3 0x10ac1b784470e66 0x277c2f582c6976f 0x13445db87e493bf) (w 0x10ac1988a28976f 0xca45674a29854e 0x111c39e870305c6 0x237c153842b06de)))) (q (q (q (w 0x13445db88671452 0x135c1b880130022 0x12c4260879689a3 0x10062008796959f) (w 0x3d440084c50e6d 0x2ede09184d701ae 0x277c0f38ae1045d 0xed417a805b0652)) (q (w 0x1a344fa871f0a96 0x1cf439987390e2a 0x48c215836f088e 0x1f9445b8bb708be) (w 0x219c153804493bf 0x13445db89df177f 0x4c008842b116e 0x2c62268c7e506e2))) (q (q (w 0x4c26f88df0c2a 0xe5452349df86e2 0x331c2dc4c1b841a 0x237c6b088cb128a) (w 0x1cf4399870313ea 0x1e1c1dd83750886 0x4bc4ed82a71102 0x219c4ef845f0262)) (q (w 0x136446f86151816 0x135c26884df09ba 0x220400980110856 0x50478f437586e2) (w 0x16c6d5886708bf 0x1d14381871f0772 0xdd446f88f10e92 0x13141b785330822))))) (q (q (q (q (w 0x3d440081d90026 0xdc445b87e50022 0x19ec0f489a08773 0xa9c482873f0faa) (w 0x2b14433826f1196 0xdbc1dc8ee512ae 0x38c1ba88810856 0x200400984c501ee)) (q (w 0xee645b801101ea 0x16c0688f291195 0x10ac22f814101a3 0x20040ec80d7101e) (w 0xdbc22fc8b701ea 0x1d243818dab10ce 0x13ec00888df11e2 0x22dc1ba87e50772))) (q (q (w 0x5c21dcc375173a 0x1d02068c80f01a2 0x192c54c83bb14ba 0x3784465853b071a) (w 0x13bc3cb83d10b46 0x4c46f68b2b0e6e 0x34443382a70662 0xdc4440842b11be)) (q (w 0x4c26280d706ea 0xdbc07a880103b2 0x1f9445b83b90246 0x48c78040d18022) (w 0x3d440080d103b2 0x22dc3f280130022 0x17e45d440d18772 0xbd446583291b92)))) (q (q (q (w 0x11842a58387071a 0x1ccc48189f5126e 0x237c215836f088e 0x10ac5df8123088f) (w 0x3441dc83750022 0xee446988b68773 0x442158bbf0026 0x110477540d181a2)) (q (w 0x20021dcc50d08b6 0x237c15f84d18396 0x3f42478e568a97 0x36ac433854b0772) (w 0xafc3a488010e06 0x116c22088df11e2 0x13421dcc50d0022 0x2e7476c801101ea))) (q (q (w 0x306c5ae88ca89a3 0x10ac07180f70d02 0x1b845ab82a71102 0xcac197868d1dfa) (w 0x23c43ea87490652 0xee42688867054e 0xdd43f280130022 0x26c444143b981a2)) (q (w 0x1104700898101fa 0xafc400850d08b6 0x20040e5801111be 0x48c00888df057e) (w 0xdbc40c817289a3 0x192e2868441091e 0x2c9239bc32b1d4d 0x192a39fc5c9068e)))))) (q (q (q (q (q (w 0x72c22d80d70246 0x192e00880f51002 0x169414f888712bd 0xdc4009886714fa) (w 0x203e4ea8e248fab 0x116153842b0089 0x134409187d50022 0xdd406883b90c96)) (q (w 0x31b427340d18fca 0x138c1dd83d11656 0x237a1bac88109ca 0x76426283751b86) (w 0x14cc208803d1bda 0xa9c26b81d9098a 0x22042158a5510ce 0x230406b80f51002))) (q (q (w 0x4c1b887e501a2 0x370a01ec8b70022 0x20246b24375898a 0x10ac1ba83b99002) (w 0x237c16e82a7116e 0xb7646082dd1452 0x219c2158b55157d 0x255a1bac0d11182)) (q (w 0x74c14683b9098a 0xdd41538a2911be 0x44215803d05ba 0x4c06887e506e2) (w 0x31b201ec4d7116e 0xb7659584e70846 0x71a1bac8c10a66 0x28242eb8eef081a)))) (q (q (q (w 0x1e5c1dcc59d083a 0xdd425884c1081b 0x219c0e984d71182 0x2edc45b43758246) (w 0x4400983710fca 0x202416144d1807a 0xf41ba82a709a2 0x1f941b880110856)) (q (w 0xf645b801301a2 0xdd627385f11b1d 0x20041b484c51d39 0x22dc43380f508be) (w 0x200222fc7e516ae 0x25d4262844501ea 0x118400587410c6e 0x2f64465838d087e))) (q (q (w 0x117c091842b0b3a 0x10fe45b87e510ce 0x139c2f086191dcd 0x200216ec59d05ba) (w 0xb7422fc4c516e2 0xf421f82a703a6 0x1f941b880110856 0x22dc00980d11182)) (q (w 0x29a41a38656807b 0x126a21fc6150c76 0x72c22d850d0882 0x219c61488010fca) (w 0x4c26f88df1816 0x4401e84d706e2 0x16ac4c7449b8856 0xa343268a690496))))) (q (q (q (q (w 0x30a440081cb0936 0x137c46f8c0b10ce 0x4c008842b09ae 0x34446087e506e2) (w 0x116c330428d807a 0x110415f880110ce 0x1f9401e850d0022 0x7d42fc8d8e8937)) (q (w 0x237c0a08eb712e6 0x1f9400988670936 0x265224dc0d11182 0xa9c67586091922) (w 0xdc444080130662 0x4c414680d11182 0xf400883f9025e 0x3b9c6dc403d8936))) (q (q (w 0x3012146c31514d2 0x16741468c791dce 0xa3626684b90f2e 0x23041b88013007a) (w 0x126c614880101a2 0x389201ec42b0022 0x185421f86370b52 0x200401e88df051a)) (q (w 0x44215849b1852 0x34446083710026 0x73c24982ba807b 0xdc422d844101a3) (w 0xaee45b803d02b2 0x248c18accdb0dc5 0x27443898cd711fe 0xfe607786af0d6a)))) (q (q (q (w 0x5740b18063117d 0x20c1dd872507f2 0x138c27280ef0856 0x1b1c6998df880c7) (w 0x1e5c091873d013e 0x12c42608cdf088a 0x18c3e181d51bb2 0x10ac22d844109ae)) (q (w 0x200407781591102 0x108c249853680c7 0x376459584ef0f2e 0x107424985348107) (w 0x12c4260879709f2 0x20e22d84410106 0xdbc16680671575 0x20c0ea87c301de))) (q (q (w 0x22dc0ac83710026 0x2a52041c03d0022 0x2e7c12543f989be 0x3bbc17b85f9056e) (w 0x20c1fc80108937 0x168c49743f9807a 0x237c6058e25099a 0x219c1b8801307f2)) (q (w 0x302c26b828487f3 0xfe440082bf11be 0x441b880130856 0x2afa041c8670106) (w 0x10ac0ae86ad1206 0x3212142c8c101de 0x3a7430b841d0846 0xc7e2738375063e))))))) (q (q (q (q (q (q (w 0x4c4608371057a 0x4404182bb116e 0x60433d86b887f3 0x58c0cc8195002a) (w 0xaa439e86b70d8e 0x4ac1fc845f088a 0x10ac2718285024e 0x4404180ef1102)) (q (w 0x237c01e82bb1002 0x219c45b801311a6 0x6412a8916850b 0x1b1c0b182c90332) (w 0x111439e86b70d1a 0xa1469a81270256 0x20c07788810856 0xf415d88010022))) (q (q (w 0x137c60588de8107 0x10ac657828589ae 0x219c04182bb81de 0x4401e83710026) (w 0xf4077842b1626 0x188c34540118022 0x7945348c70807b 0x4458180128107)) (q (w 0x16942848bb28027 0x29a431d86391cba 0x2bda1b8c6151972 0xfe609680ef0856) (w 0x306a268c0050705 0x15bc28745a98262 0x18e657c88388adf 0x92a325c0c505e5)))) (q (q (q (w 0x128c3cb40a18142 0x17262e485748fab 0x126a404cafb0591 0x11a42e448198246) (w 0x168c2f045c98496 0x17c405f800a910f 0x23c62d2824a8017 0x17c430c8c590c7e)) (q (w 0xcfc12548ff8c76 0x245e14d8b1a920b 0x15e424d8151152d 0x29a40e7821f1656) (w 0x255e13f85d8925f 0x3bc76a83710fd1 0x37d21b8c42b1ab2 0x257e534831d0b86))) (q (q (w 0x255a2e2c5c50bad 0x27ac5884287850e 0x17043ea86568baf 0x16942d18df5067a) (w 0x197c30a898f0c76 0x255e7128c0a8fab 0x2d8a3bdc2090ef5 0x26063238643065a)) (q (w 0x15e24d8c33f1d7d 0xe1c50f85b10412 0x24dc52b8b110c92 0x1cf439987031206) (w 0x24ba4edc33109be 0x24be534831d0b7e 0x1194230812b1e59 0x71a13dc27b0856))))) (q (q (q (q (w 0x2cec41549df9dde 0x295658188349453 0x29a2135c26b034d 0x26ca52ec63b0e7e) (w 0x16b431f4a958552 0x35922d6ca690496 0xadc4de4abb854e 0x2a7255fceef0496)) (q (w 0x8c0d945d78bae 0x5d40bd8633156e 0x123c0e5873f1c4e 0x29a430a845b0882) (w 0x6ce27e8e208047 0x3852562c47f16a1 0x11ec73c4b118562 0x2c963368b4a9637))) (q (q (w 0x28f2574c1d515d1 0x141c6274a3d86ba 0x2d4632f8ef49697 0x1d1a4afc65f12bd) (w 0x72c144474786b6 0x60008f088513 0x31ca51dc66d1475 0x309c5664b55878e)) (q (w 0x35340028cc2959b 0x18f42fd84570aaa 0xb6426582d30bea 0x38422aac31b0232) (w 0x3f477d4b578afa 0x2d560858b54973b 0x320a5d4cb611685 0xac44de433f867e)))) (q (q (q (w 0x18fc30c88f0976f 0x157a31fca690c76 0x19c0b148f18706 0x276c5878da6977f) (w 0x17d417b49db8856 0x2b062778ac0961f 0x3b2a5ecc34516b9 0xdc44ab81e707ca)) (q (w 0x15f44608dc50cbe 0x213c46f8bd91196 0xaea1b8c8d10022 0x22dc1b884df12f2) (w 0x2c0c3f28a55109e 0xa8440c8d348577 0x3443e18063084e 0x1adc10d866d177e))) (q (q (w 0x1c242be873d1196 0x44215845b0882 0x234c46f88d10fca 0x2efc3e140639606) (w 0x1cf41dc86b703aa 0x24c456087970246 0xc7c25884c119be 0x18c460866d01a2)) (q (w 0x10ac22d84410576 0x2c0c3f28a55109e 0x213c3f283f910ce 0xa7c11c40639606) (w 0xb1c44181e700ea 0x1a344e282a50572 0x1cf41a28eb712e6 0x200415f8a8b11be)))))) (q (q (q (q (q (w 0x116c22088b70cc2 0x2954581884f0856 0x297a068c0630282 0x2b0420642a18afa) (w 0x139c33684b10982 0x74c15088c10016 0x44031814101a2 0x2e58188d114aa)) (q (w 0x213c005804510cd 0x57c46540d19606 0x204416281e713b6 0x57e58188c1054e) (w 0xa366e2865f0519 0x344460815f11be 0x10ac45b8c291002 0x2c4338a55109e))) (q (q (w 0x19b416e415f9606 0x74c22f80d11182 0x2c43382a702be 0x2954031884f0856) (w 0x48c67e400b9606 0x10ac38484470e66 0x37545a08b2080c7 0x110403188c103f2)) (q (w 0x2c0c46f84df0856 0x219c45b88350016 0x398479a40639606 0x290478882130532) (w 0x232c7818f351782 0x2c0c46880110afa 0x219c41a800b0562 0x28ec56740d19606)))) (q (q (q (w 0x29540fc8eed06ea 0x219c00580d11182 0x3c92031c0631606 0x2ef2068ceef170e) (w 0x1f9446f812d0662 0x22da0afcb0300c6 0xa8658188df1586 0xaee46083a51069)) (q (w 0x240c5f2827b1859 0x138c48e86ad120e 0x220446887e502be 0x2c0c46f80630662) (w 0x2d545c7894280c7 0x1e5c20e8a3b0b7a 0x274c26084b11582 0x15f409188cb03a6))) (q (q (w 0x20d4008815f8452 0x19b400588d10c46 0xaec58180630542 0x18e58180630016) (w 0x2302114cc8f0ad1 0x188c33683a502be 0x37d20afc8d10022 0x316c32f87d51d92)) (q (w 0xa8627d8ebc84f7 0x185439f833f16b9 0x15f446042bb8cbe 0x1f9415d83a51196) (w 0x9ee13d8867025a 0x197c30a8e251d75 0x18c41a8b5118b6 0x263a005cb030016))))) (q (q (q (q (w 0x2844356406397de 0xafe0c381c28577 0x1fb2162c5d7069d 0x17ac523433f81d2) (w 0x5ca1b8c12d1876 0xcfc3e6407180e2 0xee620f8532867f 0x14ca206c63114d9)) (q (w 0x1c2a20fc1cf1582 0x273a1a9c3531bee 0x1c3c48389030d62 0x279c43344478e16) (w 0x35c3f28f3b140e 0x380222fcb030016 0x237c26f854b157a 0x116c24788b701ae))) (q (q (w 0x139e07787e50882 0x232c6b08023101d 0x197c14688c10afa 0x20043f284e70c2a) (w 0x2c06b80f501de 0x2c0c4688a550022 0xe942c688c08047 0x22dc52a842b08be)) (q (w 0x117e5818023109e 0x23041d2828d1e75 0x185432f827b1632 0x8c427845f11be) (w 0x234452a80110016 0x16fc73340239606 0x37842d28b7b048a 0x230454b857d1196)))) (q (q (q (w 0x131416e8b2b1b3a 0x4422d866d03b2 0x8c07a880111a2 0x3bc3f280d714aa) (w 0x2c0c4278b030016 0x35c18d8ef08023 0x9ee00880230016 0x3cec52a815f0045)) (q (w 0x2c0c008800b04f6 0x462fc82f08017 0x344a011c3311041 0x17220afc53f1bd2) (w 0x192213dcee7153e 0x17e42d882f70652 0xe1c09185770af2 0x240c49b8a5708c6))) (q (q (w 0x13146f0428d89be 0x1d7216ec66d0b3a 0x39dc73343a582a2 0x117e12285bf1bc6) (w 0x10cc093892502b9 0x152e21c89e089cf 0x1a3a2c6c8fb02b9 0x172666b82c903d6)) (q (w 0x272a2ebc923069d 0x572318c1050872 0xc422c466191ce 0x1a3e2e3865a8063) (w 0x37ba384cad30a2d 0x71a39fc4b5098e 0x13046ed47d5813e 0x25040df480f8962))))))))) (q (q (q (q (q (q (q (q (w 0x71c1ff80b89023 0x296c44c43ff813e 0x112240cc00b08b6 0xa12473c45b0246) (w 0x235c34742858c02 0x18bc01e879711be 0x144c26b84df050a 0x1ad435b87130eb6)) (q (w 0x12d426388e702ba 0x39841328206807b 0x97c77742078462 0x14fc31e82ef040e) (w 0x112428f85f10bf2 0xce212fc21b08b6 0xf412f4265847a 0x1e5a01eca551032))) (q (q (w 0x92a12fc4b5098e 0xbbc18082818502 0x8c428f825d0bf2 0xb240f3821b0892) (w 0xf652a845b007a 0x116c224812302b9 0x295401e86f50d6a 0xa1658188b6807b)) (q (w 0x205a01ec527007a 0x15e448189370b62 0x1be428b83870e9e 0x2c0c433433989be) (w 0x19ac300403d807a 0x2c9420e8c6c8a4f 0x9a414f8a090c6e 0x149c10d88ff0936)))) (q (q (q (w 0x149c0918899097a 0x24fc766462f8016 0x23044e889030b92 0x200435786ad0666) (w 0x24bc0ae8e1b063e 0x2204468845b11fe 0x18bc4278899097a 0x2c29388d311be)) (q (w 0x149e02d8b1c863f 0x216218fc66d063d 0xf418f886715ca 0xd3a01eca550016) (w 0xc7e6e8815d1d3e 0x16c42bc891b15b5 0x179447b86430652 0x24dc48184df051a))) (q (q (w 0xd9c1b187b8851b 0x18be00d854e8b93 0xca42bd85f905dd 0x205c47b83870b62) (w 0x240c49b846308ce 0x16c45b9846088c7 0x1f922bdc64911ee 0x205a01ec03d1606)) (q (w 0x190e3e08d6d0ef6 0xd52347c4150a31 0x35123e0c2c9049e 0x247440bc6af13a2) (w 0x2972473c03d1033 0xca45ae48fb8996 0x240c49b8642924b 0x386a321c4df025a))))) (q (q (q (q (w 0x190c4298925025a 0x2b94422815d0d5a 0x4b4473884f1082 0x1f94473c00b007a) (w 0x2c57287d6924b 0xd7c33a8a56925f 0x9e42bc8e41070e 0x2a245f181310412)) (q (w 0xb6c42a85611b56 0xd7e2d88331054e 0xd7c37d89d10585 0x19242d88d270fba) (w 0xcc426f82a711ee 0x19264bf851286bf 0x1f6c26f8bdf06bd 0x239c3e78925125e))) (q (q (w 0x1cfc6fd435f807a 0x35e471683470b8e 0x185400587d709ae 0x192437a465d8cba) (w 0x19743e782a70586 0x24bc3ed835f0fd2 0xf64738925007a 0x86c10b863f0fe1)) (q (w 0x177c0a88cec86bf 0xc7414c85bf0936 0x86c47f80830c7e 0x7546ad40838996) (w 0x19260ed8d5a863b 0xde4006800f06c1 0xd9422b465d86fe 0x340048c87001e)))) (q (q (q (w 0xa3610d828c8ceb 0x1674103c299040d 0x132c6f0863f06be 0x20c400435f8fe2) (w 0xf4073845b06be 0x20e0058899106a 0xd6e1ad835d08c1 0x23f21afc05505e9)) (q (w 0x20a39fc061071e 0x173431e47f19272 0x17dc5cf857514d2 0x200426588c90be6) (w 0x219c286845b0436 0x2c44c80e701ae 0xf404187f1106a 0x4ac39f4083909e))) (q (q (w 0x185c21b8aea8e7f 0x85c10346178996 0x19b416e863f1bc2 0xb760968e08840f) (w 0x20d23f8c72b083d 0x1ebc16e88b7040e 0x36ac380870314e6 0x39c44c88010996)) (q (w 0xf4427812d0016 0x1bf450540838106 0x137c1988dab1a9e 0x20e5818082840f) (w 0x275237ec61511f5 0x197c37e48c992be 0x39c04188df1002 0x2c0c0058899007a)))))) (q (q (q (q (q (w 0x14242638e50807b 0x358465c8dfb0a02 0x214c30a865f16ba 0x2c041803d1082) (w 0x1a7407c403d8fca 0x5c041c7d30ce6 0x1bf62198e8e8d3b 0xf2473c1cd1dd1)) (q (w 0x26c059403d9606 0xd941b08dc691ef 0x108c0068009001e 0x12f429b89890e2e) (w 0x14de0e9866d0912 0x1b8c62b48fb807a 0x19e447d88b68dc7 0x2c44c88fb807a))) (q (q (w 0x2c47d888f064e 0x10dc22848fb807a 0x205c0ae48ff896a 0x4b40738690902f) (w 0x240c6714925854e 0x57435786ad13a2 0x6fc25581c6925f 0x38321ffc09d07fe)) (q (w 0x12ae17782f10412 0x58a49cc5f116f9 0x1acc1db48099012 0xb942f482288d67) (w 0x19c3e34229948e 0xdc42f682289283 0xdc62768d608453 0x8a24a1c5091aad)))) (q (q (q (w 0x31408e4229825a 0x262620e8d9492f3 0x241c48183871d31 0x58410486ad0af2) (w 0x8da4c7c12d1212 0x250c48249cb8546 0x27c04b49059ace 0x2dc13380969287)) (q (w 0x2de18181be812f 0x6fe289832914d5 0x1c224e7c06b02e1 0x1e1a384c9371206) (w 0x2241c249d3917e 0xa6e14d83fe93b7 0x20a4f0c4150775 0x4bc4c94083803e))) (q (q (w 0x160c5ab88c69327 0x1b7c13c878093cf 0x1b7e4f38b5716fe 0x1e0607580db0d05) (w 0x39bc28b83a908cd 0x197c21f4a078d1e 0x2cbc0f5862e887f 0xe960a583a48c5f)) (q (w 0xc7a504cb5f0bbd 0x754299431f81ce 0x282e21b8af08a67 0x3322508cbed0e95) (w 0x1cdc36e86811326 0x46c3c64a3b8656 0x295e0328c68948f 0x83a52ec4331c2d))))) (q (q (q (q (w 0x2ca2107c38d1b6a 0x1b4436a867717ea 0x2fd459486808dab 0x29ae1f3863c94bf) (w 0x29b648189f5041d 0x2af603080650e9e 0x2b4e1c68a370a2e 0x1b9614a867f0dc9)) (q (w 0x243a56dcae50fc9 0x137c09682471a9e 0x8e0118838921f 0x191e30983350c8d) (w 0x4c472081eb0581 0x1a345338be305c6 0x1cda58cc2a70e06 0x1c343d0834f1a76))) (q (q (w 0x133a58ec9470d8a 0x69c1f08523094e 0x2362253c0bb035a 0xbd2267c8d115f2) (w 0x46c5c64b219d4a 0x2d0658188d49653 0x2d4621a847b08e1 0x23424f5c9eb0c89)) (q (w 0xdbc2c24b559672 0x2d7e2de8ba68b0b 0x23425b9ceed1061 0x11e25bdc8a51b1a) (w 0x55c3964b878742 0x5541784b8f829e 0x19145dec329174f 0x2dca5ecc5830b0e)))) (q (q (q (w 0x2dce0aa8b911482 0x22543ff836f1a95 0x48c5c785ef14fe 0x2c7c5ec47ff8562) (w 0x231c104857d172a 0x20c43ff8dc905e6 0xac42c18b73117a 0x2bba3ffc7e1114a)) (q (w 0x2f6444a80d7126e 0xac42c08b331316 0x1ffc46a815511a2 0x10bc5ee47ff914a) (w 0x22545648b40918f 0x16044898b4094ff 0x2bbe51784449227 0x135c0aa83cf14fd))) (q (q (w 0x1ffc46889131096 0x2d543f08b7b1166 0x133e43188a5099e 0x16621edc3db010d) (w 0x266c44943d987b2 0x38ec24284df0892 0xe823ffc1591132 0x2272489c4750a0a)) (q (w 0x2d8454b4a7f95f2 0x15dc17985bd08de 0x82c4a64b1f8aea 0x11c0534337866e) (w 0x5a40e189a30816 0x29e38b8898808f 0x22a44fd81af1b81 0x12c429880a70016))))))) (q (q (q (q (q (q (w 0xec0b140a799fe 0xd261458348835f 0x308a205c05705ed 0x10142ee494d86de) (w 0x156413182029347 0x209c00588288407 0x2d0600588a893f7 0x2d561fe800d0741)) (q (w 0x112a053c4eb014d 0x1adc07681630036 0x2dce3a889750eb6 0x15ca505c4b71415) (w 0x5722e3c5c7072e 0x8a25bdc161002e 0x1b725c7c20d072a 0x30625cacd3b17fe))) (q (q (w 0x33640ae81630076 0x156c014823297b3 0x15c711423383f6 0x17ec6bd4bdf9d16) (w 0x8045c28a6497db 0x30160c4832497df 0x11c2181c3030649 0x1c2a605c36306ca)) (q (w 0x106c51b4c1998d6 0x137c75c889c946f 0x28ae26f8a2b09ae 0xae414f81df0e99) (w 0x5044e282f11ce2 0x1d3c3ff8a7e83bf 0x77c19481410a2e 0x74405d41df8c0a)))) (q (q (q (w 0x1eec03b823904c6 0x77a131c4110836 0xa7c41382631456 0x223c41381411726) (w 0x38ec30241df864e 0x1b7a0efc15903be 0x27d465f874b0932 0x1ab41f988f91206)) (q (w 0x23f40b086b30d5e 0xe342be853b0ac2 0x126614f8eee84c7 0x1bdc2af47bb9cc2) (w 0xb2416181e70bce 0xef41ef8e4a8def 0x240c49f874a8fff 0x57435786ad13a2))) (q (q (w 0x16bc2ed49c581ce 0x28ae2ce8d128b5f 0x10d40a489131589 0xe2c1d8491388fe) (w 0x197c5be4c1b999a 0x3dc3544b7d8c2a 0x26ca613c2a701c6 0x38c55643f787ee)) (q (w 0x30b620a89b2955b 0x15ae10683910ad5 0x11dc67084070381 0x17cc2e08b869877) (w 0xe825c3c6570cb2 0x324c4914c4f87fa 0x18861e3862098af 0x14c24bec4f312f9))))) (q (q (q (q (w 0x12bc2984c6987c2 0x31ae21a8cee8a63 0x27ca636c15501a1 0x35f24f9c4830286) (w 0x3b43404c71854e 0x23c0d340dd81ba 0x11740968ad2834f 0x122c1e6445d8bd2)) (q (w 0x187413d8572879b 0x35842dd85f10c36 0x1794232427b8cce 0x17942f1885098e7) (w 0x17c41f28a6a8bc7 0x3fc087875e90a3 0x4ec0a2875e94d7 0x1bc03a875e98f3))) (q (q (w 0x321606d86769907 0x21545f18e7501f5 0x9f460b4c8785b6 0x2bb41634c178a76) (w 0x243476142c78de2 0x25c422146f193a2 0x22724b8c97511f2 0x295c1074c8f8cf2)) (q (w 0x240c4fa87211a82 0xe3429d87610ed2 0x1c861d282f2841f 0x1ab426c89f50dbd) (w 0x58447e8413082a 0xe342be85610d66 0x19c4e587c68d67 0x8a410486b300b6)))) (q (q (q (w 0x22ec3f48889025a 0xe34462857d090e 0x1ace44e847d115a 0x29b6032806114d9) (w 0x21ac648c3a51725 0x582359c6b31947 0x4b445d8cad9612 0x29441d585509973)) (q (w 0x241c60982950b2a 0x1abc35688f9121a 0xeec50d86eb02c2 0x104c20a868b037a) (w 0x237c44488d91972 0x202a375c12d1176 0x17ac29c82e50412 0x58435689070dd6))) (q (q (w 0x22b409688df0c02 0x202e0368a048dd7 0x179c0428e6f1495 0x21617382e50e6e) (w 0x1c04539897f140d 0x2c740c08197010a 0x32ec35c82f9100a 0x19ec340820908d2)) (q (w 0x18403282371bc6 0x1d7405e86eb00b6 0x1a2c15181bd1016 0x22b4096888911b2) (w 0x22ec46f86010f8e 0x7dc0f382cb0fd2 0x121c0fc88c503e2 0x21646f860508fa)))))) (q (q (q (q (q (w 0x1d74036821d1395 0x7dc3e380851376 0x106c0338cac810b 0x233c651812d010a) (w 0x11f445d88ad0d66 0x7dc0f88605090e 0x1fa4429889d03f2 0x2a6a042c8df191e)) (q (w 0xe5c5af40bd8c12 0x21604288388597 0x1d42018c0350061 0x2bec0b046b38de2) (w 0x155a375c12d149e 0x72c0d64a058b3e 0x29461498736940f 0xbba58ec67911bd))) (q (q (w 0x16e233ec7210cfa 0x27d453d897f198a 0x1e1452786ed0dea 0x38745c7820b0d02) (w 0x4b4153857d0a76 0x104c37c4a7b871a 0xaec0b04b5f89ba 0x2e3e030820d0577)) (q (w 0x17a43b982750ad9 0xcbc17486ff1956 0x9d6096820b198e 0x1804174c66f1175) (w 0x16e44e982628adb 0x2d5c536862f198a 0x14ec4fa88890afa 0x2dec06d8a7a8c5f)))) (q (q (q (w 0x2224317812d02ba 0xfc06d8e408c5f 0x1bac0ae82e516f6 0xe92375c2a7025a) (w 0x21ac10d84491cc2 0x22b431788cf0dd6 0x18be48189071112 0x1bae0a681530eb9)) (q (w 0x23140f38b330c5d 0xd3c1aa8273051e 0x1ad44bf870d0d16 0x1bcc37a89d10ece) (w 0x15b43f486010dda 0x237c0428839163a 0xa9433e456d913a 0x27943ae82c10432))) (q (q (w 0x79c16480e7100a 0x79c527886b074a 0x86c4b488ce8c5f 0xa942f682ef0412) (w 0x3bbc73881230582 0x18bc0f98a4f10d6 0x23142b68b33115a 0x20e458e87e903ce)) (q (w 0x15b644e88df010a 0x1a2c31385e50e95 0xfc7208a3b04a6 0x2dec1aa803f81b6) (w 0x1e8c172815d02c2 0x241c48186b50e1a 0x1bb437a89d10d1a 0x22b40cf832f149e))))) (q (q (q (q (w 0x222446c81230dd6 0xfa317c2a70fd2 0xb940ae816116f6 0x240c48382a7025a) (w 0x1e8c37a86b50dda 0xd3c1aa82730d1a 0x2fe201fc9d10e1a 0xf3c6bd84a30a0a)) (q (w 0x19f623e84351936 0x222446c803f149d 0x346c681403f8fd2 0x114426483eb023a) (w 0x141427f8bf90cba 0x11f421a83cf0cfa 0x79c317803f115a 0x21ac58e8601057a))) (q (q (w 0x15b40fd81f51922 0x237c44e80851072 0x128c201865c807f 0x21621a8cb108ea) (w 0x476202840908ed 0xfae030804102c1 0x102626484b70011 0xa52116c4bb0459)) (q (w 0x1a04373812b00ba 0xd3c13986e10db2 0x9cc132405d86aa 0x15b60e58b9c84cb) (w 0x6b60d4850b0359 0x114a285c4ff0cb9 0xdfc01b462f896e 0x10e40838452806f)))) (q (q (q (w 0x1b6612782c88cfb 0x3082373c4f51cd1 0xf1c26946eb8cce 0x179c6be46f3877a) (w 0x92a4b4c9530dff 0x25fc3b449d38516 0x221e212888693cb 0x28ee20d8b09177d)) (q (w 0x302a53dc1551b91 0x2c266588153029a 0x348a4bcc97918e9 0x9a44e94ab5956a) (w 0x274e18085e10bbe 0x128258ecb8100f5 0x12a42fe4b9d8b62 0x32606280c908e6))) (q (q (w 0x129404280cd0bf9 0x10d4064845308aa 0x167c68d40858a7e 0x198428c40c98cba) (w 0x1e0038084819b 0x21666a8daf0741 0x19ea252c15508f1 0x3702254c06500c2)) (q (w 0x180c42746618286 0x14a642285230a52 0x1982301c601109d 0x10d42384661890a) (w 0xf24429447188fa 0x14a420886030cc6 0x3022294c84f1e72 0x31b2301c5c10a06)))))))) (q (q (q (q (q (q (w 0x104c2874bf9839a 0x1cc5fb450f89c2 0x3b451e844297ef 0x302e1cd847481db) (w 0x304e15c814f05e5 0x16cc47188b50e51 0x4445d548b589be 0xf3c06283629757)) (q (w 0x2baa610c4711b12 0x2f4c3944aeb896e 0x194625b865098db 0x323e10d8e030935) (w 0x30aa648cc950a25 0x197c65b4c9b86fe 0x37ec1458a389947 0x28e632f86150cae))) (q (q (w 0x1a3407a8a2f1515 0x28be3a889750eb6 0x2fa655cd6b08a5 0xfa41c140bf8a7e) (w 0x3ac642402f805e 0x1c2626f870887d3 0x976180825d0501 0x7dc10d87eb14a5)) (q (w 0x1b7e2b086de8503 0x117c1de83fd0b5d 0x17e465d829903ca 0x22d222fcb3300f6) (w 0x119c1b984310d42 0x1dc465f854f11c6 0x1ea43d588f91462 0x9241c6853b09be)))) (q (q (q (w 0xdcc58b42498afa 0x32fc0208431116a 0x2dfc4718b5708ce 0x137c1c682490afa) (w 0x1c7451887a911f2 0x92629d87ab0ee2 0x1dc43e9856113ce 0x100c65045af8f56)) (q (w 0x17a46e94403952e 0x205414582f68d43 0xc04169428b843e 0x33c47547718562) (w 0x23aa065c0cb0ee2 0xc1418489cd018a 0xac429f80cb0bfa 0xb5c083880c818b))) (q (q (w 0x92c0ff855904d2 0x314158853f043e 0x32c158864a8197 0x156413482d68197) (w 0x52c14540cf83fe 0x31406580cf0496 0x2e32062c2b10a7e 0x33a065c201101a)) (q (w 0xac429f81ff101a 0xa2e1588ba8819f 0x31414585c90e5d 0x32e158853f0196) (w 0x10dc32e8a050019 0x15417b83090bfa 0x92c1588571152e 0x32c29f8c591a22))))) (q (q (q (q (w 0x29941b0428b8b7a 0x37ac397464b8ab6 0x15dc110864b0402 0x32c29f80c50516) (w 0xd8c100864a8517 0x14fc2ba85730442 0x32e14580cb018a 0x31432581f918c1)) (q (w 0xe6c71a428b8a7e 0xdf42de80088c97 0x31842ad477186c2 0x33c1258a2d0ee2) (w 0x15dc6f58573043e 0x192c14580c50562 0x92a10fc53f0196 0xdf40048a2d18b2))) (q (q (w 0x33c1b182010ab6 0x192c14580c50562 0x32c10f83970a7e 0x1f5c00587d8818b) (w 0x2b2c07a8aec8197 0x80632e8556819f 0x200210fc42b16e1 0x226442788dd1596)) (q (w 0xdf65a088988517 0x291a2bbc2b70f4d 0xf544d94771820e 0xd541a7862d04e6) (w 0x58a1eacd3b17fe 0x35d451547a781ce 0x29da3f5c59d1a36 0x357c41f8575042e)))) (q (q (q (w 0x205629f81f9101a 0x2b8a41fc13f139d 0x3c1c17248b583b6 0x3b422549cd85c6) (w 0x12bc25d879681db 0x12ee25e880e895f 0x31e21edc25907b5 0x13d446d480f8292)) (q (w 0x198627f866091b7 0x19223b8c1130ee1 0x46c5f74649898a 0x279e32f8c4c939f) (w 0x16b2502c43715d5 0x45c01b44cd899a 0x16b612e89d2806f 0x342371c5830dc5))) (q (q (w 0xf9c3ff40d1839a 0x1ffe1c48b5e87cf 0x222a4b8c36f12e1 0x4a45c7435b86b6) (w 0x274e5fe8b949117 0x1172523c7d3184d 0x2ff41ea445d86ba 0x1bc42c88d6e87ab)) (q (w 0x2b2e48683690c5a 0xdc6333861b06e1 0x15d2571c33d1759 0x9fe2f88aa704fe) (w 0x2bae1c180290471 0x14fc76e81f915a1 0xa42e7823895a3 0x7e456888150ab2)))))) (q (q (q (q (q (w 0x2e2a40ac53f1dba 0x18343144ad1847e 0x2284005889095db 0x5840948f16962f) (w 0xeec2548b4182c6 0x1f8a5afc4e1192a 0x19403086831e2e 0x4b467947e39682)) (q (w 0x2e2e127854c9683 0x34da5c6c4f31b05 0x393c5f44b8f8cda 0x4146d14b958662) (w 0x13d46348b6a97df 0x5e402686e696d7 0x27cc24181d316ea 0x13d432446e78286))) (q (q (w 0x2ff6757824a8c93 0x2ff2613c01113d2 0x309a5fec5f9056e 0xafa613c2f1056e) (w 0x14c215fc5010396 0x14344df453189de 0x318663b8e68989b 0x12b60c384b30959)) (q (w 0x2c7a327c0730c9d 0x313446e4b1f8436 0xe540988b46989b 0x198c2dd8b1c968f) (w 0x186c2808656963b 0x27d447286de98d3 0x23540094c779206 0xe9c2884c79906e)))) (q (q (q (w 0x25d44818751164e 0x2c9a288c4df0e66 0x110c1d183ab12b2 0xe8e26f842b0a22) (w 0x22e21d5caf911b9 0x238463c8c4d0746 0x19e444d43a38756 0x22e21d5c8dd0746)) (q (w 0x21e43ca4511989a 0x1e5641b811302f6 0x21e60a183ab1155 0x44c5d580271241) (w 0x5dc6e78c60804f 0x128c379830b10f2 0x144428684351896 0x27043ca81cb0226))) (q (q (w 0x23720bbc3ab1156 0x21ba0bbc1770916 0x10f4342818917b6 0x74441f43ab856a) (w 0x22ac59c88dc8947 0x5de0bb889b0746 0x1114216842f06b1 0xac417946858896)) (q (w 0x1e562658c448de7 0x20fe65f85e91565 0xeec6f386ab0269 0x1aae2f6842d085e) (w 0x162a437c6091659 0xab46be487989be 0x111e096844692b3 0x241c4818a8305c5))))) (q (q (q (q (w 0x2c9e1bd84589507 0x1b825b7c1cf16dd 0x1adc3f140dd81ba 0x308463a4bab8e7a) (w 0x25fc3844c21886a 0x3ce2384c70b0e26 0x210c59d8845167e 0x25464a88605090a)) (q (w 0x207c28fc51f0891 0x88c42988791076 0x21143e78f391086 0x2e7403d4c459676) (w 0x2114289874f126e 0x1a3a5cecf391676 0x39843c84c4b8ea2 0x86c5c98c13053e))) (q (q (w 0x1f8c1dd4c4d82aa 0x1ea435b88f518c3 0x212c41d8be90f5e 0x31e679c860b107a) (w 0x31363258c4d103d 0x210403d85b118f2 0x11f45ce84db09c2 0x2cec42287cf0c0a)) (q (w 0x2f943478b5e98f3 0x1eb438186b712fe 0x20ec1988be90f5e 0x3ce4305883d1096) (w 0x313459d884509b6 0x2cec4228d270b62 0x181423e8841173a 0x214c63c88470f9e)))) (q (q (q (w 0x2f323d6c223188a 0x119c1b98231074e 0x1ed4518835b0546 0x1d8420d87ab0e52) (w 0xce447781bd122a 0x1ffc30584df051a 0x3c2c09188530652 0x180410d84490cc6)) (q (w 0x2cec422883d1096 0x211c40f88431e72 0xa3c3a78a088673 0x135c19483531bee) (w 0x198c64585bb163a 0xce441d887910a6 0x21143e78f391086 0x55400843399676))) (q (w 0x214c51283311076 0x28921a9cf3915f2 0x2be442983530652 0x14e429f83391e72) (w 0xce64a887ad0bf2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11438305440071300866067),(1,1805979735667294212),(3,69823915677937673894011027),(4,119860593524869),(5,16979255381),(6,119860593524871),(7,119860593524883),(8,124807321936022),(9,761166618121920597),(17,139650191917119),(19,7969952806079227306117),(22,62870636617056572025143429),(23,14228693133),(24,990910679572848773),(27,69218862224589580804358277),(30,1139537711398584407),(31,139649050722388),(34,3726634162789846261780),(35,4401753353801517744990785513848969),(46,53174799168555242284179674803720044548),(49,9445881522749269713084),(56,65287897906426778783719557),(61,1121527164602957921),(63,3726625153939578953733),(65,25388807397082652290990086),(66,77077507502626044578029774),(75,515044718533180521813973803150),(76,1216014784571498502),(80,102266125279367),(82,8301967182757513920662),(83,9445872500154771898583),(90,62870636581021727692275848),(91,7010614031154278482062),(94,16845348926),(95,1139537714687090857),(97,6896232216620433909786073026838532),(98,127008962437301),(99,56825896815999337094086789),(100,8523427206229543993549),(101,1139528367697231896),(102,436893145997950996),(103,68725181423645),(104,8191178622027387027601),(105,138551150149788),(110,2150145887743171632728846970822662),(118,841831266384576189692098322438),(125,207993875794555023565875363844),(132,32947139744644019507281964),(142,1076479072627450006),(144,954862087519248519),(153,15237573608719084118071),(154,767606847874518221259964350482),(158,7969961813278951940243),(175,8707903660211597377704),(178,96218610188421),(187,138550613057660),(191,1270064574820999191),(207,391847256133115929),(208,572025878663061559),(211,56825896815999337094086801),(214,623988277361513036796581281932),(215,1261021641102753799),(217,1148538315932745878),(222,53332421566486),(223,860257356004204638),(239,1121512867729973332),(240,23623114769),(241,14093884498193632993367),(242,127006881996969),(246,1315079681447600132),(247,1315106069726666756),(256,8707894651365021622478),(257,8707894651362471116941),(258,235303877386260),(259,4685909891718528278550),(263,7241077751165384189684190292418566),(264,1324114368627269638),(271,391859900382593053),(273,140204444541154),(276,31435871731111196889497625),(278,9445746394417000456352),(281,8449626696043126374533),(286,1806001728584532012),(289,959370086871089305),(291,38387896242242555199545369),(292,7768477352751411295588703221243970),(293,12483674284),(301,103366375415972),(302,12819341489),(303,1139547059999383758),(305,2555893126203498307715122164056072),(306,38085074311363111414013996),(309,71635791567149200395419796),(314,31133049903827740552192025),(317,1148544913673797801),(318,13208337187768711503919),(319,9408970011955728621740),(320,1040432131384615045),(322,16980377696),(323,140753327480999),(324,67103500263154165560295572),(325,9298276022417515315250),(326,124830114095224165166227543),(333,5152286701149666038394332898271368),(336,1148557008301686965),(343,1396163716931960851),(349,2029367048981818032136),(351,9408825870374407446678),(354,572008833883742228),(355,562996686222557204),(357,127008962699471),(358,1878047778421514265),(366,115465033918153988346667033),(372,1157564758922084448),(373,11363577185613537116185),(382,155039394127890),(383,15385134030717125541914),(385,1135011021490192539),(389,968391031027835033),(390,1153061707239088283),(391,136349105725449),(394,123624471449218656481148945),(398,1139534415682830481),(399,792374722761754633654071697433),(401,1031448573240713380),(403,16711950489),(411,314473646274736963223181254703),(412,136904701280308),(414,140200551833772),(415,756690509506453525),(420,1144045709810942134),(421,20737146928),(427,80273342496835),(428,32039855016569794759639046),(431,896320791733649543),(432,108311694327940),(433,109411205955716),(434,116008275722372),(435,124804368744580),(440,140203236532443),(442,1139536614907412644),(446,139104865665236),(448,125358554316997),(449,116561924366468),(450,125358017388676),(462,9187519006129589231785),(463,68010194893611054185111712),(464,126457663250566),(465,138546787311701),(466,1144014920800567422),(469,9298127386585368526995),(470,1261052430515380244),(476,77379554490089513927573649),(477,15053020595190753755202),(479,112709740839044),(481,32644834507279763107266628),(482,113809252466820),(484,69827377766480),(485,120406322233476),(486,5111783781967674704429161278636185),(487,1121518367436087446),(490,114859759342596382591139906),(492,1639370194458026028),(493,1207024624592855044),(494,15385147562957692182545),(497,9445872495206566863053),(499,9371981930071911170222),(500,14499438108649850052614),(501,153934245339143),(504,563017030409298002),(507,2150170653798176453410861072367660),(508,391859900516835353),(509,1013428674756812935),(511,42207532655818064223487422742362464392),(512,1117024113858846924),(513,9408965495159814340742),(516,995412629462950021),(517,7342659925882862485639),(518,76774980719650129333895310),(519,127008023109777),(523,1144039658134085701),(527,77380403053827703516528797),(543,1148557008100360349),(547,1445703312832929799),(548,1040449173949063318),(558,257522661590274382982602235927),(559,343046002905460259561503988127787908309089),(561,1022608294668062850242652594198),(564,1040433780048076967),(565,13134550210374361849892),(568,1121518367436087494),(588,105015642824873),(589,1040432130780610710),(592,1720444885033402462),(593,84122572824711),(594,999917328870719671),(595,343040685466027991641699281211697637982344),(596,1787965337627672585),(597,57430728741723228793978967),(598,9224385468831423414429),(599,1117016417478811854),(605,1139534415615606868),(609,1117016417478754461),(614,9445872489157440684189),(615,7181353014),(616,116561924366471),(627,423386195406520339),(628,311992929939422362203222278210),(645,8449613206687674122437),(647,193522570109007),(648,16912449632),(650,209463475421264),(653,1153061707440382105),(654,34086538346504),(655,1040455773099319465),(656,8302003222551192674454),(658,81922005573685),(659,176480810377236),(660,121510062096436),(661,100617260753062),(663,572025877857714244),(664,9445746396066469290144),(665,9445746397716005126289),(667,139103322153113),(670,9445881507354093748381),(672,15436906723),(677,7859114702455671259283),(681,463926292795531286),(682,139102516584605),(686,815247201072816281),(693,13208364209916567019527),(694,999920074092650643),(695,3726679203735935795280),(699,860288146155643045),(701,7748727289405614060789395989651518),(706,1603340298196131925),(708,6510329904),(709,4686035996358532849689),(710,3468379737509561810964),(711,170977615298596),(716,1639370194458083372),(717,7139722654736088710972879837610028),(724,3800421137435417001991),(726,140751448563901),(727,948300458099523999769880616984),(731,1648378493358686254),(732,1648386740299874350),(738,1153051260939264175),(739,1148544913740849359),(740,8523220013704153186436),(741,1144045712428351662),(747,1819630179841818668),(753,554002134774620245),(759,959366238378991749),(767,17114800344),(769,140204712845519),(771,126457663250575),(779,1139532766214004893),(784,1144052860663226554),(791,8080646798916378140820),(792,1139529467276009619),(796,16711483518),(799,1153060607593136285),(801,124830113842983000930181145),(803,1720444882952609847),(804,1139534415212552337),(805,1040455773166428295),(806,9408839379524223475862),(807,76169078905243975587799164),(808,8080633258976881049740),(814,1031444175731146949),(816,136903896260761),(818,968374537145360519),(825,1751936540138848260),(826,68916889267328125742186644),(827,1769950938648330244),(828,16711852185),(829,1787965337157812228),(830,990910679572979859),(831,1751958533056086060),(832,1823994134176776196),(833,1842008532686258180),(834,12544263398417475207174),(835,229256563433492),(836,436900846740488214),(837,141303955308668),(838,3547445),(839,23623114829),(840,238718269719232532),(845,3481873),(846,25388475337673277540737030),(847,3252501),(848,257522056610770156716539805716),(849,3318037),(850,3186967),(851,2629943),(852,51509329287318229683920247373133037572),(853,3456788386828657865528419853499010030175092760),(856,3449113),(857,194072191344676),(858,3514649),(859,3547417),(862,3318043),(863,3350811),(864,2629917),(865,25692699239112873404039188),(866,3514653),(867,3547421),(869,3252517),(871,3350821),(873,3252519),(874,89168609670513698986409990),(875,3350823),(876,1387137825576951828),(877,14352044320389790793794),(878,1783483730447679532),(879,7261414630130764430353781572075586),(880,1819512527466643500),(881,4095636594410358423596),(882,3910970979345934680080),(883,123709488218265),(885,1148544913673683120),(887,194072191344660),(888,229256563433508),(889,100617462005910),(891,114859317089171251877290004),(892,3579091736498750930966),(894,1540282755446136851),(895,67624126308374),(897,3547447),(898,14794766178158820032578),(899,1148548762098712766),(900,1445725305884565583),(906,3547457),(907,1153060607526371541),(910,3449161),(911,3481929),(912,9371770246043937046654),(914,14942340130748496445506),(915,9408852905718818726041),(916,14610298737421724516418),(917,1117016417277452492),(918,80273342496875),(919,92368775725188),(920,1026900988382969956),(922,563009333827903570),(923,1819512527802261548),(925,68725181423636),(927,51682885181447),(929,572010484829044758),(931,262474421489161483201370275844),(933,1540287703248683030),(934,954843394345042004),(939,6510215216),(940,1134987379439861884),(942,1143994578694602878),(943,963850593599782998),(945,15385071003414905397316),(946,3449189),(947,3481957),(950,1616849445528829960),(952,959366236432547864),(953,3481959),(957,127001042673703),(960,15089733919008555704326),(961,819735405523927094),(964,1035908187637710950),(965,1860053722890649650),(966,684627416702812184),(967,1008886589873487968),(968,810728206269186100),(969,1139534415213011092),(970,9335020892328060952733),(971,136354073264332),(973,140203706269883),(974,1116993323170717828),(978,3137845),(979,1261037034668236808),(988,1040455772025577641),(989,860288145484464261),(992,1441321209106374676),(996,6678405983748827086872),(997,999917328870719511),(1001,548888),(1002,8191286718314249896081),(1009,15090697706923750776857),(1013,1139537714687484116),(1015,810733700538114069),(1016,77380403053827704187617437),(1017,881501563393400308432514744324),(1023,53332153065494),(1027,100617059377302),(1028,238710573137821704),(1029,1040428282288414855),(1030,1031448573710205077),(1031,824242854582845526),(1032,539799287857172058024212349070),(1033,1125997773176488068),(1034,9298199470571846541481),(1035,247727118241415188),(1036,391843407707971604),(1037,972895727549358228),(1038,116561924366501),(1042,136901412503606),(1049,14093884496543895789647),(1055,107606942294679253848596557),(1062,1878056575655387161),(1064,1139535514053419196),(1066,1491011),(1067,1153052361860325581),(1074,186923755462741),(1079,1148548761762848891),(1081,1148555905836744852),(1083,99516809379987),(1084,4686035998007800291353),(1085,1148518522240204950),(1086,959359089875525766),(1087,1035926876180766772),(1089,136349240836228),(1091,1153060606586519697),(1093,463901001544572935),(1099,117110270566547),(1107,163422896224259102404061036553),(1114,9408852909568585605265),(1119,15089828501747556081668),(1123,212951379493209001652161396740),(1124,9445881522746249633949),(1129,140204712927415),(1131,2621631),(1133,123709488275639),(1137,1540287703718486098),(1138,12618036870511105556559),(1139,9335043388883103547537),(1140,99517413433477),(1141,104465887043734),(1142,846776247090651269),(1143,1720444885033271358),(1144,8707894643667500302468),(1145,6383316631413488566420),(1146,1878069770868924493),(1147,7674566190327542120583),(1148,3416421),(1149,1139537711398125655),(1150,3468379737509561810952),(1151,1139531116745236676),(1152,1387155418165714969),(1153,3383639),(1154,140754602811564),(1155,3383607),(1156,2287643984011888607240),(1157,3136225745947647483926),(1158,3416445),(1159,4685936918815998140441),(1160,194072191909996),(1161,8486470664936548933766),(1163,936844940499099784),(1164,131401304367238),(1165,130857387319462),(1166,1261055728110739476),(1167,1148554810150863059),(1168,116010624778388),(1169,1819524075560099884),(1170,391843407708004377),(1171,1860056471401062422),(1172,8449599696438547423365),(1173,1540282755446104086),(1174,1396149973036736534),(1175,3468379728163712974868),(1176,186922815889428),(1177,140202162692249),(1178,972895731307806868),(1179,3383679),(1180,1153060608197550268),(1181,84122774044758),(1182,1387137825643929625),(1183,1387154318519672857),(1184,1143993478645227529),(1185,515045625780947561594479673489),(1186,13208364209916567396422),(1187,3416349),(1188,2892061),(1189,8302025742199402438809),(1190,13134568226422474448981),(1191,238718269987700756),(1192,136901278507060),(1193,68727664902206),(1194,8191075030989150511246),(1195,9445881522749135487159),(1196,34088820334614),(1197,3137889),(1198,4685968444013859700798),(1199,1148557005885464733),(1200,1153061707843354796),(1201,20737663098),(1202,176478126587984),(1203,436900846270660656),(1204,563009331210412054),(1205,136904231075936),(1206,138555176239228),(1207,140200014823574),(1208,1878058225996832804),(1209,140200014921878),(1210,3416405),(1211,815247201408360596),(1212,4624924244112600478662396315099268),(1213,1860056472475123774),(1214,1148541614467752086),(1215,3514721),(1216,7748194942240954539450896461873196),(1217,34088417640484),(1218,3449173),(1219,1013428677844287638),(1220,1153045214430691535),(1221,100617461874836),(1222,1720444885033402430),(1223,71939609054679745840750600),(1224,140200014946454),(1225,14647106643980540108804),(1226,1720444884831944759),(1227,1720444885033271351),(1228,1040449722765156487),(1229,15237582618667923464254),(1230,1148517422460141725),(1231,27985436797),(1232,14610298722576773791788),(1233,9445795929614452318384),(1234,572025877991956500),(1235,707149264204234888),(1236,8191061518541202309262),(1237,1387138925356941332),(1238,756688860037677108),(1239,1153060608197492924),(1240,17114325164),(1241,262470492037476332793191841836),(1242,136904499511396),(1243,824256599686299783),(1244,103366241001619),(1245,117110606307475),(1246,104465887019161),(1247,138555176222816),(1248,990910129817165977),(1249,4612235505416387600413),(1250,3800421121490753363990),(1251,1153060607526084765),(1252,7969700589106596216967),(1253,92919873806472),(1254,93702598165046504173256710),(1255,125908377051269),(1256,3416373),(1257,1783634381123854382),(1258,1153060606586618013),(1259,7674624745369370738828),(1260,1535774205734699037),(1261,8412634140247971733645),(1262,30830043577577798159638532),(1263,8191178622027588354190),(1264,123314344747334449559617602),(1265,7748456756011550802067),(1266,2924897),(1267,140204712624301),(1268,855784546259771542),(1269,1445725307562475582),(1270,436895898468384788),(1271,3514709),(1272,116561924366473),(1273,123709488152729),(1274,3383655),(1275,1720444883154198590),(1276,116010759012502),(1277,139102583947432),(1278,77380587521269540660576461),(1279,1878047778421514260),(1280,1148557008301629628),(1281,1148541614534819993),(1282,1126021967331893405),(1283,8117414155484080013452),(1285,140202431127709),(1286,463926293265309781),(1287,2547774),(1288,103374595022295088895549462),(1289,4612235486722340921369),(1290,3121509),(1291,140753461944496),(1292,1040449173949046870),(1293,26389956968456),(1294,572025875844186150),(1295,1396185707164614694),(1296,3375166),(1297,69822679760934),(1298,8523849790),(1299,1153060607593250989),(1300,16711483488),(1301,139103724937380),(1302,1017933926738911410),(1303,194069506990109),(1305,3837359668177857445896),(1306,468427692929761288),(1307,3837359668177185939464),(1308,140204712902876),(1309,53327991832593),(1310,32039670540121858879045636),(1311,69823731201487537983512728),(1312,139100905971886),(1313,468427692929744904),(1314,186926976639044),(1315,6287759928510736227634058669236230),(1316,25703735421),(1317,68727664812126),(1318,68727664812112),(1319,169328482099236),(1320,14905446627756126642193),(1321,100617461989524),(1322,2072744),(1323,12101532542244747419653),(1324,3837377678728411873288),(1325,1121519466880598168),(1326,1540282755445891091),(1327,122414069709916001290829830),(1328,792726454156796037),(1329,139102919516317),(1330,1031448573777313925),(1331,1396149973036736550),(1332,139100905914525),(1333,7896021699202881994838),(1334,8376892688969767052951997208797193),(1335,9482657902458339401864),(1336,1126024165952250003),(1337,3514711),(1338,229256563695684),(1339,103915996954781),(1340,9298019300196190748820),(1341,1040449723704950953),(1342,1148518521837527190),(1343,136903425769556),(1344,27649646686),(1345,15237402456538739040278),(1346,436900846740586566),(1347,572010484829167686),(1348,1396185707164639270),(1349,1531270608053510173),(1350,25502408829),(1351,68726725288016),(1352,2891838),(1353,6510329918),(1354,2150158270771006118239079124811820),(1355,117661570228358),(1356,1540282755446382662),(1357,8389607486),(1358,34088417640468),(1359,9445804942310728138925),(1360,140753461969069),(1361,8523849783),(1362,102266461036689),(1363,140204578291884),(1364,572025875844210726),(1365,6715317487940734992405),(1366,14647097636781151133702),(1367,153941761531912),(1368,186923755413524),(1369,186923755413586),(1370,1715926989069852697),(1371,136349710737540),(1372,1711554783766814740),(1373,1387155418165714973),(1374,7159948112750666827515162131636233),(1375,100616992293017),(1376,136354543165644),(1377,572010484829167636),(1378,999917329071923353),(1379,1026919676791791668),(1380,68725181423641),(1381,1878126947084050485),(1382,115457101795687044351639596),(1383,1139547060267884750),(1384,138551150108828),(1385,17282053276058650089243089998113587225),(1386,810740300292726809),(1387,229256563998828),(1388,1531271707766267929),(1389,1139534415078293528),(1390,1026920776303419446),(1391,69827377422384),(1392,21476286526),(1393,1153061707239055532),(1394,139104932864213),(1395,1153061709319774398),(1396,140202833838225),(1397,7822338329890541346980),(1398,25502392411),(1399,1531393203801333780),(1400,1148538865957093533),(1401,1143993478645817425),(1402,468427692929761348),(1403,382851049981132820),(1404,2089209),(1405,2531609),(1406,2924873),(1407,103366375415941),(1408,99517749108884),(1409,2072825),(1410,9224227824150620070045),(1411,92368640614409),(1412,1040453574210543748),(1413,436893145997934600),(1414,140754602934444),(1415,1130507972356915350),(1416,1031424932129742981),(1417,3210116319877456404500),(1418,1121513969187749985),(1419,1139536064413335652),(1420,8782535928677774487155115309834286),(1421,1139534415213011077),(1422,1148554809680838753),(1423,8523413694878892572841),(1424,8486430124843791212694),(1425,106398017173118717551386644),(1426,139103322087600),(1427,8117540287063461625989),(1428,1031441424804364421),(1429,1139534415548506272),(1430,1148555359906676919),(1431,1261037034399662085),(1432,257522661737848336671119294472),(1433,16711868629),(1434,34088551882790),(1435,69827377766494),(1436,16711868569),(1437,2040033),(1438,1144031964371361887),(1439,69827377766487),(1440,3579091736498885025817),(1441,1040457421293019271),(1442,196271215165548),(1443,257522661627167870578587910151),(1444,8117553784115428565140),(1445,140204712845493),(1446,1121515615502409814),(1447,1117010917370028164),(1448,1013431976379195590),(1449,1121512865716158548),(1450,1035947775090065607),(1451,1612349146651205719),(1452,1153061709118447806),(1453,572025877857714196),(1454,140204712976574),(1456,109413689344135),(1457,314470321470415540720478142508),(1458,968389378672681031),(1459,886437307940069363370683064418),(1460,972869339471618183),(1461,9445746394417134674080),(1462,9445746394417134690464),(1463,9445746394416664912029),(1464,382851051860410397),(1465,194069506760709),(1466,972865490711134341),(1467,16711950552),(1468,1148554259522642124),(1469,153933305790469),(1470,140204712960188),(1471,1612345298226176038),(1472,1153061708313157822),(1473,124807187701924),(1474,124806717800596),(1475,633902377621617324592161013894),(1476,7674638256168252801159),(1477,107598382910851810972803117),(1478,9408852906269715611783),(1479,1139540463198052540),(1480,100617462079638),(1481,100616858050710),(1482,69827176546359),(1483,1040455771220181161),(1484,8301827554674377588872),(1485,824258248953725061),(1487,127008761045158),(1488,140203236532407),(1489,954848893111279751),(1490,104465887043719),(1491,118210252169394),(1492,1040457420286345351),(1493,15090972426501020377113),(1494,1153061707239112876),(1495,140200014921881),(1496,1139548709937578153),(1497,1153061707238981804),(1498,1135032458745126981),(1499,104465887043737),(1500,9445746397716005191887),(1501,1148541614803321039),(1502,118209782366271),(1503,153933305774097),(1504,103366241173637),(1505,1531270607113789465),(1506,3579051200253008257049),(1507,154487088513044),(1508,382843353399721992),(1509,382843353668198408),(1511,69219341839931097863897173),(1512,118210252169397),(1513,14647012062339038109700),(1514,64079746868077093224218708),(1515,1139540462862303411),(1516,841883855432596264896902144020),(1517,118209647976595),(1518,25994340335139282386731012),(1519,140203236565127),(1520,69825498669118),(1521,1396163717401862163),(1522,1396149973036507155),(1523,193522570109019),(1524,1720444884832075831),(1525,9408956492909435797708),(1526,972894631259168916),(1527,990910679572783251),(1528,8117540287063797440645),(1529,136354408882380),(1530,14942159953224739758086),(1531,62870636635070971340005509),(1532,8191322743263783526545),(1533,564567156693471044646867304605),(1534,1031424931995697321),(1535,25502392379),(1536,136353871487108),(1537,761194658957279365),(1538,9298010288047657279635),(1539,4462662491399397460933783316537352),(1540,140204713033950),(1541,8523368657784918950023),(1542,10293760624173689438274),(1543,140204712902846),(1544,1139542110049312935),(1545,118209782268051),(1546,208915598712877),(1547,13209309965838315200559),(1548,1445725307562344510),(1549,108210962388052657274740804),(1550,1153061709319692471),(1551,1135029716073300092),(1552,75264044986226156643197060),(1553,13134568226422474448964),(1554,77380587498732848476881044),(1555,1031428780554789014),(1556,382851051994652701),(1557,990910129817288852),(1558,2150175605558518093897895155974188),(1559,14094897809210108289103),(1560,1711436586065633325),(1561,21475876923),(1562,108312969494662),(1563,1035927981732978822),(1564,12101532540045589946385),(1565,549710667369788644338594611334),(1566,208915598286893),(1567,1148555359436914878),(1568,990910129816895557),(1569,76170185763930494244798588),(1571,235853767778391),(1572,968378385771675814),(1573,27918082125),(1575,126457864577158),(1576,932341890627543180),(1577,1072086299601879153838980743174),(1578,269902968788186869195566759980),(1579,314468810091802611547632033836),(1580,127008761110703),(1581,140204712566957),(1582,981902380337037398),(1583,74961592143371466979074180),(1584,5679337159514763458467752835473433),(1585,2302014),(1586,1139547059999326365),(1587,9335115471767049961629),(1588,140754602909886),(1589,123709488275609),(1590,2150158270771006118240176891420676),(1591,8486322021958314688646),(1592,34088551882774),(1593,1540298698364862486),(1594,8412688192243149996164),(1595,68623951121052519097939784956891463746),(1597,572025878663118910),(1598,23623114831),(1599,9150557926050648621188),(1600,9187518998430524686487),(1601,7895967656007152246870),(1603,51509349614293674749765282574907785220),(1604,68916815471344631917691028),(1605,1148554809681100897),(1606,9445881514501657575622),(1607,8523220013704421712005),(1608,119696643221691613122756674),(1609,122408425186410819356295234),(1610,119688342092277903713206338),(1611,38386973864499874327928857),(1612,1004420928631717972),(1613,8449599695888791535749),(1614,1139547608681193629),(1615,140202162446517),(1617,140204712829133),(1618,3579091732646768836616),(1619,8523395679381877997718),(1620,959366236432547868),(1621,8117526774611486359576),(1623,436900846606368788),(1625,572025879535558750),(1626,1148556458747240655),(1629,959366238379032733),(1630,6493974569610130817159),(1631,13134644787616005505101),(1634,108211847831768195333365839),(1635,1396172513025081391),(1637,3456759802610970293228846808983953707041439748),(1639,7674638256168252850309),(1640,21475205137),(1641,28992069757),(1644,1531279404347629573),(1645,175926021578769),(1646,193520556818449),(1650,139104932864215),(1651,140204444491992),(1652,139104932864153),(1653,1153060609606852828),(1656,1143998428126150782),(1657,436900846740586518),(1658,69827377741886),(1659,68725987065939),(1660,4612122919273994035229),(1661,7969808679346279424133),(1663,16980582616),(1664,7969961814377993674887),(1665,1035946675980648595),(1666,972865490711117959),(1667,563003286044205078),(1669,119860593524904),(1670,62870636653085369849487496),(1672,125909249466541),(1673,129757876101284),(1674,572013784035156053),(1675,1031423831812808851),(1676,5903665252851260727429),(1677,129757876101316),(1678,972895731307823254),(1679,815243902068105350),(1680,959366237707739270),(1681,1531279404347662361),(1682,572024229395677246),(1683,1121527164602982497),(1684,37480722203628425615786021),(1688,3800484189481279455252),(1691,9445872506202488479932),(1693,208928685137965),(1694,1531276106215890964),(1697,1126026915805282482),(1698,169328482099220),(1699,990910679573217413),(1700,382843353399738388),(1701,382843353668198422),(1704,17114833071),(1707,140754602934447),(1710,14315015698960621871108),(1712,1153061709118496990),(1713,1153061707440578750),(1714,1387155418031472669),(1715,140754602811582),(1716,9335178530960543547549),(1717,119311306506264),(1720,2924853),(1721,972895731106570390),(1723,761192459732680849),(1725,972894631594926228),(1726,34088551858198),(1728,9445881507353825247377),(1729,999917878962176135),(1730,8191327264457945718919),(1731,999917878962151559),(1733,1040453574143393927),(1734,16711950551),(1735,139103590695076),(1736,972895731106242695),(1739,139104127328388),(1740,153933305790481),(1741,14093884498192760496183),(1743,968373436022988947),(1744,77380661308244735987212496),(1746,9445804952206936891567),(1747,127008962543780),(1748,1396185707164614678),(1749,1396185707164639254),(1750,11437553330685045284889),(1752,7563957791726800871560),(1754,1540287703248216083),(1755,21475876919),(1757,1153061706299728048),(1758,69521425955105635693084806),(1759,120411020517526),(1760,999919528296767638),(1762,140204712960220),(1765,959366238378950809),(1766,1013428675696337044),(1767,972885831676248197),(1769,257522057164172478927826354196),(1770,1031424932129874068),(1771,8449626718586067517589),(1774,1148517422661345425),(1777,127005338443912),(1778,140203236311206),(1782,15089819494550180372486),(1784,959366236768223379),(1787,15237433991081979469849),(1795,1878069767647412269),(1799,226507918942295),(1801,1153060607593193645),(1805,34086538362900),(1809,140203236565158),(1810,140204377366732),(1811,1148555359436914863),(1813,1008890439305035872),(1815,9445746397714998100125),(1816,1139534415213011140),(1820,824255500174696583),(1821,1121515609998917656),(1822,1157562007659970644),(1823,1116979029519540358),(1824,30830043577577798159613956),(1825,262463237744553761983627837444),(1826,1747451633954234372),(1827,136899399221272),(1828,1134986279256858705),(1830,3547198),(1831,3137598),(1832,981897982156111924),(1837,262470492037476332790507159556),(1840,96768366002309),(1841,562997787881807901),(1845,762601289780493551067883257862),(1846,1040455773166313607),(1847,119687567288493311217205314),(1849,1008906931979452512),(1853,968374537145335961),(1854,229254953082962),(1855,972865490711109768),(1856,100617260679321),(1857,7969952794534355206277),(1858,7305658333200229924999),(1859,116561924366485),(1860,129757741858853),(1861,140203236565190),(1862,5903665252851260653701),(1864,7969961814378463568008),(1866,77379554490085665703985309),(1867,8191327264456335212694),(1869,1315079681447600149),(1872,1153061709118447799),(1873,104465886945415),(1874,126457663250599),(1876,1135026966690889852),(1877,140200014921894),(1879,125909249401001),(1881,125907236135076),(1882,125907236135081),(1888,12544812874406124208152),(1891,8264952076524132671509),(1893,139103590449316),(1895,1540278906819895303),(1896,13134550211474074664996),(1899,88520954478620),(1902,1040457421158785193),(1904,6494042131851214160008),(1907,12483698857),(1910,1031427681043259561),(1911,12819292332),(1918,1387164214124494893),(1919,3136189716049103593478),(1921,1040432131384615062),(1929,1035951066040688711),(1935,46246947236024010383204373),(1936,9445746397716005118112),(1937,9335065933273747808416),(1938,67102135280663800793243798),(1946,136351724003460),(1948,136901278269492),(1949,1116978479696093205),(1952,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bd21a9c8f51895 0x1b7a1adc4130716 0x14e638c838b93ea 0x12a43f98433041d) (w 0x14e41da8a5700c2 0x14ec41e884b0e52 0x2cec422857d06b6 0x10542c983c2841f)) (q (w 0x13642188a848787 0xeec367820e8863 0x20f4425835b0786 0x3ce4218857d0a76) (w 0x28d2107cb3b108a 0x104c289812d157a 0x15f429d84dd0ffe 0x1d143b986de8787))) (q (q (w 0x36d425482628a73 0xeec39488bf0a72 0x83c1b683730786 0x3ce441e884b0862) (w 0x3b2107cb3b108a 0x290c3a8806112ea 0x2bf43f9436d8a32 0x1841c886cf076a)) (q (w 0x336443280ed0776 0xd4c29d883d1096 0x211479c857d06b6 0x2d9c2ed40ed9676) (w 0x308c2a7859103ce 0x1ccc39c89f50ece 0x1ed440f82a301da 0xd6c1b684110836)))) (q (q (q (w 0x11f44208ac706a6 0x25443e786051096 0x14ec79c8b3b108a 0xce442488470afa) (w 0x30c450a8c2281db 0x137c12489810b2a 0x83a124c57d0c16 0x25443e78f39167e)) (q (w 0x210c43f8b3b108a 0x211c19c884901da 0x21140df8c2681db 0x6fe79c860b1676) (w 0x7ec3da82a314c1 0x52c37c87910836 0x137c0df812302a2 0x20ec40f8b3b108a))) (q (q (w 0x2be4429860b048e 0x25443e78f3910fe 0xce44248b3b108a 0xf9c57541bf81da) (w 0x2e4c0fa8eb5053e 0x20ea107c155100e 0xce4429820f1546 0x6fc421847d01da)) (q (w 0x34a107cf390c0a 0x14a41ef8b5515e2 0xbc2f0847904da 0x7d475a829f0bee) (w 0x355c5d985a11d5e 0xce431181230a0e 0x210c23e866301da 0xbe79c8605037e))))) (q (q (q (q (w 0xf7c3f78af11ca1 0x17846a485c10a52 0xa7c2fb83690bb2 0x2ecc2d08eaf1d6a) (w 0x198c01785071aae 0x11f442089510f9e 0x3b430281bf1086 0x322a017c81f041e)) (q (w 0x23c4eb40ed89ae 0x83e6b98b20837f 0x1d1a123c3d50a31 0x19fa19cc46716f6) (w 0x12c113436d865e 0x187c7578b9686e7 0xbc42743918a7e 0xf0e2038606805f))) (q (q (w 0x3c82203c55f1141 0xd2c161452989ee 0x310a1a5c0f5054e 0x14fc6884539820e) (w 0xab419a82fe8a9f 0x375c16c42ff8c26 0x19b44fe43359706 0x2f8c19789a08c0f)) (q (w 0x1b3436586a301f2 0x2d22309c01f03de 0x4b410346a3896e 0x10942d183ec8d9f) (w 0x1d162818bea87db 0xba3b0c1471815 0x1794526477390e6 0x14643a889751516)))) (q (q (q (w 0x22ac1d1889a8f23 0x32523d6c9fb0f57 0x179469247b597a6 0x12b23e7c4df19e6) (w 0x13f46e044ad89de 0x201e63e8bd88fdf 0xbd240fc4f315c5 0x1f9a41dc04b0092)) (q (w 0x78c42d483d82ee 0x1564134826a9083 0x1fac675426b91e6 0x217205fc0bf1762) (w 0x1ea442047eb9676 0x2b243e88a751672 0x15641b481f9005e 0x88c43585cd0aae))) (q (q (w 0x1ec2d88b0310d2 0x2164300853f0fd6 0xbc15282c09083 0x79c0fc83911a86) (w 0x1564100868d089a 0x16f42e687af0aae 0x2c0c434886b03c6 0x14fc3f5807b0b62)) (q (w 0x1814420847d10b6 0x806410860115f2 0x181433c84850f55 0x11365fe8b1e8723) (w 0x14fc62c88370c0a 0x14fc62c844c8fd7 0x8841af8b42889b 0xae44c18c350652)))))) (q (q (q (q (q (w 0x79c062802f054a 0xca44f5834e8443 0x2ea41b0814b05e2 0xd401f860b0442) (w 0x16c42e685570ab2 0x2b2429f807b0446 0x88630080c5005e 0x1f5a1afc48b0f99)) (q (w 0x20121afc35f03be 0x1ea41f281e3140e 0xda401a8a750706 0x155c2ac815f0406) (w 0x1ec2d886010b9a 0x33c220853f0446 0x314017873b01ae 0x1fa452481e2806b))) (q (q (w 0x88c03d85b1006a 0x8843e640358a7e 0xd45a687eb089a 0x1fac226822106be) (w 0xe443f340358c0a 0x57e3598512819f 0xd61008b030069 0x28a2101c44d0c09)) (q (w 0xd61008203006a 0x17e43dc846f0a3d 0x181410d82ef05ea 0x2164009885a8403) (w 0x4e4318679090a 0x80e3fa800b0fed 0x56c25487ff0e51 0x323c2e4415b81b6)))) (q (q (q (w 0x2efc3df899902aa 0x1f6c763884d0d5e 0x304c4478b39057a 0x39ca110c21b1666) (w 0x88422482010f76 0x20ac10d8035115e 0x39cc781422190ba 0x884017882b0502)) (q (w 0x16ec5c0422190ba 0x2cec110435f8446 0x10ac26f856e8443 0xe441d38a868723) (w 0x2ce4302885b0026 0x1f44412867910b2 0x208401a885f0442 0x2ccc59f885a8027))) (q (q (w 0x1e821c8cac910b2 0x2fdc3c143a7988e 0x2f6c01c82a3039a 0x2aac2088a3d0f6e) (w 0x2acc66c81e10a1e 0xdbc1a9844b0a32 0xe9c42d8b3310b2 0x1e7c3d0898512fe)) (q (w 0xe44017815910c6 0x2a344124391904a 0x217c41080130722 0x3292009c221006a) (w 0x2c0c434403580ce 0x20a2009c0130723 0x2a343cc893703c6 0xe9e2048d4683c7))))) (q (q (q (q (w 0xf962de83970af1 0xd8a226cb150441 0x1ee432585d31cc2 0x304c300822100f6) (w 0x16c40f1446f8026 0x4c2fc807b0a3e 0x286400941e38442 0x78c0098e811672)) (q (w 0x110422641e39672 0x28941948bd0889b 0x4c3e68ad50a3f 0x29ec2fc846e8adf) (w 0x4c325c21b08df 0x78e0f1844d0ade 0x78c226cb33104d 0x1eec2e441e39052))) (q (q (w 0x11240a581510402 0x86c23780130436 0x20da0f1c1e30026 0x4c0f188ab0c96) (w 0x272a0f1c6010cd2 0x1d3c66e87c50c9e 0x137c10d828d0892 0x19a400981e308b6)) (q (w 0x19a441b82210c02 0x8840f18b3f0c02 0x1fd408a8bd483c7 0x50422488388443) (w 0x198c0f180131672 0x1264100428d8c02 0x20e410d803f0462 0x4c300866303c6)))) (q (q (q (w 0xac414087208403 0x86c1008ac9005e 0x1a2c14687e91072 0x4c300866303c6) (w 0x1d7407f8d768027 0x202c11c81f719e2 0x7843e382a300ee 0x231455989750ea2)) (q (w 0x11042868491102a 0xba4456842b0016 0xfe43f441e38c02 0x2b2c20b4201891a) (w 0x48c4e6428194ea 0x19dc3e386d11aee 0x1d043a88ecf03c2 0x38c07b82810df6))) (q (q (w 0xb6c42a873b01ae 0xa9c215800b0746 0xbc10088bb0922 0x1104009856103c6) (w 0x78e41c8605115a 0x2ac2100c217173d 0x231448086f513de 0x2b24470868b017e)) (q (w 0x4c41c844101de 0x2fc59c87e8817f 0x36340f140bf83c6 0xa3659c81e28503) (w 0x35c11b805b1791 0x17e42bc82d30ba6 0x1d7410e8e6d0736 0xeaa169c8ed1372))))))) (q (q (q (q (q (q (w 0xe6c118875d059e 0x7940b282991902 0xc5c53b831108d2 0xa343f481e305a6) (w 0x2fc01786011606 0x3b7420b41e39072 0xbc41c81e306d2 0xe7441c41e3817e)) (q (w 0x2fe05f802f0882 0x104c167caed048d 0x1e8430085190d16 0x25d44f787150ea2) (w 0x2fc4628d230e7a 0xa343f481e3100a 0xb6c42a82811176 0x41c16b40bf8026))) (q (q (w 0xbec4d941e3856a 0xa8c4a08a1a8503 0x82415d428d851e 0xaee11c823100b6) (w 0x1fa409682a7051a 0xe5c282847085a7 0xeae2e6855885d3 0xfe605f8b331139)) (q (w 0xa941598ee70575 0xa3410e82308577 0xb542f781070eba 0xfc169802f0576) (w 0x181424587e9025a 0xfe445680bf113a 0x2c9a05fc8390026 0x2c72146c0090812)))) (q (q (q (w 0x1c4c69d42bb8652 0xb4e35786b5121a 0x2fa1fcc32b12b1 0x9dc4ee444995f2) (w 0x4c41c7846684ef 0x2a7400f8992871f 0xb6c42a89831afa 0x2cfc41e4469854e)) (q (w 0x18043318b03017e 0x121c3ed8b330fb2 0xeaa237c7d70c0a 0xeae29f8d2703f2) (w 0x314c1a682711631 0x1ebc020812f0e2a 0xcc46cd8aa9040e 0xa9c3f38af9017e))) (q (q (w 0x1f6c237802f007a 0x2ccc30287d9090e 0x4c16d88550ac2 0x141c58442718fae) (w 0x15d42d88be8869b 0x28743cc8209126e 0x2d4a237c60b151a 0x366a238c2710cf2)) (q (w 0xcc4337888f1c9e 0x9c433c801308e2 0x7c34044718c02 0xb0c77e87370262) (w 0x299c17282af0582 0xb6c42a87030d1a 0x11c422442af854e 0x9c633c827088e3))))) (q (q (q (q (w 0x226a246c6791c8d 0x11c413884999606 0x11be23780be84e3 0x11c60098aa30891) (w 0x1eaa020c041148d 0x1104238856f9606 0x2be4237447184e2 0x4c2a881e7170a)) (q (w 0x2fc28786aa8aa3 0x15442c9859515f2 0x2ac42f685e901ae 0x26143b2897f0886) (w 0x1e8c3cf87a10e06 0x116c00982db10aa 0xe743ee836f0fc2 0x12043ed82710882))) (q (q (w 0xe762388b390c0a 0x391c1ce8a8d0891 0x11c21cec4711672 0x1046d544499b1a) (w 0x2aa454687a30e06 0x10417045518662 0x1c0c020c2a705c6 0xbc39d87a305c3)) (q (w 0x9c4238845b073a 0x346c76045c98026 0xb8439e844306d2 0x18b431485910bca) (w 0xe74017873b0b92 0x4c138847108b6 0x1f6c2a880bf0576 0x11c422d873b0892)))) (q (q (q (w 0x4c1ce802f04e2 0x9c62388b391c8e 0x9c43e642bb9056 0xe7419382ba873b) (w 0xe7613888288577 0x2fa224c4370c5d 0x5f40cb447181da 0xc8e1918da68b93)) (q (w 0xcc42f4cb1d017d 0xaec2f7c0130652 0x182c26f8d248c5f 0xe7415d8af9017e) (w 0x2ce43e642bb8c5e 0x1eb215dc2bb04e2 0x9c441b439d8916 0xdbc413462f8576))) (q (q (w 0x18be67f862e8c97 0x9c431784850739 0x9c613887cd0576 0x71604e83470389) (w 0x7144ce8a77034d 0xd920d3c1030306 0x2a8c4df42bb8012 0xe7619887ce868f)) (q (w 0x2482317c6431c1d 0xc65f8811b0062 0x15e2321c5090ca5 0xd1c009464f8736) (w 0x1aae096839c868f 0x2422191c53f0645 0x15cc10485f70f96 0xd7c05f45738af2)))))) (q (q (q (q (q (w 0xd7e00983290662 0x2be405f8623068d 0x1ace06b8e1a868f 0xd1e1a38b03137d) (w 0x2c0c0098aa3106d 0xd9a2f4c3470bd2 0x117c026849117b6 0x8042df8de302ca)) (q (w 0x56411f821703ca 0xbc581850d0c0a 0x1361a385e904e2 0x1ec1b3821d0c9d) (w 0x1ab426b897a82cb 0x16c0248163194e 0x79610e839b046e 0x2f2409284a91929))) (q (q (w 0xdbc1a98d491966 0x1cc43ac82210e5a 0x5942d885d303ca 0x46408a81030922) (w 0x2154026897701ae 0x1434302815905b6 0xbc58186010322 0x2fc009833104e2)) (q (w 0x1361a385e9163a 0xbc30083ab068d 0x1362f4804d0403 0x45408181650921) (w 0xbc13881590232 0xeae1a3850d0c0a 0x7dc2488bdb02c9 0x17e45c28b0108be)))) (q (q (q (w 0x9c40ac807b0756 0x2c0c1a3850d0c0a 0x204a0b2c201005e 0x454081849103ca) (w 0xacc18480d70232 0x16fc2e9834912ee 0x198c05f81650b62 0x1434302815905b6)) (q (w 0xbc300804d0652 0x59613883470026 0x3ec3808a730df9 0x194220815d190e) (w 0x263c39f84910d5a 0x215422d812d1bee 0x20a207dc15905b6 0x143430280fb0a0e))) (q (q (w 0x59402683290322 0x135c2dd801304e2 0x124207dc3471916 0xaea0f2c4370876) (w 0x2a8c00942bb801a 0x20da07dc0fb017e 0x15ca07dc0fb02ca 0x16f42078505160e)) (q (w 0x271c2488d0b147e 0x3ec3348c9d0aaa 0x1434302802f02b2 0x4c1388329068e) (w 0x2fa026c04d02ca 0x263c6fb85bb09be 0x3ee1a382710026 0x2fc07d866306bd))))) (q (q (q (q (w 0x24dc00082dd0952 0x21542b089071206 0x4c138834705b6 0x36425440fb8da6) (w 0x3ec356891d02c2 0x4b416d88550e52 0x1fb4418801304e2 0x3b449540fb809a)) (q (w 0x36403086d5139a 0x1adc481891d02c2 0x1d6c3a780bf0e06 0x6f407d868f0d56) (w 0x158409687ed0ffe 0x13400982db10aa 0x3b6414834704e2 0x2fc07dc60b1729))) (q (q (w 0x2c0c11185b1106e 0x596009853f1a4e 0x1ca42898be708e1 0x104c0328bd30ea2) (w 0x2f2c6a58975082a 0x20b43258d23178a 0x4c16d885502ca 0x1343f6883104e2)) (q (w 0x3b423e8827068e 0x161464840ed8c0a 0xebc3b387510952 0x1ce44ba8125082a) (w 0x2ac46a48bc913da 0x5961b782db10aa 0x5940748aa31005 0xb7455188c285bb)))) (q (q (q (w 0xc265518e3c85bb 0x11f43178aa31155 0x2c0c05f82dd0612 0x1814009820115f2) (w 0x18041a38271009a 0x1c5446b404d81da 0x8064ba868481db 0x322a16ec6a10d85)) (q (w 0x3902184c0bf1932 0x35f454e812501d6 0xa9c16d88550662 0xeae3868db6868f) (w 0x284a207cac91119 0x5400186bb05fa 0x6640ca81250252 0x1ad4362816302ba))) (q (q (w 0xb6c42a893d0dea 0x1340738013054e 0x25fc591400384e2 0xbf613886b513de) (w 0x226c17e86f51ac9 0x2c0c00982a70006 0xbf6026827101ce 0x24f437a86b50f4d)) (q (w 0x9c4009804d054e 0xbec7208a6688bf 0x65435c81810476 0xb6c42a812917a6) (w 0x1b14376890701ce 0x8ee153893d0dea 0x8ec17282771259 0x112c216842f0036)))))))) (q (q (q (q (q (q (q (w 0xb6c42a856116e2 0x27bc376890701ce 0x134153893d0dea 0x2fa00dc2710026) (w 0x22342408aa319ce 0x26fc22f801b111e 0x6e0098b0305fa 0x2ccc58180031155)) (q (w 0xba41d340038036 0x59200dc43508fa 0x1a2c329416581de 0x2fc03d85f1183e) (w 0x13458188c302ca 0x2fc2dd801304e2 0x134138801302ca 0x2c0c44d8b031186))) (q (q (w 0x27441d5407b9666 0x8cc2b8847882cb 0x3aa42e781e509fe 0x369c19185590706) (w 0x20dc0b282eb03ce 0x2fc198890b0246 0x4c0ac82230b7a 0x134581889b0a1a)) (q (w 0x9c4693853f0c0a 0x9c203dcb3300f6 0x59603d804d1592 0x7960b080db0951) (w 0x2434314860b0611 0x8ce2f7834f0e1a 0x2fa11dc01b0699 0x8cc23e8aa30bfe)))) (q (q (q (w 0x1ee03d801302ca 0x35c4ca87a51a89 0x6c6108c7509ae 0x134009847d086a) (w 0x2b24447401b8c16 0x13413880bf0036 0x379200dcb03137e 0x3584533846d0412)) (q (w 0x88c33185f106be 0x4c42686fb0bfe 0x59602688af04e2 0x594447847d0475) (w 0x6e6c687f90036 0x11bc00d853f0445 0x2c0c4df8013054e 0x1ec00d853f009a))) (q (q (w 0x164474440038006 0xd1a00dc9531306 0xcc46be82790252 0x1ee15380fb1552) (w 0x1342b08af9017e 0x9c458188ab0026 0x12a40b040038006 0x2be410380be81f7)) (q (w 0x4b4581804d137e 0x59600982710006 0x88e6d6899f0df5 0x2fc1388013009a) (w 0xe57c800302ca 0x14b429a81d909a9 0x21da009c3c7077a 0x534239404d820e))))) (q (q (q (q (w 0xcc463840bf887a 0xa9c1988a9c829b 0x8ce195836c82cb 0x8ee0e681411a31) (w 0x1142138cb4b005d 0x7ac6e942778cba 0x24743e6427986ee 0xba172c0d7135a)) (q (w 0x14243ea42e99782 0xbf62f9845485d7 0x376105820d01b9 0x326c1bd86510ce9) (w 0x73420480891856 0xc8e57683d48613 0xcfc5e183ad0a31 0xba19fc7ed02b2))) (q (q (w 0x314468543478232 0xdb6211860686bf 0xdde2e18da50ca9 0x2c321bdccc70db9) (w 0xde441643a78a0e 0xa9475282f68757 0xca4669868d0586 0x34741e784d7058a)) (q (w 0xc0b2882102aa 0x20dc57c8839077a 0x11f421a8d7b01ae 0xbd47528474854b) (w 0xca401189bd0bf6 0x1f342428143144a 0xc15288271592 0x20dc57c8839077a)))) (q (q (q (w 0xca45e88022854b 0x20e4152802f144a 0x13a2152c83715f2 0x264459e42c59a7a) (w 0x57428988210246 0x1ac44bf82f7923a 0xf3e414870f0e26 0x1d6c204c4dd0a25)) (q (w 0x6f435b82d31366 0x2084096832b05ca 0xd541948273174a 0x34843e683cf069e) (w 0x20c441180d7135a 0xb9601784411052 0x48c096898b1041 0x240c52e833888a3))) (q (q (w 0x144c3ad874f0d6e 0xb9422881bd1062 0xc417802f07a2 0x2be459e43399052) (w 0xce615288370672 0xce619c86790f99 0x11561c68c730c51 0x274441683790ded)) (q (w 0x2cbc40486af03d6 0x1ca445f84a901d6 0xf4441888230776 0x115c2be83aa83d7) (w 0x2394209842908ba 0x36d4264845503d6 0x2cba1d5c003105e 0xeec39488bf0952)))))) (q (q (q (q (q (w 0x25fc204872901f6 0xeac3d187a10d6e 0xf4441888231b6a 0xc417838d0862) (w 0x5740ad816081f7 0x56c09381ea82b7 0x1adc486874f0812 0x3ec3a487411206)) (q (w 0x20c4411838d0862 0x3ee001882f07a2 0x49c73780150cf5 0x58c28981990256) (w 0x1abc3a886c502ba 0x560738687040a 0x23da0adc8230951 0x2ac3d98091039a))) (q (q (w 0x56c73785170822 0x49c1e888311046 0x1a1c38640ab80b6 0x1b6415486dc83d7) (w 0x56c3ad868d0586 0xd3c1aa82730156 0xf4400a87ed03d6 0x2ae09388231062)) (q (w 0x58a0adc6870d5d 0x1cbc0ad815d0156 0x3ec06b8117020a 0x20c441180150fda) (w 0x94414040ab87a2 0x65413984d909ba 0xd3c1aa85130332 0x81438687510d8a)))) (q (q (q (w 0x272439740fb8d0e 0x13241468bef03d7 0x208c07d87ed021a 0xf041e883bd1062) (w 0xa0605587cd0916 0xf041de828d03d5 0x122c06b8d7b0872 0xe3454241eb8f9a)) (q (w 0x91a154c67b1cde 0x240c38a890d0e9e 0x119426e87490e82 0xe5401d8431150a) (w 0x7ac3f680df0552 0x35c00b8d7b0852 0x20c4411805b0502 0x122c001882f07a2))) (q (q (w 0x16a200bc0ab0f9a 0x19ec5d78821054e 0x20c44118a851cde 0x2cfc41c8003105e) (w 0x183426c8a4a83d7 0x3c40f587470553 0xc417883101be 0xed463b871883d7)) (q (w 0x20b4218857d0492 0x11641b48379071a 0x10a40f587ed0992 0x208c06b8bed1af6) (w 0xc41783d11062 0x5c05587cd0916 0x1c6426e838a83d7 0x92420d83b51466))))) (q (q (q (q (w 0x20b43d984310afa 0xda41bc806b071a 0xa345f784590e5e 0xa043f6810d0992) (w 0x208c00b81eb01f6 0xf041e883bd1062 0x1f342458003105e 0x20dc19c88290156)) (q (w 0x2a1c31c4017854a 0x20a4001882f071a 0x5e00b8827054a 0x1cf435b82f715a9) (w 0x20a449889750ea2 0x2ae085802e80d7 0x1d443d088e5059d 0x25d44f787151206))) (q (q (w 0x10ac498873d0e66 0xc41788371046 0xf5c0cc410b81ae 0x8143a886c50a32) (w 0x1fb407d81eb8d0e 0x42c41389ad021a 0x35c41b88311046 0x35cc27f8d0a81f7)) (q (w 0x10d443e8d83028e 0x2a8c410410b904e 0x140c6c242498a3e 0x92441c87ef1a16) (w 0x43c07f872f028e 0x1214085873b005e 0x5c41b80fb1052 0x247c6b940fb81ae)))) (q (q (q (w 0x1fbc6858503023a 0x144c1f982c48217 0x1adc1e989750eb6 0x35240ae80cd0d5e) (w 0x208c320810b0246 0x20e2085c45b1062 0x2b24017810b0492 0x1f3406b8017106e)) (q (w 0xba085c44d01f6 0x198c634411d91d6 0xbc1e7834f0652 0x7ac00a414781ae) (w 0x282c3f68147002b 0x209c41488311046 0x71a0a3c0d700d6 0x20820cdc1c90336))) (q (q (w 0x66c1948345033e 0x45c082872f0146 0x20c441180150fda 0xc32082c50901ae) (w 0xca40e4818f0cc6 0x41c05183cf069e 0x41401781191a42 0x20a40a38d0b0a12)) (q (w 0x28e06b806b104e 0x66428c83d705c9 0x20a44188823002a 0x251c06b806b104e) (w 0x1fb435b875b0d5e 0x209c0ad802f0232 0x20e200ac0d700d6 0x48c051806b967e))))))) (q (q (q (q (q (q (w 0x35c414801502ba 0x32bc5b988c6802b 0x2b8405a40a38a26 0x342c39e84210e2a) (w 0x11e4214843b088a 0x12c02780a309ae 0x89401c8ba316c2 0xac419486f31722)) (q (w 0xc41182db11d6 0x2b5400a845b01ae 0x28e09187cd104e 0x7040c3819d06bd) (w 0x2d668f81cd0136 0x20e41948663170d 0xc5d18aa3069e 0x1ecc05188210246))) (q (q (w 0x42c23e80d71476 0x5c07d87cd002a 0x37742064105906e 0x347c0e680b50136) (w 0x1ac44bf833e816b 0x1c34387871312ea 0x48c56a80b5020a 0x209c51d87b30146)) (q (w 0x54085847d01ae 0x20dc00b80fb0f9a 0x141c59b88388147 0x1f3400a80a309ae) (w 0x28e41b801701f6 0x1abc1698c5515ad 0x1794216864b0826 0x2bdc6a480cd02ba)))) (q (q (q (w 0x35c41888230146 0x54085847d104e 0x20dc00b80fb0f9a 0xdac20a89ec8147) (w 0x42c23e88270146 0x35c07d87cd002a 0x18e200ac017106e 0x28e41b84150792)) (q (w 0x3152038c1d100e1 0x34ec5268a8f0c1a 0x1c544ba890d1566 0x106c0f0875b0ea2) (w 0x10a439780710f66 0xfbc2828d731b0a 0x19840a18d0b1a06 0x20dc00188311046))) (q (q (w 0x121400b80150146 0x2c045714071904e 0x262a051c6630562 0x31a468540b582aa) (w 0x8c51240fb9ace 0x2b5405a8af91072 0x5441b80710f9a 0x13f40424071904e)) (q (w 0x2ccc0384085878e 0x2d615a802e80e3 0x135c082ccf71509 0x1c44148837071a) (w 0x58a085c003105e 0x2a54161411982b6 0xd3c1aa82730f82 0x63e4cd8a20828f))))) (q (q (q (q (w 0x6762c98419151d 0x18b469d85930c25 0x1c0c48686870de2 0x14643ad87510e2a) (w 0x7ae3318d66833f 0x7ac32983290179 0x341c59e85c10cc6 0x2a0c38540bd9052)) (q (w 0xca41c681eb869e 0x198c05186571042 0x1ac001882f0c36 0x20a422880bd1a16) (w 0xca45db80228147 0x2be441c8b3d19ea 0x8e01780a30f9a 0x183c234890706f5))) (q (q (w 0x2084126870b0bce 0xd144d8834f1536 0x20c433180fb0652 0x8c0358003105e) (w 0x54038810b1052 0xba00ac837002e 0x179c54e401795fe 0x39c3e040239536)) (q (w 0x1cf43d18ab880d7 0x1c4363819880e3 0x2f618b802e8147 0xba07dc1fd005d) (w 0xb44017410b83e2 0x7f616a802e83e3 0xba112c8e9005d 0xb5c01741138226)))) (q (q (q (w 0xa0616c802e8493 0xba08ac115005d 0x3fc01741038206 0x41e083802e81ff) (w 0xba087c10f005d 0x7dc017411b8236 0xa36158802e83ef 0xba152c2b3005d)) (q (w 0xc4c01742b18622 0x7e60fc802e8567 0x34a0ffc1ff005d 0xaf419040d3857a) (w 0xb0e18d802e856b 0xba162c319005d 0x262c017425b84b6 0xb46537802e859f))) (q (q (w 0xba16aca77005d 0xc2c01742d794a6 0xb96580802e85b3 0xba17bca79005d) (w 0x2e44017430b9482 0xc465c1802e861b 0xba189cb85005d 0x316c017431797b6)) (q (w 0xc6e5fd802e8633 0xba190cc25005d 0x32ec01743399822 0xd7e654802e867f) (w 0xba1b5cc9f005d 0x367c017437b9296 0xeae6e5802e8717 0xba1e0cdf1005d)))))) (q (q (q (q (q (w 0x270401743c79baa 0xf3e68b802e8793 0xba1e9cddd005d 0x4f401744199c26) (w 0x113667d802e827b 0xba090c2bd0241 0x1f2401744519622 0x11764ce802e88ab)) (q (w 0xba22fceed005d 0xa8401744698aba 0x11b615e88fa8543 0xf2237c9cf005d) (w 0x90c017403d857a 0x11c633e802e8487 0xba0d6c2bd0359 0xaf44bc44759376))) (q (q (w 0xa2e15e828a88fb 0xba15ecd11005d 0x2ca401744818ee2 0x316062802e89ab) (w 0xba281c6f3005d 0x1e54017417782ee 0x147e5cd802e8a13 0xba013c027005d)) (q (w 0x29ac017452d907a 0xcd619a802e8aab 0xba0f1c1e3005d 0x88401745398a72) (w 0x153e2a7802e8443 0xba0d3c1a7005d 0x13401740318062 0x1364078170805f)))) (q (q (q (w 0x224a2aec4250175 0x34122b8c8990006 0x13bc62e41218242 0x5440a5875e8ae7) (w 0x16f603387a68b0b 0x167c2f083df0abd 0x15c400588a28b9f 0x187415285fc8ba7)) (q (w 0xa9415882488bd3 0x11ec21a82768bdf 0x17ee189855a84ef 0x22d228ac5151519) (w 0x139a259c4ed0966 0x199c5ac44e781b2 0x1a343d1862c89db 0x38ba2ffc5e7127a))) (q (q (w 0x94c5c54607839e 0x186c27e86528c27 0x2c6c6cb8e308c3b 0x2c1d1462f971e) (w 0x92c15b82f08747 0x27444ba8aee8c73 0x35f42f38b948c97 0x30bc4d9464f8662)) (q (w 0x195619388a88ca7 0xb461e78c8305a1 0x182c19882a70035 0x13c05b401b85a2) (w 0x974773816b02ce 0x7f40f88c6f046a 0xf3c0fc8c830472 0x59e2a8873a816f))))) (q (q (q (q (w 0x17e43028e3b016e 0xb6c00181590036 0x27bc522401b9152 0x11ac49d876902e2) (w 0x74411c81e703ee 0x7843de80770546 0x15f41b78a750ea2 0x56433c888d02ce)) (q (w 0x228c29d8655113e 0x6c45088a90006 0x22a200dc8a90c02 0x10e463a40b795f2) (w 0x8ce1198e4485a3 0x6e00d80b71159 0x22ac05bcb031151 0x1814454401b8036))) (q (q (w 0x154658188aa879f 0x22ac11c81e7058d 0x198607a8b030546 0xbcc15b8aa51c71) (w 0x13407e875f0432 0x1fdc0eb823b101e 0x56471d80770cc2 0x22a400d885b079e)) (q (w 0x2acc1b48406809b 0x16443a8897514ea 0x293454781e10bca 0x2acc45081f50836) (w 0x1d44456897514fa 0x29340f085e50c16 0x216c40780b71156 0x22a41e78e3b0036)))) (q (q (q (w 0x1343de841b02b2 0x300a0ebc655113e 0x6c42d81d70282 0x2c0c3c888aa83af) (w 0x1ef420d81d70fee 0x5641e78e3b009a 0x1364548655113e 0x43c2aa880f136d)) (q (w 0x203c16741d7851a 0x216c02681d70a3e 0x1d9c768401b8036 0x6e00d8828809b) (w 0x152a0ebcacb14e9 0x154205423b816a 0x16840ff855e80ab 0xf3e77782f483ff))) (q (q (w 0x101e31985c50615 0x27440c9801d0591 0x199c6b14193928e 0x2f407d82488817) (w 0x147e2438b7681f7 0x5641a80151451 0x52299c4270a65 0x3bc5df401594aa)) (q (w 0x186c21d84ac8a97 0x10607780408877 0x1a12256ce630745 0x53c23c45558072) (w 0xca460745c5887a 0x19560d083a28c67 0x1bc2191c3f30645 0x24343168a750a92))))))))) (q (q (q (q (q (q (q (q (w 0x19861bb8a688a93 0x19d621580e91625 0x1e5a1dcc4f90771 0x7dc14044f989d6) (w 0x1a8609681ea8cfb 0xca41988ae71139 0x1ae6005838d0d42 0xca41988ae71159)) (q (w 0x1b46581837c8d87 0x18ec2f9837b0fc9 0x17ce58186d1097a 0x15340f386b30641) (w 0x283a190c2e30bd6 0x39343b545eb8662 0x10645d846b38662 0x1acc190857d1196))) (q (q (w 0x230446f83310bd6 0x1644454863b025a 0x2c0c25e8d371402 0x19b4581837d0be6) (w 0x106653f837c8643 0x12f457282a111bd 0x17ae1a783310832 0xa822f9cadb0195)) (q (w 0x13942db42a1897a 0xcc4493864f1422 0xc2c13782a111be 0x240c483812d15ca) (w 0x10641988a108543 0x2fd43c282a10ae2 0x241c48186b1123a 0x17ac385870f088e)))) (q (q (q (w 0x2c09682db10aa 0x200457282028543 0x80c15085f28407 0x348a101c3210586) (w 0x8c2150c76913de 0x16440f38ee7050e 0x14ec150894d08d6 0x2b94451888d0afa)) (q (w 0xc2c45480030cd6 0x80c45087f70fb2 0x80e19082c30566 0xc423883fb06c9) (w 0xc625e848906f6 0x80c0188ce906f9 0x80e096858c8063 0x2dbc09689c51001))) (q (q (w 0x14dc3cb87e50846 0x1c5c23688cb1312 0xa1e25e850d0cda 0x19b46518b791aad) (w 0x1f0c26b85328643 0x1ab45398d9908ce 0xcc46d68a830e02 0x19b431f832111be)) (q (w 0x4b44e2838d1002 0x122401e87e51196 0xa1e25e8ae5050e 0xc41438ae51151) (w 0xc8633586b8850f 0x14cc4438b2b0ae5 0xbe43de8ee703aa 0x331c5f28ccb0a96))))) (q (q (q (q (w 0x215416686fb0d5e 0x14ec13c88a505b6 0xa9c1b782dd03d2 0x1fda13cc0ef0afa) (w 0x9e4262844b13b2 0x22341b780ef0d86 0x174c19380cb0642 0x2c5c1be80030cd6)) (q (w 0x5401882a7050e 0x32e2d185dc8063 0x1ce213cc07714a9 0x2ac41b7857d009a) (w 0x1cc0368882809b 0x45c1844287802a 0xb761e38014859b 0x520fac1f50029))) (q (q (w 0x86c00a42f988be 0x13cc13d80148437 0xc262be894c84f7 0xc8609281290ce5) (w 0x521bdcded0ef1 0x17b457b407780ee 0x10e0218bdc878f 0x1a3c0328bd31921)) (q (w 0x1ad44bf816302ba 0x1066077869087f7 0x52223c1d10fa9 0x8e400a41f783ee) (w 0x117e33e80148473 0x52085c10b0029 0x87400a406f80de 0x7e60fc8014843b)))) (q (q (q (w 0x11b607f80b503f9 0x27b2186c1490619 0x52238c36f0836 0x85c00a422f845e) (w 0x117e087845e842f 0x245c1e98d0d08b9 0x14ce3a28c0887a7 0x3211ac2350029)) (q (w 0x228a2b9c4c7096a 0x3bbc08e45b78006 0xa3433280148ba7 0x17ce4f480148bd7) (w 0xbcc10cc2190029 0x193e75180148c77 0x18a332c10b04b5 0x199c6d040638c2a))) (q (q (w 0xf2c58187968cd7 0xf161e283bf0eb2 0x88215dc00f0575 0x14146c3422186be) (w 0x16160aa858486bf 0x278a294c6670a51 0xef406446738296 0xee60ea83b88193)) (q (w 0x207a33ec9c30745 0x160408446918cce 0xcde2da83368213 0x3152359c20d168d) (w 0x3c40c945818b02 0x11e0b780468327 0x101a0b7cb3f0745 0x182c4e144078c6a)))))) (q (q (q (q (q (w 0xa7400a46358746 0xa7e14f8014853b 0x520f9c1f30029 0xa6400a42a38546) (w 0xa5e14b80148533 0x5203ac0750029 0x1b400a407380e6 0x84e109801480db)) (q (w 0x5210ac2150029 0x8ac00a41fb83f6 0x8c611880148457 0x201a00ac2370029) (w 0x7e42ad423781d2 0x1ae677782f08ab7 0x220a361c1f51d65 0x2cfc1e246d18c02))) (q (q (w 0x19bc331878f0eba 0xdbc53a46d18da2 0x1b6630288828dab 0xe345438af90eb9) (w 0x1d3436c84850ebe 0xd84193878f079a 0xd943c483c50c46 0x220c00183cb077e)) (q (w 0xf2e56483c4877f 0x1d321e6c3bf0f1a 0xbd21e6c3cd1666 0xf3444144858436) (w 0x1b665bb8882879b 0x220a2ebccd10bad 0x1d7236cc6d9090e 0x1b643c78af9167e)))) (q (q (q (w 0x1b661e6875f078a 0x1bce20a8597151d 0x1a0c34083bb0e6e 0x3ac06d888b0ffe) (w 0x1b6636c88828def 0x1e3436c83cb0e99 0x4b42a943cb877e 0x1b4636888828db3)) (q (w 0x144c26b83630949 0x1cc41b78a750ea2 0x1d341b083670ab6 0x36343c783c51666) (w 0x1b443af88830796 0xeec3f1878306ca 0x29d4357875117ce 0xd4c1b7857d06b6))) (q (q (w 0x1cc43c7875d0e9a 0x156c6c68af91666 0xd841e2872d06ae 0xf2c1df878d06ce) (w 0x1b443af80030f12 0x76c5cc43579106 0x8ba1b2c0890546 0x7d411743678436)) (q (w 0x1cc05d43c5853e 0xd5a368c08b053a 0xbd453887018432 0xa8c2ae47218022) (w 0x200407388168abb 0x45407d472d8fca 0x2f406340fb8bea 0x4540d889b10376))))) (q (q (q (q (w 0x1ac41d68bc2818f 0xd3c386870f12ea 0x1c1435d818105f6 0x146424e83f307ae) (w 0x390a0ddc0e90a26 0xbec13982510076 0x1adc1a7835502c6 0x6ec3ad8b730e2a)) (q (w 0x220446880c101d2 0x9ce104822e8377 0x92a17dc49f0301 0x13e21d6c29f0532) (w 0x197c464449f89e2 0x1aec12c823c89f3 0x179421782fb0c56 0x237422281950332))) (q (q (w 0xb8c197832b04e2 0x23441e38da911be 0x1ab4483890d128e 0x2b6445489d11576) (w 0x3cec0ae86af12ea 0x157a11ec80102b2 0xd5a12cc59f06f2 0xb8e73f8179028a)) (q (w 0x15ea17dc06f06ad 0xbd417983290bf2 0x240c10d84630246 0x3f41ab43c7926e) (w 0x8640ab82f481fb 0x10d41078d1c82af 0x111603b8178841f 0x5e40ba8d0101f9)))) (q (q (q (w 0xd5a07ecb750292 0xd5a0a2c1450276 0x39ea09cc13f0272 0xde422c44638436) (w 0x52410743798992 0x11661518238841f 0x15ee29f81fb14c9 0xeb22cfc37f1269)) (q (w 0x18ae73d8015056e 0x36c2171ce8305c5 0x2cc444746bb8546 0xae417986790412) (w 0x1bc03a878f0276 0x22c42be838d00b6 0x30dc11a47058006 0x38ac0fd872f8472))) (q (q (w 0x154c4578141027e 0xc458812302d2 0x1cc6302848b111e 0xbd417985770029) (w 0x1d1e109824a8aef 0x21ec19e82b705ea 0x1d6614f82388e9b 0x25cc4b782b90e01)) (q (w 0x89c03787588ebb 0x8c23afc23f0006 0x1d7e3af876b853e 0x19ca3b8c7310eba) (w 0x16843fc85590bee 0x1c1416b88af0cfa 0x8643c7875902da 0x22ec305875f0ed6))))))) (q (q (q (q (q (q (w 0x122c44783a30ee2 0x28941d1416d8c0a 0x1c161098abe8ce7 0x223c3afc3310ce5) (w 0x1c1442e86050916 0x8d23b5c96b02da 0x1dac236835700de 0x11c4d888ba8ee3)) (q (w 0x8c4147829915be 0x1bc03b878f0306 0xe8c61487f9046a 0x1814245888f0856) (w 0x11e3b8876b02da 0x1dac02383cf10b9 0x34c2023c73102da 0x22bc01c85531dfe))) (q (q (w 0xa3415c81f506ae 0x217417a82f31dde 0x79c21580031162 0x15f46b8846a82db) (w 0xa9c45782c10a76 0xf3e0f3810b03ea 0x60c0c280a106ad 0x22ea050c1c3038e)) (q (w 0x28419489b10ce6 0x1bb44818a9909ae 0x30a416087f91dae 0xc458838d054e) (w 0x27bc55942c18856 0x14ec2be846b0ed2 0xf3c16081f9115e 0x223c21580031162)))) (q (q (q (w 0x79c39886050916 0x34c445742c1808e 0x42c0fa83cf9e3e 0x21740b6822b0e0a) (w 0x22c402381e70582 0x122c447842b0006 0xf3a023c7310c0a 0x22c40f381f703f6)) (q (w 0x122c447842b0006 0x11c03a87310c0a 0x1d64382823482db 0x1cbc0b6804700ea) (w 0x11c002807502da 0x7ec11a40478006 0x11e02388b682db 0x18b2115c21b0029))) (q (q (w 0x39cc2e942c18a8e 0x32f21e7c1f70216 0x15dc11a448b80da 0xbbc12e82308a8f) (w 0x116603984588ba7 0x16d619985b51319 0x2514250827d07ed 0x182c29d8b630c8a)) (q (w 0x16540f4854c84fb 0x268a1fbc595168a 0xf841bb43fd87fa 0x168c03186370616) (w 0x306c69440638c2a 0xdde29d83091da2 0x12c125810b0471 0x85c5cf404b842a))))) (q (q (q (q (w 0x34007835687c3 0x130425880098012 0x363c592881c801b 0xc142f883ad0aae) (w 0x3e2ce89af19d6 0x2b8a258c4f11771 0xeb42ee44c1944e 0x177610686848a9b)) (q (w 0x101c31bc9391b1d 0xa7c2f0464583f2 0x107400946738b42 0x1a160fc855e8027) (w 0x1c162798b8d1b79 0x16ec3758aa104fd 0x1964202870484ff 0x13cc21a847b16a2))) (q (q (w 0x12e0258230880b 0x22375c41d0011 0x11ec5b5853116da 0x16ac0fa85588e63) (w 0x1bc03a83ca8b57 0x15dc0f987008ed3 0x1c0615c87688aef 0x227a162c2c50cc9)) (q (w 0x173432d4047808e 0x7fc2f883a71362 0x7fe283855b0d0a 0xd5a2e6c36914e9) (w 0xa64025823900ea 0x11b405584690bde 0x199c28d446983f2 0x102c63480088a37)))) (q (q (q (w 0x27c00446658cce 0x2420e8dba8ed7 0x1dc633381f90b9e 0x3a323c1c219161d) (w 0xf360a483cd0ed2 0x13023c2c5a111e1 0x257c00484fd0972 0x12e632f860309f2)) (q (w 0x74415f82eb0011 0x13060858758857f 0x2ae227cc05b0471 0x8e227ec975121a) (w 0x97411747898532 0x15c39742ed85da 0x11c3ed478d846a 0x120c0a48e96808f))) (q (q (w 0x118e14684628f1f 0x197c031861d0011 0xa940fe40638c06 0x7e41f0880d0496) (w 0x7c230ec53f0a9e 0xa7405d4795854a 0x389a14ec1cd011e 0x523d2c3e10be2)) (q (w 0x3aaa3d3c299042e 0x54c74247ad8436 0xe6e1cd821d00da 0x2a7a3c7c4f30f1d) (w 0x1e6c4b08c8d075a 0x199c1b885bb09f6 0x17a62f4824a8f67 0x4723dcc2a51459)))))) (q (q (q (q (q (w 0xf6431647bb8292 0x8021ecc90d14ea 0x186c00442018826 0x13cc333840b0cae) (w 0x18c2e1830a8caf 0x215c00445c396fa 0x1ef62dd866706e2 0x83a3e4c067114d)) (q (w 0x12d4004420f88fe 0x328c3018a39096b 0x6a40c183ca8f97 0x1324048806d00e6) (w 0x122a0d4c2a31b62 0xb3400483570122 0xf2e1bf81fe859b 0x124264c1f9045d))) (q (q (w 0xe661cc847900a6 0xda166c1cd0599 0xf84553403783f6 0x1f362dd8c3f0e0e) (w 0x14fc2a782170bd1 0x6c420245e99c46 0x9ec333873112fa 0xefe08883be8363)) (q (w 0x83e0a48485041d 0x35ea202c65d1855 0x121621a847f0226 0x1da41db83870b89) (w 0x304c3b443b780b6 0x5c22e2c21b0c56 0x1dac05c462b8292 0xa8c3b5c1cd1b62)))) (q (q (q (w 0x108400447cf80ee 0x1f561518db10ed6 0x55c17882b90799 0x160c5f484ce82af) (w 0x60c3b443cd8b0e 0x1da40b841ab8356 0x8ae151822a8b07 0x27c0df850513bd)) (q (w 0x6fe0e681550842 0xbd412682b70e8d 0x26c405042b785e2 0x1f02047c089011e) (w 0x1f52050c7150d1a 0x1d1e02d8587839a 0xcc41a786a70081 0x58c3a387c28d4f))) (q (q (w 0x79c7654747977e 0x27fc16488c106d2 0x1f064e880ef109a 0x55a3f5c34f0e1a) (w 0x1fb60a483290396 0x138420985b312b9 0x38fc0d5862a8b67 0x16945eb8e7b0432)) (q (w 0x55c1a08eef14d2 0x6ba0abc1490396 0xaac38781370d62 0x4de54e834f1c36) (w 0x104420d87cf0f85 0x319c2f885aa8357 0x29a4460859d0c7a 0x16963538164835f))))) (q (q (q (q (w 0x133c2d98c0d026d 0x28e46518744826f 0xa8c0df82cc8c7b 0x106c60342cd912e) (w 0x1c4a353c7c3061e 0x176a3e7cdb707f6 0x6dc74847f58b3a 0x6de0b28867041e)) (q (w 0x6dc62f816510cd 0x35c21a81010ed2 0x1adc346831e836f 0x1d841ab420f8e2a) (w 0x1d1a18fc4350202 0x386a403cd4515f6 0x43422941e583ca 0x10d422d87e51ad6))) (q (q (w 0x16cc0758c6c88a7 0x20261988165029a 0x329446080d70809 0xc3c353841b0afa) (w 0x141427f82cd0f86 0x101622988cb09ae 0x14ec2be83eb0ad1 0x16044fa86b10cf6)) (q (w 0x36c385870f0e52 0x16cc4a9824d01d6 0xca47778137069e 0xe821f5c8090c16) (w 0x164433d83fd0072 0x254c07580db0e52 0x202430581370b66 0x1d5466886528073)))) (q (q (q (w 0x1c6438f8715126e 0x30ac1b483b30e46 0x106c01c832d0666 0x7341d687c3061e) (w 0x7240e3819b030a 0x11e41c383c307d6 0x20244338155080a 0x234422d88cb08a6)) (q (w 0xe630584351102 0x53467a80eb0f69 0x30aa09bc33102ca 0x10941878ca501ae) (w 0x169c2f0841107be 0x30aa0c2c4d717e6 0x45c0f983670052 0xa7c0c28d8b06ae))) (q (q (w 0x86c44b81550936 0xe4229813710ce 0xe621a888111a2 0x45e19482b71245) (w 0x1e5a09bceef0c71 0x142a064c2cb0192 0x149c1a741858a0a 0xade60c834e8337)) (q (w 0x4da1d0cd8d111d 0x4417a85ab0426 0x19b40d187308023 0x237a0d1c7930c5e) (w 0x3c8c00441b18362 0x19b427a81cf0c0e 0x152c32487c287bf 0x1b41ab43eb8fca)))))))) (q (q (q (q (q (q (w 0x199c303800887fb 0x1b9a202c1cf0a52 0x76424189f3073e 0x114e03b86ba873f) (w 0x219a07ec14901f9 0x12c400444ff91b6 0x29e336836d014e 0x29a1a5c28f0695)) (q (w 0x11121b6c48309ea 0xdc404241dd83ba 0x19ac5dd84230012 0xd620d803486e3) (w 0x2ce1e18c4f0165 0x3bbc222c5f3026d 0xa5e14b8ee08963 0x142e2548bd302c1))) (q (q (w 0x149e3e1830f146d 0x9de27584f104ed 0x106c36d8d5d0331 0x136c27086c7082a) (w 0x182c59b87a3149a 0x258c6a244eb951a 0xc3c20d8b0a89e3 0x25d406145298f86)) (q (w 0x1cda061c75116e6 0x17fc52f835504a6 0x4a4092870d0d5e 0x1cb4011868709e2) (w 0x237c28387cb11ba 0x39c44088d10f9e 0x18f2011c7e51002 0x662129c60304be)))) (q (q (q (w 0x1bd436281950376 0x8c44c823d1576 0x8e3f2880101ce 0xd3c289868f18ad) (w 0x2744389875b00d6 0x6ee35786b50d6e 0x2f7415580c1129d 0x5740b1803b00ca)) (q (w 0x1f2a0ddc0e70376 0x1d6c46e851309ae 0x8f635786b70d0e 0x65446e86c50409) (w 0x2f7428380c10f96 0xec032888108b6 0x237c11e815d02c6 0x2204468845b0376))) (q (q (w 0x135c31940c181ce 0x6ec28987eb11be 0x28bc44088d108b6 0x30444c8ac911ba) (w 0x22dc3f288010046 0x3061988c628047 0x1c4c64a897f0d1d 0x35f41a78a9317a6)) (q (w 0x1d1c07581bb8662 0x30455188dd14c6 0x8f6153888111a2 0x1d1a278c4cb0c79) (w 0x15a634386af1416 0x1d6c28983230a31 0x1ad435b890d0e26 0x23c62843238d5e))))) (q (q (q (q (w 0x6a403980091802 0xa8c50581cd0ed6 0x14643e184d70822 0x232a2d5c1e10a26) (w 0x18246658507187e 0x2ffc3148329065e 0x1c0c4868e07069e 0x16ac3ad87510e2a)) (q (w 0x15a406b80eb01b6 0x8f446f84f111ba 0xa9c45b888111a2 0x3045318746847b) (w 0x13c656488dd01de 0x168c4ea84250cc1 0x180c30a8a630f2e 0x237427888df0cbe))) (q (q (w 0x22640778ac90a52 0xb3211ec8b7047a 0x1384616442594c6 0xccc19680a109b6) (w 0x28943d18a4b149a 0x109446e8a8d0c16 0x13c644088d10a52 0x1c746cc80430765)) (q (w 0x106c3ad87530d6e 0x10943e1830f03c2 0x3104433888108b6 0x12dc16640438996) (w 0x105420d80390f86 0x182c5258a4d09b6 0x36c02188dd0ce2 0x190427880d701d6)))) (q (q (q (w 0xe611e8867116e 0x135c208829d17f1 0x1d4402d85130a32 0xc8c294868702c6) (w 0x34ec13240439102 0x24341a7835517fe 0x16ac3ad87510e2a 0x237c25c88dd11a2)) (q (w 0x237402180d710ce 0x22dc01c88df0972 0xfb201cc23d10ce 0x16c0488bc906d2) (w 0x6fc3ea8c650f2e 0x23740aa8dbf039a 0x125c0778ac90a52 0x219c45b80391132))) (q (q (w 0x8e3f28023047a 0x11ec58d847d130d 0xe60118899086a 0x29a021cac91131) (w 0x24623d84bd04ee 0x152c2f082a30f85 0x1f0456786af083a 0x16740488899001e)) (q (w 0x3e3f280230cda 0x8c0dfcaa309fd 0x10c0d8c0230362 0x3e3f2800f11ba) (w 0x232c1ed857d1845 0x79c25483670d2e 0x66415188670556 0x19c55d8d650592)))))) (q (q (q (q (q (w 0x1d9c02d830f00ca 0x1ce45e4868d0d8e 0x2204691836f0e7a 0x237211ec7e501ce) (w 0x8f444c80390362 0xe6400800f1182 0x3bc1b78bc707d5 0x8c3f281a31132)) (q (w 0x6c655188668347 0x12fc1b881bf11bd 0x2374021802308f6 0xe400788c10346) (w 0x1c1ab400f8fca 0x32246a3831e800f 0xe608087688047 0x237a021c1110b3d))) (q (q (w 0x31ac00741119266 0x10d412f80228347 0x8e22d81591ad6 0x1d840648043000d) (w 0x10d422d81591ad6 0x37c07886a8800f 0x8344838165054e 0xcc46db8a230e16)) (q (w 0x220422d825311be 0x2004153800f02b2 0x3c55181108087 0x32402188dc8193) (w 0x157c0fa83a68087 0x36dc46f865f0b3a 0x112c1b4864b0e1a 0x1bd44f78ab11182)))) (q (q (q (w 0x10c44c80f51576 0xa9c14540df9002 0x10e02180df037f 0xdb456781d316d9) (w 0x232a06fc4830cda 0x6dc65540438086 0x10d4129857311be 0x116c00781591ad6)) (q (w 0x74440841b7800a 0x36fc19487c31892 0x364428a8cf50836 0x237426b8d1d00a2) (w 0x5646b58d73036e 0x2b140a4843508b6 0x10c433800f1226 0x14645b800f0222))) (q (q (w 0x1d4420a859b1845 0x25d44f6835b0ece 0xdbc2be81e90e72 0xe0a026c04d1562) (w 0x8e42af807507ce 0xd04777829f03ea 0x2302088c59d0022 0x22043118111009a)) (q (w 0x6de46f88991196 0xb1c12a801d09d5 0x237c0db88dd0146 0x226407a888111a2) (w 0x83632f8c1c83d3 0x65434a849d0db5 0x106c00e86c7010e 0x33e403884150826))))) (q (q (q (q (w 0x23743c880a3058e 0x23443a6824d041a 0x7a444c80f51102 0x219c0a488b700a2) (w 0x7600788010086 0x30ea028c00f01be 0x5f427a81d30242 0x2a343d186c7032a)) (q (w 0x226407a800f0906 0x4c75240879002 0x13cc33387270f1e 0x237446d808711be) (w 0x219c0a481dd00a2 0x3c00e84830086 0xf946df80228087 0x8240a1847f000e))) (q (q (w 0x237c2d28a231132 0x1e153800f08b6 0x14cc194834b142d 0x94c2dd8b5d1132) (w 0x200400e80070cbe 0x6fc06488dc8047 0x171443340238046 0x7600e800f0046)) (q (w 0x2b3c1b640238346 0x2a3410488dd07ca 0x1a3448387a3143e 0x8c44c8abb0dda) (w 0x9ec43388df054e 0x200400780430b8a 0xf0c4d4401d803a 0x50c21e818308f2)))) (q (q (q (w 0x35c2aa8e3e8047 0x256c287404391a2 0x1042ee40519066 0x21e1988a890b66) (w 0x1414315857d076d 0x44463280d71182 0x21c4338157036e 0x1d4c38189750e3a)) (q (w 0x6ac28c875b0ea2 0x232c468845b14c6 0x72c23f889911be 0x3260078143003a) (w 0x135c31580230ed1 0x24dc4c288ef0086 0x219c3cc879f0fda 0x182c0b38a8d00a2))) (w 0x116c0e580c911ba 0x232c46f801d02b2 0x10e007847f1132 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11438305440071300866067),(1,2040039),(3,76776124715049965236707381),(4,14631420108),(5,16979255381),(6,139103322218702),(7,136353871495221),(8,1139536612558299286),(9,633901470742785173434417143961),(10,11812520072),(11,103366375022644),(13,14362550358),(14,136353871527989),(17,8486502191231707324563),(19,7969952790684990742580),(22,62870636617056572025143429),(23,117108995416116),(24,1139536065151549495),(26,436900842579329041),(27,8449568138800999235717),(28,959350843269783605),(30,1139537709519003701),(31,139649050722388),(32,93694924242954495960981525),(33,76775940166536738267471925),(34,3726634162789846261780),(35,123159664394264),(37,837766298721116212),(38,2576173059927071452424964002979860),(40,572024229798355023),(42,896320791733747847),(46,53174799168555242284179674803720044548),(49,1148557009174061108),(53,11807303344999421419545),(54,9731907719),(55,10268778631),(56,237502900903956),(57,9731907717),(58,10268778629),(59,10268844169),(61,4686036000754431860761),(63,3726625153939578953733),(65,25388807397082652290990086),(66,1148544363515281623),(67,56498477682304866929415776840047845429),(71,77077212075463599038013581),(72,1139536614907371733),(75,515044718533180521813973803150),(76,1216014784571498502),(80,238047824551956),(81,562996684611813388),(82,8301967182757513920662),(83,9335065933273747882199),(85,86321931657268),(89,69520577152638178315796614),(90,12013690932),(91,16980295766),(94,103915459944500),(95,122060287959187),(96,18858631223),(97,874011662776843948400559972358),(98,127008962437172),(99,9408699751442496397364),(101,9445872507300859191472),(102,436893145997950996),(103,138555176222744),(104,8191178622027387027601),(105,138551149953077),(110,17614360242809067532637432951517421589),(118,3547327),(125,1130498624762978356),(126,7969961814378463600793),(127,84122639949876),(129,86321663205428),(130,563003286044205126),(131,117107988783156),(132,4021840609816753848364),(133,11611185204),(135,84122639835188),(137,117108257234996),(138,86321663090740),(139,14905793452761022283839),(140,562979092157333512),(141,117107988668468),(142,104465886789684),(153,15237573608719084118071),(154,767606847874518221259964350482),(155,100616992293014),(156,10268893316),(158,7969961801733610037300),(162,100615582834820),(163,6491133676272589314955955927425044),(166,69822679785494),(173,154489772744724),(175,563003286043926564),(178,69822679785492),(179,38388006846139204574289944),(182,125905222566021),(183,69825498636373),(187,138548733771828),(191,1270064574820999191),(194,1031446924644491461),(199,572013783833829438),(201,1878030183618002949),(205,75320707457044),(206,563005485268705297),(207,170158797699022540378445004216566274031640),(208,572025878663061559),(211,77077212075463598836686900),(212,64382863780211486444625973),(213,9150566931600635600977),(214,623988277066311086771828523061),(215,9335169514962578284644),(216,136351656697981),(217,1148538315932745878),(221,314468810091671995612492144644),(222,53332421566486),(226,9408839372927153684625),(235,1878126947084181557),(239,1121512867729973332),(240,23623114769),(241,959370085729984564),(242,119996218070704886762381334),(245,391851654649405462),(246,1315079681447600132),(247,1315106069726666756),(248,103366039732276),(249,11611185285),(250,15369347237),(251,11074052148),(252,15369281588),(253,15369281669),(254,97867541938228),(255,1148543813490868276),(256,126034427841464616423161862),(257,3468379737511575101460),(258,235303877386260),(259,4685909891718528278550),(263,15975704617827302613017),(264,1324114368627269638),(265,12282355879),(266,11745419399),(267,15503581351),(268,12282290311),(269,15503646887),(270,15503515783),(271,391859900382593053),(272,671110017394835484),(273,4686035992508094652441),(274,95118292983860),(276,31435871731111196889497625),(277,127005875118216),(278,9445746394417000456352),(279,96768164659336),(280,11812520100),(281,32040223852359431087235076),(282,11141415048),(283,7140250064340820585500926894383129),(284,11812503688),(285,7859020123015071555636),(289,959370086669557812),(291,940940827135494306750597283906),(292,846774597487591476),(293,12483674284),(300,125908377247908),(301,103366375276596),(302,12819341489),(303,1139547059999383758),(305,2555893126203498307715122164056072),(309,69219341880469543971930260),(312,140204712845364),(313,96768030212135),(314,31133049903827740552192025),(316,139098489757833),(317,140203236532439),(318,34897343597550057887119129673395410492580658888748),(319,9445881521648483180752),(320,103365100077108),(322,16980377696),(323,136349240926345),(324,67103500263154165560295572),(326,12282388532),(331,788217905451991176),(332,1450159),(333,5152286701149666038394332898271368),(334,936843840786145416),(335,1450157),(336,1607840598012960793),(337,1450129),(338,12550823988),(340,68725987041367),(343,130870131137938629398536230),(344,103916399468596),(345,139100906020916),(346,1135011022429847605),(347,69827176415294),(349,119860929085644),(350,125909249400884),(351,77076548127784934516637841),(352,1711436584924782661),(353,139100905775156),(354,139100503253044),(357,127008962699471),(359,100615381483572),(360,8412688192238989238404),(361,18858614829),(362,103915527053364),(363,100616321007668),(364,968391031027605556),(366,125906363514932),(368,1072082069062486778537545236501),(369,7969952807179208827016),(370,97868145918004),(372,103366039478324),(373,9408771827179080302737),(374,7047507517102942773384),(379,9298019298545446846516),(380,125906699345972),(381,84122438541444),(382,1130522268021588116),(383,1878070867561734170),(385,1135011021490192539),(388,1603340847884836949),(389,139100905914420),(390,968374536943902772),(391,136349105725449),(392,124807187562548),(393,124805576818740),(394,123624471449218656481148945),(395,118208037281844),(396,140204712501300),(397,564567156693471044645457993780),(398,1139534415682830481),(400,14351864157159685283844),(401,154489773105218),(403,16711950489),(410,8449586183988720205876),(411,38387896246749454301323311),(412,1139542110049198132),(414,140200551833772),(415,959364588843016244),(419,117108525670452),(420,1144045709810942134),(422,1148544913069760644),(425,563005485268770893),(427,9798992004),(428,32039855016569794759639046),(429,468430992605569092),(431,118761685901447),(432,108311694327940),(433,109411205955716),(434,1013396237553041541),(437,140202162446388),(441,1035927981531652233),(442,1139536614907412644),(443,3992318007128340062201930750295545948561506370),(444,8449581680390233628820),(445,13318932063474063417350),(446,139104865665236),(448,125358554316997),(450,125358017388676),(453,968358592548855860),(455,1540282755446136839),(456,136901412487222),(460,567043641308738599251115827252),(461,127008022601863),(462,572010484828921878),(463,1013430876867109017),(464,1121514518943105108),(465,8322211925),(466,1144014920800567422),(467,140754602877100),(469,959364588171894836),(470,1523889),(476,1153045214430617745),(477,15053020595190753755202),(479,959350843269857414),(480,959351393092788276),(481,15436669071),(482,125905692573832),(483,15238051037011849756759),(484,990910129816936500),(485,9408870920118334431284),(486,210015244607574),(487,1008906932918681652),(489,77076695566629534834950196),(490,114859759342596382591139906),(492,15386223936464317227052),(494,15385147562957692182545),(495,9335065932174102028445),(496,15503999151),(497,9445872495206566863053),(499,9371981930071911170222),(500,14499438108649850052614),(504,563017030409298002),(507,37783433336941040000999469),(508,3959873558),(509,1062190941012775669417600294932),(510,80274080735364),(511,42207532655818064223487422742362464392),(512,1117024113858846924),(513,9408965495159814340742),(514,9408852909568586104989),(515,9335047911177784369204),(516,193520556761167),(517,140202833731774),(518,76774980719650129333895310),(519,7896161295393939169305),(523,1144039658134085701),(524,382835108740276246),(527,77380403053827703516528797),(536,53332421566534),(541,1148541614736203933),(543,1148557008100360349),(546,104465886970006),(547,8191286718313780134033),(548,986407079945412756),(550,7969714099905276977204),(552,1031424930250530868),(553,923325895078518929),(554,5608481308422950846488),(556,11007041669),(558,1148513574035103796),(559,103364361756724),(561,1040449723704746036),(564,125904618725428),(565,13134550210374361849892),(566,90170222338100),(567,125908376657972),(568,454916894382784529),(570,117110606028852),(576,959348643239198744),(578,968391031631585332),(581,792721505079361671),(582,136903492861976),(588,136903425753172),(589,1040432130780610710),(591,1117016417613045964),(592,1720444885033402462),(593,84122572824711),(594,999917328870719671),(595,343040685466027991641699281211697637982344),(596,1787965337627672585),(597,57430728741723228793978967),(598,47834460495901),(599,1117016417478811854),(600,12282331286),(601,1148541614735728785),(602,1139532216055480524),(605,1139534415615606868),(608,11610947636),(609,1117016417478754461),(612,1031421082832273460),(614,9445872489157440684189),(615,7181353014),(616,116561924366471),(618,1031441424602669108),(627,423386195674996755),(628,311992929939422362203222278210),(630,140204511600830),(636,11812503561),(638,229256563695636),(641,100616455241780),(644,9335020892328060756020),(645,119996218070701036592578564),(648,16912449632),(653,140202833535129),(654,34086538346504),(655,16711950549),(656,8302003222551192674454),(658,81922005573685),(659,74958713946827931051933721),(661,100617260753062),(662,138546787024920),(663,572025877857714244),(664,9445746396066469290144),(667,139103322153113),(668,9298118361792853803060),(670,9445881507354093748381),(672,15436906723),(675,100616455241864),(676,1878069770868924469),(678,1153052362329948346),(679,127008962355252),(680,136903559970902),(681,463926292795531286),(685,125909249589300),(686,923325894273106056),(693,13208364209916567019527),(694,999920074092650643),(695,136903560691836),(696,14227914836),(699,6752287544433007804552),(701,127008962683013),(704,32946918338680239438708780),(705,5903647236803349594165),(706,100615448461398),(707,119857304707208),(708,6510329904),(709,4686035996358532849689),(710,3468379737509561810964),(711,170977615298596),(716,1639370194458083372),(719,8449581681490282053765),(722,572004437380751413),(724,3800421137435417001991),(726,140751448563901),(727,948300458099523999769880616984),(729,572013784035090494),(730,1720444885033345071),(731,136903559790678),(732,1648386740299874350),(734,1261037034668236817),(737,1148557008570081332),(738,1040449723704746037),(739,1148544913740849359),(740,156141053255692),(741,1144045712428351662),(742,229261395861589),(743,1153047412446986404),(745,851280946833703076),(747,1819630179841818641),(753,554002134774620245),(756,1148544913942134836),(757,118209782014004),(759,842263300809064500),(761,104465886994582),(765,1031432077814431796),(769,140204712845519),(771,1153045214564819101),(777,13134550210374361554989),(779,1139532766214004893),(782,127008962674740),(784,1144052860663226554),(789,7932924198398115086472),(792,1139529467276009619),(794,572004987136548893),(795,1153060608197230756),(797,100617260548231),(799,1153060607593136285),(801,1153061709118554319),(802,77380587539283388877365300),(803,1720444882952609847),(805,229253879078932),(806,9408839379524223475862),(807,12752183431),(808,8080633258976881049740),(810,572010484829167671),(811,1148541614467678398),(814,1031444175731146949),(818,140202833707198),(825,140752857989293),(826,391859900516638745),(827,1769950938648330244),(828,16711852185),(829,1787965337157812228),(830,549486988999696413),(831,1751958533056086060),(832,1823994134176776196),(833,1842008532686258180),(834,129757741613108),(835,229256563433492),(836,436900846740488214),(837,141303955308668),(838,3547445),(839,23623114829),(840,1148541614467506348),(845,3481873),(846,25388475337673277540737030),(847,3252501),(848,391851654649405465),(849,8080633274370245238932),(850,3186967),(853,572010484828921881),(856,3449113),(857,31435871780660140451487751),(858,3514649),(859,3547417),(860,100617260728470),(862,3318043),(863,3350811),(864,2629917),(865,15369535661),(866,3514653),(867,3547421),(869,3252517),(871,4685909891718528278553),(872,936843840987472005),(873,3252519),(874,229256563826773),(875,3350823),(876,3800484190580992565273),(878,1783483730447679532),(879,7261414630130764430353781572075586),(880,1819512527466643500),(881,4095636594410358423596),(882,3910970979345934680080),(885,123709689569484),(887,194072191344660),(888,229256563433508),(889,68725986926637),(891,93545788386145526235141030261721201226464959899287573),(892,3579091736498750930966),(894,1540282755446136851),(895,67624126308374),(896,824257148368265269),(897,3547447),(898,77077507516135194125549774),(899,1148548762098712766),(900,1445725305884565583),(906,3547457),(907,1153060607526371541),(910,3449161),(911,3481929),(912,9224331408041292513412),(914,14942340130748496445506),(916,14610298737421724516418),(917,1117016417277452492),(919,1035927980860309638),(922,563009333827903570),(923,1819512527802261548),(925,68725181423636),(927,51682885181447),(929,572010484829044758),(930,1148554259388358860),(931,10331293693842240512020),(933,1540287703248683030),(934,140200014872726),(939,6510215216),(940,11611177096),(942,140200014692484),(943,69824827531319),(945,15385071003414905397316),(946,3449189),(947,3481957),(948,84122438541365),(949,8043717261627418091656),(950,1616849445528829960),(952,9408870925616228466740),(953,1148555904158957620),(957,127001042673703),(960,15089733919008555704326),(961,1130507972356784263),(962,8449563661041774395524),(964,11745394824),(965,1860053722890649650),(966,1035937327917334664),(970,103366643712052),(971,136354073264332),(973,140203706269883),(974,1116993323170717828),(978,140203236507823),(979,15503581320),(981,138552828133500),(982,140203236188338),(985,17114652897),(988,1017933926738911284),(989,968378385771470900),(990,1148544913942257870),(996,19949084011750378711433225),(998,1148544913472209068),(999,38387305919393554151710740),(1001,548888),(1002,981872690234269832),(1009,15090697706923750776857),(1015,1148538315999994006),(1016,77380403053827704187617437),(1017,881501563393400308432514744324),(1018,1139541562978074800),(1023,53332153065494),(1027,74961444303618527820193812),(1030,1031448573710205077),(1036,391843407707971604),(1037,972895727549358228),(1042,136901412503606),(1053,104465886683271),(1055,107606942294679253848596557),(1064,1139535514053419196),(1066,1491011),(1079,1148548761762848891),(1084,4686035998007800291353),(1089,136349240836228),(1093,463901001544572935),(1099,117110270566547),(1119,15089828501747556081668),(1129,140204712927415),(1137,1540287703718486098),(1138,12618036870511105556559),(1139,9335043388883103547537),(1148,3416421),(1150,3468379737509561810952),(1151,1139531116745236676),(1152,1387155418165714969),(1153,3383639),(1154,140754602811564),(1155,3383607),(1158,3416445),(1159,4685936918815998140441),(1160,194072191909996),(1163,936844940499099784),(1164,131401304367238),(1165,130857387319462),(1169,1819524075560099884),(1170,391843407708004377),(1172,8449599696438547423365),(1175,3468379728163712974868),(1176,186922815889428),(1177,140202162692249),(1179,3383679),(1182,1387137825643929625),(1183,1387154318519672857),(1185,515045625780947561594479673489),(1188,2892061),(1193,68727664902206),(1194,8191075030989150511246),(1195,9445881522749135487159),(1197,3137889),(1198,4685968444013859700798),(1202,176478126587984),(1203,436900846270660656),(1204,563009331210412054),(1206,138555176239228),(1208,1878058225996832804),(1210,3416405),(1215,3514721),(1217,34088417640484),(1218,3449173),(1222,1720444885033402430),(1225,14647106643980540108804),(1227,1720444885033271351),(1229,15237582618667923464254),(1231,27985436797),(1234,572025877991956500),(1235,707149264204234888),(1237,1387138925356941332),(1240,17114325164),(1241,262470492037476332793191841836),(1242,136904499511396),(1247,138555176222816),(1250,3800421121490753363990),(1256,3416373),(1257,1783634381123854382),(1261,8412634140247971733645),(1264,123314344747334449559617602),(1266,2924897),(1267,140204712624301),(1270,436895898468384788),(1271,3514709),(1272,116561924366473),(1273,123709488152729),(1274,3383655),(1275,1720444883154198590),(1276,116010759012502),(1281,1148541614534819993),(1282,1126021967331893405),(1285,140202431127709),(1286,463926293265309781),(1290,3121509),(1296,3375166),(1298,8523849790),(1301,139103724937380),(1306,468427692929761288),(1308,140204712902876),(1309,53327991832593),(1313,468427692929744904),(1317,68727664812126),(1318,68727664812112),(1319,169328482099236),(1320,14905446627756126642193),(1324,3837377678728411873288),(1325,1121519466880598168),(1327,122414069709916001290829830),(1329,139102919516317),(1332,139100905914525),(1334,8376892688969767052951997208797193),(1336,1126024165952250003),(1338,229256563695684),(1344,27649646686),(1345,15237402456538739040278),(1347,572010484829167686),(1348,1396185707164639270),(1350,25502408829),(1351,68726725288016),(1352,2891838),(1353,6510329918),(1355,117661570228358),(1357,8389607486),(1361,8523849783),(1366,14647097636781151133702),(1367,153941761531912),(1369,186923755413586),(1370,1715926989069852697),(1371,136349710737540),(1376,136354543165644),(1377,572010484829167636),(1380,68725181423641),(1382,115457101795687044351639596),(1384,138551150108828),(1385,17282053276058650089243089998113587225),(1388,1531271707766267929),(1390,1026920776303419446),(1393,1153061707239055532),(1396,140202833838225),(1398,25502392411),(1401,1143993478645817425),(1404,2089209),(1409,2072825),(1410,9224227824150620070045),(1413,436893145997934600),(1425,106398017173118717551386644),(1426,139103322087600),(1430,1148555359906676919),(1431,1261037034399662085),(1433,16711868629),(1434,34088551882790),(1435,69827377766494),(1436,16711868569),(1437,2040033),(1439,69827377766487),(1440,3579091736498885025817),(1447,1117010917370028164),(1448,1013431976379195590),(1451,1612349146651205719),(1453,572025877857714196),(1458,968389378672681031),(1460,972869339471618183),(1466,972865490711134341),(1468,1148554259522642124),(1469,153933305790469),(1470,140204712960188),(1471,1612345298226176038),(1476,7674638256168252801159),(1478,9408852906269715611783),(1488,140203236532407),(1491,118210252169394),(1493,15090972426501020377113),(1494,1153061707239112876),(1498,1135032458745126981),(1502,118209782366271),(1505,1531270607113789465),(1508,382843353399721992),(1511,69219341839931097863897173),(1513,14647012062339038109700),(1519,140203236565127),(1520,69825498669118),(1522,1396149973036507155),(1523,193522570109019),(1524,1720444884832075831),(1536,136353871487108),(1538,9298010288047657279635),(1540,140204713033950),(1546,208915598712877),(1547,13209309965838315200559),(1560,1711436586065633325),(1561,21475876923),(1564,12101532540045589946385),(1566,208915598286893),(1567,1148555359436914878),(1575,126457864577158),(1577,1072086299601879153838980743174),(1584,5679337159514763458467752835473433),(1592,34088551882774),(1594,8412688192243149996164),(1597,572025878663118910),(1599,9150557926050648621188),(1608,119696643221691613122756674),(1609,122408425186410819356295234),(1610,119688342092277903713206338),(1611,38386973864499874327928857),(1617,140204712829133),(1626,1148556458747240655),(1631,13134644787616005505101),(1634,108211847831768195333365839),(1639,7674638256168252850309),(1640,21475205137),(1644,1531279404347629573),(1645,175926021578769),(1646,193520556818449),(1650,139104932864215),(1657,436900846740586518),(1658,69827377741886),(1659,68725987065939),(1667,563003286044205078),(1673,129757876101284),(1674,572013784035156053),(1681,1531279404347662361),(1682,572024229395677246),(1688,3800484189481279455252),(1693,208928685137965),(1698,169328482099220),(1700,382843353399738388),(1704,17114833071),(1707,140754602934447),(1712,1153061709118496990),(1715,140754602811582),(1716,9335178530960543547549),(1717,119311306506264),(1728,9445881507353825247377),(1729,999917878962176135),(1733,1040453574143393927),(1734,16711950551),(1735,139103590695076),(1740,153933305790481),(1741,14093884498192760496183),(1748,1396185707164614678),(1752,7563957791726800871560),(1755,21475876919),(1762,140204712960220),(1766,1013428675696337044),(1767,972885831676248197),(1778,140203236311206),(1782,15089819494550180372486),(1795,1878069767647412269),(1809,140203236565158),(1810,140204377366732),(1821,1121515609998917656),(1822,1157562007659970644),(1823,1116979029519540358),(1828,1134986279256858705),(1837,262470492037476332790507159556),(1845,762601289780493551067883257862),(1847,119687567288493311217205314),(1849,1008906931979452512),(1854,229254953082962),(1859,116561924366485),(1861,140203236565190),(1866,77379554490085665703985309),(1869,1315079681447600149),(1872,1153061709118447799),(1874,126457663250599),(1895,1540278906819895303),(1899,88520954478620),(1911,12819292332),(1929,1035951066040688711),(1935,46246947236024010383204373),(1938,67102135280663800793243798),(1946,136351724003460),(1949,1116978479696093205),(1952,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74007810d1035 0x1c0c4ba80868193 0x6ac28c875b0ea2 0x219c0b388dd14c6) (w 0x32444c81cb01fa 0x3c0ac88d108b6 0x232c46f8043003a 0x354426687968087)) (q (w 0x37e301865f14c6 0x381c37885490465 0xa9c3ad875105c2 0x2ca07ac73b01ee) (w 0x1f5404781b30916 0x2ce283864d075a 0x3d406b862b10cd 0x1f0c0f0875109fa))) (q (q (w 0x1da406f88dd0166 0x50c283864d0046 0x564468845b0396 0x11fc44c8043003a) (w 0x14940b94023801e 0x226406f876911ba 0x141c499864d017e 0x7400781cb0286)) (q (w 0x22dc01180430167 0x5cc1af8e3e8047 0x120c1cf81430986 0x10e007801d03b2) (w 0x10c1e189550ed1 0x7640a184f513e6 0x8e0078023003a 0x1e0b3800711b9)))) (q (q (q (w 0x219c0ac845b11be 0x11fc44c80230b8a 0x3d40f04043801e 0x15fc01d837a817f) (w 0x1c6c17383b10766 0xe042e685430df6 0x1bec020403b86d2 0xea020c73b0a92)) (q (w 0x388c2af83870412 0x6cc13482610822 0x1f54253829d1182 0xafc194804100ee) (w 0x2fc3e18453011e 0x92c46e873b01ae 0x19343d28c09075a 0x72c02185bb0a0e))) (q (q (w 0x564468888108b6 0x219c45b8561003a 0x11fc44c80230b8a 0x75c460403b801e) (w 0x1c44c40418a92 0x56422d88df0192 0x8c00785c510ce 0x3c0a1803b0166)) (q (w 0x27cc1cb84c2800f 0x8c00e800f073e 0x1840614007800e 0x1adc4ba808702c6) (w 0x14643ad87510e06 0x2b2444e400f819a 0x8e0ef8858803b 0x1f7c467807b1199))))) (q (q (q (q (w 0x10e00e88e08077 0x8e42af83e713e1 0x8fc14f85a103ea 0x21e58188cc80f7) (w 0x23e11883730471 0xcc40dd80650a39 0xb6c42a8895113a 0x1d444f78b228167)) (q (w 0x240432586f50d5e 0x2272059c2a70166 0x3bc07588950376 0xb6c42a82a70166) (w 0x16cc3f189e08167 0xcc4060800f17c2 0x226c47088d501de 0x21a007c2db10aa))) (q (q (w 0x21e00188931592 0x1ec77781550889 0x3060018869017f 0x55420a8c93022d) (w 0x21643058a4d1496 0x2b2400e8a2510da 0x2cc2678b030182 0x26fa00ecb3308b6)) (q (w 0x744478b031592 0x169200ecd8d1666 0x1f42059c7d708b6 0x1fa459980b3017e) (w 0xea00ec003003a 0x26ca007caa3001e 0xcb4199841509b6 0x1445268a4b07ee)))) (q (q (q (w 0x14ec2be860b144a 0xee43688911136 0x3bc46188850099 0x133c043803b1592) (w 0x2c0c0218003001e 0x3e00e845b1666 0x2c0c4df8ac90741 0x9f2007c00f1666)) (q (w 0x26143b2883f1866 0x10b4386876f0f52 0xfc41fb86d50f3e 0x2c0c3f3860b151a) (w 0x1f843e98b330fae 0xc3ef857d0a76 0x7400787e90fba 0x2ce40038af9000e))) (q (q (w 0x56c0ae4007800e 0x12a43c08118801f 0x10c426e8e6f0776 0x7bc378401d871a) (w 0xef420e841e8077 0x17841f184008087 0x238a026c7170bb2 0x1ab44e88903127e)) (q (w 0x248c4cd40878d5e 0x144c3ad874f0142 0x39c26f808714be 0x21e4e281270256) (w 0x237c32f8ca312ad 0x2344440837d010e 0x1f944e2812d10ce 0x39ba059c0071152)))))) (q (q (q (q (q (w 0x12a428980bf8d1e 0x56c34381630ea2 0x271409380b311ba 0x22a4468888101ce) (w 0x17ca059c7e5000e 0x6bc79a80c18682 0xdf426585431252 0x36c44ed88fe8187)) (q (w 0x1044143876b0176 0x14ec2938ad3039a 0x220406188c10afa 0xdf431888a9071a) (w 0xcec58240c390ce 0xa641d68a690c32 0x243c26f88670186 0x389421f40c39152))) (q (q (w 0x30c46f80c99946 0x30e46e837d0996 0x201c09686f718e1 0x2cfc46f8a0b054e) (w 0x1c454838d0862 0x2b2444c888111a2 0x232c05988010fca 0xd8479a8782819b)) (q (w 0x170459682fd06fe 0xd1450583790f2e 0x161c18740df912e 0x135c06f40f580b6) (w 0x98c47e80d71182 0x22a41c68881001e 0x226446f8a0b01ea 0x1c24a80c31592)))) (q (q (q (w 0x1f9445b80b31002 0x29342e0886e81fb 0x741e884150f2e 0x22a4468888109ae) (w 0x2b2444c8a0b000e 0x44605988010fca 0x20043f2815b0e8d 0x389406f41218166)) (q (w 0xa1c2c340df86f2 0x23042be852702af 0x44409080d701be 0x225c07e812b024e) (w 0x237c50580cd10ce 0x30c5648899167e 0x22dc24a80b31002 0x22a4465838d0fca))) (q (q (w 0x1e8c1ea40b3800e 0x102428c820f09b2 0x1c343a8821b0a26 0x39c492868710ce) (w 0xf446e87e51102 0x2372061c0071152 0x1c454803d167e 0x4b41918160819b)) (q (w 0x1c454888110ce 0x1c1c2ba40df8fca 0x135c06f821b068a 0x1c454803d11ba) (w 0x4b468340df8b76 0x1f9400388a910ce 0x1542f8840281fb 0xd146f285751236))))) (q (q (q (q (w 0x3d406f80fd0436 0x33446f85bb1416 0xf446e8ac91132 0x20043f280071152) (w 0x15645b80b30186 0x1af434081810325 0x237c49184e3065a 0x274438988d300d6)) (q (w 0x49c35786b510ce 0x16f428e812d0256 0x234444080e7138a 0xc3c454803d1196) (w 0x12f426b831d0f86 0x1f9402a800706fa 0x185c30387f080d7 0xdf425e806b1002))) (q (q (w 0x135c02a866d000e 0x24fc230406b91ba 0x1abc35689d11206 0x172c0658ac08167) (w 0xee4151831d122e 0x1f0c02d81d5084e 0x234c05985bd02c6 0x39c4e2812d10ce)) (q (w 0xdf425e87e51002 0x232c1c680550cda 0x1c45488dd007a 0x185c3cb403d80d6) (w 0x10c14c8b251582 0xdf425e803d0c7e 0x1c46e80550cda 0x39c0598162807b)))) (q (q (q (w 0x1f9400388a91002 0x1ae4cf86ae8087 0x16c43398b571181 0x232c33286590846) (w 0x1ecc3338ae3068a 0x1ab44fa806b11be 0x206443384d700aa 0x1c454880101ce)) (q (w 0x662059c03d0fca 0x2ec03e82050d8a 0x16c0ea84270546 0x2cc2de81630f86) (w 0x1f9440080e700aa 0x282c20240b3807a 0x53444c88df097e 0x219c153812d0832))) (q (q (w 0x1543f280071152 0x187c13382b48187 0x32e50286510d46 0x2892052c3410149) (w 0x294792824d1246 0xeec1e880cb0f2e 0x4ac45f88990d02 0x35c07780db0246)) (q (w 0x22040b18161165e 0x73c31187e511a2 0xf426b80c300aa 0x1c45484e509c6) (w 0x1992052c03d00d6 0x33633383450c0e 0xa7448b8f351e49 0x16c1878365084e))))))) (q (q (q (q (q (q (w 0x30c06688df014a 0x2cc0e784d70fca 0x32c0ab40a580aa 0x35c0778899112e) (w 0x3a5424940b38fca 0x33406140df8a6a 0x237c1268acc8187 0x86c5d083890936)) (q (w 0x238c2f388cb0086 0x240c49b893f127a 0x48c35786ad13a2 0x2064497816310ce) (w 0x1c454880101ce 0x10e05280550fca 0x2b405783f50131 0x1c4449b869b0942))) (q (q (w 0x1b842eb82930e16 0x182c15b832d0666 0x2cc0d48ac08133 0x6b403e80990f86) (w 0x1a6425f86e1049a 0x36c1f488990d02 0x46406b80ef01d6 0x1cfc15b8333065a)) (q (w 0x73c31188d11102 0x219c30580550086 0x1f9401e80a50b16 0xd9204cc0071152) (w 0x2b60a58f35050e 0x26446f84fb0185 0x176a021c04300aa 0x189c25085910b62)))) (q (q (q (w 0x248c05087a30f5e 0x39c27382b70d02 0x29446888811002 0x154213806500c2) (w 0x1f94021830f0546 0xf430580071152 0x2b427780d080c3 0x219c0308587053a)) (q (w 0xf400388a90b16 0xc3c213805b014a 0xf602a87e50086 0xd1417584af0925) (w 0x48c0ea8ae91b02 0x39c40c892f10ce 0x29400388a91002 0x1f94021830f084e))) (q (q (w 0x15401e88df0cce 0x36c45bc80de80c3 0x237c333806103b6 0xc3c21382a3007a) (w 0x1c02a804300b6 0x132c064403d8fca 0x15603b83fe8087 0x36da030c3ff11cd)) (q (w 0x184472d409992ca 0xadc384841501e2 0x137c6db809902ca 0x81c098812f0662) (w 0x2865488cdc8133 0x1c644d5869d0765 0xcc41c6899b0dda 0xa9c2c78a88814b))))) (q (q (q (q (w 0xec46298722815b 0x84436b87790afe 0x232c2bc8387015a 0x150c11781e7014a) (w 0x10dc22b8369070a 0xd2414180890822 0x9bc14b89170b0e 0x114c03b8061048a)) (q (w 0x2843e182a311ce 0xa9c16d84df02b2 0x4bc09183a30662 0x43426582070262) (w 0x20040e588dd06fa 0x143444088d10132 0xf446f80071152 0x237c26f833119ea))) (q (q (w 0x63a030c0071152 0x1c042a3408989be 0xefa04cc21b05e6 0x5c404d80a18202) (w 0x10440e880770172 0x337428b828f0f86 0x266c385874f06a2 0x2302052c8df09be)) (q (w 0x8244fa8b7f0022 0x5c2008c14105ea 0x1f0c0e880770142 0x864008874f19ba) (w 0x232c052832905ea 0x226446e81410132 0x237c26f8635166e 0x18443380071152)))) (q (q (q (w 0x225c2c14011807a 0x226408681410396 0x22a446f838d150e 0xf40308867000e) (w 0x1f0a008c0111002 0x1e7466e80750456 0x232c1e380990e9e 0x237c26f803d0022)) (q (w 0x1c454806110ce 0x1861a0829a8023 0x7846b380ed0eb5 0x4432f8a3904be) (w 0x3c411940a189ae 0x1a1c37883dd069e 0x1d4430789b30e2a 0x293414982910eb6))) (q (q (w 0x28446e875703c2 0x136443388d11102 0x106c00388a909ba 0x27c04b89e68143) (w 0x28e412f89050842 0x44151865f1946 0x1f0c0e884d70322 0x22a425688990142)) (q (w 0x157204bc03d000e 0x1644547408d811a 0x22c0f9841104da 0x634125408b8da2) (w 0x71c0e18797013a 0x250a052c1d1088e 0x25240cb40ad8842 0x2c4208807d0a32)))))) (q (q (q (q (q (w 0x2be0be81b9199e 0x196c2e8802d045d 0x2bc0e28227175a 0x2b43cb861b187e) (w 0x23404589b1014a 0x1dc0e88191000a 0xd3a016c2a311ba 0xca40be81970d82)) (q (w 0x122c0e381c100fa 0x24c2ae407d8136 0x6240c5824b0f2e 0x111c0e381c3013a) (w 0x9ca045c07703a2 0xca44c18b3503ce 0x2adc03e83570116 0x25c06982a3005a))) (q (q (w 0x2843e181d100ee 0x644008803d09ae 0x219c2568899054e 0x359a016c0071152) (w 0x28e412f8a930652 0x1f632f8ca31c4a 0x93c34682af1cd5 0x1d6c097813105be)) (q (w 0x341c549858902be 0xb403e88dd0a26 0xa9c00888d11102 0x22a443384ad1132) (w 0x1d643a6402d800e 0x1d3403a81f30282 0xb403ec1410eba 0xdf2016c011007a)))) (q (q (q (w 0x29441aa40438086 0x1d2c000408b869e 0x7c4c980f90866 0x240c4e88d45149e) (w 0x22c385870d120e 0x39bc392869f0da6 0x161a000c4dd09b2 0xe3c041401f80ee)) (q (w 0x240c6a28a4f0dfa 0x145c3ad874f0d1a 0x67c00f87c30002 0x22042208a0b0356) (w 0x4401e815911a2 0x1c454802d1002 0x2ab473785128003 0x1d043a88ecf0d1e))) (q (q (w 0x2264215873b0082 0x22a446888810002 0x4402188dd000e 0x219c003802d1002) (w 0x4403e803c8003 0x14c439540018002 0x12243338a03045a 0x2a8c46f401183a6)) (q (w 0x219c29b88dd0022 0x4601e8001116e 0x168411384d10abd 0xa2200fc3c503ea) (w 0xb627d8405030e 0x1ccc2c885e30f15 0x148c55985c10a9a 0x11406b802d0986))))) (q (q (q (q (w 0x7c460853b0afa 0x3b5c215864d0496 0x181c6ab87b31196 0x1d7c46f866709f6) (w 0x200400088b7007a 0x226443382a7043e 0xb600388a90022 0x154c113816d1181)) (q (w 0xb40918ab7027e 0x13ec6ab87b31196 0xf43af88df0cce 0x1c4548001116e) (w 0xb6008889910ce 0x148c1d689190bbd 0x60c2b6864d0382 0x1da4037807702d2))) (q (q (w 0x87c4008ed7005a 0x237c33384fb054e 0x2264433803d0ebe 0x22a400088b70022) (w 0x4c261402d800e 0x199c27d802d0a7a 0x1d7c10f88df1002 0x22a4008889906fa)) (q (w 0x1c00088b7007a 0xb8a008c867054e 0x12240e98dcd0072 0xf40088001116e) (w 0x7d469888c08027 0x3bbc14f822f03ce 0x5c471f821905ea 0x19f476b8f1f1002)))) (q (q (q (w 0xe8c21580010c16 0x26446580131132 0x1c454803d0022 0xe628d88de805b) (w 0x4400088b7005a 0xf40088141007a 0x15f43b68b7e805b 0x3bbc13588c106de)) (q (w 0x17dc4fc82f10412 0x20040c18e3f01aa 0x4305867d1dae 0x16c00988990746) (w 0x232c1c682b900de 0xb43b4813b0132 0x1c454803d0022 0xb62e787848027))) (q (q (w 0x445b80130071 0x1f62000c03d0022 0x5441ab40118036 0x1be43c089e08027) (w 0x4b4101888b0ffe 0x1bcc36e4039854e 0x3ac06d867b003a 0x2064445827507f2)) (q (w 0x28d201ec2a7025a 0x52c1ab4041882a 0x10e3ae81510eba 0xd6403484150765) (w 0x23940f084d91cde 0x1c6c3a0875111c6 0x11633b86930856 0x1142a48e0707b1)))))))) (q (q (q (q (q (q (q (w 0x16a46f68aad0efe 0x38c564842b054e 0x8c3eb404581ee 0x1a653683b48047) (w 0x136c20a868d028d 0x292c52687a30e1a 0x182c0288a8d0d0e 0x12a455781168107)) (q (w 0x136c20a87290e4a 0x28945258a4d0646 0x228c028808301b6 0x2a8c42d860b0006) (w 0x1c43888a50aa2 0x147c44f40518002 0x1c446800100a2 0x14457c88ac80a3))) (q (q (w 0x103a028c001000e 0x400385510882 0x1804000405180a2 0x1842bb81368107) (w 0xff2030c2a30472 0xe2030c06100e6 0x22ec1c6803d037a 0x4b442a88cf11b2)) (q (w 0x74377868e8073 0x3e00781270256 0x1ac44bf81e5017d 0xf61a7870f0e26) (w 0x1ce43486cf137d 0x1cc1118b3f10b9 0x14404186690cde 0xe443540738002)))) (q (q (q (w 0x198c00180730d16 0x14400080830cde 0x73444b80608073 0x163401a81230f8a) (w 0xd640184df0f56 0x2a02030c38d0e85 0x1a0409181171336 0x137c39f80db01d6)) (q (w 0xe34043803500c2 0x26fc46688d5110a 0x19a43318003000e 0xe402880830cde) (w 0x2cfc45840358002 0x2cfc01a40618006 0x1ac0ae407380a2 0x7340658586810f))) (q (q (w 0x36640b087bf00b6 0x27143fc84d700d6 0x22ba045c08701ae 0x1efc6188e73006e) (w 0x19c36e8117121a 0x19ec340874100b6 0x119c47e8333065a 0x36c045818f0e7e)) (q (w 0x27143fc808701d6 0x22cc43a838d0c16 0x1a0408b8a24806f 0x1ac0b18065010f) (w 0x1ac075808680d7 0xdc09181270256 0x18403988751166 0x144041866f0cd2))))) (q (q (q (q (w 0x296c01a80010072 0x20c3378159000e 0xc8c6cc40358002 0x1c8401bc4590f8e) (w 0xca401f82f10bea 0xe4564889d007a 0x19bc45d88d90d16 0x20c33180351112)) (q (w 0xda01ec0510002 0xde4448ac9007e 0x22ec01b83a50079 0x19bc01c80350d16) (w 0x1a2400080830cc6 0x233c33788bb071a 0x20c3318003006a 0xea01bc0510002))) (q (q (w 0x1d4436685930b2e 0x10543478681151e 0x414007801d01d6 0xe3401b81270256) (w 0x222445d88cf11b2 0x198c33780350d16 0x14400080030106 0x1f7c33c8892801f)) (q (w 0x76000800f0006 0x4334800f019d 0xe3426f8104806b 0x1c0078011006f) (w 0x19e459f87e88073 0x440008083006a 0x126201ac007001e 0x7401a889d0072)))) (q (q (q (w 0x760008af90002 0x1b7a01ac2d106ad 0x11a01cc4d909ba 0x4003800f0a3e) (w 0xc9c3eb403b803a 0x74023803b007b 0x76003800f0002 0x23641c680450e75)) (q (w 0x1f4c0008003119e 0x3c00886550746 0x457c801d000e 0x2be40b788ce8077) (w 0xc0038011003a 0x1ae2022c001001e 0x155c0fd85f9028a 0x18b41b485910abe))) (q (q (w 0x1ec1d1890d14ea 0x2a1c43584410006 0x3c0088045071a 0x401d801d000e) (w 0xa8c0e8805480a3 0x48c3e381371dde 0x1d043a8874b03c2 0x2314435807b00a2)) (q (w 0xe34543842b0006 0xec52d8011008a 0x74220850d001e 0x457c8001000e) (w 0x164c3b786de8077 0x1cd453a84d909ba 0x2a1c01d836f141a 0x10ac3e98045071a)))))) (q (q (q (q (q (w 0x1c00780110746 0x2cec023401d803a 0x3c0008007003a 0xb6c42a83fa8003) (w 0x3e10982ee800f 0xf7a00ec2a30461 0x743e3403b94c6 0x12f4053401d8412)) (q (w 0x108c375404588f6 0x15626384b480a3 0x107427b827f1ac1 0x2fa2030c6670f7a) (w 0x27c006406b8ac6 0x20e1cb82ba80e7 0x40fc83131b1d 0x41618d68810f))) (q (q (w 0x408980868117 0x1ee2043c00102ee 0x156c32e824b0002 0x14fc2a782cb07c2) (w 0x10e41b1408d8002 0x2f7c745857b0bd2 0x1b426440938002 0x25e0008299042a)) (q (w 0xb7426a810706ad 0x266000828d0bd6 0x10d422781851b05 0x4083811b06ae) (w 0x27e59988dc813b 0x1f94050cd6b0c09 0x1ca2052c45b010e 0x25fc4fb868f0a16)))) (q (q (q (w 0x36407289370d62 0x1f3c385870f0e26 0x16cc0458801069e 0x2346c788cb0be2) (w 0x7e446883310b3a 0x237c000809910aa 0x26459988670b86 0x46c2cf408b8002)) (q (w 0x27c04580a48133 0x22c04888b68117 0x220a045c09f1666 0xacc08382990096) (w 0xbe416e84d50616 0x7e44878867051a 0x28ac46540918002 0x24600081f90122))) (q (q (w 0x27e00081f906e9 0x1f9404888b7097a 0x237404588a9010e 0x13415983ac8123) (w 0x42ce865f16fa 0x22c043850d092a 0x13604888df11ba 0x13445b84bd1b89)) (q (w 0x13646e809111be 0xb742e982190a71 0x40fc828d05f2 0x2334487896c8123) (w 0x24443489bf0006 0x21c3f3808b0aa2 0x2c0c0264087809a 0xaf4192404d810e))))) (q (q (q (q (w 0x8ea043c00108d2 0xa94043408b8002 0x7e41d583130502 0x4089804d0c46) (w 0x404c40878fca 0x266551804c8123 0x282c44183990f2d 0x17bc1d683170796)) (q (w 0x1d1421a8801068e 0x29600081f904b2 0x1cdc0e482510b91 0x1b1c1a783550652) (w 0xc0c0e440a78e2a 0x9342fc89b10492 0x18b42c885990ab2 0x29c3ad87a30d1e))) (q (q (w 0xf0c0ff877d013a 0x494094847914be 0x215431185430246 0x23421a88d105b6) (w 0x21c0fc82590e8a 0x402680a50322 0x89c56881e2813b 0x300423c80571106)) (q (w 0x10d416d86230796 0x7e412c8745011a 0x15e000804d0322 0x16c18782a30991) (w 0x2740b040a78002 0x21c0528057014e 0xcac197810880af 0x1d6c316834f0d1e)))) (q (q (q (w 0x1adc169890d0e26 0x150c02b86af0d6a 0x22dc04c88df009a 0x313c2d681e280af) (w 0x195c5c68b511106 0x127c04c88df0cce 0x10d40fc8259011a 0x22a402b847b0122)) (q (w 0xb4c4d940578002 0x1d6c197868f011b 0x58435686b71506 0x20041a3844901ea) (w 0x125446882db10aa 0x6f41fc815908b6 0x445b812d0ffe 0x584020808c8123))) (q (q (w 0x8a4104820b014e 0xfe446882db10aa 0xe3409687ff037a 0x243461e805c8083) (w 0x1d5c3ad87510e2a 0x5741d780d90a32 0xb6c42a816116f6 0x160202ec12d07f2)) (q (w 0x24343ad862d0d1e 0x17435786b705a6 0x232c1c680910082 0xb6c42a85430126) (w 0x6f443c88df11a2 0x15c096804d0ffe 0xba020c8b7010e 0x199446f402f8002))))))) (q (q (q (q (q (q (w 0x1a8202ec3290662 0x21c02b808d871a 0x1040fc825900ba 0x4b44b440918002) (w 0x2444658d130b22 0x7e4026825900ba 0x4020808700ae 0x8d412e883a8083)) (q (w 0x220c02bc2190462 0x7e417c802f09aa 0x40208867051a 0x10202ec0a10083) (w 0x181402040879666 0xa942ea804a8123 0xc4c0fe86010ab2 0x3254254851d01ae))) (q (q (w 0x241c4bf8be50d1e 0xadc1a7870b0e26 0x2be4456860b0662 0x11bc1ab804d114a) (w 0x40fc8041005e 0x121c44f885b10aa 0x17404380410122 0x1f7c198808880bb)) (q (w 0x116c02386790006 0x1fa2043c041090e 0x1f44043808995f2 0x104048867900ba) (w 0xe7478981ea810f 0x12a049c12d0662 0x416a82b10532 0xa8c57987568133)))) (q (q (q (w 0x264568808f051e 0x1343118af91176 0x24424383350006 0x11bc0fc802f06ae) (w 0x24c04cc0010082 0x121c043805d0006 0x262043c0410122 0x21c430885d006e)) (q (w 0x1740268091090e 0xd5a020c0410006 0x7e417c802f00ae 0x104000828d09aa) (w 0x1f5c20889ec8083 0xd5c19c80ff0fea 0xcc14c804b0462 0xda418582b301ae))) (q (q (w 0x363c34283110626 0x40fc80410b3a 0xd5c03a872e809b 0x1d4406b84fc80bb) (w 0x1f0c15281e103fa 0x1bc11c82a3075a 0x1f94236861d00ba 0x104026852d1132)) (q (w 0xc2a026c00103f2 0x174188806f0f12 0x7e42368a2b1b1e 0x214474340878002) (w 0x1ba414a40918492 0x2665f38c608127 0x2761408311179d 0x28600081cd07a5))))) (q (q (q (q (w 0x2840e681a7050d 0x104426b81e10f86 0x2a8c46f85190a26 0x1dfc1ec40a18002) (w 0x1adc4868d3b0fc6 0x2843ad87510e2a 0x28602088990a86 0x363c34285f90121)) (q (w 0x28446e859d0586 0x246000804103f2 0x24204ec0010139 0x246433804d10aa) (w 0x22a2050c8d10f9d 0x22641d188dd0b86 0x1f22052c0010082 0x58c1978251024a))) (q (q (w 0x1abc1a7835502ba 0x29427e80a30e1a 0x10444c80a111be 0x56402088991e76) (w 0x13443380911002 0x2c0c296404d90aa 0x28602680918002 0x2272052c5d50471)) (q (w 0x6c0208571006e 0x7f201bcaf91672 0x13c152840d02d6 0x135c11c8235075a) (w 0x1814082806f027e 0xe340fc846d00ba 0x2be44678b390036 0x1954000804d0006)))) (q (q (q (w 0x2ce400d80a1006e 0x3454435404f809a 0x2be401b804f10c2 0x2840018b390036) (w 0xc5c1ab4037809a 0x11640478ad1012e 0x25fc0f087b10546 0x7e404e8a8d0f42)) (q (w 0x1f4432a80110c16 0x10402680030fae 0x28401b80010c46 0xde02680370112) (w 0x1e52027c0410931 0x17ea044c0010562 0x8e41ab81150052 0xc5c04483ad0096))) (q (q (w 0x1f3a025c00103f2 0x2354025880301d2 0x15443008b030d16 0x21541c8804f0746) (w 0x190a027c04d006e 0x2a8c44e40898b82 0x58a04bc04115f2 0x1f1c35b82a309f2)) (q (w 0x12c7a08a3b00e2 0x2be430284911546 0x1040ac850d03f2 0xdc0278001012e) (w 0xa8c3db4097809a 0x2934568841b011e 0x1244305809d0096 0x7e457c860510d6)))))) (q (q (q (q (q (w 0x13442c86230006 0x25c00080410a1a 0xde01b8159009e 0x1ac44bf868f0131) (w 0x1aba025c70f0e26 0x1360b18b0b0402 0xf2027c3a30aa1 0x10444788990082)) (q (w 0x1074322403d806e 0x1f6c336809f001a 0x21e0008037010e 0x7c2047c0010179) (w 0x40fe40978002 0x27600082248133 0x922050c0010239 0x414040a78002))) (q (q (w 0x2be0008346815b 0x41a058c00101fd 0x408740b38002 0x2fe000811a817b) (w 0x7b205ac0010169 0x414640c38002 0x32e00082a48193 0x96a066c0010585)) (q (w 0x416740cf8002 0x34e00082d481a3 0x5a06ac00105ad 0x416c40178002) (w 0x37e00082e481b7 0xc2a071c00105ed 0x418b40e78002 0x3b6000877281d7)))) (q (q (q (w 0x9c2077c0010631 0x418d40f18002 0x3e6000833e81ef 0xdaa07ec00105d1) (w 0x41c540ff8002 0x41e00083c08203 0x4f2084c0010791 0x4226410d8002)) (q (w 0x4460008450821f 0x117208cc00108a9 0x4121411b8002 0x4860008474823b) (w 0x1202092c0010fe5 0x406241278002 0x4a60008502818b 0x9a095c0010a11))) (q (q (w 0x429640278002 0x4ee0008220825f 0x2aa081c0010205 0x408940ab8002) (w 0x45600081148227 0x7e209ec001080d 0x40fb41418002 0x42e000810a828b)) (q (w 0x11b20a3c0010619 0x43b8414b8002 0x54600082f8829b 0x117a0abc00105b9) (w 0x4162415b8002 0x57e00084c082bb 0x7fa0b1c001079d 0x42ad41658002))))) (q (q (q (q (w 0x5ae000868482cf 0x19120b6c0011d35 0x42f5416f8002 0x31e00080c682e7) (w 0x18a07dc00101f5 0x430e40638002 0x5f6000848482ef 0x1eea0c0c00108c5)) (q (w 0x21c09740018002 0x11c59c88b6810f 0x20342fb85208307 0x1e34020848316d2) (w 0x174037823500a6 0x237a029c1410296 0x14c00889a509da 0xc1406b8183064e))) (q (q (w 0x32c04b80990602 0x1740378239075a 0x5042b080370296 0x1f6c59d87e480a7) (w 0x21c01e803700a6 0x22c400188b680a7 0x5da02ec053006e 0x36340c1c8cb0082)) (q (w 0x59c1b4852e830b 0x18446f853f0856 0x21c0c28011064e 0xc9c02988cb007a) (w 0xc3f2403d80ba 0xf6029803d0fbe 0x22e457c8aa31175 0xdc45b80371606)))) (q (q (q (w 0x12ec20e816e80a7 0x10444d866d013e 0x3420e813c80bb 0x504336809f0c6e) (w 0x2a8c0298d8d11ba 0x173c014801e801b 0x5946ab829f005a 0x13cc0a08041074e)) (q (w 0x158400688df0cce 0x36340c180531b1a 0x4541ab400d80a6 0x2dc005805c803f) (w 0x3455180410f56 0x355c08d400b80a6 0xa8c259814c8053 0x1d2435b8d990f86))) (q (q (w 0x19d446588010e96 0x237c096842b02ee 0x10459d88991152 0x14c01e800d0016) (w 0x9421380788017 0x217459d8866801b 0x296a005c0370016 0x5fc6d4402d8082)) (q (w 0xeec15682ff0d7e 0x32c12540379366 0x1eac027837c807b 0x1762db88a880a7) (w 0x174a030c0b106ad 0x226c03cc0e70426 0x5440a080c90082 0x1e446e40878016))))))))) (q (q (q (q (q (q (q (q (w 0x2c0a881410192 0xc040aa80a080f3 0x84c04fc07b0496 0x1e430085d30cc6) (w 0x50406280c90082 0x21c029800b02a2 0x52c1ab40798082 0x21e00581410222)) (q (w 0x44600581730fca 0x2b440888af9013d 0x5cc04381190322 0x55c0a880c50082) (w 0x27e03c86230016 0x5043f28057010d 0x296a088c00b02a2 0x44402b80871676))) (q (q (w 0x5440a08041013e 0x55409b40878016 0x226457c807b013f 0x64456880c50082) (w 0x55c0a080570276 0x15e311800b02a2 0xca467981230141 0x227426f8c7b19ee)) (q (w 0x226459d8af9111e 0x2c0208057111a 0x19cc04f405780f2 0x84c31186410ce2) (w 0x3240a881410ba6 0xf5c24e84e90016 0x144c0ca841107e6 0x1c43a886c70a32)))) (q (q (q (w 0x22dc40084fd0146 0x15c0ab80d71102 0xb6c22d84cf00f2 0x5042e9821301a6) (w 0x27e00581510192 0xcc01280a502d5 0xc04050814f023e 0x180457c807b0496)) (q (w 0x174c10980d3013e 0x50406280c90082 0x21c0ac815702a2 0xc045d340258016) (w 0x112c1b486c30496 0x35c546879f130a 0x5042e9821302ae 0x1ee00581510192))) (q (q (w 0x1a44339800d02bd 0x363403d88df0cce 0x2c0ab8173004a 0x15c043815900f2) (w 0xcc2c8816a801b 0x27bc3d080430c5a 0x22dc561893111be 0x2c0ab80d71152)) (q (w 0x940ac802c804b 0x1e40438057001a 0x20342f88ea0804b 0x10ac5ad88df0cce) (w 0x35c0a080411152 0x9403c800b02ae 0x9459d8057001a 0x3679d8b5a8017))))) (q (q (q (q (w 0x9c0ad81a502f5 0x11fc089843518ea 0x161a012c00b0212 0x26c03681c1030e) (w 0x31d2013c1cd02a6 0x36c23f81431b9e 0x1f9400584350226 0xce0088899005b)) (q (w 0x1a3c072850b1921 0xeca003c97f000e 0x48c20d8cdd16ca 0xda40e681610f86) (w 0x298c09580f701ea 0x1c40084cb019a 0x1c74358897f17ca 0x1c2c3878713120e))) (q (q (w 0xcc455188dd1b6e 0x215421a886711a2 0x22a444c800b0066 0x3f41ab4007916e) (w 0x2fc1ab40338242 0x51404c40418166 0x34203cc0bf00af 0x1e45a783570166)) (q (w 0x1c064889902e6 0x8640738032800f 0x57477782f50426 0x1c45440338192) (w 0x4d435286c8800f 0x17b4217825702da 0x110c225876312e2 0x49203dc36f12ea)))) (q (q (q (w 0x1c0c03d40878d9a 0x18203dc75b0ea2 0x2ec0b8809b0056 0xa8c0e880770172) (w 0x14640f084110f86 0x1f940a188c100f6 0xae43383310016 0x144c3a885e51cf9)) (q (w 0x2a440f0407b9a4a 0x5c40a280608133 0x1dc1cd81d10472 0x50c04c87c30546) (w 0xcc4015857d1196 0x2c3f288c110ce 0x21a015c8b7000e 0x25c43b186810a8a))) (q (q (w 0x3cc070805f11f2 0x7842388a430ea2 0x2e2202fc36f0836 0x2f44f683570822) (w 0x7440b880d70162 0xd3a030c2a300ee 0x21e198804b8096 0x215403d84e10095)) (q (w 0x2304433833111a2 0x256c323404b8016 0x12c45b40998a2e 0x1ac44bf82368097) (w 0x1c34387871312ea 0x1c025802a8137 0xc1c085824a8057 0xd5c0588101015a)))))) (q (q (q (q (q (w 0x274777404b82b6 0x55407582f106ae 0x1f0a04fc1730192 0x15f4400805f00c2) (w 0x12c46580d306de 0x230444081730302 0x1f940a380010292 0x3245de40018016)) (q (w 0x324c054809280bf 0x1ea41eb83510b6a 0x13f40518a4d0e1a 0x57446588dd0c16) (w 0x4a4777821b049a 0x17c64b815505e2 0x56404f88011e76 0x133c44088b70002))) (q (q (w 0x1c01582db0192 0x51405640019152 0x4840938357000f 0xd5c05f80068057) (w 0x20405140078242 0x7e081801e8103 0x24e65f89e50d1d 0x2962c989110d1d)) (q (w 0x1162054c57d06ed 0x9e0138357028a 0x7844cb87b109ae 0x3ac3a887a90fa2) (w 0x4bc1b78a75013e 0x181459c8e3b0fba 0xcc463d40b18016 0x2ee00588c30167)))) (q (q (q (w 0x2ea05ec0b31135 0x29d43a8407b80f6 0xcc403d40bb8a26 0x1ee0008b33017a) (w 0x2f6005809f10bd 0x21a442c8add0175 0x404f8b3300f6 0x241c01b407b8016)) (q (w 0x254c385870d0b2a 0xde0498337069e 0xcc429d857d0c16 0x15c444d8891112a) (w 0x2c04f88550322 0x2c45e80868177 0x31646a8086817f 0x29d43d483cd010d))) (q (q (w 0x215405f836f018a 0x2ccc05880bb013e 0x403d84db09c2 0x30e401387b6810f) (w 0x15f40758a750e36 0x21a442c886115ba 0x1ec26b8087017a 0xc59980b1013e)) (q (w 0x1542013c00b0002 0x15f401b407b8166 0x64403d84db09c2 0x154430588a510e2) (w 0xcc4450805d0a76 0x12c201bc0010016 0x33c00b810b0b0a 0x34c109852a802f))))) (q (q (q (q (w 0xdc42d80c9002e 0x16cc0624027804e 0x4bc71e88cd0662 0x2a8c16d88550006) (w 0xde00086011666 0x1d9c3a88be70151 0x25d420a89f50e3e 0x2f0c4f687330e72)) (q (w 0x2214466880301d2 0x4bc71e8bb51186 0x2a6a02ec00b0006 0x292c0aa8c93022e) (w 0x38ec3ee87d106a6 0x2c30584cf0fa6 0xc043108ea480f7 0x12942fe80a10252))) (q (q (w 0x135c2148155002e 0x3a40648a4b16b6 0x1904448885f0ff6 0x2c30580030a82) (w 0x16d41268294802f 0x1c5449b8eef06a2 0x1e6405081170dd2 0x554649841b0f46)) (q (w 0x21b40528a4d151a 0x292c267857110b2 0x336409240878c16 0x2a343cf89850eca) (w 0xfc2054cc950d96 0x15f405440b186ba 0x2a32054c36f0a76 0x2a43fe80b3956a)))) (q (q (q (w 0x292c04383530162 0x133c001807b002e 0x181401b805d0c16 0x45998b390c02) (w 0x8640204017804e 0x161401bc0d105e6 0x223202ec0c900f2 0x36dc42d805d1a46)) (q (w 0x1e8c3cf8715130a 0x22843ec87f7151a 0x9c00b85510036 0x217200bc00b0002) (w 0x6e44f809f1546 0x1f6c00d80b30ff1 0x22bc5998b39111e 0x26fc0058001113e))) (q (q (w 0x45818001002e 0x5e00588c08003 0x128c48b80e70055 0x10443e1827903a2) (w 0x266c3a7851719ba 0x426f81130662 0x4bc1d188990fca 0x16bc6cd401b8002)) (q (w 0x243c00b801b0002 0x32c08e401b8002 0x1e9c0af80e70496 0x1b8c1f78a96804f) (w 0x85c2df82930af2 0x2644ae896704de 0x1f0c015841b01ce 0xcc4013827900de))))))) (q (q (q (q (q (q (w 0x6c26f845b1196 0x4bc44c87e50002 0x3e200dc0010746 0x9e3d3815f007a) (w 0xd41ab81690115 0x44c013807500de 0x6c0d08000804f 0xdf200dc0010d56)) (q (w 0x3cd4000845b0066 0x116c1be80c900f2 0x6c46e88670002 0xae59f80008037) (w 0x6e0008b3f0035 0x243c46640358122 0xc00080351606 0x123401140358036))) (q (q (w 0x3241a080f88047 0x8640368014807b 0xa8c01e80e30082 0x15f42558ad31c92) (w 0x221446680c90a76 0xc26f88c310d2 0x8c0008b030016 0x6c22d804f006a)) (q (w 0x422d856f0002 0x10200dc02b0036 0xa1445c40238c9e 0x1ac173402b8036) (w 0x4b448389371506 0x422d801b008e 0x1e6454640358662 0xc4588035007b)))) (q (q (q (w 0xae015860b0036 0x39cc01ac0c9006d 0x2174064801b00f2 0xae00d88b70056) (w 0x22dc00185531161 0x22bc22d8047025a 0x400d802b111e 0x35c5ad40378016)) (q (w 0xdc42e816301aa 0xac44783a30856 0x4e2000c01b0002 0x6e0ba817b00ea) (w 0x44c000848903a6 0x225c00980c08057 0x4e064807901f2 0x230401bcb3b0001))) (q (q (w 0x2dd417d40478016 0x74c0a1810d02f2 0x176000804f8906 0xc2201dc4c50075) (w 0x1f92035c625142a 0x4008805d1b1a 0xc7403980b880bb 0xc3c21382a303aa)) (q (w 0x2f2427a8ce500b6 0x200444c80e906de 0x339427a803b008a 0x174023850d0a22) (w 0xdbc5e4403b8002 0xec05b40459e76 0xee000850d0a22 0x1160ac80451131))))) (q (q (q (q (w 0xec0d8805f1449 0x22a201dc0011b1a 0x6a01dc03b006e 0x6e0e984890226) (w 0x11a015c02b0fc9 0xe8c305842b07e2 0xae01d802b1132 0x4b41c68a830079)) (q (w 0x263201ec3310076 0x24dc54182e70ef6 0x11e4658a21120e 0x32403c8f350065) (w 0x14441be803110ce 0x2c22d80010a1a 0xcc401e80468003 0xec0158001025a))) (q (q (w 0x37c60281068063 0x1e4003804106ae 0x35c0cd822e800f 0x3bbc071810b053e) (w 0x1c10c864f0652 0x32403c80131e6a 0x4311803110ce 0x3cd2009c03b0056)) (q (w 0x7c05680a1028a 0x15c79a40338c9e 0xcc00f80d30182 0x7a019c0c90c9e) (w 0x2740568f350c76 0xcc777810b011e 0x3401888670192 0x56400988990856)))) (q (q (q (w 0xdc01d802b0002 0x19fc36480c28003 0x4e0168010801b 0x15400485011471) (w 0x328c32f80ef120a 0x237c07888a88057 0xdf2016c00111ba 0x2374016845b0056)) (q (w 0x134a016c00111be 0x5f40128109010a 0x50c03040259ad6 0x29d43a881e10f86) (w 0x1434012889906de 0x5c01686230ac2 0x445487e511be 0x9402788b6804b))) (q (q (w 0xd3a012c7e51152 0xcbc66d40318656 0x1adc5e98d988067 0x28ec521875b0042) (w 0x334401986dd03c2 0x19c01888d10836 0x184c50a8c148043 0xc4010832f0dca)) (q (w 0x14ec42a834f06aa 0x5c2be886711a2 0x13a2010c02d004a 0x25fc5768513198a) (w 0x1c3438989f5121a 0x24c01080010e16 0x2344016853b10aa 0x32d2010c0170afa)))))) (q (q (q (q (q (w 0x10d423d87050016 0x22dc01686230ac2 0x446f88a90042 0x18242c8806a8067) (w 0x9042e080890a9a 0x181c01480510012 0x199c27980170876 0xcc44c88a9005a)) (q (w 0x401088b711be 0x49419086c88043 0x3cec15080651a92 0xdbc0108801008a) (w 0x219c2be80331132 0x14ec42a802502b2 0x5143974021802e 0x13741c98104804b))) (q (q (w 0x24344bf82468053 0x1ddc3b787750e2a 0xa426c80930dbe 0xe342be853b020a) (w 0x6c3f240338002 0xb40108033116e 0x3200dc855002e 0xc2410580190b2a)) (q (w 0x1d9c5bf83b508d6 0x1ce44fa81330e3e 0x10ac1b784430e66 0x15f41c6801b1132) (w 0x8400b802d0a76 0xc52006c86711a2 0x1ccc39b87150266 0x384498808100e2)))) (q (q (q (w 0x1fc1dd87250d06 0x66154842b033a 0x1d0448682c114e9 0x4c41ca86b308ca) (w 0x2a6a00dc42b0a76 0x19c13140378dfe 0x102c257403b8002 0x22dc00088df15d2)) (q (w 0x226404683290066 0x4b401d87c30aa6 0xb4010800d10ce 0x29c2006c855002e) (w 0x3a00bc35701da 0x5a007c0c90686 0xbb406740178082 0xbbc024833d0216))) (q (q (w 0x3e400b821905e6 0x5e00780c900f2 0x7e00f80d30159 0x3446f80ff1151) (w 0x1f446f40218002 0xb600687e50002 0x4006804311bd 0xe341b780688067)) (q (w 0x1ccc39c871f0afa 0x51400f880115b2 0x840168033000a 0x14ec00780171132) (w 0xb6c44088c111be 0x42b08541001a 0x2d400340058016 0x1d4037813906ae))))) (q (q (q (q (w 0x874180804a801b 0x57c00a824b0f9a 0x135c03b82a30f4e 0x1d440f085130f86) (w 0x4c2b8836f14ea 0x16ec45b806311ba 0x1446588c104f6 0x43f288a911be)) (q (w 0x171c004400f8016 0x29c13685f90b4e 0x34c1d68145012a 0x1e943cd83570236) (w 0x141c50580eb1b16 0x1446585bb015e 0x4454843511be 0x243428589d28013))) (q (q (w 0x1d4414887150d6e 0x1d5c07280d90eb6 0x4e20d8a3b03c2 0xc41aa832f0dc9) (w 0x104c2744015869e 0x2bb4289868f0a32 0x1c34389890d12fe 0x92c1268013002a)) (q (w 0x200428387a50f36 0x219c46888550012 0x16ec03188dd001e 0x237c454827b116e) (w 0x2600080051196 0x11dc23987ef0105 0x30fc13680c70b4e 0x46c1d680fb012a)))) (q (q (q (w 0x1e943cd814501a6 0x56424b8507069a 0x16ec13d8009001e 0x237c45480051196) (w 0x94400a40178002 0x26c00980a306aa 0x15c400b88011e76 0x22dc03188dd0012)) (q (w 0x234442a827b0b76 0x1446588671182 0x3c0ac88a911be 0x1f92004c00b0002) (w 0x2c00288cb004e 0x6d410e8058801f 0x4140b88007070e 0x1e6c03c84d7156e))) (q (q (w 0x1e9c0af824b0196 0x44c01588dd001a 0x232c46f85bb0fca 0x40078009000a) (w 0x7440878c7e800f 0x1d440f087c300ee 0x23042478ab312ea 0x10ac286845b0fca)) (q (w 0x2400280070ae2 0x2944d940078016 0x30fc3e68609049a 0x341c194832f09ae) (w 0xfe40de87ff006e 0x234442a802b11ba 0x237c00288cb1182 0x240038867025a)))))))) (q (q (q (q (w 0xeea006c00b0002 0x13741a98ab31756 0x10ac09681bd1682 0x342b8845b00a6) (w 0x23044338009000e 0x2c002885511a2 0x143d988ca800f 0x400388b711be)) (q (w 0xd5c02482ec800f 0x26064802f012e 0x32446f87ad1195 0x160008005000e) (w 0x182003c0ab134d 0xa400c87c7082e 0x2962003c007100a 0x1dc3e3841b0afa))) (q (q (w 0x2c00088c500b6 0x14ec46c8006801b 0x3446280530036 0x22ec33c889d1672) (w 0x1400188cf064e 0x92003c00b0002 0x340038139027e 0x2ce40088679113a)) (q (w 0x21ac42a83271176 0x1fa40028003119e 0x1e0028af90002 0x40028b0311c1) (w 0x8a401d801c801b 0x22b4096857d071a 0xc46788551666 0x1c43588c5000a)))) (q (q (q (w 0x444e803f001a 0x3e0028af90016 0x360028af90019 0xea42ca80dd0099) (w 0x15ac2b2856700d6 0x1e1c1dd85b90c1a 0xc43f18519182e 0x1c3435787510ede)) (q (w 0x15f41ad835314ea 0x233c462853b082e 0x14001886b11b2 0x34007800710aa) (w 0x1457c800b0002 0x400589b4801b 0x363436c88ac8023 0x400188cf1176))) (q (w 0x4412801115f2 0x14003800f001a 0x3540048022800f 0x227401f803500f2) (w 0x2be400080070192 0x9800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,2040039),(2,248),(3,182),(4,84),(5,229),(28,7261414630130764461883377614159938),(79,14429905053),(425,563005485268770893),(429,468430992605569092),(523,1144039658134085701),(628,311992929939422362203222278210),(1271,3514709),(1338,229256563695684),(1398,25502392411),(1404,2089209),(1409,2072825),(1436,16711868569),(1437,2040033),(1681,1531279404347662361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715667 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x27bc3d08aed09d1 0x2ce440287e91a46 0x144c01c88ad013e 0x29d41ad87510ede) (w 0x1c58188e106a6 0x2420b888911b2 0x1400188cf0afa 0x2be40058001118a)) (q (w 0x2cec0024003800a 0x2be400080031176 0xa 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h16 h20 h28 h30 h32 h36 h44 h46 h58 h59 h64 h79 h81 h92 h100 h116 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715667 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3958 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,Z929,(R u101 Z1987 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z261,(R Z4097 u60 60),Z261,Z261⟩,(R u85 Z1157 85),Z2255,Z3325⟩,⟨Z489,(R u85 Z1475 85),(R u79 Z2424 79),Z3578⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1759 u100 100),(R u37 (R u21 Z2710 21) 37),Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4018 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R u120 Z2047 120),Z3155⟩,⟨⟨(R u79 Z343 79),Z4125,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1224 120),(R u37 Z2296 37),Z3417⟩,⟨Z510,(R Z1548 u96 96),Z2468,Z3658⟩,⟨Z708,(R Z1814 u100 100),(R u120 Z2792 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),Z2117,Z3211⟩,⟨⟨(R u1 Z417 1),(R Z4145 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2369,Z3452⟩,⟨(R u79 Z544 79),(R u79 Z1596 79),(R Z2537 u81 81),Z3718⟩,⟨(R u79 Z772 79),(R u101 Z1891 101),(R u120 Z2840 120),Z3913⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4058,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1107 85),(R (R Z2191 u44 44) u59 59),Z3293⟩,⟨⟨Z466,Z4167,Z466,Z466⟩,(R (R Z1363 u28 28) u59 59),Z2390,Z3524⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2594,Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R u120 (R Z2911 u116 116) 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,Z936,(R u101 Z1998 101),Z3105⟩,⟨⟨Z284,Z4101,Z284,Z284⟩,(R u85 Z1169 85),Z2262,Z3333⟩,⟨Z496,(R u85 Z1488 85),(R u79 Z2428 79),Z3613⟩,⟨(R u79 Z656 79),(R u36 Z1770 36),(R u101 (R u85 Z2736 85) 101),Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4024 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,Z2064,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z369,(R Z4130 u60 60),Z369,Z369⟩,(R u57 Z1242 57),(R u101 Z2316 101),Z3427⟩,⟨Z520,Z1553,Z2475,Z3665⟩,⟨Z719,(R u36 Z1825 36),Z2796,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1073 85),(R (R Z2142 u46 46) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2373,Z3488⟩,⟨Z548,(R Z1601 u96 96),Z2560,Z3724⟩,⟨(R u79 Z776 79),(R u101 Z1896 101),Z2850,Z3918⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4063,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1111 85),Z2198,(R u120 Z3301 120)⟩,⟨Z472,(R Z1367 u59 59),(R Z2408 u15 15),Z3550⟩,⟨Z600,Z1712,(R Z2618 u59 59),Z3782⟩,⟨Z901,(R u101 Z1938 101),(R u57 Z2926 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3997,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z959 u20 20),Z2011,(R u57 Z3117 57)⟩,⟨⟨Z288,Z4116,Z288,Z288⟩,(R u32 Z1190 32),(R Z2271 u100 100),Z3341⟩,⟨Z500,Z1532,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3617⟩,⟨Z671,(R u36 Z1775 36),Z2753,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4028 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1037 u92 92) u116 116),(R u57 Z2076 57),Z3199⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R u121 Z1265 121),Z2358,Z3434⟩,⟨Z532,(R u32 Z1560 32),Z2484,Z3672⟩,⟨(R u79 Z756 79),(R (R u36 Z1839 36) u44 44),Z2806,Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1079 21),(R Z2164 u122 122),Z3246⟩,⟨⟨(R u65 Z449 65),(R Z4156 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1336 u92 92) u122 122),Z2377,Z3500⟩,⟨(R u79 Z555 79),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z2566 u58 58),Z3759⟩,⟨(R u79 Z808 79),Z1905,(R u120 Z2893 120),Z3924⟩⟩,⟨⟨⟨Z178,Z4083,Z178,Z178⟩,(R u21 Z1130 21),(R Z2217 u123 123),(R Z3313 u96 96)⟩,⟨Z476,(R (R Z1390 u92 92) u123 123),Z2413,Z3566⟩,⟨(R Z612 u92 92),(R u36 Z1727 36),Z2639,Z3787⟩,⟨Z920,(R u37 Z1959 37),(R u121 Z2939 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4011 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z2026,(R u121 Z3138 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4121 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1215 120),(R u37 Z2287 37),Z3384⟩,⟨Z504,Z1544,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3652⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z1809,(R Z2776 u56 56),Z3873⟩⟩,⟨⟨⟨Z88,(R Z4033 u20 20),Z88,Z88⟩,(R (R Z1041 u92 92) u116 116),(R u121 Z2100 121),(R Z3206 u122 122)⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,(R u121 Z1277 121),Z2365,Z3445⟩,⟨(R u79 Z539 79),(R Z1579 u15 15),Z2488,Z3712⟩,⟨(R u79 Z761 79),(R (R u36 Z1844 36) u44 44),(R Z2830 u56 56),Z3905⟩⟩,⟨⟨⟨Z139,Z4054,Z139,Z139⟩,(R u21 Z1086 21),(R Z2169 u122 122),(R Z3262 u123 123)⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,(R (R Z1340 u92 92) u122 122),Z2383,Z3517⟩,⟨Z565,(R u37 (R u1 Z1666 1) 37),(R (R Z2589 u116 116) u122 122),Z3763⟩,⟨Z816,(R u37 Z1911 37),(R u120 (R Z2907 u116 116) 120),Z3930⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4088,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1142 21),(R Z2222 u123 123),Z3320⟩,⟨Z481,Z1447,(R u79 Z2417 79),Z3572⟩,⟨(R Z616 u92 92),Z1755,(R (R Z2645 u116 116) u123 123),Z3800⟩,⟨Z924,(R u37 Z1970 37),(R u121 Z2943 121),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z930 u81 81),(R u101 Z1995 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z262,(R Z4098 u60 60),Z262,Z262⟩,(R u85 Z1166 85),Z2256,Z3327⟩,⟨Z491,(R u85 Z1481 85),Z2425,Z3579⟩,⟨(R u79 Z645 79),(R Z1760 u100 100),(R u37 (R u21 Z2716 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4020 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z983 u81 81),(R u120 Z2051 120),Z3158⟩,⟨⟨(R u79 Z344 79),Z4126,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1227 120),(R u101 Z2304 101),Z3418⟩,⟨Z512,(R Z1549 u96 96),Z2472,Z3660⟩,⟨Z709,(R u36 Z1821 36),(R u120 Z2793 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2370,Z3454⟩,⟨(R u79 Z545 79),Z1597,Z2541,Z3719⟩,⟨(R u79 Z773 79),(R u101 Z1892 101),(R u120 Z2841 120),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z152,Z4059,Z152,Z152⟩,(R u85 Z1108 85),(R (R Z2193 u44 44) u59 59),(R u120 Z3295 120)⟩,⟨Z469,(R (R Z1364 u28 28) u59 59),Z2394,Z3525⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2613,Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R u57 Z2923 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u101 Z1999 101),(R u57 Z3106 57)⟩,⟨⟨Z285,Z4102,Z285,Z285⟩,(R u85 Z1170 85),Z2265,Z3335⟩,⟨Z497,(R u85 Z1490 85),Z2429,Z3614⟩,⟨(R u79 Z657 79),(R u36 Z1771 36),(R u101 (R u85 Z2742 85) 101),Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4025 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,(R u57 Z2067 57),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨Z372,Z4131,Z372,Z372⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3430⟩,⟨Z521,(R u32 Z1554 32),Z2480,Z3666⟩,⟨Z720,(R u36 Z1830 36),Z2797,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3237 u59 59)⟩,⟨⟨(R u65 Z441 65),(R Z4151 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1319,Z2374,Z3491⟩,⟨(R u79 Z550 79),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2562 u58 58),Z3752⟩,⟨(R u79 Z804 79),(R u101 Z1898 101),Z2858,Z3920⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,(R u85 Z1112 85),Z2200,Z3302⟩,⟨Z473,Z1378,Z2409,Z3551⟩,⟨Z604,(R u36 Z1723 36),(R Z2619 u59 59),Z3783⟩,⟨Z903,(R u101 Z1939 101),(R u57 Z2927 57),Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,Z3999,Z35,Z35⟩,Z967,(R u36 Z2016 36),(R u57 Z3118 57)⟩,⟨⟨Z289,Z4117,Z289,Z289⟩,(R u32 Z1196 32),(R Z2273 u100 100),Z3352⟩,⟨Z501,Z1533,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3618⟩,⟨(R (R Z692 u16 16) u30 30),Z1782,Z2770,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4029 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1038 u116 116),(R u57 Z2080 57),Z3200⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,(R u121 Z1268 121),Z2359,Z3436⟩,⟨(R Z533 u15 15),(R u32 Z1562 32),Z2485,Z3707⟩,⟨(R u79 Z757 79),(R (R u36 Z1840 36) u44 44),Z2823,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4049,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),(R Z2166 u122 122),(R Z3258 u123 123)⟩,⟨⟨(R u65 Z450 65),(R Z4157 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1337 u92 92) u122 122),Z2379,Z3501⟩,⟨(R u79 Z556 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2567 u58 58),Z3760⟩,⟨(R u79 Z810 79),(R u37 Z1906 37),(R u120 Z2894 120),Z3926⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,(R u21 Z1131 21),(R Z2219 u123 123),Z3317⟩,⟨Z477,(R (R Z1391 u92 92) u123 123),Z2414,Z3568⟩,⟨Z613,(R u36 Z1728 36),(R (R Z2641 u116 116) u123 123),Z3789⟩,⟨Z921,(R u37 Z1960 37),(R u121 Z2940 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u36 Z2029 36),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z331 79),Z4122,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1218 120),(R u37 Z2290 37),Z3395⟩,⟨Z505,Z1545,Z2462,Z3653⟩,⟨Z698,Z1811,(R Z2777 u56 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4034,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),(R u121 Z2102 121),(R Z3207 u122 122)⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,(R Z1282 u81 81),Z2366,Z3446⟩,⟨Z541,(R u79 Z1591 79),(R u57 Z2490 57),Z3713⟩,⟨(R u79 Z762 79),(R u37 (R Z1888 u5 5) 37),(R u120 Z2837 120),Z3907⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R u85 Z1103 85),Z2170,(R Z3263 u123 123)⟩,⟨⟨Z462,Z4161,Z462,Z462⟩,Z1341,Z2385,Z3519⟩,⟨Z567,(R u37 (R u1 Z1672 1) 37),(R (R Z2591 u116 116) u122 122),Z3764⟩,⟨Z818,(R u37 Z1915 37),(R u120 (R Z2908 u116 116) 120),Z3931⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4090,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1143 21),Z2250,Z3321⟩,⟨Z484,(R u21 Z1461 21),(R u79 Z2418 79),Z3574⟩,⟨(R Z617 u92 92),Z1756,(R Z2646 u123 123),Z3810⟩,⟨Z925,(R u37 Z1972 37),(R u121 Z2944 121),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z931 u81 81),(R u101 Z1996 101),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z267,Z4099,Z267,Z267⟩,(R u85 Z1167 85),Z2259,Z3328⟩,⟨Z492,(R u85 Z1482 85),(R u79 Z2426 79),Z3591⟩,⟨(R u79 Z647 79),(R Z1761 u100 100),(R u37 (R u21 Z2719 21) 37),Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4021 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z985 u81 81),(R u120 Z2053 120),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4127,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1235,(R u101 Z2310 101),Z3422⟩,⟨Z515,(R Z1550 u96 96),Z2473,Z3661⟩,⟨Z713,(R u36 Z1822 36),(R u120 Z2794 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1312 u28 28) u58 58),Z2371,Z3456⟩,⟨Z546,(R u79 Z1598 79),Z2548,Z3721⟩,⟨(R u79 Z774 79),(R u101 Z1894 101),(R u120 Z2842 120),Z3916⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4060,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1109 85),(R (R Z2194 u44 44) u59 59),Z3296⟩,⟨Z470,(R (R Z1365 u28 28) u59 59),Z2399,Z3545⟩,⟨Z593,(R u101 (R u65 Z1703 65) 101),(R Z2615 u59 59),Z3778⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),(R u57 Z2924 57),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,(R u101 Z2000 101),(R u57 Z3111 57)⟩,⟨⟨Z286,Z4114,Z286,Z286⟩,(R u85 Z1171 85),Z2268,Z3337⟩,⟨Z498,(R u85 Z1493 85),Z2435,Z3615⟩,⟨(R u79 Z660 79),(R u36 Z1773 36),(R u101 (R u85 Z2745 85) 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4026 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1021,(R u57 Z2070 57),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R Z374 u16 16),Z4132,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u57 Z1248 57),Z2325,Z3432⟩,⟨Z522,(R u32 Z1557 32),Z2482,Z3668⟩,⟨Z723,(R u36 Z1831 36),Z2799,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,Z2145,Z3239⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1320,Z2375,Z3495⟩,⟨(R u79 Z551 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2563 u58 58),Z3756⟩,⟨(R u79 Z805 79),(R u101 Z1901 101),(R u120 Z2887 120),(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,Z1128,Z2201,(R u120 Z3304 120)⟩,⟨Z474,Z1384,Z2411,Z3563⟩,⟨Z606,(R u36 Z1724 36),(R Z2620 u59 59),Z3784⟩,⟨(R Z904 u20 20),Z1957,(R u57 Z2928 57),(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4003,(R u1 Z36 1),(R u1 Z36 1)⟩,Z968,(R u36 Z2022 36),(R u121 Z3132 121)⟩,⟨⟨Z290,Z4118,Z290,Z290⟩,(R (R Z1205 u20 20) u56 56),(R Z2274 u100 100),Z3372⟩,⟨Z502,Z1536,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3619⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z1785,Z2771,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4031 u20 20) u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1039 u92 92) u116 116),(R u121 Z2093 121),Z3204⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,(R u121 Z1271 121),Z2361,Z3437⟩,⟨(R Z534 u15 15),Z1566,Z2486,Z3708⟩,⟨(R u79 Z759 79),(R (R u36 Z1842 36) u44 44),Z2824,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1082 21),(R Z2167 u122 122),(R Z3259 u123 123)⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R (R Z1338 u92 92) u122 122),Z2380,Z3505⟩,⟨(R u79 Z557 79),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2586,Z3761⟩,⟨(R u79 Z812 79),(R u37 Z1908 37),(R u120 Z2900 120),Z3927⟩⟩,⟨⟨⟨Z181,Z4085,Z181,Z181⟩,(R u21 Z1133 21),(R Z2220 u123 123),Z3318⟩,⟨Z478,(R (R Z1392 u92 92) u123 123),(R u79 Z2415 79),Z3569⟩,⟨(R Z614 u92 92),Z1729,(R (R Z2642 u116 116) u123 123),Z3791⟩,⟨Z922,(R u37 Z1961 37),(R u121 Z2941 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,Z972,(R u120 Z2045 120),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z334 79),Z4123,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1220,(R u37 Z2291 37),Z3412⟩,⟨Z506,Z1546,Z2466,Z3654⟩,⟨Z702,(R Z1812 u100 100),(R u120 Z2790 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,Z1288,Z2367,Z3447⟩,⟨Z542,Z1592,Z2511,Z3715⟩,⟨(R u79 Z763 79),(R u101 Z1889 101),(R u120 Z2838 120),Z3908⟩⟩,⟨⟨⟨Z146,Z4056,Z146,Z146⟩,(R u85 Z1104 85),Z2183,Z3291⟩,⟨⟨Z463,(R Z4165 u60 60),Z463,Z463⟩,Z1353,Z2387,Z3521⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3769⟩,⟨Z821,(R Z1931 u46 46),(R u120 Z2909 120),Z3932⟩⟩,⟨⟨⟨Z247,Z4093,Z247,Z247⟩,(R u21 Z1144 21),Z2252,Z3322⟩,⟨Z486,(R u21 Z1467 21),Z2420,Z3575⟩,⟨Z618,Z1757,(R u36 Z2650 36),Z3816⟩,⟨Z926,(R u101 Z1985 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3981 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z934 u81 81),(R u101 Z1997 101),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z270 u5 5),Z4100,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),Z2261,Z3331⟩,⟨Z495,(R u85 Z1487 85),(R u79 Z2427 79),Z3610⟩,⟨(R u79 Z648 79),Z1765,(R u37 (R u21 Z2720 21) 37),Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4023 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z988 u81 81),(R u120 Z2057 120),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1239 57),(R u101 Z2311 101),Z3424⟩,⟨Z516,(R Z1552 u96 96),Z2474,Z3663⟩,⟨Z718,(R u36 Z1824 36),(R u120 Z2795 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4042,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),(R (R Z2141 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1313 u30 30) u58 58),Z2372,Z3458⟩,⟨Z547,(R u79 Z1599 79),Z2553,Z3722⟩,⟨(R u79 Z775 79),(R u101 Z1895 101),Z2849,Z3917⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4062 u60 60),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1110 85),(R (R Z2195 u44 44) u59 59),(R u120 Z3298 120)⟩,⟨Z471,(R (R Z1366 u28 28) u59 59),(R Z2406 u15 15),Z3546⟩,⟨Z595,(R u101 (R u65 Z1704 65) 101),(R Z2616 u59 59),Z3780⟩,⟨Z883,(R u101 Z1937 101),(R u57 Z2925 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z957 u20 20),Z2009,(R u57 Z3112 57)⟩,⟨⟨Z287,Z4115,Z287,Z287⟩,Z1182,(R Z2270 u100 100),Z3339⟩,⟨Z499,Z1496,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3616⟩,⟨(R Z669 u69 69),(R u36 Z1774 36),(R u101 (R u85 Z2746 85) 101),Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4027 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1036 u92 92),(R u57 Z2074 57),Z3187⟩,⟨⟨(R Z379 u16 16),Z4133,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u57 Z1251 57),Z2356,Z3433⟩,⟨Z528,(R u32 Z1558 32),Z2483,Z3670⟩,⟨(R u79 Z751 79),(R u36 Z1837 36),Z2804,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4047 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),Z2158,Z3245⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1331,Z2376,Z3496⟩,⟨Z554,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R Z2565 u58 58),Z3758⟩,⟨(R u79 Z807 79),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120),Z3923⟩⟩,⟨⟨⟨Z175,Z4082,Z175,Z175⟩,Z1129,Z2205,(R u120 Z3307 120)⟩,⟨Z475,(R (R Z1389 u92 92) u123 123),(R u79 Z2412 79),Z3564⟩,⟨Z609,(R u36 Z1726 36),Z2636,Z3786⟩,⟨(R Z906 u20 20),Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u36 Z2024 36),(R u121 Z3137 121)⟩,⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1214,(R Z2275 u100 100),Z3375⟩,⟨Z503,Z1543,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3620⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z1808,Z2773,Z3868⟩⟩,⟨⟨⟨Z87,(R Z4032 u20 20),Z87,Z87⟩,(R (R Z1040 u92 92) u116 116),(R u121 Z2096 121),(R Z3205 u122 122)⟩,⟨⟨Z403,(R Z4138 u60 60),Z403,Z403⟩,(R u121 Z1274 121),Z2362,Z3439⟩,⟨(R Z538 u15 15),Z1571,Z2487,Z3710⟩,⟨(R u79 Z760 79),(R (R u36 Z1843 36) u44 44),(R Z2829 u56 56),Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R Z2168 u122 122),(R Z3260 u123 123)⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R Z1339 u122 122),Z2382,Z3506⟩,⟨Z558,Z1659,(R (R Z2588 u116 116) u122 122),Z3762⟩,⟨Z814,(R u37 Z1909 37),(R u120 (R Z2906 u116 116) 120),Z3929⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R u21 Z1140 21),(R Z2221 u123 123),Z3319⟩,⟨Z479,(R Z1393 u123 123),Z2416,Z3570⟩,⟨(R Z615 u92 92),Z1732,(R (R Z2644 u116 116) u123 123),Z3792⟩,⟨Z923,(R u37 Z1969 37),(R u121 Z2942 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4017 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,Z2046,(R u121 Z3150 121)⟩,⟨⟨(R u79 Z335 79),Z4124,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1221 120),(R u37 Z2294 37),Z3415⟩,⟨Z507,(R Z1547 u96 96),Z2467,Z3656⟩,⟨Z703,(R Z1813 u100 100),(R u120 Z2791 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),Z2112,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1296,Z2368,Z3449⟩,⟨(R u79 Z543 79),(R u79 Z1595 79),(R u121 Z2516 121),Z3716⟩,⟨(R u79 Z771 79),(R u101 Z1890 101),(R u120 Z2839 120),Z3909⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4057,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1106 85),Z2188,(R u120 Z3292 120)⟩,⟨⟨Z465,(R Z4166 u60 60),Z465,Z465⟩,Z1358,Z2388,Z3522⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R (R Z2593 u116 116) u122 122),Z3774⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R u120 (R Z2910 u116 116) 120),Z3933⟩⟩,⟨⟨⟨Z258,Z4094,Z258,Z258⟩,(R u85 Z1156 85),Z2253,Z3323⟩,⟨Z488,(R Z1470 u30 30),(R u79 Z2421 79),Z3577⟩,⟨(R (R Z640 u5 5) u15 15),Z1758,(R (R (R Z2669 u20 20) u56 56) u60 60),Z3817⟩,⟨Z927,(R u101 Z1986 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
