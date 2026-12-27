import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2721609 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094042157) (lf 50583239802948) (lf 17249018049)) (node (lf 113809185431687) (lf 32988906012692) (lf 6376054863) (lf 3342691)) (node (lf 118207768879251) (lf 1581121) (lf 128108608659625) (lf 15436374118)) (node (lf 319523) (lf 745549) (lf 67076786634802) (lf 1597547))) (node (node (lf 872488965) (lf 1433647) (lf 52232641372183) (lf 3293453)) (node (lf 3025491222364862709779) (lf 34088551759894) (lf 6308986960) (lf 10939924496)) (node (lf 119307280490633) (lf 811075) (lf 1925347) (lf 15436415078)) (node (lf 99517145063557) (lf 7315529805) (lf 17114783959) (lf 15772336214))) (node (node (lf 1105927) (lf 16040452239) (lf 136354006221012) (lf 3227943)) (node (lf 1677893637) (lf 4094124085) (lf 130307766132963) (lf 98966247473176)) (node (lf 6241394709) (lf 117111747289221) (lf 69826438291535) (lf 139650057355316)) (node (lf 783718705347707014) (lf 6375989319) (lf 17114816731) (lf 139654620758136))) (node (node (lf 1122313) (lf 11879653521) (lf 16846119067) (lf 3309887)) (node (lf 117110136316053) (lf 69823350956091) (lf 468430992672604198) (lf 12080930868)) (node (lf 4362346521) (lf 1035945575865442498) (lf 16040960177) (lf 125357211287616)) (node (lf 483373) (lf 14027432081) (lf 69827176546366) (lf 483373)))) (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 50583239688212) (lf 3187075)) (node (lf 13892706439) (lf 99517816152213) (lf 69825364418639) (lf 3342701)) (node (lf 14429642899) (lf 35738289045536) (lf 16712016101) (lf 16643981347)) (node (lf 1368227) (lf 1679555) (lf 2023603) (lf 17046683715))) (node (node (lf 2483200005) (lf 4228243495) (lf 51682885550102) (lf 3211543)) (node (lf 10403111059) (lf 8254890043) (lf 1859683) (lf 105562780467216)) (node (lf 972861642219094152) (lf 1859779) (lf 1639370194860933164) (lf 17047027838)) (node (lf 125906229436549) (lf 14832771277) (lf 1153058410315186392) (lf 15301697636))) (node (node (lf 2617434119) (lf 1369121227842879504) (lf 1794139) (lf 3195179)) (node (lf 46730922074117) (lf 4094074925) (lf 130307497435301) (lf 13087473688)) (node (lf 414348759649124364) (lf 1026937276495052932) (lf 13503584176538449985582) (lf 14227767350)) (node (lf 92919941079177) (lf 14966989007) (lf 17248788669) (lf 92919941079177))) (node (node (lf 1677860873) (lf 3959857203) (lf 761947) (lf 3342661)) (node (lf 1237015) (lf 69823216705591) (lf 9076870068535266394278) (lf 12886237248)) (node (lf 532513) (lf 7047012421) (lf 1153052362330144976) (lf 136352327729216)) (node (lf 10994736881380318609442) (lf 6107603027) (lf 9445881521099734106302) (lf 10994736881380318609442)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 121510330671253) (lf 3260675)) (node (lf 7674566190327676371080) (lf 99517749035156) (lf 17114587355) (lf 3309935)) (node (lf 13745439023113) (lf 1153027620231151776) (lf 1117020816129425576) (lf 12080971828)) (node (lf 29140078338053) (lf 1794255) (lf 1859795) (lf 126458065109076))) (node (node (lf 10000343173) (lf 7449600047) (lf 9076798002144061571222) (lf 3277083)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 8634112179769926238370) (lf 117657408552976)) (node (lf 1270064576834265106) (lf 6778691653) (lf 15906676941) (lf 13087703092)) (node (lf 1368103) (lf 13758931085) (lf 140754200363224) (lf 15435915366))) (node (node (lf 11208302727) (lf 106114751783057) (lf 8255168603) (lf 3326251)) (node (lf 5704687637) (lf 12685107381) (lf 1062975421309026468) (lf 126454038577176)) (node (lf 14966595727) (lf 6912925767) (lf 17114718415) (lf 876598)) (node (lf 128104447385737) (lf 13893165199) (lf 140754267373756) (lf 128104447385737))) (node (node (lf 92919001325703) (lf 92484965266054652776169490) (lf 761933) (lf 3244363)) (node (lf 47830433718279) (lf 12953575611) (lf 9076870067985174806694) (lf 1597603)) (node (lf 4362346513) (lf 5436383241) (lf 1153052362061512880) (lf 14362001475)) (node (lf 1433763) (lf 6107586579) (lf 9408965512754617893054) (lf 1433763)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 990909030104334484) (lf 3350935)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 17114587343) (lf 3187075)) (node (lf 17593863946248) (lf 1597507) (lf 876643) (lf 1597608)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 17114800375) (lf 139652204838996))) (node (node (lf 13221601413) (lf 12819226791) (lf 136903762043093) (lf 3309861)) (node (lf 46730922074131) (lf 9224227824150620029082) (lf 486445941139456068) (lf 139647641436176)) (node (lf 119859250946194) (lf 46734412128261) (lf 15906480301) (lf 126455917625396)) (node (lf 10847144907794593103878) (lf 1695823) (lf 13946306040904549089338) (lf 16643981419))) (node (node (lf 11208417415) (lf 106114751766673) (lf 14832853147) (lf 3326257)) (node (lf 117108257235091) (lf 12685058221) (lf 56631493189671) (lf 139648178307096)) (node (lf 999903581619536014) (lf 98531217821735768159698950) (lf 140203773452463) (lf 12885450816)) (node (lf 1044928033423917192) (lf 663631) (lf 69827243663455) (lf 1044928033423917192))) (node (node (lf 3020038157) (lf 837768498751226002) (lf 121510666338508) (lf 3211615)) (node (lf 10256632912558071889926) (lf 17114341567) (lf 8121032807) (lf 14362632278)) (node (lf 106113677861009) (lf 57179973926920) (lf 1007667) (lf 15435874371)) (node (lf 1925307) (lf 14698602707) (lf 17249067257) (lf 1925307))))) (node (node (node (node (lf 548869) (lf 3288702989) (lf 50583239802900) (lf 2105537)) (node (lf 11745239183) (lf 29140413874196) (lf 8523604055) (lf 3178861)) (node (lf 10268893319) (lf 35738356260897) (lf 16712016103) (lf 1925155)) (node (lf 417827) (lf 745539) (lf 2056439) (lf 1925315))) (node (node (lf 1409359877) (lf 3288719399) (lf 51682885648454) (lf 3178773)) (node (lf 10134659219) (lf 1531963) (lf 6308986912) (lf 11275468816)) (node (lf 720660063086346376) (lf 1614019) (lf 2056427) (lf 1376363)) (node (lf 125906229469349) (lf 6241755205) (lf 16577781975) (lf 136353804124246))) (node (node (lf 1543577607) (lf 8781505959783715618958) (lf 119311374647448) (lf 3309863)) (node (lf 3556974613) (lf 35738221977645) (lf 130307766132933) (lf 10200989720)) (node (lf 6241624097) (lf 125908377182341) (lf 69826438291503) (lf 12885426230)) (node (lf 1035923583082487970) (lf 7449731143) (lf 17114816699) (lf 1035923583082487970))) (node (node (lf 1677795335) (lf 12953460881) (lf 9224371956933029675162) (lf 3326271)) (node (lf 117110136283269) (lf 35738356211759) (lf 495453140528185382) (lf 442403)) (node (lf 270361) (lf 963883583311200390) (lf 17248936169) (lf 126456722931776)) (node (lf 876589) (lf 114912791199888) (lf 69827176415294) (lf 876589)))) (node (node (node (lf 1106053) (lf 4094009357) (lf 121510599237829) (lf 3195139)) (node (lf 927837190414786694) (lf 103915996881045) (lf 12913288357382577635406) (lf 3211631)) (node (lf 14429642887) (lf 35738154827808) (lf 15638241449) (lf 16644333688)) (node (lf 1466531) (lf 1794253) (lf 2056419) (lf 17047249022))) (node (node (lf 4630683653) (lf 3154436111) (lf 135804653068487) (lf 3227927)) (node (lf 12013723795) (lf 4228341787) (lf 6913040483) (lf 9664225296)) (node (lf 972865490711134344) (lf 1613893) (lf 1639370194860736556) (lf 12080037940)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 140754200477928) (lf 15772450916))) (node (node (lf 4764917767) (lf 106114751783081) (lf 6376104027) (lf 3244331)) (node (lf 46732801155093) (lf 11658630518499585720364) (lf 1062977070778040516) (lf 116558433779736)) (node (lf 414364153214615572) (lf 1630279) (lf 17114718439) (lf 14362001462)) (node (lf 128104984289447) (lf 16040730831) (lf 15906611389) (lf 128104984289447))) (node (node (lf 9739988966106397196292) (lf 3557187603) (lf 6241869909) (lf 3211591)) (node (lf 30238247673875) (lf 69823216672815) (lf 8781695141208057757862) (lf 548899)) (node (lf 35736342700049) (lf 4765294601) (lf 1153052362330144944) (lf 139650862661696)) (node (lf 1433773) (lf 5704933395) (lf 9445881521099733975230) (lf 1433773)))) (node (node (node (lf 1204359) (lf 11879686285) (lf 990910679573217476) (lf 3293443)) (node (lf 7674638247921714299016) (lf 846776247694688404) (lf 140202699579599) (lf 3342703)) (node (lf 144128933447761928) (lf 9445602264933595480224) (lf 1925227) (lf 1376310)) (node (lf 55528894341157) (lf 1925327) (lf 1859763) (lf 14227955796))) (node (node (lf 11074084997) (lf 4058562945784431820814) (lf 9076770979996205891734) (lf 3326235)) (node (lf 1220629) (lf 12819325083) (lf 1876069) (lf 9664552976)) (node (lf 12550627475) (lf 5704818693) (lf 15906676909) (lf 116560312827956)) (node (lf 56628540203047) (lf 15906611405) (lf 2056315) (lf 15772467302))) (node (node (lf 13355786375) (lf 12953460911) (lf 4501428942933745877018) (lf 3178801)) (node (lf 46732801122309) (lf 106115557138605) (lf 1062977070777794724) (lf 10201423896)) (node (lf 855771900466610318) (lf 5839052807) (lf 17114718383) (lf 1925174)) (node (lf 792726454291169416) (lf 16040845519) (lf 137454792966332) (lf 792726454291169416))) (node (node (lf 92919001325701) (lf 12550840499) (lf 6241820749) (lf 3260747)) (node (lf 47832447000599) (lf 140200686117051) (lf 1908841) (lf 14227767331)) (node (lf 10805780625) (lf 57179973926980) (lf 1153051262549885104) (lf 14362894422)) (node (lf 1532079) (lf 14430150867) (lf 17249067257) (lf 1532079)))) (node (node (node (lf 1597587) (lf 12684992653) (lf 990910679573102740) (lf 3211529)) (node (lf 1204243) (lf 34088551858214) (lf 1144036915530088654) (lf 3219847)) (node (lf 17593863929864) (lf 565315) (lf 1007723) (lf 14228455508)) (node (lf 99517413531813) (lf 1679437) (lf 16712130791) (lf 125358687682646))) (node (node (lf 11074183301) (lf 16040452263) (lf 119311441764505) (lf 3326245)) (node (lf 3556941843) (lf 1548349) (lf 486445941139456036) (lf 10200834072)) (node (lf 2214813717) (lf 55531042021381) (lf 15906676941) (lf 12080472116)) (node (lf 96218610196615) (lf 5436465223) (lf 2089211) (lf 16644923512))) (node (node (lf 13355901063) (lf 12953460909) (lf 16846151899) (lf 3309875)) (node (lf 117110136283283) (lf 864795044787683500) (lf 61029808136231) (lf 1376291)) (node (lf 999903581216882830) (lf 127008023109831) (lf 140203773255855) (lf 13087801408)) (node (lf 1044931881915957384) (lf 663629) (lf 69827243532351) (lf 1044931881915957384))) (node (node (lf 9887797121270329483268) (lf 1482805) (lf 1826911) (lf 3244383)) (node (lf 10256777027746147745798) (lf 17114325179) (lf 8121032805) (lf 15301640227)) (node (lf 105563922038928) (lf 57179973910536) (lf 811091) (lf 15436636262)) (node (lf 1053944579064430754) (lf 14430134419) (lf 141304358969537) (lf 1053944579064430754))))) (node (node (node (node (lf 548871) (lf 7315267629) (lf 46734747664404) (lf 17249018049)) (node (lf 13892722831) (lf 32988905898004) (lf 8523604047) (lf 3244397)) (node (lf 14429659287) (lf 35738289143856) (lf 15638257833) (lf 1335403)) (node (lf 811043) (lf 12175328519692063703106) (lf 2023651) (lf 16643981379))) (node (node (lf 2483101701) (lf 4228259887) (lf 51682885648406) (lf 3277077)) (node (lf 10403094675) (lf 4228358203) (lf 6308888608) (lf 98965710602256)) (node (lf 7969714099905612644488) (lf 1630403) (lf 1941613) (lf 1925288)) (node (lf 125905424130181) (lf 7315628109) (lf 2039929) (lf 139652339056726))) (node (node (lf 2617319431) (lf 1450033) (lf 136354006220952) (lf 3326247)) (node (lf 5704458261) (lf 4362575925) (lf 130307766132901) (lf 105563317338136)) (node (lf 6241624085) (lf 954875284410613892) (lf 69826438094895) (lf 548918)) (node (lf 1035923583015338118) (lf 7449862223) (lf 16846119099) (lf 1035923583015338118))) (node (node (lf 13745036271621) (lf 1466419) (lf 1810525) (lf 3350935)) (node (lf 810731505810817156) (lf 69823350956087) (lf 131407143297191) (lf 1335350)) (node (lf 4362346513) (lf 1035941177349128326) (lf 15906709681) (lf 12885778496)) (node (lf 483375) (lf 1728595) (lf 69826371108926) (lf 483375)))) (node (node (node (lf 1204357) (lf 7315365933) (lf 121510599237781) (lf 3227907)) (node (lf 1187857) (lf 103366241173668) (lf 140202699612375) (lf 3244399)) (node (lf 1253401) (lf 869299194305052832) (lf 136904835899561) (lf 17046683683)) (node (lf 1859747) (lf 1925325) (lf 2056403) (lf 117661971955796))) (node (node (lf 4630814725) (lf 7449468967) (lf 9076798002144061571270) (lf 3277079)) (node (lf 12013756563) (lf 4501284810151336230938) (lf 106993846205060452603936802) (lf 13087408144)) (node (lf 972865490711117960) (lf 5704884293) (lf 13429720636300764741676) (lf 105565196386356)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 140754200477912) (lf 136354743648356))) (node (node (lf 4765048839) (lf 97318524493969) (lf 6241869907) (lf 3260715)) (node (lf 3556941829) (lf 106115557187765) (lf 1062977070778040484) (lf 117657945423896)) (node (lf 414364153214615564) (lf 5839118407) (lf 16040911055) (lf 15301640246)) (node (lf 97318121808009) (lf 14966972615) (lf 140754267504860) (lf 97318121808009))) (node (node (lf 84122371432583) (lf 3959873587) (lf 6241820749) (lf 3162443)) (node (lf 47830433718291) (lf 11732696719620923932718) (lf 9076843046387410583718) (lf 1597475)) (node (lf 2214797329) (lf 7047094343) (lf 1071986469257216176) (lf 14227767363)) (node (lf 1532077) (lf 6107619411) (lf 9445881521099197104318) (lf 1532077)))) (node (node (node (lf 1335431) (lf 15906250925) (lf 990910679573217428) (lf 3318163)) (node (lf 7674638256168252850316) (lf 103366241058964) (lf 14967038159) (lf 3252619)) (node (lf 17593863946260) (lf 1153027620231053472) (lf 893035) (lf 12886278208)) (node (lf 55528894275589) (lf 1794243) (lf 1728691) (lf 15772319828))) (node (node (lf 13221568645) (lf 11879702695) (lf 9076798002144061472918) (lf 3178789)) (node (lf 1677893651) (lf 12550824091) (lf 55531981545509) (lf 15771762704)) (node (lf 14698111123) (lf 6778560517) (lf 1941709) (lf 117659824472116)) (node (lf 56628540137479) (lf 14832738445) (lf 8523833435) (lf 136354877866086))) (node (node (lf 11208351879) (lf 106114751766697) (lf 14967087323) (lf 3211569)) (node (lf 83418980840614172431630340) (lf 12953559221) (lf 1892455) (lf 15771828248)) (node (lf 999887088542466190) (lf 6912794631) (lf 16040714415) (lf 16643981366)) (node (lf 1044931881915957412) (lf 8781650092566125265038) (lf 140753327849660) (lf 1044931881915957412))) (node (node (lf 92919001391241) (lf 12148170899) (lf 14832853205) (lf 3293515)) (node (lf 47832446984211) (lf 12953575599) (lf 66527500755045) (lf 14228414548)) (node (lf 12953329817) (lf 43985163288584) (lf 1007715) (lf 15301640259)) (node (lf 1925295) (lf 14698586323) (lf 2105599) (lf 1925295)))) (node (node (node (lf 873787397950718084) (lf 15906349229) (lf 1761367) (lf 3326217)) (node (lf 1543675923) (lf 34088551858198) (lf 6376104017) (lf 3277179)) (node (lf 88520954912905) (lf 581699) (lf 1941739) (lf 14362673238)) (node (lf 95119098552453) (lf 5436448837) (lf 16712130775) (lf 126458199326806))) (node (node (lf 13221666949) (lf 12819226767) (lf 136903762043033) (lf 3162407)) (node (lf 5704425491) (lf 35738222026805) (lf 468429893160960036) (lf 10939990040)) (node (lf 4093911067) (lf 97926681115943859833552900) (lf 15906676909) (lf 15772057652)) (node (lf 127005338443943) (lf 6376005711) (lf 2056411) (lf 17046683755))) (node (node (lf 13356032135) (lf 106114751733905) (lf 14967070875) (lf 3277117)) (node (lf 99516071190661) (lf 1564735) (lf 495453140528414790) (lf 1376419)) (node (lf 1318945) (lf 118211393151111) (lf 9372022478413690945710) (lf 116561118134336)) (node (lf 1044931881915941000) (lf 663569) (lf 69826438225983) (lf 1044931881915941000))) (node (node (lf 112161729912964) (lf 33538661720085) (lf 6376087639) (lf 3318163)) (node (lf 10256777044238822162438) (lf 17114325167) (lf 15638257893) (lf 15302156388)) (node (lf 1335331) (lf 647245) (lf 811059) (lf 876611)) (node (lf 1417261) (lf 8043744303020015894674) (lf 17249067201) (lf 1417261))))) (node (node (node (node (lf 548883) (lf 4094009381) (lf 414377900465750036) (lf 3162371)) (node (lf 11745222791) (lf 103915996995749) (lf 69825364451415) (lf 3309933)) (node (lf 118207768879239) (lf 35738289143840) (lf 136904835915945) (lf 1925283)) (node (lf 1351843) (lf 1695949) (lf 2023635) (lf 16644595832))) (node (node (lf 4630585349) (lf 7449485359) (lf 47834259308566) (lf 3162391)) (node (lf 12013707411) (lf 4094124083) (lf 6174670880) (lf 9664118800)) (node (lf 972865490711134356) (lf 1728707) (lf 1639370194860933196) (lf 16644374648)) (node (lf 125906229502117) (lf 14027432133) (lf 141303956299993) (lf 126459138850916))) (node (node (lf 4764803079) (lf 35737416605713) (lf 136354006204568) (lf 3162411)) (node (lf 29138736029701) (lf 4362575917) (lf 128108474179749) (lf 10201096216)) (node (lf 270233571573268492) (lf 1026932878448541828) (lf 13503516619794991923246) (lf 1597494)) (node (lf 97318121824421) (lf 14027448519) (lf 17248919741) (lf 97318121824421))) (node (node (lf 1677795333) (lf 3691421747) (lf 6241869909) (lf 3178821)) (node (lf 954862087049461892) (lf 69823350956079) (lf 9076870068535266394310) (lf 12885426211)) (node (lf 270353) (lf 5436399685) (lf 17248886961) (lf 15772155968)) (node (lf 876591) (lf 5839167571) (lf 9445881521099734106334) (lf 876591)))) (node (node (node (lf 1335429) (lf 11879686309) (lf 119311307415701) (lf 3252619)) (node (lf 6493974569610265067656) (lf 103366241173652) (lf 14967070935) (lf 3285391)) (node (lf 18143619768341) (lf 1153027620231151792) (lf 16712016041) (lf 17046986878)) (node (lf 1351717) (lf 1695939) (lf 2056371) (lf 125358553464916))) (node (node (lf 9463472261) (lf 4228243471) (lf 8191327264458147414166) (lf 3293463)) (node (lf 14161240211) (lf 12819341499) (lf 15504023779) (lf 116557896908816)) (node (lf 1269787) (lf 6778626117) (lf 1941733) (lf 12080144436)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 136905708339416) (lf 139653278580836))) (node (node (lf 10134560903) (lf 11879702697) (lf 8255152219) (lf 3309867)) (node (lf 5704425477) (lf 12953559227) (lf 1044961022799544484) (lf 125354526933016)) (node (lf 14966595739) (lf 6912860231) (lf 16040911023) (lf 15435874358)) (node (lf 128104984289445) (lf 16040714439) (lf 140754267504828) (lf 128104984289445))) (node (node (lf 92918464454791) (lf 3691405331) (lf 761941) (lf 3195211)) (node (lf 30238247673863) (lf 11732696719070832541742) (lf 9076870068535266164902) (lf 1335363)) (node (lf 4362346521) (lf 5436399625) (lf 1153052362329948336) (lf 14228676692)) (node (lf 1925293) (lf 5839151123) (lf 9445881518900173848766) (lf 1925293)))) (node (node (node (lf 1597575) (lf 12684992677) (lf 972894631594852500) (lf 3326211)) (node (lf 7674638256168252850312) (lf 34638307680279) (lf 17114587351) (lf 3162491)) (node (lf 13745371906056) (lf 1153027620096835744) (lf 909419) (lf 1376323)) (node (lf 10773132750418740527108) (lf 1925339) (lf 1126035161941164210) (lf 136353669906516))) (node (node (lf 10000375941) (lf 12819243183) (lf 9076798001593970114710) (lf 3227941)) (node (lf 29138736029715) (lf 16845856923) (lf 57731139018789) (lf 136349106503696)) (node (lf 14698373275) (lf 55531042086981) (lf 1941677) (lf 125356405981236)) (node (lf 10846928735012479320070) (lf 15906480269) (lf 8523833403) (lf 139653412798566))) (node (node (lf 13355835527) (lf 11879686313) (lf 16846135515) (lf 3244337)) (node (lf 99516071190675) (lf 12953559213) (lf 61029808365607) (lf 136349643374616)) (node (lf 999903581619568790) (lf 56630687883271) (lf 140203773452495) (lf 17046683702)) (node (lf 8560081976655523119240) (lf 1712209) (lf 2089087) (lf 8560081976655523119240))) (node (node (lf 756688309476966532) (lf 12550824083) (lf 14832804045) (lf 3342667)) (node (lf 47832446984199) (lf 140200686117039) (lf 7047274597) (lf 14362001443)) (node (lf 12953329809) (lf 57179302821896) (lf 1007699) (lf 15302418532)) (node (lf 1532067) (lf 14295916691) (lf 17249067201) (lf 1532067)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 52232641470535) (lf 3244301)) (node (lf 1812127763) (lf 30239925518358) (lf 6376005665) (lf 83572547584016)) (node (lf 119307817394325) (lf 680003) (lf 1958123) (lf 15302197348)) (node (lf 125905692598437) (lf 6241787981) (lf 17114783975) (lf 14362173526))) (node (node (lf 13221798021) (lf 16040583343) (lf 136903762026649) (lf 3211559)) (node (lf 46732801122323) (lf 4362575931) (lf 486445941139210276) (lf 11275534360)) (node (lf 4093911061) (lf 125908377247941) (lf 1957999) (lf 136351522422836)) (node (lf 127004935774343) (lf 7449747535) (lf 2056379) (lf 17047576702))) (node (node (lf 7305658333200028598407) (lf 12953460905) (lf 14698569883) (lf 3277119)) (node (lf 117108257235077) (lf 35738356244535) (lf 495453140528414758) (lf 12080021539)) (node (lf 2214797329) (lf 127008023044231) (lf 16040960233) (lf 117660629778496)) (node (lf 385069) (lf 14027448465) (lf 69827176546398) (lf 385069))) (node (node (lf 9731956871) (lf 32988906012708) (lf 8523604059) (lf 3195235)) (node (lf 10268893331) (lf 1144019871287689390) (lf 136904835916005) (lf 15435874339)) (node (lf 303139) (lf 630851) (lf 679987) (lf 1925187)) (node (lf 3288703013) (lf 1744981) (lf 2105593) (lf 3288703013))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x108a2dcc51b0b71 0x32c08a47c386a2 0x1f1e1f384248f8b 0xbce17982f703f5) (w 0xa023e4c5770bc5 0x6623e5c2670196 0x2430386090c6a 0x1f3e07981148f9b)) (q (w 0xe6403e80810125 0x161c2c685e68fa3 0x14bc01e83468fa7 0x16f42e68413082a) (w 0x1a408c47d587ea 0x1f662bc829c8faf 0xa723edc57f0849 0x16ec2e647dd84ce))) (q (q (w 0x1f861f384028fbf 0x4143f1c5a10861 0x3fc081801c8fcb 0x10bc2c384348fcf) (w 0x10d60618280885f 0x1fae2bf87e9858a 0x1e3a3f6c52f0e6d 0x160c2e647ef8a5e)) (q (w 0xbc417a81fa8fe3 0x1fd60ba812a8fe7 0x1cb23fbc4ab09b9 0x17dc2e847f98fea) (w 0x38420a47fb8b76 0x17cc300876a8ffb 0x200629787de8fff 0x1c7a401c76b0ec2)))) (q (q (q (w 0x19ba400c7291002 0x16ec2e848058d36 0x202616a87fa900f 0x7ea405c3e70845) (w 0x125c3f1480d85fa 0x1cd4399874107e6 0x204617c8756901f 0x132a409c57b0979)) (q (w 0x15dc2ef48158a5e 0x20661f38404902f 0x7ea40dc5bb0b9d 0x61c0cd81a30f56) (w 0x207e17285e2903b 0x3e2410c1bf00bd 0x162414748238c52 0x209e12a81fa904b))) (q (q (w 0xa6a414c2670505 0xc5a115c22f0456 0x11bc0a4422f84be 0x9a42ef82ee9057) (w 0x16743d2482d8af2 0x3843a4482f8b32 0x3843cb48318e56 0x14bc2ea48338e7e)) (q (w 0x185630a862e906b 0x1e62317c58f0b9d 0x19d241bc74101c2 0x7a41c2864f0cfa) (w 0x147c2a981fa9073 0xa3a41dc2cf05ae 0xc3a41ec0db04ea 0xb542e8483f84be))))) (q (q (q (q (w 0x5d417c83149083 0x7a430c86509087 0x21161f984148ca3 0xc3a423c7c90845) (w 0x212616a819b05e6 0x1f92425c57d0979 0x1a5431547e5892e 0x213610781fa8c57)) (q (w 0x1e1e38587870039 0x772427c5f30b55 0x762428c1a304be 0xc22429c1870312) (w 0x8540fd485585ca 0x21662da85e290af 0x48a42dc5bd08c5 0x15fc202485d82ea))) (q (q (w 0x193e32781e890bf 0xc52430c25f0ae1 0x1f24212486384be 0x1be43b987e690cb) (w 0xd0c20b47e7820a 0x21a6172829a90cf 0xa022e2c5c50b2d 0x2014345486b8afe)) (q (w 0x21be2a3886d870a 0x21a4438c579103d 0x21d62dd85e690e7 0x192c43bc6950c19) (w 0xb640fd48798012 0x16542e4841890f7 0x21ea43ec291052a 0x21dc338487b85a2)))) (q (q (q (w 0xa7a43bc3850012 0x99c13f487f8362 0x220e24184229103 0x129a442c3310801) (w 0x14ec266488788de 0x22262be829a8a77 0xbfa445c2670535 0x22360ac81550566)) (q (w 0x2c230bc6190c2d 0x2cc204461984ea 0x10042bd84b8911f 0x224e19883729123) (w 0x2256200832b0995 0x165a44bc2e51115 0x34420148998b7a 0x166c2d5489b88de))) (q (q (w 0x227e24b85e6913b 0x128a450c3310ec1 0xc941b148a382de 0xe62452c3cd06c7) (w 0x15c42b583c70a72 0x10e42d44539864a 0x22a62e181fa914f 0x120c455c0f30851)) (q (w 0x22be122830a915b 0x2152458c3310811 0x129a459c24502de 0x183400448b587ae) (w 0x15fc201460d8c1e 0xfe42e2460f8506 0x22de19887368b8b 0xc2245cc3310e99)))))) (q (q (q (q (q (w 0xc2245dc5e1044e 0x6f40fd48bd848a 0x23060658828917f 0x7a2461c0cb0811) (w 0xf74253487990f2 0x63c19584ce918b 0x23261958408918f 0xe12325c64b03d1)) (q (w 0x58c25346718ce2 0xb3616681fa9197 0x1022466c0610235 0x31420448cf88de) (w 0xa3a469c46f11a3 0x32c14148d5842e 0x23662ff85aa91af 0x1a8a46dc6010b55))) (q (q (w 0x14f426648dd80d2 0x23862bc85e291bf 0x1002471c0670235 0x181c00448e588da) (w 0x2cc14746078c12 0x239e23784028c13 0x128a474c0f3084d 0x120c40548eb88de)) (q (w 0x22a629188a891db 0x452477c1770619 0x16ec2f448f18166 0x23d6133829e91e7) (w 0x70247bc6010e29 0x15fc14f41c18312 0xd0c26748f9884e 0x23e607988f891f7)))) (q (q (q (w 0x16ba47ec0c70235 0x1741b148ff8872 0x240e16e83069203 0x241638e84830e51) (w 0x16ba483c2fb0be1 0x11bc3f04909887e 0x25a486c0d11217 0x17fc2b8490f80ea)) (q (w 0x244e06882809223 0x165a48ac0b30805 0x48a15bc2b7056a 0x201433c491780c2) (w 0x241a33cc48b070a 0x3a421345c38b86 0x241e0b484a2900b 0xb3248cc173012d))) (q (q (w 0x98448742cd85a6 0x246e0b986b8921f 0x23a248ec43f0b51 0xf9c213491f87ce) (w 0x248e1f984169243 0x15aa492c57d0975 0x1372493c5710756 0xb32494c4270af6)) (q (w 0x24ae18a831104a2 0x24b62e784c50519 0x16c42d685830b12 0x163c107828c925f) (w 0x25a10ac2150b9e 0xcfc20949318106 0x24d625584de9267 0x7b413981ad0519))))) (q (q (q (q (w 0x24e62bd84e0926f 0x4e249dc4af09d1 0x144095493d88b2 0x25061298314927f) (w 0x1fca4a1c5250b9d 0x2516188831704b6 0xb343f982350629 0x9643f9494785a6)) (q (w 0x90a12cc311062e 0x251c3f982510106 0x90e12c82d3059a 0x63c2c78943097d) (w 0x109a128c295051e 0xd4421449439272 0xc40198294928f 0x252629785ce8063))) (q (q (w 0x21324a5c351084d 0xa3c14a8273046e 0x38420b484d862e 0x253e2c9828c929b) (w 0xa424a8c32b06f5 0xfcc4a649538b26 0xede1db807c92ab 0x13a230bc6170011)) (q (w 0x168c27649578b3e 0x5624acc4af09fa 0x235414840838106 0x256e25584e091ab) (w 0xd441bb495d86a2 0x258645485e892bf 0x258e0288055011d 0x7ea490c3511241)))) (q (q (q (w 0x139a4b2c2d7059e 0xd420b4967895e 0x17ac2a988a892d3 0x170c406896b8bde) (w 0xc5a2e1c59f0a96 0x1342169c2d304b6 0xbec2f5496d8b16 0x173a454c8a903f6)) (q (w 0x21344b7c58f0a3a 0x213616a8311051e 0x17b62f685830bdd 0x9e20e1c1890385) (w 0x147c2ae42798316 0xd8619283608abb 0x12c21b2c32506c9 0xc9c1fe44b18652))) (q (q (w 0xd16191834487fb 0xd221a3c323068d 0x6240e243498646 0x6b60c381ac838b) (w 0x6ba0d5c1870355 0x167445341af830e 0x229e2ce88fe8bdf 0x149a47fc43b12a9)) (q (w 0x145429645278a2a 0x14ae28a852a8a5b 0x6da294c5150a51 0x6040dc41b78302) (w 0x9c60c182708373 0xd6219ec31b0679 0x5fc0cb4359863a 0x152628b8548832f))))))) (q (q (q (q (q (q (w 0x12b22a3c5170a8d 0x5fc0cc44ad8a32 0x255627b895c8333 0x14e210ac2d90429) (w 0x7dc49b453983de 0x9660bb8258926f 0x90a3eac3950fa9 0x61c424424382ee)) (q (w 0x1f4600b87d09093 0x1f32416c2671059 0x184c00447cd82fe 0x182e30580088c27) (w 0x7a2004c6110011 0x19240f446118c8e 0x7a632681e88c8f 0xe12138c65b04e1))) (q (q (w 0x19bc1c246498cda 0x196e33983848c9b 0xe12336c6750709 0x1a0425643858cee) (w 0x12b633f84ac8cdf 0x16e2339c69d0b71 0x1a6431345b98d2e 0x18f634c863c8c4f)) (q (w 0x1922308c6990c21 0x1a642dc46498d32 0x182e34d860a8b73 0x1932323c69b0c8d) (w 0x1a6c256464d8d36 0x18de34a8636895b 0x22320c6950c81 0x1a3c0f440098d1e)))) (q (q (q (w 0x196e347865a83d3 0x184a310c67d0c41 0x19f433646138cfa 0x198e33286628cdb) (w 0x18ca31dc6650c75 0x199432246338cca 0x1876332861c8c8b 0x7232cc6650cb1)) (q (w 0xe3c00e46658f06 0xc9e193801c871f 0x72191c3230039 0x1e0400e46758dda) (w 0xc6618c801c8cef 0x72192c3250039 0xe2400e43298652 0xe561ca801c8713))) (q (q (w 0x7233ec7190039 0x1dbc00e467f8eee 0x1a3e3ad801c8d03 0x7234ac78b0039) (w 0x1d1c00e46978ee6 0x1a6e3bd801c8d33 0x7234ec6c90039 0x1ab400e46c98e62)) (q (w 0x6e00d8398803b 0xe62356c6f10731 0x5c1cc40118022 0xe6638386ac802f) (w 0x12c2332c7070cc9 0x5f433a44b1831a 0x19de38286768ceb 0xca218cc6ef0631))))) (q (q (q (q (w 0x6143374329831a 0x12b60c284ac8cdf 0x19fa33ec6dd0cf9 0x1bd4340467f8dfa) (w 0x1a3e374868e8d03 0x1a5a34ac70f0d29 0x1b9434c46978df2 0x1a6e380869a8d33)) (q (w 0x1b2234ec6bd0d39 0x1a8400e46ad8dc2 0x1a861c587d4803b 0xa0a364c00b0fa1) (w 0x9a443c46ed8afa 0x6c3c346f184d6 0x1c1e3dd8011002e 0x15cc2df825705b5))) (q (q (w 0x142c29785d50b9a 0x1cc610e85d08e33 0xa423a3c2670501 0xb14185475b84ea) (w 0x36406f867c8edf 0x1dde1a887388ee7 0x14143bdc54b0ad5 0xfbc1a9860c8f03)) (q (w 0x1eba3c1c4250852 0x684148478b8662 0x1f5627d87ae8fa3 0x1e3a4aec4fb0e99) (w 0x13ec39b497189f6 0x25d629f85e092e7 0x9cc4bbc03b0519 0x8dc0fd8937926e)))) (q (q (q (w 0x213418b8311042a 0xfac1f4887692f3 0xa540c784bc90ef 0x102420080b30af6) (w 0x217e42f828092f7 0x25f62ce84390b59 0x25e24bfc5bb0bd5 0x8640d6497985aa)) (q (w 0x2606146828f0076 0x24de1398937051d 0x21624c1c0eb0c19 0x30408d485988fe) (w 0x3f4004862c930b 0x19b4343852c81fb 0x261e137829c8a5b 0x119c200498981d6))) (q (q (w 0x263623f84a29317 0x125c4bf498f88ce 0x16844bf49918b42 0x265624687069327) (w 0x17424cbc57f0539 0xbe44c949998b7e 0x26324cdc5f7092e 0xfc1a3498d88d2)) (q (w 0x36c0718318933b 0x26861d985d0933f 0x1a3a4d1c0b50c25 0x269600880170036) (w 0x1a522bcc5790535 0x269e3df8011002e 0x100a4d4c5f712fd 0x260a4d5c5d308ca)))))) (q (q (q (q (q (w 0x7a432f498381de 0x16024d6c2a505da 0x125421749af84da 0x89411385e09363) (w 0xc7c18d84009367 0x89411385e4936b 0x26e62fb881a936f 0x145432486830a55)) (q (w 0x88c2bc89b29377 0x18443294579844a 0x26fe102852a937b 0x264a4e0c5f510e9) (w 0x88c15049c38bea 0x12c27049c5844a 0x89c1118934938f 0x272e25584ba9393))) (q (q (w 0x27361e083c509b9 0x12e24e3c049138d 0xf6433849cf8956 0x274e301874293a3) (w 0x275633880b50c19 0x1a224ebc6030eb1 0x276628a89bf0ca2 0x276e28d85170bbd)) (q (w 0x277617085b70bc5 0x277e2fa86030ed5 0x271a4f0c3a50971 0xfcc20c49e38956) (w 0x279e15d830693cb 0x121425283bf0bbd 0x27ae01f832293d3 0x19fa4f6c3dd06f5)))) (q (q (q (w 0x27be008801b002e 0x26924f5c18713d5 0xe8444849a58ece 0x1a342a349f1873a) (w 0x145428c84b893e7 0x27de2db85e093eb 0x206a4fcc1310299 0x27f616c89fb8a6e)) (q (w 0xf7c2a6835b07a9 0x201a4ffc495010a 0x1a4c2a348078bea 0x28062fa89fc8d27) (w 0x6c00880170d2d 0xfcc21b4a038f42 0x21c6438829c940b 0x281e2fe82f312d5))) (q (q (w 0x96c12982f312c1 0xcd41bb49618bfa 0x98c0bb83129413 0x105c1d683469417) (w 0x3406d8a0d882a 0x283e2df85ce801b 0x22a2508c3bd0945 0x27f44c98875047e)) (q (w 0x28564f3828e9427 0x7ec43d85370b9d 0x28661958376942f 0x441a34a1b882e) (w 0x121423f866c943b 0x121423f8670943f 0x262e1f4898a9443 0x269e3df801b134d))))) (q (q (q (q (w 0x288e1f984390829 0x2692512c4970f11 0x206a513c48f092a 0x11942514a298be6) (w 0x24ac11f82cc9457 0x90e0bb82590486 0x96e12d825303f5 0xa32495c3dd0949)) (q (w 0xbca516c18b030e 0x96c18749fd93fa 0x3a41a58436945f 0x21c617288709463) (w 0x12c2519c47b0949 0x25dc1474a358a42 0x28de4d08a2892ef 0x1f7a51cc3fb064d))) (q (q (w 0x17a251dc53508ee 0x23a51ec55305fa 0x1044149408f80fe 0x28be49b8a2e947f) (w 0x160c2c489810b9d 0x290603489ec9303 0xf641b983c10949 0x291603181189487)) (q (w 0xc22523c13902b5 0x26d43b649c99392 0x292e24b85f09493 0xd1a526c6410371) (w 0xc6c1b94a4f875e 0x27342524a51863a 0x29561a7837294a7 0x922508ca11094d)))) (q (q (q (w 0x6cc14d49bd937a 0x6d414f4a5785c6 0xefc1dd84dc94b3 0x1522529ca5314b7) (w 0xbc04a4a5d8d16 0x152c2b64a5f812e 0x12342164a618a0a 0x2996104819694c7)) (q (w 0xcee19d80c90811 0x299e2ce843d0b59 0x6e2534c16d1255 0xbc03e4a6b81ee) (w 0x23aa017c095012e 0xff42cb4a6d82d2 0x29be23d842287fb 0x2582538c52f0b99))) (q (q (w 0x4e24b0c59f0a96 0xcc41bb4a738562 0x29de29284b894eb 0x259418785611371) (w 0x23ca2b0c8f30aa6 0x18042d649b98bee 0x29ee2ff85ac94f3 0xd9253ec5990e51)) (q (w 0x29fe2198431079a 0x1b40b981030255 0xb4c17983109503 0x2a1627c87209507) (w 0x6b601f84c70359 0x1f0a543c953099d 0x69c26649399272 0x140c2d54a898a66)))))))) (q (q (q (q (q (q (q (w 0x2a3617e85ea9517 0x23b2547c4af0999 0x14242d54a9186a2 0x2a561f387c29527) (w 0x255254bc3f30865 0x17fc5494a998362 0x2a764fe85609537 0x25f2468c33111a1)) (q (w 0x8244dd4a9f8c02 0x3b407886169543 0x2a8e33883850f06 0x2a9629787f11535) (w 0x25fa553c6370ce1 0x23540d64aa98b32 0x2aae19884bc91ab 0x1012556c5fb0bd5))) (q (q (w 0x11f42514aaf8662 0x6040c1829a9563 0xc7c18e88e89567 0xc7c0658404956b) (w 0x3142024ab78636 0x165a55cc31b063e 0xb943c44abb895e 0x104c01e8414957b)) (q (w 0x2b060b18114957f 0x2afc3b680e9018a 0x117421880a90632 0x2b0e22f84590b3a) (w 0x1db4562cab90d8d 0x1b1a563c43d0872 0x2b1c2188ac3020a 0x2b0e2ce845d08be)))) (q (q (q (w 0x1db2563c1050861 0x9d44f54ac991a6 0x452565c295051e 0x5bc08a4acd8186) (w 0x2b2e5658418959f 0x1dc2568c4050ed9 0x3143e74ad3956a 0x2b5e052831895ab)) (q (w 0x1e2256cc50f0e2d 0xac40fd8883151a 0xc742e685d1043a 0x118418f877f0dde) (w 0x16aa546c45908ba 0x2a343b84adb95b2 0x2afc56b4a8d9586 0x116422f843f082a))) (q (q (w 0xc7c133858095bb 0x220c3c44adf8642 0x2a34571c5f315c3 0x2b0c3b8831f063a) (w 0x2b9618e88ec951b 0x1b1a573c48314d9 0x2b943b68add11d2 0x16643c4831f063a)) (q (w 0x1d145618771151a 0x2b0e2a985ec951b 0x5d42f6824102b1 0x220c074878905ee) (w 0x105421d8771084e 0xc7c18e82810166 0x37c56b42f784ce 0x1dc42fb8ae095af))))) (q (q (q (q (w 0x2b5c20a843b05ee 0xaec4b2889b0eda 0xc7c3bf86ef063a 0x2b76441877085ef) (w 0xc7456b84150876 0x226c3b64ae5863e 0xbdc3fd878915ca 0x116422e845f063e)) (q (w 0xb5430185d085ef 0x116423082f70e5e 0xc6c18f840485ef 0x21443ba4ae981a2) (w 0x13cc27d80610e2e 0xc6c18e837306ea 0xbde17b874490a3 0x1744575c2bb0869))) (q (q (w 0x99c576c30113ae 0x1b1c3a2845908c2 0x267c5654aef85ee 0x2bbc39782d51592) (w 0x1b1c22c845f0636 0x7a433942f785ee 0xb8c17282df03fe 0x5a4183827f0616)) (q (w 0xe0c3be86eb058a 0x2af4183445f84ce 0x174c2e682bb0bea 0x2b2e27d84b8957b) (w 0xc6c292852f0eea 0x2bc655e8aef8642 0x2bce22c846102d2 0x13d43c485c30ef1)))) (q (q (q (w 0x1bbc18384b905ca 0x1dd4190831b0efe 0x1d122e1c5250a5e 0x1d64546878515e6) (w 0x17d42f642f785ee 0xc7c18e8804951b 0x1e4163814695e7 0x19cc31181e901aa)) (q (w 0xa5c2c0845f0b72 0x1bac18f831d084e 0xc8400380030efa 0xb94171812f0706) (w 0x2b0c50b407985be 0x16ec3bf86ef0bea 0x1e608680788707 0x1dfc00d847715e1))) (q (q (w 0x11dc2fa85d08b73 0xc6409c80110562 0x5cc0ac80850b72 0xb743bf80790d56) (w 0x2bcc17287890b76 0xc7453781690eda 0x11bc5244079863e 0x1e4311c3ff0b73)) (q (w 0x16e62dc876c80f3 0xa3c13982750271 0xc1c15d82c50e5e 0x68c14a4a6f95ae) (w 0x167c2a585e695e3 0xc7c18e888295eb 0x1e453785b895ef 0x1d1417b875902d2)))))) (q (q (q (q (q (w 0x2924232880680f3 0x29be18382bb14de 0xaf407d862b0c95 0x143be86eb0fba) (w 0xfcc5724af9800e 0x2b96232846f0eda 0x2b945248ad7051d 0x18b407d829d04ca)) (q (w 0x143be86eb03d2 0x1cbc15d8771000e 0xc24100857915f2 0x26ba572c10d060e) (w 0xc8418f82a98552 0x2b961838ae5135f 0x1f961f9843b0fc9 0x29be5728a6f0f11))) (q (q (w 0xb943c48a251385 0x1d640b48a6f05ba 0xbdc3a280790ee2 0xc7c18e842680f3) (w 0x2b96039871694df 0x2be600d80110631 0x34457dc2c50501 0x1c5a57fc26715fb)) (q (w 0x11944da4b018342 0x1841bb49b58eda 0x48c03a87169607 0x21441ee86ab02f2) (w 0x1c5c03a86aa960b 0x48c030837507ba 0x2a418d831d02ea 0x2014572885c960f)))) (q (q (q (w 0x2c1c18c831f063a 0x201603c89b515ae 0x1dc421d8ae50259 0x2c1c18c8175100a) (w 0x4b603c89b515ae 0x210a402c5a30865 0x220c3c485fd04be 0x1c5c2dc843b0ee2)) (q (w 0x49a42ec31f063a 0x109c07489b582ea 0x2b9656b831f063a 0x2b5c57288450ee1) (w 0x1e409685b910ba 0x4b616a829480f3 0xa3a42ecb010631 0x4b416a885d015a))) (q (q (w 0x2cc4cf8ad0825b 0x4b618d831f025a 0x21762a884990bd9 0xc044eb8aef0b9d) (w 0x16cc06187470576 0xc8418f82670b02 0x1cbc3a280790d8e 0xb5c2e7412d825a)) (q (w 0x1602568c53d0b76 0x2b5e190831f0b66 0x1d6221ac2670869 0x28941c14a15942a) (w 0x285416e82e50f12 0x5843a28ab50ee2 0x4cc1c1c6c70eb2 0x2b4052812d00f2))))) (q (q (q (q (w 0x1fa613387e8942b 0x1b1c50a8ae58e5e 0x4b43ac874500f2 0x119429a85cc942b) (w 0x2c1e4cf828e9603 0x4e415a82b115ca 0x1db4363875905ee 0x1e40968a15158a)) (q (w 0x126400840798e8a 0x7cc15888a9146e 0x1dfc377813903da 0x4b62dd85f30b32) (w 0x2cc5674a158632 0xd6c2588343082e 0x1254218842d01d2 0x11dc09c8011056e))) (q (q (w 0x167421c83f3157e 0xc643bf8af70ee2 0xc1a258ca150f12 0x27ac149872f058a) (w 0x2b7250ac31901be 0xb9450a841707e6 0x4b40b482b10f12 0x1b1c06f843f0272)) (q (w 0xc6418f831d0962 0xc7c0688406825b 0x25dc39744078636 0x4e423782b1080e) (w 0x12c62dd8a3c880f 0xc624bbc2e50609 0x1d64096876d080e 0x1d1417b80790f0a)))) (q (q (q (w 0x101e034811a825b 0xbdc09682b50271 0xad61338ad6825b 0x2856300883f0e2d) (w 0xc4256ec7cf0ee1 0xacc50a4ae582ea 0xbdc09681390562 0x10ca096c0790f0a)) (q (w 0x215a50ac431079a 0x1bbc1888317046e 0x2c260ba88578efe 0x30c23c897d15b9) (w 0xa3c42b872f02ba 0x215e58486c70766 0x2b762ce84390861 0x17442e7813310ad))) (q (q (w 0x215e05680a50c02 0x2ade5118ab70ed9 0x2bc24a8add08f1 0x2adc3bf801b0152) (w 0x2b4052828f0e5e 0x1b1c21e8a14956f 0x2bc3bf801b156e 0x174255bc59d0152)) (q (w 0x53c0934b098bfe 0x2bc052843d0862 0x228a0a7c59d0152 0x11dc52448a388ca) (w 0x292655b8b0908ca 0xc741d98a2915c1 0x2b8c2e84ab7863e 0x2ade18f831d156e))))))) (q (q (q (q (q (q (w 0x179c26085571469 0x17cc51485970b52 0x220c23d87890b32 0x5a418f831d0946) (w 0x130623280ad015e 0x17cc3b688ed0f11 0xc7426085d1082a 0x1742260c0a5015e)) (q (w 0x1e2421f85f308f2 0xc7447488830d8e 0x2adc00d84c1063e 0x1d6452487710efe) (w 0xad439744c190ae 0x11dc51142b5851e 0x29405682b48aaf 0x1d409140ad8982))) (q (q (w 0x2b6a260c173056b 0x2bdc3c485990be6 0x215e2f98aa88b53 0x1dc251acaf70f11) (w 0xc1a0a7c5a9029e 0x5845128a4985ca 0xaec05480af0862 0x10e45644a258b3a)) (q (w 0x2896569831b144a 0x6a554c1630f9d 0x1db456e8557092a 0x99c55a87711226) (w 0x28943ac82d50e5e 0x2b415d814f0d8e 0x4b405280af0152 0x1e1417b87450efe)))) (q (q (q (w 0xeb420b407980f2 0xc2c3ac40a9882a 0x2be46286aa815b 0x1dc2096c4010ed9) (w 0x16c218414f94de 0xd7421742f7885a 0x17fc2ce85aa8aaf 0x14bc266491395b2)) (q (w 0x14ec1a284ce944b 0x2ade02c84328a77 0x2b2618f831d0845 0x2b6657b85f90f11) (w 0x1aac130807f1231 0x246603883d707ba 0x24641b984f30b55 0x220c36387890b32))) (q (q (w 0xc6c18f831d156a 0x244c3b880790e2e 0x244c3b88ad90e8a 0x84c159880c9233) (w 0x1fc0488159012e 0xf7403086ab02e6 0xc74528837707ae 0x84e18d877f0dde)) (q (w 0x167c2a581bf1275 0x13ec38b87790eea 0x11ec10984f309f2 0x29bc21180e90427) (w 0xc7c18e8ab50d8e 0x24ee03881da901b 0xc7c18e880d15c1 0x16542e4828e901b))))) (q (q (q (q (w 0x1e256cc94d0836 0x1d1448c8785101a 0x2b6e2fa8788901b 0x9b44de4ae185ca) (w 0xc1c14e89c50402 0x4640348ae10612 0x5bc3a2877d0dd6 0x4e2570c9d70d8e)) (q (w 0xf52230c5bf08c2 0x16141ef84cb0ac6 0x10bc21b817b0816 0x7cc1ae8089111a) (w 0x116423b8139002e 0x3a43bf852f157a 0x2b143b6846107e6 0x275c18085d702de))) (q (q (w 0x20343b886c715c2 0x158e03c80130e8a 0xb1c4d789d91595 0x1dd418483070af2) (w 0xc6c37582e50ac6 0x275c0b7837f0642 0x1b1c3a289190f0a 0x118455e456395b6)) (q (w 0x2b1629a801308ee 0x5c56288eb0ed9 0x158c23d845d092a 0x1dfc36389d702de) (w 0x20343b8874500f2 0x2b161ee807a8ac7 0x1ff423284a70292 0x1884162872f01aa)))) (q (q (q (w 0x8040f4864f0c4a 0xc241838579135e 0x1c001877d0dd6 0xb94086812f06fe) (w 0x188c3b6843b07e6 0x1e24003c1690ee2 0x10ec07089b481ab 0x188e3f9830c8c43)) (q (w 0x158c2fa80d513ad 0x24f206ac745101a 0x2bbc2e785cd0562 0x18843978adf0b66) (w 0x17522b1c1070026 0x158c2dc462195de 0x1e20e80068ac7 0x1d6400387e50f11))) (q (q (w 0x1e1403c85b90ac6 0x1e06a87451232 0x2bdc3c482130845 0x1dc4081831f063a) (w 0x24643c28079000e 0x1aac1ee8850800f 0x84e3bf86ef0486 0x2bb423281630945)) (q (w 0x1cbc1338adf0b66 0x173a109c6c70426 0x2bb4577845914e6 0x4c1338adf0b66) (w 0x5640bb80ae8ac7 0x4e400b82b30112 0x2104232845908ee 0x4c3bf846102c6)))))) (q (q (q (q (q (w 0x158c397847b0216 0x84e363821315a6 0x1b1c1098ab90ed9 0x118600984608427) (w 0x4e415888a30ba1 0x1176009847b08ba 0x1bc13083df0d91 0x2240ac817b0e2e)) (q (w 0x5c08581ed0566 0x173c22c83b30272 0x5ee009877f0ba2 0x11642e6821d0b85) (w 0x5ec15d82b10272 0x118422e816f0026 0x1c36382130eb2 0x24643c2874501aa))) (q (q (w 0x1c3638ad300f2 0xb143a340078e8a 0x58418340798166 0xd7c0df895881ab) (w 0x53a0bdc4f90ef2 0x15ca0a7c0e9020e 0x68c14841ed84be 0x117628587168427)) (q (w 0x35c13a83fb0161 0x16fc12d44618202 0x170e00b8af88ac7 0x170a312c52f141d) (w 0x8dc2b745c38efe 0x203608385568d93 0xdda420c4af099d 0x17b2428c31b063a)))) (q (q (q (w 0x1732451c3c90796 0xe9c1d584130b1a 0x99c172829c8757 0x24f61fc82f69233) (w 0x16c24d7c5070b5d 0x103c1484a0f8a1e 0x143c46c4a73899e 0x16a448987709597)) (q (w 0x14fc12f856e8b53 0x12e426e85250e2e 0xc8418d831d09ea 0x2ba489c5a90f0a) (w 0x96c2b940af93fe 0x1dd422e852f0c4a 0xf5c05787791226 0x11d42e18163094e))) (q (q (w 0x1dfc377846508ee 0x2ae43b68ab50ee2 0x16a43c286210e8a 0xb5421a872e815f) (w 0x1d144eb80af0576 0x17d425840af8eb2 0x2c1c1688382886b 0x2bc4cf8301021a)) (q (w 0x26f21c1cab90eda 0x15e4258c77d0dd6 0xc1c1848201057e 0x2bc0b7874505ca) (w 0x1bae2fa8a128c43 0x231423d86210f12 0x2bbc55e84650946 0x2bc0b7877f0dde))))) (q (q (q (q (w 0x16242d487850e8a 0x12f21c1c3830b1e 0xc6c0d1877509f6 0x63c2d487850642) (w 0x1a2429546218e2e 0x12f410481970c76 0xc3ba84fb0972 0x1e141bf83210636)) (q (w 0x1de231dc27b0b52 0x75c0d881bf09c2 0x290403086ab04c2 0x18ec22e817b10a2) (w 0x1e14190831b063a 0x1c5c31083830b52 0x1d120bdc74515a6 0x1cbc0578adf08be))) (q (q (w 0x134a057c74502f6 0x20a422e817b831e 0x23fc20b872f0166 0x2bc363843b0e8a) (w 0x15542b5438387e6 0x275c4a4896504a6 0x2b7c56b845f0eb2 0x14bc3bf86ef04ce)) (q (w 0x241c3ac46218e8a 0x53c2178b0508f6 0x18843978461071e 0x16a43c280070dde) (w 0x1dba0a7c0af0d8e 0x9144eb872f02d2 0xc642b6856908c2 0x53c1ae83cf078e)))) (q (q (q (w 0xe0c1a1841108ba 0x10ec23280070a5e 0x11d42e180af0d8e 0x1874035414f88ee) (w 0x8241ee852b0d12 0x12e442884bd14a2 0xc6c002800309f6 0x1e14057837f0642)) (q (w 0x53c001c7750b52 0x91413180ac800b 0x173c2b786ab0576 0x15441eb83dd093e) (w 0x1e2452885f50b76 0x12e444184230a4a 0xc74279845d0eea 0x2b6190831b063e))) (q (q (w 0xf5c2fa85510ad1 0x53e44183730f12 0xc7c18e84fb15de 0xdfe2d487850636) (w 0xc6c18f831d029d 0x53e1bf87750a5e 0x13340d186210e5d 0x13e438b8779095e)) (q (w 0xdfc3ba852f029e 0x2b605685a90f0a 0x1dc20a7c169060d 0x11d42e18005015a) (w 0x37c433400588ee 0x1194002812c815b 0x55a002c31b063e 0x117c3ac82f902ea))))))))) (q (q (q (q (q (q (q (q (w 0x108c3c480e908f6 0xc7456f888314de 0x1b1c3a28007063e 0x21ec403412d815e) (w 0x1bbc546824106ff 0x1c0ad80050efe 0x1c17e837e800f 0x1bbc18e842308f6)) (q (w 0x1cbc002831f0efe 0x1e51a8af3025a 0x4b600285f50fbd 0x21120adc1ff0961) (w 0x16e4120c0e10876 0x1dc400280af0d8e 0x88c0ad4007800e 0xb9444b8171060a))) (q (q (w 0xaec4eb827f157a 0x1e242e985cd0b6e 0x99c0968adf15ae 0x143a280070e5e) (w 0xc2a001c0030a5e 0x17d42e6400582e2 0x1522003c5bb0a5e 0x17cc2d640af845a)) (q (w 0x56e21f85ac825b 0xa421bfc50311b1 0xf4094438381c2 0x11942e9445d806a) (w 0x68c06b829088bf 0x12c627c84dc88c3 0xa7a2d4c2090a55 0x6c34045b98fb6)))) (q (q (q (w 0x170e3ca80170022 0x10bc218835f1471 0x1fc410461d8b46 0x27443c462186be) (w 0xa6c52b829f05be 0x68c139828c8c77 0x1aae12588268d13 0x1b1e0de824f03b5)) (q (w 0xd8a3a2c59f09cd 0x1dd627484eb0b46 0x1de61d2844b0709 0x1df617482eb1071) (w 0x85c410c03f0355 0x214626688278996 0x1374270822d036d 0x2fc069861690cf))) (q (q (w 0x5c00d869c90f3 0x1862489c6d50022 0x4e230cc3f701b6 0x1f6c14e42b38566) (w 0x7ea4dec0f3133f 0x17442e6821d055e 0x1bc6378828093af 0x284e2d083f914c5)) (q (w 0x49a51ac2b302a9 0xd9c2504a518882 0x1342134a638846 0x2192537c0f7053e) (w 0x1f1a55ac2e50906 0x255437f4ab98906 0x2b4e0c08507157b 0x6140c0835109c1))))) (q (q (q (q (w 0x2b6e21f894c95af 0x2aaa3e8c0e30fa1 0x61637d818502fe 0x109256fc45f0801) (w 0x6044344817902e 0x14bc5474ae18306 0x13e437d86ff0346 0xa42571c4f309f6)) (q (w 0x166c55e4aed8b2a 0x2b4c2d54abd8302 0x29cc2214abd957a 0x16ac2d885850b12) (w 0x2af437d850d0346 0x612539c10d083a 0x25f42d586f30a1a 0x61653986f70b3a))) (q (q (w 0x16ac2ce8a730ded 0x1bea0c2c18509e6 0x299c37b850d157a 0x1bca37dc1850d76) (w 0x10fc38686ff1522 0x16ac2d885990b36 0x1aec53386f70df6 0x23ca0c2c6db030a)) (q (w 0x2b5a37dc54b0b3e 0x264437b86db15c6 0x61438482dd0e1a 0x252412f8a2e830b) (w 0x1c0c0be82d5061e 0x1b8c0c28ab28def 0x1c2616e8ab2830b 0x1c340c286ff0df6)))) (q (q (q (w 0x158c18741858dc6 0xb54381817d0dee 0x1b9a2b1c6e30e12 0x1b8c0c2856315c2) (w 0x158e15d85d2830b 0x612310c06f0c41 0x180c37346f78bea 0x1b8c37b870d15c2)) (q (w 0x143c4274185830a 0x1bfe1d783448def 0x188a384c59f0bd5 0x57c08d462382ea) (w 0xb3417989408e1b 0x1602166ca8305a6 0x21b42a442d387d2 0x13a41e7836290db))) (q (q (w 0x264606182829283 0x60c0c286df02fe 0x29ce3318384945f 0x5fc0c180d10505) (w 0x9fa541c1850dbe 0x1b9e3738abd858a 0x1b7c0bf81830505 0x32c2014ad3830a)) (q (w 0x22ae1a888aa95af 0x154c4b24ae18906 0xfdc09980b095c7 0x1c4355867504ee) (w 0x5f4091830d00e6 0xaec36d81750e06 0x60c56980b304fe 0x1b7c54186f302fe)))))) (q (q (q (q (q (w 0x24c2099c6bb030a 0x4cc373417d849a 0x2acc14f82dd01d2 0x1b7c0bf81830302) (w 0x1602099c6e3030a 0x28bc099417f8b6a 0xeec2bb88828267 0xf5c252418193d2)) (q (w 0x6162fc8a8a8307 0x2b2a13bc16f0615 0x143c45346758b3a 0x1b6e2f9897c8d77) (w 0x19ba36fc03f0689 0xc84256466f8642 0x12b61f98adc8643 0x1bea371c5f715a1))) (q (q (w 0x166409646e78bea 0x6162cf8184825b 0x24d2379c4f512b5 0x13d44f146fb89ea) (w 0xeae1d483aa8e07 0x2a92498c5991559 0x42c310495b8bfe 0x1b1e28286c68c43)) (q (w 0x1a823bcc5150ef1 0x13d44e546a188ea 0x272e2dd8a3692fb 0x2122401c9df1005) (w 0x145429648498bee 0xb362fe82cc8a5b 0x23aa4f4c5fd13f9 0x17f454e49fd82c6)))) (q (q (q (w 0x15862fb8560945f 0x13ae275858509dd 0x32230c27508c1 0x17cc4e5400d87ee) (w 0x272e1cf89f089df 0x1baa4f8c4830f85 0x11b41c246eb8b42 0x3044d14a3788ce)) (q (w 0x65414149a38266 0x2a2e1f388849507 0x166450084351151 0x1ba423d84830ed6) (w 0x3cc3e34a9d8ece 0x2ab62878714954b 0xde2559c3af0ba9 0x23541c14ad187ae))) (q (q (w 0x16b42c38589129a 0x1d8a2d6c43f01c2 0x3cc2d5859b128e 0x1d0c2f7875f153a) (w 0x235636285ff155a 0x1d8c3af8351123d 0x1d0c2d5859b0b3a 0x23543ae85ff155a)) (q (w 0xeb436f48d58d8a 0x256c26584cd123f 0x2a443ae4a9d8a5e 0x166421f87630ed6) (w 0x16ac2d8875f0b36 0x17fc55688d514ce 0x101443c8a3691ab 0x109a51bc133110a))))) (q (q (q (q (w 0x2ab61a883ef01da 0xa6a569c50d03a9 0x137a153c2a5054e 0x222611382251112) (w 0x2b7601f84c7068d 0x12ac577c35109b9 0x2be6079811695e7 0x1c262dd85f70e11)) (q (w 0x17524f7c7ab13dd 0x1a52582c53705b2 0x129a583c1070202 0xfe421b4b0988ca) (w 0x9bc14f4b0b8b42 0x15642f84b0d81ea 0x3844b7828e961f 0x97c31182d50c06))) (q (q (w 0xb5451682950336 0x16a425c462381c2 0x21d22d4c57b097a 0x12407d496f8be6) (w 0x10ba588c29d0536 0x10ba589c05900ba 0x177a58ac04f00a6 0x178258bc5b5090e)) (q (w 0xe7c25147d98fb2 0x4cc3034b19894a 0x2609980088c0f 0x21da305c1330c15) (w 0x4cc30b48778266 0x1836099860c8c2f 0x193a309c1330c25 0x4cc328464f8266)))) (q (q (q (w 0x192e099864a8ca3 0x191a308c1330c21 0x4cc0f446478266 0x1e0e099878283d3) (w 0x20e207ec13301f9 0x4cc4ea48398266 0x276609989d893ab 0x260a4d6c1331359)) (q (w 0x4cc55149838266 0x18ee099863a9547 0x1bc23bec1330ef9 0x4cc43c46f18266) (w 0x21e62ce8a7a8267 0x29ee36b843b0f45 0x29ec21c843f0d99 0x2c6e2cd874e94f7))) (q (q (w 0x2c7630986430371 0x66258fc6130c9d 0x91c41c4b218c6a 0x2c9629783469647) (w 0x74a593c07503a5 0x184c31c4b298362 0x192c32081b69657 0x25be2cc896e836f)) (q (w 0x2cb62cc859b0f6d 0x1afa597c6170709 0x1af436a89e9107e 0x2aca598c2d50bee) (w 0x16f423c4ab3875a 0x26e2599c5cf0baa 0xcc0ea4ae395c6 0x62445f4b3583b6))))))) (q (q (q (q (q (q (w 0x10ba59bc4eb117f 0x12fa59cc61d06ca 0xcc427d840504fa 0x12241a684229677) (w 0xd4c099866e967b 0x182c4114b3f86a2 0x7ac0f982da9047 0x2d0e0c9827e9683)) (q (w 0x168c0df835f09d9 0x100c1ec8876968b 0x2d1e1968333094e 0x2d26240847d0ce1) (w 0x2cba5a5c2270a8d 0x38c20c4b4d865a 0x99c079829c969f 0x2d4e0e084f096a3))) (q (q (w 0x173a5aac25f0e49 0x13325abc51d0a46 0x14741c684cb0dbe 0x134c3d546df8a42) (w 0x2d6e27e84e896b3 0x147c274805d09cd 0x72c3924b5d8a42 0x2d86065811696bf)) (q (w 0x2d5a464c8c909a5 0x1f825b1c2d50bee 0xd441b94b6581a2 0x120c07985b896cf) (w 0x139c0d885a30f42 0x2da6290851f09d6 0x57e034815f0231 0x23a25b5c03d0689)))) (q (q (q (w 0x17325b6c29f0afe 0x2d5a5b7c51d0a46 0x20842654b7185aa 0x71c2664b73899a) (w 0x2dde07a842496eb 0x19924dcc59f1371 0x291a5bcc0d701ba 0x291e009805b00ae)) (q (w 0x174a5bdc0d70271 0xe5c1c6852308f2 0xcc43d54b7d8a3a 0x16602c893e96ff) (w 0x24fe08080d90251 0x1474195833116b1 0xf4052832496b3 0x120c0798870814b))) (q (q (w 0x2e0e15d8b569703 0xd8a5c2c3bd165d 0x5a43b34b5d96ba 0x22f43b34b8796aa) (w 0x167c2f882dd16aa 0x2e265c3851f0a46 0x2e243df88550ea5 0x2d543b38245170e)) (q (w 0x1eac40e84cc9713 0x148428e81f903ea 0x2e36470829a9717 0x265e079899711d1) (w 0x1d9c12282c50609 0x14143924b8f96aa 0x1efc17288469723 0x2e4427487530b3e))))) (q (q (q (q (w 0x147c02e835f0f42 0x11ec5aa87670a42 0x2e225c9c34b1712 0x21cc3df4b95892e) (w 0x2d543b38b9510e7 0x13a40d88b8908f6 0x2e442d1851f0a42 0xe4c5c983630ea6)) (q (w 0x147c5c884ea9727 0x72c3a28872972b 0x147c3a98b950362 0x1c945aa87670a42) (w 0x21ce5c98b8908f6 0xc2413081650d69 0x2d543b3824505ca 0x26aa5c9c7531713))) (q (q (w 0x2cc070879507ce 0xaec28e8523051e 0x3cc30481149357 0xaec18189ab0daa) (w 0x1d9a304cb550ece 0x19925cacb5502de 0x734091810301fe 0x2e5e1c180e10fa2)) (q (w 0x1b545cb89210f29 0x57443987b3172a 0x1d4c12286090616 0x1e842c48b550ece) (w 0x24865c987bf0b42 0x1e84490829912a9 0x2e4c3df87530b42 0x248643987b31716)))) (q (q (q (w 0xc144d581610da9 0x162412289210612 0x2e4c3df85a10f42 0x19ca490cb550ece) (w 0xfbc212858108a2 0x1dfc14f81b50c1a 0x144c0f4864b0956 0x3dc14c863a83d3)) (q (w 0xb7c0c9819503d2 0x144c182827f0502 0x99c52b82450efe 0x2d543b388730f66) (w 0x2d543b382c503d3 0x13340c78abc88a3 0x1cf413384510f56 0x16843d087531242))) (q (q (w 0x148428e8b930f7e 0x1d4a228cb550ece 0x13340c7827f04ce 0x1d9c290851d058a) (w 0xb143b3463b96aa 0x292c3df467396aa 0x148c3a9892185ca 0x19cc18282dd0a3e)) (q (w 0x2d543b38451048a 0x2e5617287529497 0x1d4a5cbcb550ece 0x2e3c5cb867303d2) (w 0x18ec3d58a4b0f42 0x18ee0b4830a83d3 0x292e5aa8767048a 0x182436a8351132d)))))) (q (q (q (q (q (w 0x182643987b31356 0x17c24d5c18f03b1 0xb9418187bf1466 0xc0e28f852305ba) (w 0x1b54091828903b1 0xa740ae80e901e6 0x2d543b382450612 0x292c3a9860904ca)) (q (w 0xa260f4873d0f42 0x2cc0388af90da9 0x73401882950cca 0x296c52e403180c2) (w 0xb94181820d0c8e 0x26ac14484bb05be 0x9d452b8aef0062 0xaec3a9860904ca))) (q (q (w 0x1d9c28987a11496 0x13d4255845116aa 0x1ecc0f4873d1716 0xb74490403190e6) (w 0xc220f4c51f0a46 0x1d9c12281e9170e 0xc4228875316aa 0xb942d087be8063)) (q (w 0x166442741e983d2 0xc0e01887bb0513 0x1d9a228c16f0611 0x1e82304cb551166) (w 0x21cc3d9843d1522 0x213c30486d4909f 0xc0c3df87530f2a 0x1f0a304c0310f76)))) (q (q (q (w 0x2e043a9484f8f92 0x10e421f87a10daa 0x1eec5aa87670c12 0xc0e18187bf0062) (w 0x1eec304c5ff0b61 0x762018c3030062 0x24e2181c0730342 0x3dc4a148b386a2)) (q (w 0x11945b7492186ae 0xc601887249273 0xc1416283830e79 0x3cc14c87950daa) (w 0xd4445984291016 0x168423d87a10ea6 0x148c2f485ed0b12 0x21cc3d982450a3e))) (q (q (w 0xc124a1cb550ece 0x9144a182dd1706 0x73c2798b550ece 0xc42b380310e4a) (w 0x65c31b864a8063 0x159e2878724839f 0x1efa4a1c105085d 0xa32018c0311712)) (q (w 0xc439249ab8b12 0x17455b40318ea6 0x21cc01881f5038a 0x1d4a519c3f30b42) (w 0x1b540b7830903d2 0x1d9c1228a330876 0x72c5ba4a3396aa 0x25543d581c31497))))) (q (q (q (q (w 0x6c4290851d03ea 0x2ade43987b30062 0xc4290851d1495 0x28cc55b87a09497) (w 0x7d45c981c29467 0x21cc51987bf0062 0x1b7c5af80308387 0x2e2c3924a338386)) (q (w 0x5c40b7806a956f 0x182c185837b0c36 0x21dc1f5867307b6 0xd5425e8a37032a) (w 0x9143bf85130662 0xf0c25581c30f2a 0x1d9c27a86f3126a 0x1ecc51987ab16aa))) (q (q (w 0x1ae01881b110e6 0xa54059845f1161 0x70c3ca851d0a46 0x1ac39e8a330f56) (w 0x18ea035c031038e 0x1d9c122806b0576 0x1d9a035c72516aa 0x5a415d8b55115e)) (q (w 0x22f20e1cb550ece 0x186e5aa876702d2 0x186c17285f90f7d 0x1d9c0e189ab0b56) (w 0x72c0e3875316aa 0x70e03587bb0062 0xaec1728a290f7d 0x91428e830b0612)))) (q (q (q (w 0x2d543b3806b0f76 0x10fc21e83fc8bf3 0x17e40ae80590b4e 0x148c0e2801304f2) (w 0x14841cb81f903ea 0xc403587bb10e6 0x25543d540598386 0x6c443987b31496)) (q (w 0x1643a942798062 0xf9c5ac840080b3 0x10f43ca87a11272 0x1eec02c85b1087e) (w 0xc40e381cb00d6 0x70c461873c80b3 0x71c453879516b2 0x1ac3dd80310396))) (q (q (w 0x217a1fec0590daa 0xff423285d30576 0x1cf4065851d0a46 0x2d6402c86d50386) (w 0x72c0e388a70f2a 0xc603587bb0062 0x1c9401882790f41 0x147428f856b0063)) (q (w 0x1ae0658aae80b3 0xa3a0e1c3311031 0x17fc02c41cb81c2 0x9e619888d280b3) (w 0xff643386130c85 0x169e3e1857b15dd 0xc1202cc56700b1 0x15c1b245678576)))))))) (q (q (q (q (q (q (q (w 0x17f43c087248bf3 0x2d5a30dc0310a3a 0x22ac3d0467395d6 0x17a42f685a108f6) (w 0x1ecc28f852305f2 0x186e2fe87530c36 0x147428f8b910ad5 0x19c4c148738062)) (q (w 0x1cf41338672915f 0x3f245ec76716e2 0xa142418703032a 0x58c06184a5022a) (w 0x2d5c33982bb04d6 0x1cf402c87bb0efe 0xf5c2858b710f56 0x15bc30d87bf0ad6))) (q (q (w 0x1c94018851d0a3e 0x186e3d98767117a 0x6aa339c9830c95 0x21cc30d41ab8076) (w 0x1840ed461b8daa 0x22f6075811490e7 0x12e2461c6030ecd 0x177a49ac4bd14ca)) (q (w 0x186a49cc4850a82 0xcc442f461b9186 0x1c0c309485f8196 0xfb424384229187) (w 0x1a0a51bc3511467 0x9ac07e4a4b8c22 0xdec1d184a694cb 0xa425e4aeb87b6)))) (q (q (q (w 0x1c0c04e860d066a 0x1eec3bf81190236 0x1d4a5aac4ab00b2 0x4525acc77f1306) (w 0x18c3068b59016a 0x144c5108b5500ce 0x27842534b598efe 0x1d4a5afc3db065e)) (q (w 0x2dbe251844f103e 0x275443389830229 0x2d54033806306de 0x2dbc33686710c86) (w 0x294c5af8b59094a 0x5bc3bf85130956 0xb145ca830696ab 0x1eac2858b8b0e7a))) (q (q (w 0x2dbe305865496b3 0xde4124806700c6 0x26241a585790402 0x2da40468309060e) (w 0x1d4c1eb83e305ca 0x2d543d985050ada 0xe4c1c6851f16b2 0x1efc018877f0a3a)) (q (w 0x2d625aac16f0bea 0x1efc0b78b5509f6 0x2d5602c87bb0bea 0x5bc25384650b99) (w 0x1c945aa856f07ae 0x147428f85230c36 0x27da30dc6d50062 0x3c430b46d585c2))))) (q (q (q (q (w 0xcbc1b949f781da 0x2d6617280d496ab 0x2df25b4c46d094d 0x1145b64b7185aa) (w 0x129a5b6c0f3008e 0x3cc5664b7588e2 0x2e0e323863e959b 0xf061de83c106e5)) (q (w 0x193a5c1cb830371 0x5525c3c2e705c2 0x1c40454b898272 0xe4c0fa84c10246) (w 0x22340ab8b7b0c36 0x7e417f861b072e 0xd420d408b83ea 0x4ac0388b78911b))) (q (q (w 0x2ada5bdc61b024e 0x13cc02c87bb09f6 0x2e2e0ff827e956f 0x1ad25c7c3dd0d69) (w 0xf0c58c83091646 0x8b4441815d02e6 0x1f242f288590116 0x21c417280e9171a)) (q (w 0x144c18089dd0ea6 0xe4c24d861b0efe 0x1efc241841d072e 0x188c5b8408b8e4a) (w 0x186c392808b0ece 0x126e2ba84de8117 0x182c161819104fd 0x136c0dc863f0c8e)))) (q (q (q (w 0x1f242f28883045a 0x225c17280f501ee 0x1dfc289826710e2 0x1d4c0c8c48313ba) (w 0x22e045873d0f7e 0xc52591c1410e8d 0x2dc601882dd0c06 0x180c3d985050ad5)) (q (w 0x5d45b887c90f86 0x120c018851d0a3e 0x1d9c30d87250f7e 0x2d74273408b8116) (w 0x11940b484a696bb 0x17d42b785cd07ae 0xc428e851f0a46 0x74c28281c496e3))) (q (q (w 0x2dc43b341c583ba 0x22c39e8b630116 0x2dc607b860c96c7 0x147c282859f16b9) (w 0x9225aec5210726 0xc1c32a81ff02e2 0x3d414c860b060a 0x295c45981b5128e)) (q (w 0x9fc0148b5d0f66 0x22c20e877f0502 0x1c945b1875304ce 0x210a32acb63058a) (w 0x1d9c2fb861b0062 0x248232ac08b0caa 0xb745464921836a 0x922546c47b0a3e)))))) (q (q (q (q (q (w 0x5c407b80f516de 0x222c14e822303fe 0xa45468305060e 0x22c3bf828104fe) (w 0x19545b1875304ce 0x2d8c3b382c50ece 0x8a411884de951b 0xbe42fb85ec89bf)) (q (w 0x22c32a847b151a 0x37c094408b8a3e 0x2c44004862c8cab 0x12404e80290013) (w 0x1d1c3ee888b04fe 0x7a40a7462d84ce 0x1d9c3a9808b0f42 0xf5c301856e83d3))) (q (q (w 0x147428f8167094a 0xb541864a8d8062 0xc454686b502f2 0x2a360f4861b05ba) (w 0x2d8e251846f0f29 0x49c21d80d10f29 0x2dbe059861b02ba 0xf7435a81790569)) (q (w 0x2cc30d8b6f094a 0x6c403981d2856b 0x41c080829f0cca 0xad430d803101d2) (w 0x99c3a3827f031e 0x1c9404587a10ea6 0xad6546873d03d2 0x74c23788b11039)))) (q (q (q (w 0x7e40fa80b30242 0x23aa40ec61b0062 0x2dfc1bd4a8d82ba 0x1ad433283dd08c2) (w 0x184039807500e2 0x59c35a46658c36 0x207403e88eb12c6 0x199409180dd16f2)) (q (w 0xc41c681ef16f6 0x186c3118795151a 0x1e8430d8725020a 0x1d4a03ec1e90116) (w 0x22c086877f0c5a 0x186c03e873d056a 0x3840b48b6280fb 0x117c4bd40dd8c36))) (q (q (w 0xd1c47f87950662 0x186c28e838d0a46 0x6843d5808b0f42 0xaec06e8af1052a) (w 0x37639e872500fa 0x1d9c06e82c500f9 0x7a615d8b7c81bb 0x1f415d860316ad)) (q (w 0xcc4409407d81ba 0x2bf42bf889a81bb 0x5e45c784a683df 0x2c2215ac61b02ba) (w 0x12f2291c17107ba 0x2214458857b04fa 0x10240208b4684fb 0x1dfc28980b316f2))))) (q (q (q (q (w 0x130435a45138c36 0x186c253851307ba 0x11bc3b381690e4a 0x144c0f7873c8a27) (w 0x1540aa45138ece 0x1f423d8b7b103a 0x35c09c8b790e4a 0x5d41cb81f90c36)) (q (w 0x48a02ac5130c36 0x144c02a82b50cca 0x15623787250c36 0xffc13381e90501) (w 0x1d4c02a873d01a2 0x7a61c9836480ab 0x1c452387f505fd 0x10c43f185a303d2))) (q (q (w 0x1e541f9843b085e 0x7e40fa872500aa 0x22c3d0861b072e 0x1e84082807d08f6) (w 0x183202ac61b0116 0x63c414407d81a6 0x13ec36f87aa8117 0x1eec1ff805509e6)) (q (w 0x6443df41e980b2 0x1d4c55b873d16ba 0x15427c87b30e4a 0x64602c87bb0f42) (w 0x6c409180e90b71 0x20a424181db0166 0x1efc0c7817900ea 0x15b45ae84cd07c6)))) (q (q (q (w 0x188c39e84fb0f56 0x147c3d081910ece 0x148428e8393071a 0x1c943a9861b0062) (w 0x7a43ca84f90f66 0x15427980590f76 0x27ac0e4893e8063 0x13ec3d584cb099a)) (q (w 0xc45a2843b0eea 0x1e5427c87b30e4a 0x186c02a84f303d2 0x147429080590f76) (w 0xc12018c51f0726 0x185a02ac309027e 0xd5c213405981ee 0x10020c8c9f70c2e))) (q (q (w 0x16020f4c33713c2 0x272c25341f5889e 0xad617c870883f3 0x178217fc4d70b01) (w 0xdac08b430585ca 0x3cc3894117884e 0xe361f38405022e 0x45e1f381170809)) (q (w 0xe321c9c39d094d 0xb14142438d818a 0x9c63098270872f 0x135e16181930509) (w 0x144e199834d165d 0x14763608b310db1 0x33c2358473165d 0x147e196838488e7))))))) (q (q (q (q (q (q (w 0xcb42898b3f02fd 0x148605f83e70662 0x100230dc07f00bd 0xd4c289451f8a3e) (w 0x158c1404513865a 0x28607a80a08ac7 0x167c257854b16b5 0x19962c584ca8c5b)) (q (w 0x132a35ac0bd08e5 0x3d44c346df89fa 0x5140a083068e13 0x1b7e25786de828b) (w 0x1c9639b87390fda 0x7ea179c03105e5 0xc43f941fb8062 0x1d4e01888488e7b))) (q (q (w 0x9623b3c0311289 0xc44b242598062 0x1dfe018887a8eeb 0x423cac0311151) (w 0xc44bc40118062 0x5e01880168f43 0x1baa00dc0310035 0xc450b46eb8062)) (q (w 0x1ece0188a068f57 0x28ba3ddc0311439 0xc42b047bf8062 0x90e01882428ac3) (w 0xb3212dc03104b5 0xc44f442cd8062 0x204e01889608fe7 0x1aaa40ec03113ad)))) (q (q (q (w 0xc459b46ab8062 0x21ee01888be9093 0x1ce2018c03115c5 0xad63968741056a) (w 0x185c0b483930709 0x208a1c9c02b0006 0x1c02454c003013a 0x62437e870f0c5a)) (q (w 0x251600886ac917f 0x1e824b0c2e30c9d 0x1ad420247a1945a 0x4400d869892c7) (w 0x6c00b869a92cb 0xe3435f49798022 0x261e05987e0871b 0x4cc4ebc26714dd))) (q (q (w 0x68c2858a868267 0x281e06286d893d3 0x285e06280d10d81 0x251600d80171289) (w 0xc4418b825505e5 0x28be0688710943b 0x291e0c581870521 0x142c0cf853309a5)) (q (w 0x2a1e068874094df 0x6400780150d31 0x2b8e068872c956f 0x1f8406880c50a39) (w 0x1d4c13986aa965f 0xb545168295051e 0x287416786aa8ea7 0x17dc37081751086))))) (q (q (q (q (w 0x1fce3f9883e9663 0x2cde008801b0cf9 0xbcc59fc6ab0629 0x17dc50e82d7059e) (w 0x28b42fb87f2943b 0x213451747f385aa 0x1b740ba84030166 0x1d4a517c5f707ce)) (q (w 0x2d945984b47930e 0x28be5978a2f168e 0x9d408181a10d29 0x261c1478a51052a) (w 0x169420e83ff05aa 0x1f8454381750e52 0x1e524c3cb2f145e 0xbf45614a2f947a))) (q (q (w 0xa3c561c77f150f 0x16ec5008a2f0b12 0x1dac37489df165f 0x2b8e3f080b315c6) (w 0x2b8a5a3c2fd03f5 0x5624c3c98708f6 0x2260818089146a 0x219a099c3e70265)) (q (w 0x14044204a35938e 0x210626c81b88a03 0x2b8e15e82c30c9d 0x2d5e285852f09a5) (w 0x109a597c5f5165d 0xe4c1a9c0f706a6 0x12043898b5b817a 0x1f841f3840108fa)))) (q (q (q (w 0x27a43a64b5d930e 0x2a2c5ae8b5b0656 0x11f43f080b30802 0x27a64c383e70902) (w 0x25fa5adc4ab0979 0xa443bf858905fa 0x167c17e8b0e96bb 0x2d8e0f7872a961f)) (q (w 0xcdc1c28133116d 0x27a420184010006 0x4ce23e848107ce 0x4cc5b2c1ef0e6d) (w 0x4ce4c389e916c6 0xe4c39280f71295 0x7bc19583e7017a 0x11f45b181330966))) (q (q (w 0x27a420184010902 0x17b2099c3e7130e 0x2b0c40343938a7e 0x11bc09949878bea) (w 0x14060d185008267 0x27a6127825703f5 0x287208bc0f3022d 0x21042c04ac382ea)) (q (w 0x2d8e25588669083 0x22a228ec51d0d89 0x18fc5b148a981a6 0x29460ae8a5096c7) (w 0xffc3f080b30946 0x1f1c07485a5083a 0x298c2004b6f88de 0x4ce099846f07ce)))))) (q (q (q (q (q (w 0x298e24884991349 0x1dfc4f485530add 0x17342e783a905a2 0x17a5bcc5bb0a6a) (w 0x22a202fc1bb010e 0x1b0a043c4230096 0x1ddc21148a9818a 0x17e038805e96f7)) (q (w 0xf9c1a6851312c5 0xb0c5a1446b88d6 0x2cde00b8b3692c7 0x49a4b2c01712c9) (w 0x11043e380e9151a 0x169420e83ff0906 0x8a40dc438d871a 0x2a3658687090883))) (q (q (w 0xe3609980b30719 0x185c07a894b1519 0xe14321871306a6 0xd4e38b84870cda) (w 0x12c38980f508d5 0xccc1a987c70846 0xe3420284030746 0x4cc1f38717167a)) (q (w 0x27dc1dd838486a7 0x324252898f1632 0xe3618e8483021e 0x1cf41d1c603061d) (w 0xa54139819b0d56 0x1b0436282d5051e 0xd4c059838d0d7a 0x4cc44184830f8e)))) (q (q (q (w 0xd4e1f388e707ce 0xa7c2ed82eb1081 0x185c28f4841853a 0xb54516451f8d6a) (w 0x263e43d84e88d6b 0x2f606780bd0a3d 0x2b9418b82550e79 0x147e241813284ab)) (q (w 0x2a360dd807103a5 0xd4e28f8b6f06a5 0x1cdc3f6850b0ad5 0xce4235840095cb) (w 0x6e431f864d0c16 0xa8426d822d009a 0xce61f384270fb2 0xccc202802306ed))) (q (q (w 0x2d361998b4c961b 0x2dbe0dc86450d25 0x2e341e184db045a 0x108c02582e50bca) (w 0x2df609987c707ce 0x2dfe1a9851f0e26 0x2e3e05c80c90c2d 0x81c5c8c1ff0615)) (q (w 0xc6e18d8b4c9727 0xc24484870671 0xce609982e50e12 0x2d5a1cfc39f06e5) (w 0x101419588b90346 0x10125cac3e70166 0x1c241f38b4d017a 0x3dc1a9813305ca))))) (q (q (q (q (w 0x33c41140bd8672 0x274211804b063a 0x147c08683e70f8e 0xd9c52884a4819f) (w 0x10741ff80cf080a 0x3a41f384230b4a 0x2dfc5ca851f0f8e 0x100404e8472819f)) (q (w 0xc743e3804b080a 0x4cc1f38b3d0846 0x9c4337817e8673 0xccc198851313ee) (w 0xd44361833901da 0x108c025831d13ba 0xd4c28f87c707ce 0x147c5be80cf0266))) (q (q (w 0x5fe39580cf86a6 0x2df424384890179 0xd4c067872f02fe 0x245c1bd40bd8266) (w 0x5fe0c38b56819f 0x29c4285852f0cc9 0x147c04387c684e3 0x11bc1f3840315ae)) (q (w 0x81c0cc4087817a 0xce61418281063b 0x16043378b3b1685 0x176c17486470ef2) (w 0xa7431f86450452 0x10841a88841053e 0x1224001826707ce 0x2d341cf838486a7)))) (q (q (q (w 0x109c58680f50c2e 0xc1f389d706a6 0x122424380bd010e 0x275c23543538266) (w 0x3d4405800307ce 0xd4c04380bd0f8e 0x121c2448b4c86a7 0xc4eb84010266)) (q (w 0xf9c1a98403017e 0x202a1cfc0bd010e 0x1004201839f0a42 0xf9c4eb826706a6) (w 0x21c05e81330006 0x2f612d8312810f 0x1ec419885010f51 0x1c8c28c851715de))) (q (q (w 0x84a099c32b010e 0x27d420287a90166 0x146c2c082650266 0x1cec1f387230a32) (w 0x99c3a84133810e 0x14641f3851b0b02 0x13b2043c0870266 0x1b5a099c5071282)) (q (w 0xe342114213818a 0x29e2132c3e70f8e 0x141c44e43538886 0x67e0cf88de871b) (w 0x13a21cfc0690d6d 0x5c4462446b8a9e 0x12262aa856e88e7 0x1c1a280c46f1515)))))))))) (q (q (q (w 0x11bc44245138922 0x14bc28584cc8a3f 0x176e0d189530a43 0x176a323c8df03f5) (w 0x1eb423783e7122a 0x191a2edc0870a02 0x8d43bf8689129e 0xa52323c1d903ba)) (q (w 0x3fc34c466f96ba 0x1c2603886948d13 0x19ba3bcc6ff0999 0x23b43d7466f948e) (w 0x166c3d383510b32 0x90e2ff82428f8f 0x176c28087c71595 0x254c2e384cc8f8f))) (q (q (w 0x214c323480b852a 0xca429d46478346 0x1184323807300e2 0xffc3e3850d0346) (w 0x143c304453b8bb6 0x1f1e2cd89ae8c13 0x1822420c0f31571 0x10741ff889d8886)) (w 0x29dc53b0bb6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,35738154827793),(3,17114636508),(4,1744450652739608897723787269685252),(6,1026939476591943827),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(23,62871669684270893737582734),(24,9408947469215828779170),(42,35738289045525),(44,123615875086332472095555588),(47,7305698876042773708935),(53,454910297111961625),(60,81917978796085),(62,119989023840511190087385094),(65,8191210148874247389329),(67,66527433515093),(68,67103426701361150625464455),(69,90713400713236),(71,6493974569610130817159),(80,26297162090371741957390355),(82,7342691439533838475398),(84,972894631594926228),(86,8449581680390569140357),(87,1648386740299874343),(94,77378373754336014845100192),(103,48362678163893037057048644),(106,35738289143833),(110,468429892288667684),(126,25994340335139282386731012),(139,391859900516605972),(150,17114800344),(153,616568497025439369822693802118),(162,51131653275669),(167,4362584124),(173,1153058410315030681),(175,1677901841),(189,1062977070777794597),(190,7674633757517434462344),(191,125907236102307),(192,572004986868326432),(193,14026522656),(194,17114800359),(200,1012666085185398941849200246788),(203,1315079681447600132),(204,1315106069726666756),(207,1044961022799356073),(213,810742502202318997),(214,1049447026616762533),(215,1026919682631049348),(219,32038674285319895036256262),(220,1324114368627269638),(224,95668787273862),(225,55531176370196),(226,6494037633200664150150),(229,959370086871089305),(231,32038674276312695781498884),(244,3837377684775725842509),(246,9445795942808658911401),(247,5704785973),(250,441403896880578610),(252,3837377681477190918176),(253,102266259734690),(265,1116976278525354005),(266,140749636509869),(277,30239925592079),(279,1153027620096778400),(288,990910129817165977),(289,1121502422235365521),(296,77378189246340885367267396),(298,77378373745318368619266201),(300,1153027620096721041),(301,106115355779234),(306,38387305905894302154956821),(312,1153047413453783209),(315,35738154827801),(316,6778691609),(318,31435797966661147397955637),(324,17114800360),(339,33539064520742),(340,441397847553171511),(345,119859586490514),(346,8191165085936045785140),(347,1108009767241474203),(358,1148524019999588512),(361,549493036716564530),(377,1148524020670759074),(379,9076798002144061571207),(383,4501505510174120886311),(385,8560104494653659881605),(386,572024230267854903),(396,80273342496835),(397,32039855016569794759639046),(398,1315106070867517444),(400,216060880781411),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(412,10773348928149528936452),(413,454914145603756037),(414,11953940565911115702276),(418,116561924366468),(419,125358017388676),(420,125358554259588),(425,9187586551877662679192),(428,12027736550504854511622),(432,126458200178887),(433,117661570228358),(434,126457663250566),(447,16712122599),(449,959366238378950809),(450,15053020595190753755202),(452,923326993851793540),(454,140754200354985),(455,932334193106534532),(457,1153061707239112815),(458,986377388634980484),(459,35737684967444),(460,119860593524899),(463,1116971880478351369),(465,106115624304816),(469,1153040266158547149),(475,130303671771268),(480,57180980633668),(510,2109625644049131934423140899274756),(515,17593863929873),(535,999917878962077846),(538,17114775727),(544,1324114369768120326),(552,35738289045529),(558,972885831676248197),(559,137454792704093),(560,1031423831812808851),(565,9076843046387410395302),(569,6174547985),(580,9445795929614452129967),(589,554003234286264358),(598,1121518367436087446),(600,544996034964373574),(608,761192459732680849),(619,454899300049461268),(623,468430992672546863),(629,1071984270166769830),(631,140204444328124),(640,6778708053),(649,9408956492908831801464),(654,684616416888258584),(655,6778691666),(656,125909249368228),(657,14831591441),(659,200118431940684),(660,200118431940652),(661,200118431744044),(662,32946918338680239438708780),(668,77380034150470326601253037),(669,815244448266641493),(675,1648378493358686254),(676,1648386740299874350),(683,8191327264457945694343),(686,1144045712428351662),(688,1148553157863260322),(689,9224435007316671479828),(691,103908211408944),(700,69822679752751),(723,495453140528382039),(724,13429698115552707969092),(726,77380439983340797851664537),(732,423386197419933718),(737,981901280825409620),(738,9076816018191838306482),(758,1153061708313116862),(759,1153058409375523029),(764,126457663250575),(771,1751936540138848260),(772,16711876777),(773,1769950938648330244),(774,1787965337157812228),(775,414377898519330836),(776,1751958533056086060),(777,1823994134176776196),(778,3318039),(779,1842008532686258180),(780,959366236768223379),(781,7305658333200229924999),(782,69823657410009289765077124),(784,1040449722765156487),(785,959372835650085017),(786,140752857825467),(787,3186967),(789,3252503),(790,140203236565158),(791,140753327587507),(793,3350811),(795,3252517),(797,4362567728),(798,3186983),(800,3252519),(802,3350823),(803,1044961019779424392),(804,14352044320389790793794),(805,1783483730447679532),(806,14499618272979467206722),(807,1819512527466643500),(808,1842030525603495980),(810,7969952790685863182469),(812,3350833),(813,14794766178158820032578),(817,3350847),(818,1130533264413204676),(822,14942340130748496445506),(823,9445881505702208635028),(824,14610298737421724516418),(825,2150098843603716468584700197396484),(826,16711868585),(827,80273342496875),(828,311992929939422362203222278210),(830,92368775725188),(831,1026900988382969956),(832,954843394345042004),(836,689133765109252150),(839,864771401797632064),(841,1837529677708247086),(842,1143994578694602878),(843,963850593599782998),(844,80273342496822),(845,1035908187637710950),(846,684627416702812184),(848,140752186966229),(853,869296994543542434),(854,810728206269186100),(858,12953493667),(861,136903627808937),(867,127005338443912),(868,9445804952206936891567),(874,69826370871355),(877,140204444410069),(879,129757876101316),(881,140203102052525),(883,17114652862),(885,1148539965200048290),(886,54429382639636),(888,2150098844208105591415719610859524),(889,544992186539229222),(891,140204444663977),(893,544996034964398118),(895,130306356584580),(897,544992186538844167),(899,1117012568181407864),(900,76773025234156882953797758),(902,13745237663752),(908,77379702055028306273009833),(914,882804489857040436),(920,1153058959466922157),(926,106115691282594),(930,9408911461862038323398),(931,32989040254996),(937,1148524019999645844),(941,99516809379987),(947,1153027620096721056),(951,35737685065760),(953,959359089875525766),(954,106115557081250),(955,1035926876180766772),(956,70126147164364328347664516),(957,9445881513402213130416),(958,2576128490155799620174094440783916),(959,103915996954786),(960,9445881513402145570985),(961,14647138180723541983236),(963,1116972980930379896),(965,1144039658134085701),(970,77380661402821424854696098),(976,77379665039931973060329632),(981,9445858967912862564514),(985,9408947485158948569250),(989,1026940575633998021),(991,1148553157863186594),(993,56631157776466),(994,382835107532316694),(995,136904701575337),(996,69825297276990),(997,382838957366747161),(998,30225580658762184805892100),(999,391843406298685460),(1000,959366238378991749),(1001,1153061708313116883),(1002,1144039658134380649),(1003,17593863946257),(1004,572017629976780822),(1005,51682885394454),(1006,34088551882774),(1007,140754603049180),(1008,50583374045204),(1009,9408839395470833500310),(1010,140202162692249),(1011,84122774044758),(1012,35737819324441),(1013,45634095063065),(1014,130304208306228),(1015,130306355789908),(1016,140754066178268),(1017,140200686035113),(1018,972883632652992648),(1019,495453140528439366),(1020,65288635776189726359814196),(1021,140202498072764),(1022,8117540287063797440665),(1023,141303955308608),(1024,1153042462161223780),(1025,990897479594311744),(1026,8523368657784919343254),(1027,17114562748),(1028,140202498072757),(1029,9482671414906488914068),(1030,8191327264457945718919),(1031,65288635762665729982890036),(1032,106115690905654),(1033,1148544911525945506),(1034,127558718603460),(1035,572017632124526614),(1036,47834460618772),(1037,140754603049148),(1038,9445858986605231325346),(1039,572024229194113079),(1040,887308094182588581),(1041,19949268380100378662846468),(1042,135802303979668),(1043,584377824689863841435209760933),(1044,30240126828564),(1045,382823562257530892),(1046,96113661366432238636785710),(1047,136905774579798),(1048,689132662241542196),(1049,9150274193224595308596),(1050,140752858087612),(1051,9371635122109512581172),(1052,262470492037476332793191841836),(1053,1148549309572554914),(1054,117110606307475),(1055,1153027620231151785),(1056,572004987136565273),(1057,1153061705292841113),(1058,990910679707459732),(1059,572008835561603134),(1060,71939646596761015184359593),(1061,468429891147554852),(1062,9445602259984048193684),(1063,572013783833829438),(1064,71335183677961894706446504),(1065,127554691555464),(1066,571992890495336480),(1067,140204444467390),(1068,8523571262),(1069,999920078253867162),(1070,140754602811582),(1071,454910295635566617),(1072,9445804950007913652393),(1073,1153027620230996128),(1074,572008835561537558),(1075,88859885128367218314625030),(1076,571992890495352870),(1077,45633759518740),(1078,311994441502525245713119985710),(1079,274854729019115366590001463342),(1080,572008834085085206),(1081,1044931881915957257),(1082,1153061708850118878),(1083,262468981064678267941168398340),(1084,16711876823),(1085,1040433780048076967),(1086,9482585828371627016340),(1087,91812912316438),(1088,32989040255012),(1089,69824827506758),(1090,55531511914578),(1091,5704908832),(1092,3837386668333064380454),(1093,34088551882790),(1094,8117540287059636330629),(1095,81919790981188),(1096,3984965149814021595204),(1097,468429892288643142),(1098,71335183677961888196108370),(1099,571992890495377446),(1100,1108009767845642418),(1101,5704925237),(1102,1121513969187889304),(1103,9445881521099734106327),(1104,1026926273861558336),(1105,1153061706366836926),(1106,122609909424262),(1107,136904768676053),(1108,83568588406805),(1109,463922444504588313),(1110,572004986129932313),(1111,14647012062339038109705),(1112,55531511914516),(1113,468430992404308006),(1114,14026506272),(1115,1026919676791791668),(1116,125350030385206),(1117,4686022469615054348320),(1118,247715573369307155),(1119,89618654216292),(1120,382836208453320729),(1121,1002768005627685544232784904196),(1122,6174277649),(1123,1044961022798503973),(1124,71335183677927803335647252),(1125,6174670873),(1126,75318694191124),(1127,5704810516),(1128,55531511914521),(1129,5704810521),(1130,136902084042816),(1131,382835108740366361),(1132,16712122600),(1133,136905708339393),(1134,92368640614409),(1136,69825297104947),(1137,17593863929861),(1138,46734747738180),(1139,5704925204),(1140,391858252256043033),(1141,6308929568),(1142,69824827531334),(1143,869299194305052817),(1144,81915763957782),(1145,1153061708850118846),(1146,30240126844950),(1147,141303955652672),(1148,391851654179504153),(1149,8560320698775009263749),(1150,238708374114467845),(1151,968391031027835033),(1152,117661570228391),(1153,105007723020320),(1154,139652339400799),(1155,6308986945),(1156,1121531562716471449),(1157,5839167508),(1158,5839167541),(1159,7674606730971398152334),(1160,1121527164669919408),(1161,981897982155882520),(1164,571992890495377430),(1165,1144002826306830352),(1166,9445854497302006898841),(1167,121510263562405),(1168,468430991934283783),(1169,972895731307806868),(1170,486445941139071012),(1171,1153052362061488304),(1172,4058752127208035762198),(1173,6308495377),(1174,77380476876837741833658546),(1175,9445854487955084116149),(1176,9408965514402811355326),(1177,8449599696438547857613),(1178,88255422209552704338296836),(1179,1026924081684324520),(1180,69827176489039),(1181,8560081976655523029127),(1182,9076798003793396162695),(1183,7969961830870668173448),(1185,999917878962077849),(1186,981897982156111924),(1187,56631157776406),(1188,140754267447484),(1189,56630687973398),(1190,7969952822025031950489),(1191,124807187701924),(1192,108308875313160),(1193,124806717800596),(1194,56631627538470),(1195,9408911461862038323366),(1196,1040457422433992870),(1197,16711983324),(1198,125352446599222),(1199,468430991934390280),(1200,122105418783589787358388268),(1201,454899300049502253),(1202,119860593524790),(1203,9076870068535266418886),(1204,7969952822021810364549),(1205,77380661402821425928437922),(1206,1130533264211607716),(1207,140204444598494),(1208,1026937271394050132),(1209,1026919679208005684),(1210,131400163344446),(1211,571992890830938160),(1212,1035947774888738918),(1213,56826191711672146827321412),(1214,544994935452770340),(1215,1153061708849987774),(1216,9445845480204194455720),(1217,14647012062339038109700),(1218,17593863831557),(1219,1148539965535592610),(1220,34088551653395),(1221,6107603012),(1222,8523571232),(1223,609138438975003871658716266665),(1224,29140413874201),(1225,1153061707239317694),(1226,77078171589914098054824056),(1227,391851654649405465),(1228,140752253845691),(1229,17114521793),(1230,125358017388709),(1231,423386197889835030),(1232,1153058959466799292),(1233,1823994134646661126),(1234,981897982156210240),(1235,1144034165945630846),(1236,1148553159809441982),(1237,135802303979684),(1238,38085074315869460290191404),(1240,972895730905170070),(1241,69827176046639),(1242,972883632652992660),(1243,69825296998447),(1244,1148548762366910654),(1245,4021795574921199894572),(1246,423386197889835033),(1247,200118431744049),(1248,140204243271902),(1249,140202632470718),(1250,30239858483222),(1251,468430992672219143),(1252,31435871794158843363450912),(1253,468429892288651341),(1254,468430992672809039),(1255,486445941273698372),(1256,14610298737421925843010),(1257,17247502390),(1258,2150158270771006118223683948429316),(1260,4021732513529488326700),(1261,8523702366),(1262,69825297129531),(1263,17248010304),(1264,3837377684776262672452),(1265,468430992873545735),(1266,990910129817288852),(1267,103908211408928),(1268,102266461036706),(1269,108312969494662),(1270,57179168186376),(1271,1026940575633997924),(1272,69825901289554),(1273,1783486482179801134),(1274,58830852235332),(1275,15089828501747556081668),(1276,698225990771489792647470661644),(1277,140754602655917),(1278,6308929561),(1279,127008023109777),(1280,17114243245),(1281,981902380337037398),(1282,9076798001594171441302),(1283,1143997876692230165),(1284,468429891281420293),(1285,1153027620231151761),(1286,8412688192243149996164),(1287,140754200232105),(1288,6174662688),(1289,1148538315999994054),(1290,9076770979996205965462),(1291,98966247743509),(1292,108308875231240),(1293,65289853518002668291276808),(1294,1148524019194282144),(1295,14942434715137905098818),(1296,14610393321811133169730),(1297,1121517267924459668),(1298,127558718603428),(1299,1004420928095387712),(1300,140204444582076),(1301,14831829024),(1302,12617949347),(1303,77380661420849020724936866),(1304,9076798001593969074199),(1305,69825095983174),(1306,88859885128367218314625047),(1307,69825901322327),(1308,968389929234120836),(1309,140754602860749),(1310,1153061709118619823),(1311,66801010733996155004666020),(1312,57179168251921),(1313,57179906801696),(1314,17593863946247),(1315,12148039828),(1316,571992890830938144),(1317,1643872141999194156),(1318,1787985130246430726),(1319,130307430326404),(1321,468430992672677920),(1322,468430991464718404),(1323,463906499438460975),(1324,463901001544548359),(1325,468430992672694351),(1326,1765480330611507246),(1327,7674638256168252850309),(1328,9408902454111483855017),(1329,1148540514217754688),(1330,212945636025596127444004290564),(1331,140754200223897),(1332,6308438033),(1333,88859811269309688327757847),(1334,6308929601),(1335,125907236135081),(1336,140754267447516),(1337,11769500150070453567554),(1338,468429892288561160),(1339,1067410293070250052),(1340,136905708208321),(1341,977398225181523992),(1342,136905774923902),(1343,74357424381469331744276614),(1344,118757524643975),(1345,454892702778163205),(1346,126455112474729),(1347,140754602934447),(1348,1044961022799421613),(1349,55531511930965),(1350,6494042136800291659911),(1351,1062977070912282788),(1352,69825901289557),(1353,140754200477925),(1354,56631157776469),(1355,9076770979996407218326),(1356,91816133959767),(1357,16712122597),(1358,1121523865933856980),(1359,136903627808961),(1360,4021795574921199894565),(1361,2150168177918503742550628370685956),(1362,423386199433338905),(1363,10810269458237556883522),(1364,47832447000596),(1365,468429893161099300),(1366,56630687506451),(1367,55531042127892),(1368,50583642497056),(1369,140751247286460),(1370,572004985794387990),(1371,1335350),(1373,9224480049372071608498),(1374,35737685082148),(1375,990910679573217413),(1376,1677901844),(1377,1148524019194282137),(1378,9887819656862531428356),(1379,9076798002144061571225),(1380,6308945987),(1381,16712122537),(1382,391843407708028953),(1383,35735805804564),(1384,114905944997896),(1385,9187509969790390550692),(1386,391859900516663321),(1388,77681453863054251918565524),(1389,9187437930889862357145),(1390,128106796458149),(1391,9224434989726633181252),(1392,572013783363805209),(1393,14905446628856040955950),(1394,77380033916260054219915316),(1395,69824827531329),(1396,5704802357),(1397,57179772289032),(1398,116010624778388),(1399,495453140528414807),(1400,1031427680908943508),(1401,495453140528439383),(1402,1153061709118496990),(1403,8523538499),(1404,391843405828882440),(1405,35737685082132),(1406,46733606690866),(1407,46733606707253),(1408,140754267250781),(1409,75323526398020),(1410,140752253788333),(1411,9371914347487110922366),(1412,14831714336),(1413,9408839397120100843670),(1415,1148555359436914863),(1416,84023517582450822507331602),(1417,999917878961823879),(1418,999917878961578119),(1419,69826371084375),(1420,6308864032),(1421,136905774383158),(1422,30830043577577798159613956),(1423,262463237744553761983627837444),(1424,1747451633954234372),(1425,418867754385711137),(1426,130305819713668),(1427,6494015113553259995281),(1428,792726454156722215),(1429,1319590975911280644),(1430,136905774579814),(1431,1148539962918191252),(1432,9408708771287342981172),(1433,1153051261207675068),(1434,1044931881915957381),(1435,119860593524904),(1436,549710667369995814319500083332),(1438,69824827506767),(1439,77378373754334914192621728),(1440,105565801316527),(1441,454896551270432813),(1442,8560329705974398263431),(1443,1148522920823586978),(1444,14610298740171107565634),(1445,1648378493358686257),(1447,8117526774614708363397),(1448,391847256133115929),(1449,609138438938087850119192182918),(1450,468429891953074246),(1451,125907236102308),(1452,571992890830938137),(1453,468430992873914404),(1455,468429893161033760),(1456,382835107062530056),(1457,118478567708927282362368006),(1458,1026919677798555713),(1459,468430991934488644),(1460,46734613520416),(1461,116561924366485),(1462,391843405828792327),(1463,4095636594409553059846),(1464,119989097627488584571437060),(1465,71335183677961894102401192),(1466,5369339936),(1467,423386199232012307),(1468,9445881496356359839906),(1469,8486312973522206081076),(1472,572004985794387993),(1473,32040297616812779986280454),(1474,2150170653798360943369593620054020),(1475,14905541226988472623148),(1476,67103426606785558249357454),(1477,270245118056210477),(1478,572008833883758630),(1479,15089819494548301324294),(1480,292766964148117536),(1481,35737148104736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721609,get4 s2721609 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721609 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c266803d0dfd 0x16142c482910bb7 0x9cc0cd81fa8dff 0x24c246fc28f052a) (w 0x2b2a48ac47b05f2 0x2a5439c89178b36 0x14ec043873f0906 0x1bde2cc86f69263)) (q (w 0x21c39f89310e82 0x156c2f8453b8a76 0x17c60d283448ab7 0x14340d186ff0b55) (w 0x1cc03883289263 0x118428586470a42 0x12bc29049418346 0x144e24c8512935f))) (q (q (w 0x176a4ebc45508f1 0x1cf2528caf1129e 0x173c5168ab98a6e 0x97c2c182d5061e) (w 0x1cf256bcacb11aa 0x2c362e783110a7a 0xe1259dc53f09d5 0x19044334b4d93ee)) (q (w 0x1a26081868890cf 0x2d7608180ff0d29 0x1012433c57510cd 0x243429d44b5896a) (w 0x2dfe28685aa96fb 0x2e560c3818903a9 0xc42099c59b0265 0x26b25cbc2dd02ba)))) (q (q (q (w 0x230414f8229040e 0x2c7a5cccb510f96 0xd2c59d4b9b836a 0x2e760b8892a9677) (w 0x25825cfc3cb0e0d 0xbf4479496185be 0x2cfa5d0c59f0ab2 0x95416b82cf0e7a)) (q (w 0x21c3aa425582ea 0x206a59fc53b15fe 0x94142453d8a7a 0x2e961ee83789747) (w 0x3fe07f81030d1d 0x40e248849912c9 0x2e9e37e82550ec1 0x9525d4c1870a41))) (q (q (w 0x32c4854bab8e02 0xaec5cb8b509217 0x1b8c1794b978f9e 0x11542af85e68dc7) (w 0x206c27787fb08f2 0x25fa277c5ab0b76 0x2eb62dd85e907a6 0x1c425d7c175062d)) (q (w 0x26043884bb185aa 0x24bc08f8b0c9303 0x9461988250925f 0x18ba586c7110e3e) (w 0x131614a828f098a 0x13145d9c9f10e71 0x16ac1f38b0d09fe 0x94426287ae961b))))) (q (q (q (q (w 0x2ec42d58b0d0e82 0x944412871084a3 0x85439e42519762 0x1e863d08710898b) (w 0x7ec2df82731259 0x1d0210aca2d042a 0x1e8427f82151766 0xf9c1888317046e)) (q (w 0x29e408f8bb10b56 0x1c44516892e823f 0x2ec408f85831302 0x24345be82510d7e) (w 0xffc2cc84ee823f 0x17a42ac8b7a842b 0x1b843ba82f3122a 0x166410a82d705aa))) (q (q (w 0x24341f3811f0b76 0x2df447b8b7d0e2a 0x10741ff8352823f 0x1c4a10ac11f021a) (w 0x47e08f8b7d1082 0x47c5be8a7d0429 0x1dfc29e8794823f 0x1c5210ac97f05fa)) (q (w 0xbca08fcb7d023e 0x13cc46d42518a6e 0x24343964353823e 0xd4e1a988d509df) (w 0x1b4438082550e41 0x6ba29ec6010b36 0x2ae4187479585ae 0x13dc29e47a18b9e)))) (q (q (q (w 0x1c7a29ec353023e 0x110a46dc4f3153a 0x18042d8841d07fe 0x2e9c5d4825491ef) (w 0x13cc1ff88db11ee 0x18041a98585023e 0x314557453d8a7a 0x2b5a46dc53d07ce)) (q (w 0x2e5c14048f78c02 0x1d3248ac0cb04ce 0x16141ff8915153a 0x14f446d84f30c02) (w 0x252229ec11f06a6 0x160c38f871105aa 0x23dc39b49158c02 0x13cc1ff8915153a))) (q (q (w 0x236c29e8585023e 0x13cc54e453d86a6 0x1d8c27b811e91b7 0x23de1a9853d0b36) (w 0x1d8246ac8d50e59 0x161429e88f711b6 0x47e08f83ff06a6 0xd4e37382511035)) (q (w 0x20841a282d71565 0x13f426584cd007e 0xc5a29ec4af0a5e 0x1c2c262c311098a) (w 0x2df4393482185aa 0x15aa46dc11f010e 0x204c2a586e704a2 0x204e0ba882084a3)))))) (q (q (q (q (q (w 0x6a4410cab30689 0x1cfc301881291ef 0x204e08f86d7121a 0x76a48ac2d70e79) (w 0x26e2355c8530d56 0x2e5412a48538ab2 0x15662ac84e8925b 0x23da497c1a3135d)) (q (w 0x14f426684cb05aa 0x2a1438f84af0a5e 0x2084265453d89e6 0x12bc290852f034a) (w 0x208412a86ce9043 0x13cc1ff825f172a 0xea41e583e291ef 0xc5c2b9856b02f2))) (q (q (w 0x1e9c12f852f106a 0x14f427988f70da2 0xd8a1f1c3ff09f6 0x14bc1e386cf1276) (w 0x153c2b8856b1092 0x21ec12f8b950eea 0x10741b1c2cf05ae 0x21245d586d09093)) (q (w 0xffc27d853d07c6 0x180c40988db09e6 0x11942c5889487c7 0x212629788351292) (w 0xf8c40984f9010d 0xb5c179885287c7 0x1cf405e48138eea 0x167c371897e817b)))) (q (q (q (w 0x230418e87ca8dc7 0x45e06581168f97 0x214e13380f31731 0x1ec43d486e30f79) (w 0x1b8c42982b48dc7 0xf8a15ac3e308f6 0x1b8e08f87551082 0x214e2b5854f0ee9)) (q (w 0x1fb412f88219042 0x13cc37089730e72 0x1d3c2978820912b 0xffc410c25f0e9a) (w 0x5fa46dc08709e6 0x61c0c686fd0ef2 0x13e446d417f801e 0x13ec279853d02fe))) (q (q (w 0x225408b83ff010e 0x21c27d84f90a7a 0x45e1f183ff0dc6 0xf8c08b884113a5) (w 0x5fe312825a822f 0x1d323bcc1a314a1 0x1de4117815d15aa 0x13ec16a83ff0a7a)) (q (w 0x1b8c301808709e6 0x1cfa08bc3e3022e 0x1fcc393422f9216 0xf8c08f87c1045e) (w 0xad4552422f822e 0x277c27d84f9117e 0xf8c08b822f010e 0xad42798820856b))))) (q (q (q (q (w 0x13ec29e84f9117e 0x8bc043811713be 0x1fcc3d742b587fe 0x14f415a82d50ef2) (w 0x21c27d84f313be 0x45e1ff8117045e 0x167c0fd887b0ab1 0xad629a8572845f)) (q (w 0x13ba1f1c4f90ec5 0x24bc3b144ef822e 0x21c27d84f90ec2 0x1c54277811f0ed2) (w 0x14dc0fd4117822e 0x13be17d81fa823f 0x14f629b82110ad5 0x8ee11d82350ad5))) (q (q (w 0x160c2c288511291 0x156628485ff0a5e 0x83e5b9820f0999 0x2d1a371c1b11675) (w 0x13f4547477985f6 0x21062488b369043 0x22562e6858b16e5 0x20e246dc49112f1)) (q (w 0xabc16d48f784d2 0x243648687109217 0x24fa4c0c48d1615 0x6345d4493f8876) (w 0xc7e18f8876935f 0x2762375c4970dd5 0xc4114877840a 0x28613780a09047)))) (q (q (q (w 0x9424dcc5f516f1 0x28b446f42518bfa 0x226009808891bf 0x22224ecc5091539) (w 0x13dc57948898366 0x2861f780a094a3 0xdfa044c3910111 0x13fc144437f8b36)) (q (w 0x29f639481c30e3e 0x276654d858513b1 0x2a3e24c84911225 0xbf454ec2fb0f55) (w 0x852552c5bb0dfa 0x70c38f87c308f6 0x16642f987210dba 0x24341f38a7d0e52))) (q (q (w 0xdfc548872094fb 0x2ae659581969567 0x47a53ecab314f9 0x47e2e885d50b7e) (w 0x1d0256ac1a30a41 0x2b5e1f382891136 0x2b5c579c4f316f9 0x5ac2034ad794fa)) (q (w 0x10141b488ec82d7 0x1ce21b4cb7d07ce 0x2b9c08b48ed86fe 0x29f41b48ad69617) (w 0x13dc5968aca86d3 0x4842214ad796fa 0x24c437f880b0b5e 0x1eba090c6470346))))))) (q (q (q (q (q (q (w 0x245c3d3464795ae 0x191c0e18a910dff 0xa241ff841d0242 0xda653e836915e6) (w 0x1484232858b0ba5 0xaec0c787e10a5e 0x1eb413382810506 0x243439f81c306d2)) (q (w 0x174a0e1c3690eaa 0x1996232832b0cca 0xda408b8ae70f81 0x2e8454e86e68fc3) (w 0x1eb2405c5f50b76 0x1ed42c284f715aa 0x16ec4058513145e 0x1c2c4dc8a010bea))) (q (q (w 0x1f843938117167e 0x206a0e1c3690386 0x147c38f43699342 0x2acc39447e187ce) (w 0xb4449b49178e4e 0x206c10c82949263 0x2686523877f03f6 0x8562f985990429)) (q (w 0x24c649884351341 0x1c8410a847b1529 0x1b742d5893109fe 0x70c05985990be6) (w 0x156a10ac917121a 0x1c9a27fc49905fa 0x31435f4215842a 0x243606887388ab7)))) (q (q (q (w 0x1cda48bc0d10385 0x14ec4ec88ed09ee 0x14ee10a83ff122e 0x4841f3851f0dfd) (w 0x85429d83ff083a 0x48432383e713e2 0x14ec14483ff083a 0x48610a8af3042a)) (q (w 0x84a29dc77f11bd 0x11bc54587ad1282 0x8540e189170e7e 0x199420141218242) (w 0x21c27983e71032 0x13ec38f41c38242 0x2e3437185e4842b 0x2b7a323c4831106))) (q (q (w 0xe9c1a246658a5e 0x206446382848dff 0x21c27980d1058a 0x23b61728646918f) (w 0x13cc107877b0e51 0x12bc2978121010e 0x83e39485f50fc2 0x8ec538858308d5)) (q (w 0x2124200877f08ca 0x14bc25784cb0656 0x1dee2fa87288477 0x13cc1f3820f0476) (w 0x1f8409080870dba 0x83e0908087150a 0x13cc08b88ed0e25 0x83c1f38121010e))))) (q (q (q (q (w 0x8ee1728712841f 0x484043820f1509 0x12bc4138820841f 0x209e3ea80868fc3) (w 0x12444f48539045d 0x152c57a82fb0e8a 0x8be2dd85f50dce 0x167c117818909d1)) (q (w 0x21c27988270a96 0x1e0229cc20f0242 0xbec4f481fb0a6e 0x209c2fa86e7086a) (w 0x6342c2820f0242 0x13d43db45398a72 0x13e43d347458f5e 0x21c29c85010f4f))) (q (q (w 0x23b439545398242 0x45c2808b649093 0x208e02588228a03 0x48425788c7022d) (w 0x231c4248740918f 0x26bc08b83e7045e 0x13cc280820f095e 0x1e02424c121010e)) (q (w 0x20842fa862d038e 0x22d42b941c78a5e 0x2d5a316c30b048a 0xaec1958285031e) (w 0x83c1f381c3080a 0x13e439c41c38a5e 0x231e27c890c8f03 0x70a486c4f90e9d)))) (q (q (q (w 0x14040908087118e 0x21c42487811092 0x1b9440541218242 0x46c1b588828387) (w 0x14061f3816f1032 0x281a29ccb0b0a71 0x19943bf8819086a 0x2d5c19589410b0a)) (q (w 0xf9c0d185210b16 0x83c29c89af0242 0x7ea08bc11715ce 0x1c02090c77f1332) (w 0x1e9a107c6fd09ea 0x152c4ab43e789f6 0x14860c4818d0e1e 0x1bf229cc4fb0d9d))) (q (q (w 0x44194466589f6 0x17423d3c0170036 0x17fc39348198b16 0x231e08b871a9093) (w 0x1bc2135c26b0505 0x135e26b8285032a 0x245e23a8477166d 0x1f7a498c8130ff5)) (q (w 0x2a8a398c5bb0e62 0x19c1ec836f1466 0x2666129831292af 0x12924d0c2c50ec1) (w 0x11dc48949b98302 0x8640d749f188ea 0x1c1a10cc1d5166a 0x7ea503c47508ee)))))) (q (q (q (q (q (w 0x18041c64237846e 0x12bc0d288fa871b 0x162c0c6881c834b 0x28ce57184d691f7) (w 0x29f615f82c70c9d 0x121c1f685b508a5 0xb04164864e88a7 0x2a0c19a884a890f)) (q (w 0xe9c1a345b5832a 0x2a2e23b81029097 0x20442cf89311352 0x2c644ab48118eae) (w 0xc24189a9894a 0x2a460b7811b0ea2 0x28f457a8a8b11f5 0x167c2fa822f0dce))) (q (q (w 0x1d0c54887570b76 0x141408b87490dca 0x1b94408422f8e26 0x58c4d4811a9023) (w 0x1d2411788110906 0x8be08b80030ea2 0x1b0a134c2690501 0x4f4050422f845e)) (q (w 0x8a40318067163a 0xa7c57c81150e8e 0x3cc001826716a2 0x4f61f78b1c8143) (w 0x205a408caa9045d 0x1b8e45685b90dc6 0x16e421282eb0279 0x4f60798003137a)))) (q (q (q (w 0xa161618b910509 0x1b8e24180f30dc5 0x1f24476c50511d9 0x1b124d4c2e50906) (w 0x1b041178747058a 0x67c4c74a8b9022 0x177c52784c30a7e 0x16cc2df8abf0826)) (q (w 0x175440c85830b1a 0x1414430419f8ba2 0x128448983d70a9a 0x67c232847508ee) (w 0x45c365841d088a 0x2a2c35f819f8906 0x204436087470576 0x2eb44f8422f845e))) (q (q (w 0x167c261c2f91262 0x1b2c35e822f0db2 0x8be4088a8b022e 0x191e24187c90c8d) (w 0x3dc14f804d0851 0x2a2c301822e9033 0x24645358896845f 0x2a2c1c686be90c3)) (q (w 0x30c117c811045e 0x5c00d83229023 0x24c61a1833f0732 0x1eec00d83270831) (w 0x1eee1cc80170022 0x205c3c183c313e5 0xe741bb47838852 0x109411887c8931f))))) (q (q (q (q (w 0x1caa3c1c783102e 0x13445648179022 0x120c07985b9027a 0x1c4428286e2809b) (w 0x275209ec8171022 0x12644b743bb8776 0x205e23b89448b73 0x28f440e84910932)) (q (w 0x1b842fa86e715ea 0x1ccc4f8c59f0b76 0x204409e8741022e 0x204623a8816827b) (w 0x24240bc2b105b5 0x109201ac039006a 0x1904430403987da 0x2d0c32548618c96))) (q (q (w 0x1542bc81b893e7 0xb94001860b0c7e 0xfbc5bb4055912e 0x12944c689d0947b) (w 0xba44f949d19632 0x191c15d836305d6 0x1b4c20e8505033e 0x1b1435f860304ce)) (q (w 0x135406680550c1a 0x120c40c8a3d0006 0x1b6411786c304ce 0x220a0cfc13d0d82) (w 0x1f242f281b11676 0x8be172848310d2 0x1b64283838d0d8a 0x1b0435f86c304ce)))) (q (q (q (w 0x130a0cfc19f027a 0x45c36586bd0bee 0xb740a7438d8b3e 0xe3436286e7058a) (w 0xe360cf813d0d82 0x158a048c07f0121 0x130e2f188e10b66 0x1a4a2b1c613090d)) (q (w 0xa402a46518ca2 0x156133874704fe 0x17542df85370179 0x33430940bd8ba2) (w 0x191a349c4870176 0x8e43ba49f385ca 0x16c211cc315062e 0x33454145ad8b5a))) (q (q (w 0x11d41fa841294d7 0xd4e40983529507 0x3cc409c0c31581 0x244c23a87fa9517) (w 0x1af42a985510eea 0x2a4454785ec9523 0x2a3e51d82f91516 0x12443fd883b0bd9)) (q (w 0x217451d8b37122e 0x2a4612a883b85f2 0x217454886a10731 0x2a3e51d8a8f05f2) (w 0x1cc42e8813705b5 0x26942c3847508c6 0x28ec531885d0bd6 0xf5c5b341378b76)))))))) (q (q (q (q (q (q (q (w 0x8442b7832b1523 0x13cc3a380b3082e 0x206c3e9853d0576 0x7ec4d285370aa2) (w 0x4dc40e82fb08ea 0x1ba43b18a63150e 0x28ec2dd827b151e 0x1dd40818a868fa7)) (q (w 0x1fec23a8964951f 0xbe442e8a3b151e 0x1f4c3a187d30dca 0x63445284f08fa7) (w 0x298a278c0150312 0x2bd427883531476 0x10742cf854b0b76 0x13f43f043538fa6))) (q (q (w 0x2245a947d38a5e 0x160c2c583c9078e 0xbd429b85cf0ade 0x15340ba83130e7a) (w 0x58c56687568113 0x1f8638782550db2 0x244a452c6dd1075 0x2a1c2488a959516)) (q (w 0xbe442e8775151e 0x11d454a8964951f 0x28ec12a8a8f0ff6 0x2e524b2c2f910ba) (w 0x12443ef85ed0abe 0x97c4b2839908ea 0xbe451d885d114a 0x7ec2488a868abf)))) (q (q (q (w 0xb5c16786e1128a 0x259617c885d05aa 0x25141cc87f31075 0x21744b287fb08ea) (w 0xa323fdc2f91476 0x28fc26849658336 0x1cf42c78964947f 0xb5412f883f0f42)) (q (w 0x1d0438787290f43 0xbec42e49658ff6 0x2a3e3d589a505f7 0x21360ba80e11099) (w 0xc253cc43f14f1 0x165a018c2d705e6 0x62c0c6839907ea 0xbcc29b8a28952b))) (q (q (w 0x1d0a179c5990062 0x2a2c35f4a29858a 0x2b5e5bf87109567 0x20722dcc5510b71) (w 0x96a17ec5bb05fa 0x1b7439e4adf8dba 0xb5c1678adf062a 0x173c2b2831695bf)) (q (w 0x16c42c1817515be 0x25222b2c43f14f2 0x1e542e74a798b16 0x86610c81d5166a) (w 0x14bc4ad840b0995 0x2b7e21f86088f2b 0x24c2571c0c3159d 0x2b9e53882710b7a))))) (q (q (q (q (w 0x244a579c15b0d7d 0x16645794af988ea 0x16b621f85ac95e7 0x2bce2d68af30db1) (w 0x22ac36e847b145d 0x2bcc50085990b76 0x22ac0c287209157 0x10620c2c7290e26)) (q (w 0x12220d5c4d10356 0xb3e167877504b6 0x2a1a455c0070e51 0x1dd408f4a2f8932) (w 0x2bce1f687c2823f 0xe4a40bc81708c5 0x3cc4cb892905ba 0x2c2e2c384188727))) (q (q (w 0x15ba586c43f0b61 0x3cc08c4b2b8aba 0x2cd65828120965b 0x97c56585830431) (w 0x11ec21442198a1e 0x2cfe13081da9677 0xe4e0798b3b0725 0x193a59dc2530ee9)) (q (w 0x1c525a1c61305d2 0x2c2c4794b47914a 0x172c25c82fd0656 0x242c45148f38a4a) (w 0x23cc3ef8569122e 0xaec29e87470166 0x13ba29ec6dd04f6 0x245c277c85d145e)))) (q (q (q (w 0x14f440d85d10a6e 0x12ac36e8a510a7e 0x1c7c26a8a850b76 0x13542d28511114a) (w 0x229624889ee8a7b 0x210229ec53d0e25 0x16ec3908af50932 0x2bca29ec53d1476)) (q (w 0x1524345864d08fa 0x6cc0b48a5316be 0xc391895514a2 0x2a1c54e48418956) (w 0x13d44204af38bda 0x126446d48418bae 0x1eac17d897891b7 0x236c4c38a8708ea))) (q (q (w 0x28ec2dd87010e72 0x13c440589f085f7 0xbec2cf8af50a96 0x16ec20e884109e3) (w 0x11d424889869083 0x1cdc552885d13de 0x210651d88410dfa 0x236e2dd810315e5)) (q (w 0x236c4bcc53f14a1 0x28ec39586e511b7 0x13c45a3853d1082 0x1d3429e85bb083a) (w 0x13c629e8b471082 0x251c3e182990f91 0x1ca4482853d9166 0x2a9627a8841883a)))))) (q (q (q (q (q (w 0x12841ed83d90709 0x274409d814108a6 0x9fc01486170c1a 0x206451e80030e8e) (w 0x98c351414184ce 0x245c251808902ce 0x50415d80bd08ca 0x24140ba87230dba)) (q (w 0x67c20e87290e2a 0x1c4c552872104f6 0x194205ec71f09e2 0x179444183c3045a) (w 0xb9444b89dd0f92 0x258c394848313b6 0x6da229c267154a 0x150c4f1857f12c6))) (q (q (w 0x255452889470f86 0x120c4ee89db09ea 0x151c41641b78e52 0x20e432f868b12c6) (w 0x26dc1ec865b0c9a 0x129458c898d060e 0x276c0b482c50ede 0x1ca457b848313ba)) (q (w 0x2f42788453036e 0x30408a40bd8e3e 0x3cc0268163036f 0x1c5442686bf15c2) (w 0x1b42026c6dd0e22 0x134394445382c6 0x13638984f1017a 0x2932328c3dd0d51)))) (q (q (q (w 0x2e344e887c3045a 0x5a407b87c90bca 0x1ca4482887105ca 0x2dd232fc41d0e46) (w 0x15ec441484d87b6 0x7fc25f84bb06ce 0x20e453e830b10ee 0x19b458281210442)) (q (w 0x129425183d908ca 0x27740b4898d109a 0x1b743918729120a 0x1c4427d841d0e2e) (w 0x1c7c27880bd009a 0x1b7441d8728809b 0x157c3b140bd8e2a 0x261a090c5bb15ea))) (q (q (w 0x28ec40486e914c6 0x298c5438a8e89e3 0x28ec2dd84f108ea 0x13c613d87fb0dd2) (w 0x23ca3fdc1630d79 0x201c59a87df0aa6 0x21745178a9c9013 0x22944c3483b8b76)) (q (w 0xb3a452c6fd1076 0xcac49884f31522 0x1f4c0d588950e42 0x16342de82d705aa) (w 0x14bc53888350b16 0x210439041ab8dba 0xb3c2b9808909e6 0x1a8c13183df0e26))))) (q (q (q (q (w 0x128c0b181670d7e 0x120c0d58465122e 0x1b7438a80bd0bae 0xba044c04d0a5e) (w 0x2dca017c0950436 0x20d42c582d705aa 0x1c4a04ac52f14e2 0x10744008905103e)) (q (w 0x29c400384b30b66 0x5a4481885c817b 0x2f415d8729122e 0x6ac40d87288357) (w 0x120c48341ab8a5e 0x22405e84650356 0x59c34f404d809a 0x2f651686e08113))) (q (q (w 0x1340d5c6030e29 0x1363bd804c8437 0x2e1c0c9892512c5 0x1dbc183822510ee) (w 0x1c5c32f42cf858a 0x86c02687130bae 0x255c4c28aa2809b 0x263458c84a50302)) (q (w 0x46c01081468303 0x28f402c421b8182 0x1f6c40c40599592 0x28f4564861700b2) (w 0x185e4ed87bc80b3 0x26e2213c3ef084d 0x8c42a3465f8906 0x15dc3e485478bbe)))) (q (q (q (w 0x1a4633686910ef7 0xd442bd8a350851 0x11a425147d38f86 0x145c43647db88fa) (w 0x6cc2bd83ed15de 0x1eda400c8b30f86 0x47a420c6030abe 0x148444ac5710a9e)) (q (w 0x23ce12f86030a0a 0x200447988410e71 0x2c641eb83d908ca 0x210602684a50946) (w 0x1d40b3855f0d71 0xaec3a380b30246 0x97c301815d062e 0x267c0748965009a))) (q (q (w 0x21040ae831505ba 0x97c30186230006 0x119444a4841809a 0x180c25284a307ae) (w 0x23ce0ae8314912b 0x191c5ca82dd112a 0x210429e8bab0a0a 0x2106026825f0c06)) (q (w 0x1f842afc6030abd 0x259244ac603009a 0x180c12a49038c06 0x50e0a18b22920f) (w 0x16d2492c6e104a9 0x14144964957819a 0x274432087d31756 0x276c12f86030006))))))) (q (q (q (q (q (q (w 0x274014882292cb 0x2194140827f0846 0xaec16e88e10f92 0x25940ae8317062a) (w 0x180c420810d112a 0x180c492804d04be 0x1dd2411c04d0c46 0x1b9412a423d847a)) (q (w 0x1d94124876e90cb 0xe1432b81e303ce 0x2c6451e80590c1a 0x206425283dd07b2) (w 0x79e251846904ce 0x3344ab89a10e8d 0x208c00181e783ce 0x27c42908b348caf))) (q (q (w 0x238617d85051742 0x249603a817302f9 0x1d0438786b9166a 0xf74400865711c2) (w 0x2c64001804d07b2 0x128c23284a507ae 0x1d0441b853a8caf 0x1d40b9817d03ce)) (q (w 0x13408b83dd0d72 0x12941eb88230006 0x195e32b85f50e1e 0x17440b4890b026d) (w 0x25962dd827b0e62 0x48651d8a630241 0xf6c1ec880102d2 0xc4b284650942)))) (q (q (q (w 0x1daa4b2c8230cae 0x17d44b2499f82d2 0x259632b8823133e 0x20024d0c4f10e59) (w 0x5a44d0480187b2 0x259432b8823133e 0x25942fa899e92cb 0x130232bc6571046)) (q (w 0x1cb435480ff01c2 0x17941168a7c92cb 0x25941728307171a 0xe143368059003e) (w 0x1341ee898d03ce 0x26e44ed88230006 0x79e32b84a51632 0x28f44ab85630281))) (q (q (w 0xbac133881913b6 0x1d843b185050c8e 0x21822b1c53d009a 0xb9416185e5045a) (w 0x276c4ee8055112e 0x1a461f6869080ab 0x14f440c80550ac5 0x28f4411800304ce)) (q (w 0xc0c4b240558cae 0x1d8c0b3887b0a0a 0x14ec29e81eb03e6 0x134374872d01c2) (w 0x1f0c59e8b6e8607 0x17943e480f7045a 0xc0c1728871171a 0x79c32b882300aa))))) (q (q (q (q (w 0x190c30a80f880ab 0x1f4c4a3804907de 0x1d0a07bc8b30f86 0x29ca07cc0551046) (w 0xb6c15182ef0ea2 0xc2dd87310ba2 0x1dbc18382250eae 0x2c6413d87db058a)) (q (w 0x128c23284a507b2 0x79e07c80551046 0x79c151c5f50ead 0x79e07c816900aa) (w 0x38452388091149 0x23843e1872b0af6 0xa8c23287571476 0x3e40f381690946))) (q (q (w 0x1d3207cc055009a 0x276c4c6866d059e 0x79e58c89b913ba 0xfb432089390ce1) (w 0x276c3e187d30aee 0xc0b481e68547 0x20c426041e78e86 0x109407482cf8d4e)) (q (w 0x2634326868b0ef6 0x2c644dc89db0006 0x129458c83dd0546 0x7c3c142db8006) (w 0xc16780e90d12 0x1d0c16d817101ee 0x13408b80f903ce 0x15602a8823021a)))) (q (q (q (w 0x121a07bc60303d9 0x50406684c305d6 0x16407b88030e5a 0x1c30b866d070a) (w 0xc285852f1282 0xf641eb8b190966 0x128c2348465094a 0x5c602a804d01f3)) (q (w 0x79e16280cd0e8d 0x243c0be80850ab9 0x26a42b6817300ea 0x79c352874104c2) (w 0x1c30b838500b2 0xc285852f1282 0xf74232846902e2 0x128c58c83d707b2))) (q (q (w 0x5c602a804d094a 0x179458b82c90ef9 0x15b44ef853f0282 0xf5c1ed83d90ae6) (w 0x1cb413081430942 0x250442087650d52 0xc026850b0a5e 0x5c40b3816900aa)) (q (w 0x9244168b8a8283 0x1dbc18382251696 0x1f4c4e9872b058a 0x198c32286590d16) (w 0x1c30b83850c9a 0x119423480f70e32 0x2c641eb83d907ba 0x142c00184a50946)))))) (q (q (q (q (q (w 0x1d0a0b8c9410a5e 0x5c40b4817d920e 0x50402a804d135e 0x188c370890680ab) (w 0x5c631187608283 0x61c0c48b270039 0x7b600c800f002a 0xb3e4a081410e59)) (q (w 0xf5c1e58b0915cd 0x180c12f80f70ad6 0x4da16dc52f0a16 0xbbe37485f505fa) (w 0x21b207ac0f516e1 0x294425581b316be 0x4862fa812112aa 0xc0e02a84831129))) (q (q (w 0x11f424080030241 0x154241876b0eca 0x1d02090c3030ec2 0x2cba181c6231662) (w 0x1ba4396876b01c2 0x11ec02681210606 0x205a090c0550906 0x21744bf87bb0b0e)) (q (w 0xc1c3a382dd0166 0x28ec40387310576 0x9ec18085bb0bea 0x19b44b0830687df) (w 0x258c261c84d058a 0x11ec1f787bd0f5e 0x99c23e84810906 0xfbe00180550242)))) (q (q (q (w 0x158e28b8a510f61 0x17d457a885d13de 0x7fc41c87bd0b76 0x9fc16e82e305be) (w 0xf6c3b782c5060e 0x119423a8477094e 0x120c23d800307de 0x48402a847d0902)) (q (w 0x38429d43ef84ce 0x294445287368c2b 0xb742f6853f05f6 0x2bd440382bb060e) (w 0x188e2fa8a3b0b76 0x2554326822d14b9 0x1cda2b1c56314a2 0xbec2b186fd0c2a))) (q (q (w 0x119425383db150e 0x16ec2fa8af50c46 0x1d435c46158006 0x25843db82470d8e) (w 0x1524185830714a2 0x1934336868b14fa 0x1c3c29d8221109a 0x1ef43a088370f5e)) (q (w 0xc02681170c2a 0x11f4240848308f6 0x4861f7812100aa 0x29ba1f7c84d0ac5) (w 0x206c1a9890b0816 0x200c4ef876b026e 0x9ec2598483009a 0xaec31641378a5e))))) (q (q (q (q (w 0x17d430ac94908ca 0x188e29785bb000e 0x1dbc1628b8b0985 0x4dc31187bd04ce) (w 0xc026850b05b6 0x15423e84810906 0x188c3a044c38242 0xb3e2858941059e)) (q (w 0xc8c1b080ff00bd 0x21f458784ff0686 0xa44337853b0b12 0x68c07084610b76) (w 0x17e39686e90ed6 0x13409084c3059d 0x219207fc0550906 0x1d5c3a181218bee))) (q (q (w 0xb3e02a8483009a 0x2bd43a683ef0e9d 0x11ec00185bb0bea 0x15423e84810906) (w 0x154241875701fe 0x142c311436181fe 0x142c311874287df 0x13407f83610242)) (q (w 0x48424187568243 0x158a07fc05501fe 0x1d8a090c35116aa 0x5a43b0436182d2) (w 0x2bd42af83610242 0x120c23d80030bea 0x3fc24f847d0902 0x109a090c5bb00aa)))) (q (q (q (w 0xcbc5a4860d01ea 0xd444908373066a 0x1d8c3808ac281eb 0x38407a853b161e) (w 0x1d8439686e90eca 0x16ec24f847b0006 0x3fc09084830606 0x3fc0b4804d00aa)) (q (w 0x1542af813681eb 0x48607f816901ea 0x484181816900bd 0x11ec026841d01ea) (w 0x17e02a80ff0906 0x1343b589df04a9 0x154241805f0e1e 0x5a416780ff02d2))) (q (q (w 0x157c177405581fe 0x175c4ef835280bf 0x1542d2841d088a 0x12941b7842881eb) (w 0x1d943a9873a81ff 0x21345a480fe8243 0x8c05a80ff8c1a 0x2cc5b68121026f)) (q (w 0x3cc00181150232 0x13407a851d02c6 0x2c7a07ac5d700aa 0xb8c16f81ff1242) (w 0x9fc36986d10176 0xb145668747060e 0xc0b4876f03ce 0xc400412184ce))))))))) (q (q (q (q (q (q (q (q (w 0x4820f3cb19094a 0x15407a827b071a 0x79c40586d08243 0x15436086bd0bae) (w 0x20ec57c41e78242 0x1af42fa8a3b130e 0x15436081e708f6 0x25f43d441e78242)) (q (w 0x202c1f7819705f6 0x78c39d86390bea 0x4dc4d185150e0a 0xc08c8023009a) (w 0x3cc567811916da 0x5a407a812103ce 0x29ac36740f581ea 0x26341c2805905b6))) (q (q (w 0x26e43698003009a 0x3d436c84831632 0x1e8202cc26700aa 0x16436081218c06) (w 0x15435e86c5009a 0x78e35e812080b3 0x129458c83ed0775 0x79e30b8429084a)) (q (w 0x79c24187bd026d 0x45408c8b6d0046 0x3d4001805901e6 0x67c29e86d080b3) (w 0x3d436c848304f6 0x78c360419f80aa 0x154362804d033e 0x1dac4ef87e0833f)))) (q (q (q (w 0x1640b1819e83c7 0x136c47686d080b3 0x2e343e485e50846 0x13436c848305ca) (w 0x67e02a805901ea 0x4643de8b6d026d 0x5bc0798acf1702 0xc07a8059033e)) (q (w 0x3d658c82a280b3 0x67e02c80550d85 0x79e2bd841f09b9 0x1cac251846500bd) (w 0xa8c3ab405f80b2 0x13415181e2859f 0x17c58c8ac900b2 0x1cbc02c80f483c7))) (q (q (w 0x17e02f81e30e82 0xe3407ac0590e9d 0x1f0a02fc05f00aa 0x17e0cf805f0fd6) (w 0x4542148047026d 0x1caa09bcac90232 0xe3407a805900be 0x1bb451a405f80aa)) (q (w 0x46c21089f7004a 0x190406180f5822a 0x11f42408b49070a 0x3d632280f483c7) (w 0x3d406380b70321 0x16423881e281eb 0x13820c8c19f00be 0x15ec20f81e7015e))))) (q (q (q (q (w 0x19341c2868b01ea 0x1640c884a707b6 0x17c23e84810906 0x1643a88003033e) (w 0xa0202fc0590e56 0x17c3a740f591ee 0x15602c8055071a 0x2d3202fc7f30e85)) (q (w 0x25f425c8a53005a 0x17d43ed88a50956 0x28ec1f787df0a4a 0x16402a805f0bea) (w 0x2c6409b819f009a 0x1d440cf84a308ca 0x164167413780b2 0x1d5a09bc1371632))) (q (q (w 0x236c3a6405f80be 0x17c2fa8a3b07de 0x1b9402680550906 0x120c3ab813700b2) (w 0x17e0018059026e 0x1643a781c300a9 0x1d440c0413780be 0x67c02c81370eae)) (q (w 0x1540e18756826f 0x4dc241805f0e9e 0x67c0b1800300b2 0x1b4202cc4f900ab) (w 0x180c496405f871a 0x154279813784be 0x60602c804d00be 0x71c0c8c4fb0ec1)))) (q (q (q (w 0x1d820cfc055009a 0x15402684fb01f2 0x1d0c0cf876b0906 0x16402f81810ec6) (w 0x1ce406180a081f3 0x43409e80590e9e 0x185400340a181f2 0xf9a07cc5bb0a5e)) (q (w 0x28402a84f30c46 0x9140c18570827b 0x2bd416e847b0612 0x17d409e854b0dce) (w 0x16ec050805509e6 0x99c11787d4827b 0xf9c4ae805509e6 0x606050813d00aa))) (q (q (w 0xb94252836d108d 0x60e3a787b70906 0x108a0cfc2671579 0x129458c836d0d22) (w 0x1d443ab84830cbe 0x60c410818f033e 0xc02a81810a5e 0x60602c813d0142)) (q (w 0x1cac3a089f30e71 0x28402a84f30302 0x13c2050c059027a 0x5c4367413d8bea) (w 0x1b1416a894e82e3 0x5c44a081a315aa 0x154026817189f6 0x1c0409041818142)))))) (q (q (q (q (q (w 0x13cc371419f8ec6 0x240c3b541c380aa 0x9ec026819f0386 0x1b9409087428387) (w 0x13409e81810386 0xbea09ec0590142 0x148440541818bea 0x15427985d70302)) (q (w 0x27cc3ea41c384f6 0x60c497805509e6 0x28402a804d0386 0x25720c1c13d00b2) (w 0x1340c186c31282 0x6020c1c0a100aa 0x2ad43db418184f6 0x26f20c0c0f30302))) (q (q (w 0x1b9c57a82dd08f6 0x1eba0e1c5bb0bea 0x70c37184fb125e 0x154279804d0302) (w 0x13ec497874c8303 0x4f40c181810e9e 0x28402a804d00b2 0x17c3018baa8143)) (q (w 0x4f602c804d0ec6 0x4f408684f908a5 0x1640cf413d80aa 0x166050804d027a) (w 0x15427981370099 0x1641c680550322 0x180c1b18316826f 0x4fc13f413d84be)))) (q (q (q (w 0x4f439682671052 0x12cc2978821031e 0x574279841d026e 0x13402a80a102e2) (w 0x1b940be413780b2 0x1340b8838d026e 0x2840b1805900aa 0x132a026c0a102d2)) (q (w 0x24c400880170652 0x1a841d583cb0036 0x97c30180f70ad6 0x13e43db40558a5e) (w 0x28627c86d080b3 0x1b643a080c3072d 0x4f65d1811a826f 0x29f209fc9f70cd1))) (q (q (w 0x20dc36c41719346 0x60635a86e082fb 0x28220c1c0d90e11 0xd5c214419f80ce) (w 0x2ab41fe41c381e2 0xa6427141c786a2 0x177449441e39252 0x79e0798997128e)) (q (w 0x13a2117c25d11dd 0x184a14cc4e71202 0x174a151c9a311c6 0x7cc59a42cf875e) (w 0x1ad437442db83ee 0xbee2e3885085df 0xc0e0d4834309a1 0x13439385650e29))))) (q (q (q (q (w 0xd5e026872686a7 0x21240268b0d0e4d 0x17fc1a94361809a 0x2cda1a9c3610a22) (w 0x1a842ff8a3b0b72 0xd8428885ff087e 0xd8e172884e86c3 0x107439089050e52)) (q (w 0x2acc389836106a6 0xbcc2b043538e22 0xd4e1a9871285e7 0xd8639385ad0d7d) (w 0x1c4a1b6c353009a 0xd5c1a88185115a 0x134424835306da 0x20942e4841486a7))) (q (q (w 0x38421f85af0b0e 0xd4e1a9872086db 0x1341b086e30e25 0x140c2cd891d071a) (w 0x6141ab85ff06a6 0x17fc281891d071a 0x6161a983570b36 0x16544a680a91339)) (q (w 0x38421f8295051e 0x16540d6838286a7 0xb642e487fd0836 0x6b621f80e106a6) (w 0xdb211dc23b0e51 0x5cc09341ad835a 0xd4e241836285b3 0x4b21abc33113e9)))) (q (q (q (w 0x15344b34361887a 0x146428b84b086df 0xff643584028777 0x13a4273805d0381) (w 0xcc427b89ce80bb 0x1d74026875e8383 0x46451883788837 0x19c1338a64883f)) (q (w 0x45408d82810086 0x165a212c0c30843 0x1752213c18b031a 0x1cd2229c53705ae) (w 0x1c6a238c733022e 0x12c608b849f809a 0x130e02681170d01 0x6400780150df2))) (q (q (w 0x13c6258871c89cf 0x1c7227fc331139d 0xb240cc4503822e 0x1456281871a8a23) (w 0x146650181170b85 0x14761e3801706c9 0xc7a2afc0d10e8d 0x10242018043004e)) (q (w 0x13822b0c1150236 0x1c0c08c8045008e 0x16564e283088acb 0x4641368045163d) (w 0x165414e82a1036e 0xc9c21645959312 0x45c3a445c3864a 0x21c3af45c78e96))))))) (q (q (q (q (q (q (w 0x237a2eac41b0b93 0x97c0e945f785aa 0x124c24689448c2b 0x1cd402684708c5b) (w 0x191612f8b948c83 0x21e232bc50f0cf9 0xd4c37c4659887a 0x1c2c3478ab70cb2)) (q (w 0x197e00c800f002a 0x45c2f9815b0d01 0x1a542cc86590df2 0x5400c86bd0cbe) (w 0x4ca32fc70b001e 0x19f40c68189002a 0x1c2c32c865f0e02 0x5400780190d7a))) (q (q (w 0x197e29788208267 0xd1a331c3f3084d 0x112c21146699262 0x16ec331442387da) (w 0x19be17286988897 0x19ba344c2e50fb1 0x19be00a800f0032 0xe0a348c5c11529)) (q (w 0x130a1c1c1870316 0x4cc00a800f0032 0x1ad652d8a548267 0x2922225c5a10895) (w 0x1f9438786c782d2 0x3c3408699058a 0x1a3c34b80150032 0x1bb600a800f0032)))) (q (q (q (w 0x1a0437683830dc1 0xe0e00a800f0032 0x239a376ca470dc1 0x16842dd842707ca) (w 0x6434b83830166 0x7b2381c015001e 0x25dc183824502ca 0xaec381870f05ca)) (q (w 0x1a6434786dd017a 0x1bb40078019002a 0x252205ec6bd0266 0x13420b2c5bb0bea) (w 0x1bb60c681870a5e 0x99c05f80d30011 0x99c57e838281a7 0x1a3c09980bd0d32))) (q (q (w 0x1af400a800f0032 0xe641b28980817b 0xfac5884133802a 0x1f605f807c8707) (w 0x33e1ee80cf0d79 0xd560da835509c5 0x2fe05f83eb0805 0xe4424a813902ad)) (q (w 0x1af40ba81f70032 0x20e2381c2dd017a 0x1d1c20482c9065a 0xba417580d108de) (w 0xe6409984490e1e 0x135438286ef0e06 0xfa426f88388267 0x226c38286ef0af6))))) (q (q (q (q (w 0x1d1c14182a5040e 0xe6c27c80d104ce 0x1a5c35e87e70266 0x4ce00a8019001e) (w 0x1c2c21e80e7024d 0x2f40ba827b0266 0x1f9c00a80190d2e 0x4ce1ff86bd001e)) (q (w 0x39a381c4f906f1 0x9ec007801907fe 0x18d415486108e13 0xcb41988199063e) (w 0xa0c06782070666 0xf7438184d90e8e 0x10f4030878709f2 0x7438489b50246))) (q (q (w 0x6cc0da82670e0a 0x1f9c05e81750d2e 0x6400a800f0d7a 0x23412e81ec819f) (w 0x1b740da80d3019e 0x1af437781331116 0xf445c4408d817a 0x6421583650722)) (q (w 0x24aa067c1f7002a 0x7423d813382ce 0x29fc0678075085e 0xfcc0ba86dd0256) (w 0x1af405e84d50876 0x1a0400a8019001e 0x6434b87e7011a 0x23635e8015001e)))) (q (q (q (w 0x2f2067c32b12bd 0x6432b41ed8c8a 0x1e1a0fbc015001e 0x640fb82a9809a) (w 0x7de0468015001e 0x640fb81ed0cf9 0x2320f6c015001e 0x1a640f686f5022e)) (q (w 0x23600a800f0032 0x23604681810179 0x224a0f6c50f0c89 0x1b745bf867f09ee) (w 0x16642fd815b0dea 0xf6400a800f0032 0x2f435e808d069e 0x6240c3861482b7))) (q (q (w 0x1e1c38180610cfa 0x54007801902b6 0x2f4046834f07b2 0x13742ba893882b7) (w 0x1c3c2a0834f09f2 0x19120fbc08d02b6 0x1fdc36e86fd0a1a 0x1b7412f8ad28667)) (q (w 0x6240c384f70dfa 0x15040fb870b0666 0x2f41a7815b0e1e 0x22bc08d408d811a) (w 0x11bc250415b822a 0xe441c5869083ef 0xd3e4cd86968667 0xc9c19287e7086d)))))) (q (q (q (q (q (w 0x324309438b883a 0x10e420b40b98172 0x17ee2bb8aae8857 0x166c1c685071211) (w 0x162c1d682ce8b37 0x4040568328859f 0x161421d843105ee 0x1cc34b40ad8b22)) (q (w 0x2dc30542f780e2 0x12ac26f89c88b23 0x2a456e841689bf 0x37606e84008c2b) (w 0xdb456c84c70359 0x20dc21f8adf0b5a 0x28320d6c7410f32 0xdb628785af0b0e))) (q (q (w 0x1d5c0798acf0ffd 0x143c2d744c7905e 0xdb40598a0f098e 0x3fa1b6c1a30342) (w 0x1e243de8113033e 0x58c079835109ee 0x1ebc02087a5155a 0x2b3c3b540ff8872)) (q (w 0x36c13a828f05aa 0x1b6407980ff0d2a 0x3fe3a084390f4a 0x1c3c1ee82430d71) (w 0x6c428786aa8227 0x1e941a8806111f2 0x2cc2fb81f30872 0x1d043b5811306f2)))) (q (q (q (w 0x1e941a887af09ee 0x143c59f41138872 0x46403080690d72 0x44c0b788f90362) (w 0xd4436c80f301fe 0x3fe3cc84390f4a 0x44e0338063038d 0x23c207fc0ff0ead)) (q (w 0x76c126853b02c6 0x10e43d280f30e1e 0x18459687a4838f 0xa2c29d81bd038e) (w 0x1b641b684390e1e 0x90e35c87c10a0e 0x1a5403781bf038d 0x68435c8243107a))) (q (q (w 0x1f0428386d906da 0x1d5c07981630fae 0x10e43d280ff0f6e 0x1e640d181a106da) (w 0x1f040d686d90e82 0x6b61ad836e81ff 0x49a07fc0ff0e51 0x49e5ae812b0306)) (q (w 0x5741ee8b090829 0x49c35c83f701b2 0x1c401980750d2a 0xfc5ae4033887e) (w 0x1daa093c129082e 0x37c5ae87f5072e 0x161c09381838166 0xcc21f818f1212))))) (q (q (q (q (w 0x3a44a587a4824f 0x185409483e507e6 0x1edc0c781270306 0x1f04019843f0f8e) (w 0x63c4c840338e52 0x49e36c875704ce 0x1cf2094c4810851 0x96412e8315042e)) (q (w 0xcc093418382ee 0x49e1f9842a8067 0x71e084810b0d29 0xce3cc803301fd) (w 0x1ca207fc0b3072d 0x20a43ab42438346 0x63c1218741049b 0x1fd43b542438166))) (q (q (w 0x129c1ee891a8517 0x1054232812502ba 0x10ec20b803f160e 0xdb63cc824307e6) (w 0x1ca403a89ed0d71 0xfcc21d84170656 0xdb403087990486 0x11541e6893086db)) (q (w 0x168c1b7c61d0866 0xfc583836d00b2 0x1c3c21d8417082a 0x90c3cc83f30066) (w 0x168c1f9836e8487 0xdbe130872886db 0xf361e783d3085d 0x1d043ab80c31051)))) (q (q (q (w 0x1b640c787290346 0x163c05842438486 0xfc1f98a0c8163 0x1edc3a28b5a879f) (w 0x15b427281da87ef 0xddc030850506de 0x1b6452086b90696 0x24c0a8809886df)) (q (w 0x7440e484ec8127 0xdbc21b82610126 0x12ac35c87b70b46 0x63c25e8a410952) (w 0x54636c832b07e6 0x293c1d883a7038e 0xf3c21d87d5068e 0xa2a0e4c03f0f5e))) (q (q (w 0x36434a807101fe 0x103c0c786d902fa 0xfc3cc82430392 0x1eba07fc0330e52) (w 0xe9c0a841c987ee 0x1f541a38a4f0762 0xfc3d780ff021a 0x1e6401982430e52)) (q (w 0x1d0207fc03f038e 0x63c126870f0242 0x155a0a8c7290166 0x45423d869501d2) (w 0x1d040be84a3001a 0x5443b5839702d2 0xec2328477134e 0x2a0c20b84130166)))))))) (q (q (q (q (q (q (w 0x90c07f83f3031e 0x11dc4d3400d8f32 0x19e435c844913fe 0x128c1ec83dd07b6) (w 0x1e243de8465094e 0x1ae201dc16f083a 0x36c0b586950c42 0xee01d89e50166)) (q (w 0x54610682050615 0x16041b8844f094d 0x9bc07583f10232 0x14aa0bec66d0c26) (w 0x5440be81d18d0e 0x294c2b2832f066a 0x1edc0e484ab12fa 0x5bc09b81a10076))) (q (q (w 0x1b640c787890f7a 0x1f543d7800d0876 0xcc121872901fe 0x14aa01dc7570f32) (w 0x63c255897d16be 0xcc12187d50f5e 0x3bc08c41378d0e 0x11944f2417d80c6)) (q (w 0x72625e8371094e 0x8a4126c0b51639 0x7242be84ab053e 0x6dc08a81190166) (w 0x51a145c17d0f12 0x1ec30c82bb025e 0x6844268695045e 0xa0c310861f0e82)))) (q (q (q (w 0x19c08886b91306 0x1dac0c7878900d2 0x2b140a6407b81d2 0xbb44d684a70556) (w 0x260c11084650c3e 0x3042fb84190cc2 0x1e243de87411346 0x2bac06180b30ed6)) (q (w 0x12ac3db807b0236 0xa5c16e817d07e6 0x63c3d787d50516 0xcd430981d080f7) (w 0x1ec25d84bd16be 0x63c3c4828b01d6 0x1b643ab817d0076 0x3fc3ea800d0876))) (q (q (w 0x90c3d787990e52 0x1a14295407b8066 0x1d5c4c1818f0976 0x1f54006843b0db2) (w 0xcc12187af0f32 0x277c0c1412f8f12 0x21cc1bc83dd0d72 0x141412f84ed0696)) (q (w 0x15f4254829b0362 0xec3b5870f025e 0x184c09b87b70b46 0x1d5c0be807b1312) (w 0x1f54006843b0db2 0xcc12187990e52 0x122c58c412f8f12 0x19ec097837d0702))))) (q (q (q (q (w 0x1b6420e87891306 0x1d5c3cc800d0876 0x4bc0338984825f 0x1e64006843b0db2) (w 0x15f405981c8825f 0x4bc14e81150232 0x10ec36c818f00f6 0x3fc3ea87af001a)) (q (w 0x1d5c3cc80330486 0x12ac126829e80f7 0x46405981c90afa 0x5f43c481b7022a) (w 0x1d0416a822e825f 0x1a408886b91052 0x63c0ef812f0e7a 0x20a09bc70f03fa))) (q (q (w 0xf7423d86b902ee 0x106423284a70946 0x2cc06187410bee 0x3a439e81370236) (w 0x1ec0fe81df025e 0x1b641f9818f0e1e 0x1f543d7800d0876 0xcc121872901fe)) (q (w 0xec3b587570f32 0x3421d86d902c6 0xb743ee400d8f32 0x3402687a48077) (w 0xcf2006c0330f32 0x17c436f4033873a 0x123c498407b8cbe 0x41c08086ac8107)))) (q (q (q (w 0x10a4079872a81ff 0x10fc360838d0eee 0x1cd442b847b025a 0x1b8417e41018db6) (w 0x12644bc896e825f 0xe3439c812f1022 0x1b6c39a85f3087e 0x40609681010e6e)) (q (w 0x404096c59915ad 0x17cc09641018be6 0x4be11f81fa825b 0x22dc1b088d30d81) (w 0x404238812d0e66 0x2b7c5c086c08203 0x107423881010e82 0x2a6410c412d8e22))) (q (q (w 0x143c2c287950e6e 0x166c39c86091596 0x1cb4300841d08e2 0x2a6a096c72b025a) (w 0x11c409681850ab2 0x1aec39a412d883a 0x9c445b4137825a 0xe1c23c88d30656)) (q (w 0xf8415a41478e66 0x5340a38944829b 0x23443f6414784c2 0x15ac5a0855c8307) (w 0x5340a383911666 0x1a920a3c4d504c2 0x11bc0c1814702d6 0x143c53386c1142e)))))) (q (q (q (q (q (w 0x1cd408083010bfe 0x40609b8733025a 0x51e36088b711a5 0x1cb43008a6716fe) (w 0x167409b87330202 0x1f1a080c12d0e6a 0x4242e14137887a 0x1c920c1c61d0216)) (q (w 0x11bc46988d10656 0x1b042ff85ef0e66 0x40439c8507026e 0x392080c12d0e6a) (w 0x404388412d8016 0x15c410e812e8203 0x1cfa097c2af0ae6 0x1dd40bf41378202))) (q (q (w 0x116c2cb417f84a6 0x28e05180a70862 0x115c1b680ab0b2d 0xfcc0518415082e) (w 0x6b2051c4af0b46 0x14c436f40a78b46 0x29c4a280ab9262 0x2d140d286ad0146)) (q (w 0x1b843c084af0e22 0x118a051c97309e6 0x24c424781350162 0x1c941f9840f0816) (w 0x42405384f909f6 0x13cc5a281a50d5a 0x25cc3c084af0e22 0x3fc21940a38146)))) (q (q (q (w 0x168c35680e506be 0x4d631687e28163 0x686509893d06c9 0x13342b681cd127d) (w 0x20341e386ad0fda 0x2b438884b3079a 0xd0c07f843b085e 0x69626481d8815b)) (q (w 0x174c0d6c16913cd 0x73640885bd0393 0x10ec09a874105ca 0x1cac49883f3067e) (w 0x24ea09ac34301fe 0x97c2478b391626 0x10ec37081350e5a 0xd0c38880ff1262))) (q (q (w 0x2c4c03881a4826b 0x24c409a848f1672 0x10ec1a180ff0dc2 0x125405641358e22) (w 0x102c2e940ad826a 0x3a415d85b3079a 0xb943ec80d50bc2 0xf7c2b6853f0e56)) (q (w 0x1d0452086a504c2 0x1b04195816f0c46 0x2b6051850b015a 0x4d603380630c19) (w 0x1b020d2c1690e59 0x95438841d182c6 0x1cb430186e103a2 0x11941eb84a702d2))))) (q (q (q (q (w 0x14bc03d871083b3 0x232a03dc78112e6 0x11ec4a141df87ae 0x14ac2a28a4a8433) (w 0x12e425e82091376 0x8be4e38a58843b 0x90e24784951289 0x1d020bfc60302fd)) (q (w 0x125c3a0424d9336 0x414121842e84a7 0xa2e2d089c084e3 0x239214bc5510926) (w 0x13f405342ab865a 0x12141ec81f6814f 0x2ae20fbc72f1376 0xdec1b98029008e))) (q (q (w 0x11b44e583eb0812 0x12e410481f703d2 0x13ec4c5872f1556 0x178a0f4c1010e7e) (w 0xf0c1b941f78a8e 0xad624283d90bbe 0x22dc0f4857b0a3d 0x1b404841e98e6e)) (q (w 0x26340ae81670d4a 0x1ad425e82091376 0xec439c84ab139e 0x2c4356839b074e) (w 0x2afc06c832b068e 0x10ec40884150826 0x1cbc0f4873307e6 0x1cfc320873709f6)))) (q (q (w 0x20744e1406d8202 0x190414585530dc2 0x40439f85f50b76 0x1b43a08641092e) (w 0x1902048c1010e7e 0x40439f8741092e 0xc44fd87b28163 0x19042d086e10e5a)) (q (w 0x40439f87410bea 0x3744c58aa085db 0x129c1de83db1122 0xbb40b482fd8946) (w 0x204439988b70162 0x1cbc036809108ca 0x40439f873709f6 0x48c14700db))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,35738154827793),(3,17114636508),(4,1744450652739608897723787269685252),(6,139649050722388),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(23,62871669742819887916654734),(24,1148553157863252130),(25,11953940565911451246596),(26,7674732831760427630725),(28,51683154124822),(29,105007051874326),(38,14295179351),(42,8560320693277451362473),(44,1144040757646008425),(46,74357719601440902301991080),(47,810731502656217112),(53,454910297111961625),(54,1026933976818982964),(60,81917978796085),(61,7822338320541000998964),(62,14647097636781151133702),(65,8449613206687674122437),(67,66527433515093),(68,83572547657752),(69,90713400713236),(70,10939588632),(71,6493974569610130817159),(72,1026933976818425908),(73,8228184702363708260488),(74,9445777926761687294120),(80,1035911485299957784),(81,7933059317379904643124),(82,7342691439533838475398),(83,127008962699471),(84,972894631594926228),(85,8523427206229543993549),(86,321264607885990742537312207001406904213556),(87,1648386740299874343),(92,14942245541958624911366),(94,12886237208),(95,50583239565331),(103,887266308109557768),(105,1744497695670285838739836003065862),(106,35738289143833),(110,3837377681477190844452),(122,17614096554156082120646062487361650708),(123,1062977069368484009),(124,9445881511202987188256),(126,25994340335139282386731012),(127,7932910683750807928884),(128,16711581748),(129,140202699489334),(137,257522661627167861782427672585),(139,712789),(143,1153042463839338658),(144,106115020169378),(147,1121514519011033236),(148,47834057981974),(150,810731505810817159),(151,77379812681440206951678114),(153,770065),(154,1787965337627672585),(155,12080578612),(158,2213847997219260760069),(159,11990775497364351410180),(160,959372834844647476),(161,51130982113313),(162,51131653275669),(166,1153049061714428049),(167,4362584124),(168,59927746158624),(173,14647012062339507888148),(175,1677901841),(178,17114636476),(181,35735805788177),(184,262463238002875734109953630214),(189,1062977070777794597),(190,30238717452295),(191,125907034841250),(192,12953346100),(193,74357461301979627019059332),(194,125358621130839),(200,1026926276277772352),(203,1315079681447600132),(204,1315106069726666756),(207,468429891281559557),(208,631423777459952433327488295118),(210,105565196288033),(213,17248354368),(214,12684107838),(215,1026919682631049348),(219,17593863946245),(220,1324114368627269638),(224,59380540940373),(225,463922444504342535),(226,6494037633200664150150),(227,1144032512986611838),(228,1126029663979184190),(229,959370086871089305),(230,584373895090564206583618191412),(231,32038674276312695781498884),(232,98966247473185),(236,121510062096436),(239,14026506265),(241,33249297426088228964261943),(243,38387232159450402956697625),(244,1026919679610495028),(246,136902151053475),(247,5704785973),(250,441403896880578610),(251,13503588686185123004494),(252,3837377681477190918176),(253,102266259734690),(263,1035953269560516713),(265,1116976278525354005),(266,125355600846953),(268,972895730300821599),(269,270233571573309445),(270,172881887584471195191372177407473497948218),(277,30239925592079),(279,3837386691972967055367),(283,860289795288826018),(284,9445602257235604684960),(285,139649251549247),(286,869299744127860879),(288,990910129817165977),(289,1004420928095289396),(294,968380034837364788),(296,1148545463832027298),(297,1004420926484234292),(298,1153027618821652633),(300,1153027620096721041),(301,106115355779234),(306,38387305905894302154956821),(308,32989308690452),(309,29139474219027),(312,65289927277984858256908340),(315,35738154827801),(316,6778691609),(318,31435797966661147397955637),(322,292763115857379348),(324,17114800360),(325,140203706269911),(331,17114521807),(332,74357719601440902302318798),(337,14942159954874007175174),(339,33539064520742),(340,9150544407553910014039),(341,5704925261),(345,119859586490514),(346,572024229865316420),(347,1108009767241474203),(358,1148524019999588512),(359,124808328683708),(361,549493036716564530),(364,972861642219094161),(365,140752253837493),(375,12148039744),(377,1148554810687496354),(379,7895967656007152246870),(381,77682044230938697873653928),(382,31435797966661147397996576),(383,4501505510174120886311),(385,8707894651364685815941),(386,572024230267854903),(396,80273342496835),(397,32039855016569794759639046),(398,1315106070867517444),(399,32039670540121858879045636),(400,216060880781411),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(409,1148553159608279203),(412,10773348928149528936452),(413,454914145603756037),(418,116561924366468),(419,125358017388676),(420,125358554259588),(423,9408708752593296326742),(425,572013783363887159),(426,495453140528062471),(427,58830852235349),(428,12027736550504854511622),(433,4685936917166730780727),(434,126457663250566),(436,1153061709118283964),(447,2040039),(449,688320656884113472759416635416),(450,15053020595190753755202),(452,923326993851793540),(453,609133602644225326126745043076),(454,127005673848919),(455,932334193106534532),(457,633902372972501819284898897945),(458,986377388634980484),(460,119860593524899),(463,1116971880478351369),(465,106115624304816),(469,1153040266158547149),(475,130303671771268),(477,66527634972742),(480,57180980633668),(497,1035933475532513344),(499,126459139006569),(503,1148543810402787360),(510,414377898989232148),(515,17593863929873),(525,963875881494413376),(527,4990022472863264538348699038982152),(528,25994340362177373765050388),(529,51133398310982),(530,3173137251242355195929),(531,137455463973027),(535,999917878962077846),(538,17114775727),(544,1324114369768120326),(549,140202162692259),(552,35738289045529),(553,140752253886637),(558,972885831676248197),(559,137454792704093),(560,1031423831812808851),(565,9076843046387410395302),(569,6174547985),(579,1819512527668027438),(580,9445795929614452129967),(589,554003234286264358),(591,92367097618516),(598,1121518367436087446),(600,11275280471),(602,3726688205987186515988),(608,761192459732680849),(609,657599221734514775),(610,9445602263833613975712),(619,2150185501824687082370019671310342),(623,3837386693622905561120),(627,14362632313),(629,1071984270166769830),(631,1153061706232332450),(632,14362673273),(639,486445941273698389),(640,4685864854623413805076),(641,14362673237),(648,10773348932547776913412),(649,1148554259388268664),(650,14363033768),(652,981902380739707084),(654,1035947775090065607),(656,127558852305022),(657,14831591441),(659,200118431940684),(660,200118431940652),(661,200118431744044),(662,32946918338680239438708780),(668,1026904286045216792),(670,4685941425714630418487),(676,1648386740299874350),(685,92369177976853),(687,46733271162933),(688,262471096758649569834780794900),(689,4665266200863350616088533407465538),(690,299612925378856203508879925255),(691,103908211408944),(700,69822679752751),(712,118779396986059571631013892),(714,2150098845719594947859730302967830),(723,495453140528382039),(724,13429698115552707969092),(730,468429890140667909),(732,17114800335),(738,9076816018191838306482),(739,14363033654),(740,7896071221203576725568),(746,963875881494577216),(749,8560320698774942154901),(758,1153061708313116862),(764,126457663250575),(765,67626743799828),(771,1751936540138848260),(772,16711876777),(773,1769950938648330244),(774,1787965337157812228),(775,414377898519330836),(776,1751958533056086060),(777,1823994134176776196),(779,17046528094),(781,7305658333200229924999),(786,140752857825467),(787,3186967),(789,3252503),(791,140753327587507),(793,3350811),(795,3252517),(797,4362567728),(798,3186983),(800,117659824758836),(802,127556302217379),(803,8560329651539981877303),(804,14352044320389790793794),(805,1783483730447679532),(806,14499618272979467206722),(807,1819512527466643500),(808,105562780606528),(810,7969952790685863182469),(812,16711868569),(813,14794766178158820032578),(815,15504023716),(817,1126035161202991267),(818,125355265302633),(820,8043739796121383903364),(822,14942340130748496445506),(823,89618721022015),(824,14610298737421724516418),(825,2150098843603716468584700197396484),(826,16711868585),(827,80273342496875),(828,311992929939422362203222278210),(830,92368775725188),(831,1026900988382969956),(832,954843394345042004),(836,572017630178107414),(839,864771401797632064),(841,32038969464754120205443078),(842,1143994578694602878),(843,963850593599782998),(844,80273342496822),(845,1035908187637710950),(846,684627416702812184),(848,140752186966229),(854,810728206269186100),(858,468430992672677956),(867,69823350931511),(868,9445804952206936891567),(874,69826370871355),(879,129757876101316),(881,8560329651539981819929),(883,17114652862),(885,140202162430114),(886,15369535651),(888,2150098844208105591415719610859524),(889,544992186539229222),(891,17114800297),(893,544996034964398118),(895,116562259910788),(899,1117012568181407864),(902,13745237663752),(914,882804489857040436),(920,140754602918061),(926,106115691282594),(931,32989040254996),(941,99516809379987),(947,1153027620096721056),(951,35737685065760),(953,959359089875525766),(954,106115557081250),(956,140200551743650),(958,2576128490155799620174094440783916),(959,103915996954786),(963,1116972980930379896),(965,1144039658134085701),(970,9187523509730156421333),(979,124809201172684),(981,9445858967912862564514),(985,9408947485158948569250),(991,1148553157863186594),(994,382835107532316694),(996,69825297276990),(997,88255274563518880117104644),(998,30225580658762184805892100),(999,391843406298685460),(1000,959366238378991749),(1002,1144039658134380649),(1006,34088551882774),(1010,140202162692249),(1011,84122774044758),(1012,35737819324441),(1014,130304208306228),(1015,130306355789908),(1016,140754066178268),(1018,972883632652992648),(1019,495453140528439366),(1020,65288635776189726359814196),(1021,10939990049),(1026,8523368657784919343254),(1027,17114562748),(1029,140203236171938),(1030,8191327264457945718919),(1031,65288635762665729982890036),(1032,995412629463138356),(1033,3556974614),(1034,127558718603460),(1038,9445858986605231325346),(1039,572024229194113079),(1040,129757876101284),(1042,135802303979668),(1043,9371972879436846129237),(1044,30240126828564),(1045,382823562257530892),(1047,136905774579798),(1049,9150274193224595308596),(1050,140752858087612),(1052,262470492037476332793191841836),(1055,1153027620231151785),(1057,1153061705292841113),(1058,990910679707459732),(1061,125358352932996),(1062,630816),(1063,572013783833829438),(1065,633896635297801651700370899106),(1066,571992890495336480),(1068,8523571262),(1069,999920078253867162),(1070,140754602811582),(1071,454910295635566617),(1073,1153027620230996128),(1075,119990425964225068932710406),(1076,571992890495352870),(1079,274854729019115366590001463342),(1080,572008834085085206),(1082,1153061708850118878),(1083,490934144717955118),(1084,16711876823),(1087,91812912316438),(1088,32989040255012),(1089,69824827506758),(1090,55531511914578),(1091,5704908832),(1092,468430989786751023),(1093,34088551882790),(1094,8117540287059636330629),(1095,81919790981188),(1096,3984965149814021595204),(1099,571992890495377446),(1100,1108009767845642418),(1101,5704925237),(1102,1121513969187889304),(1103,9445881521099734106327),(1104,1026926273861558336),(1105,1153061706366836926),(1107,136904768676053),(1108,83568588406805),(1109,125908846706814),(1112,55531511914516),(1114,14026506272),(1116,125350030385206),(1117,4686022469615054348320),(1118,247715573369307155),(1119,89618654216292),(1120,382836208453320729),(1121,1002768005627685544232784904196),(1122,6174277649),(1123,14228455511),(1124,71335183677927803335647252),(1125,6174670873),(1126,75318694191124),(1127,5704810516),(1129,5704810521),(1130,136902083084340),(1131,382835108740366361),(1132,16712122600),(1134,92368640614409),(1139,5704925204),(1140,391858252256043033),(1141,6308929568),(1145,1153027620231053345),(1146,30240126844950),(1149,1153046313942114478),(1150,238708374114467845),(1151,968391031027835033),(1154,139652339400799),(1155,106114214805657),(1157,864796144500637868),(1158,126451958226998),(1159,7674606730971398152334),(1160,1121527164669919408),(1161,981897982155882520),(1162,106115691421858),(1163,121510330745000),(1164,571992890495377430),(1167,121510263562405),(1169,972895731307806868),(1170,936844941103145105),(1171,1153052362061488304),(1172,4058752127208035762198),(1173,6308495377),(1176,1031444175731146949),(1177,8449599696438547857613),(1178,88255422209552704338296836),(1179,1026924081684324520),(1183,968391028141875336),(1186,981897982156111924),(1187,56631157776406),(1188,140754267447484),(1189,56630687973398),(1191,124807187701924),(1192,108308875313160),(1193,124806717800596),(1196,1040457422433992870),(1197,16711983324),(1198,125352446599222),(1200,14905446628856175190060),(1201,454899300049502253),(1204,7969952822021810364549),(1205,77380661402821425928437922),(1206,1130533264211607716),(1207,140204444598494),(1208,1026937271394050132),(1210,131400163344446),(1211,571992890830938160),(1212,131398552559703),(1213,56826191711672146827321412),(1214,544994935452770340),(1215,1153061708849987774),(1216,1148538315932745878),(1217,14647012062339038109700),(1219,1148539965535592610),(1220,34088551653395),(1221,6107603012),(1222,8523571232),(1223,468418896635412488),(1225,1153061707239317694),(1226,77078171589914098054824056),(1227,391851654649405465),(1228,9445602264933595472032),(1229,17114521793),(1233,1823994134646661126),(1234,981897982156210240),(1237,135802303979684),(1240,972895730905170070),(1241,69827176046639),(1242,972883632652992660),(1245,4021795574921199894572),(1247,200118431744049),(1251,468430992672219143),(1253,468429892288651341),(1254,468430992672809039),(1255,486445941273698372),(1256,14610393321811065978912),(1257,17247502390),(1258,2150158270771006118223683948429316),(1259,122610379292876),(1260,16711983316),(1262,69825297129531),(1264,3837377684776262672452),(1265,468430992873545735),(1266,990910129817288852),(1267,103908211408928),(1268,102266461036706),(1269,108312969494662),(1274,58830852235332),(1276,698225990771489792647470661644),(1277,140754602655917),(1278,6308929561),(1279,127008023109777),(1280,17114243245),(1281,981902380337037398),(1282,9076798001594171441302),(1283,1117014217918627960),(1285,1153027620231151761),(1286,8412688192243149996164),(1288,6174662688),(1290,9076770979996205965462),(1292,108308875231240),(1293,65289853518002668291276808),(1294,1148524019194282144),(1295,14942434715137905098818),(1296,14610393321811133169730),(1297,1121517267924459668),(1298,127558718603428),(1299,1004420928095387712),(1300,105557210349621),(1301,14831829024),(1305,8194355953691415560143200380420102),(1307,69825901322327),(1308,968389929234120836),(1309,140754602860749),(1311,4787215711312250152694669966196900),(1312,57179168251921),(1313,57179906801696),(1314,17593863946247),(1319,130307430326404),(1321,468430992672677920),(1323,463906499438460975),(1327,7674638256168252850309),(1328,9408902454111483855017),(1331,140754200223897),(1332,6308438033),(1334,6308929601),(1336,140754267447516),(1338,468429892288561160),(1339,1067410293070250052),(1340,140752858144956),(1341,977398225181523992),(1342,1819512527936528430),(1344,118757524643975),(1345,120411020501188),(1346,126455112474729),(1347,140754602934447),(1348,1044961022799421613),(1349,47832447229977),(1350,6494042136800291659911),(1353,140754200477925),(1355,9076770979996407218326),(1359,136903627808961),(1360,4021795574921199894565),(1363,10810269458237556883522),(1364,47832447000596),(1366,56630687506451),(1367,55531042127892),(1368,50583642497056),(1373,9224480049372071608498),(1375,990910679573217413),(1376,1677901844),(1379,9076798002144061571225),(1381,16712122537),(1383,35735805804564),(1384,114905944997896),(1389,9187437930889862357145),(1391,136903493230745),(1392,572013783363805209),(1393,35737684877334),(1394,77380033916260054219915316),(1396,5704802357),(1397,57179772289032),(1398,116010624778388),(1400,1031427680908943508),(1405,35737685082132),(1407,46733606707253),(1408,140754267250781),(1409,75323526398020),(1414,1153058409375506585),(1416,84023517582450822507331602),(1418,999917878961578119),(1420,6308864032),(1421,136905774383158),(1424,1747451633954234372),(1426,130305819713668),(1428,792726454156722215),(1429,633902075611559374769184178350),(1431,1148539962918191252),(1434,1153042463034032290),(1435,119860593524904),(1436,549710667369995814319500083332),(1437,106115557105826),(1441,21103644531930654356091040068146348036),(1447,8117526774614708363397),(1448,391847256133115929),(1452,571992890830938137),(1453,468430992873914404),(1455,468429893161033760),(1456,382835107062530056),(1457,118478567708927282362368006),(1460,46734613520416),(1461,116561924366485),(1472,572004985794387993),(1473,32040297616812779986280454),(1474,2150170653798360943369593620054020),(1475,14905541226988472623148),(1479,15089819494548301324294),(1481,35737148104736),(1485,17614360195764928077432756408097587204),(1486,6308765713),(1487,9150661540731674001528),(1490,57179302404104),(1495,1153027620096835737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721609 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc1bd804706b1 0x12141ec84a08163 0x5445c984be828f 0x4da176c72d02de) (w 0x10ec07341378c82 0x4c08381230256 0x5d403881370016 0x32418f84008017)) (q (w 0x4de2d087b281cf 0x1cb2197c35f1009 0x1fb428580ad00aa 0x2b6301811e80ab) (w 0x223208fc0df12d1 0x1cc388433d81be 0x36450d436181fe 0x9c458a834b0d5a))) (q (q (w 0x204423b811f092a 0x10ec051806107e6 0x1a9410c813284e3 0x3643568a8100a6) (w 0x10ec138833d108a 0x2a422a86688433 0x1ab406c8a23024e 0x47c2198a1500a6)) (q (w 0x86439f859d095a 0x47e1b0843b07e6 0xffc20e85d7101d 0x1b2093c1050876) (w 0x125410cc4771266 0x9c621d83f30486 0x119419ec8c50d49 0x49420a815d02e6)))) (q (q (q (w 0x251429781cc86c3 0x1ab4406821900da 0xb941b080df01b2 0x1d04395811f0ff2) (w 0x10ec1f98271024e 0x154408411f820a 0x40439f87110966 0x273c17689ba80ab)) (q (w 0x27fc01a873902ee 0x58c4c683db010a 0xd1c35288111196 0x15439b8a41028e) (w 0x28c397846503b2 0x40439f811f0d82 0x105c1f984150656 0xd61f980a907e6))) (q (q (w 0x1c4413088cd0125 0x3940b180131672 0xe9c1d88a410d4a 0x1b842098abf0656) (w 0x28c08f86c107e6 0xd405981010e7e 0x74202ac477070e 0x1540748115023e)) (q (w 0xd4059811f0d82 0x4e009812c80ab 0x19c049c9830ce1 0x1cbc4a283b9109a) (w 0x2042072c1630e76 0x46c39580e50722 0x263401a80b3022a 0x47c360805502c6))))) (q (q (q (q (w 0x104c0528462824f 0x160c39580e5024e 0xfcc370842f0862 0x3a408d898d00aa) (w 0x2cc3608163022a 0x90c08f80350026 0x260c395401380aa 0x288402ac067006b)) (q (w 0x454426811b094a 0x1b0439d872f02c6 0x15433840a5823e 0x58c4c681150236) (w 0x47c360873b0e5e 0x15605283d907b6 0x2d64052c2010611 0x3960b782e50b2a))) (q (q (w 0x1834093ca2113a1 0x46403180b5109a 0x1cec3978163036e 0x4b602a811f0d82) (w 0x1cec39780351441 0x4b4087811115d6 0x28c02a811f0d82 0xd600984390e7e)) (q (w 0x18340258a1913c9 0x1cbc25189d108ca 0x10e439f80a30e76 0x2cc06080350026) (w 0x4b40878111013a 0x4e02a811f0d82 0x94a01ac13513a1 0x17d451d40558026)))) (q (q (q (w 0x207411f88748147 0x17d4096c5bb0bd6 0x4c3a085a1036f 0x156370846500aa) (w 0x16420e6ca7b0829 0x84411b41d1818e 0x9441441d9855e 0x1b32108c8fd018e)) (q (w 0x8de39a82198186 0x1db211fc4d50ac5 0xfe444c4243809a 0x9c623b85d284a7) (w 0xabe36581170d99 0x1e8a176c9310995 0x22421b0c797022e 0x37c1c7436d8662))) (q (q (w 0x30c386436f81b2 0x1b7c48f865e86fb 0x2c0420143818a5e 0x109c12983e50732) (w 0x45c34b818d0316 0x31400c800f002a 0x168422582970dea 0x16ec26185f50d2e)) (q (w 0x63600a800f0032 0x94e27d84f9117d 0x2be37980af0fed 0xe5e14e8441053d) (w 0x181c05c83eb155d 0x18c03386350c72 0x39e07384088173 0x27ea1d3c3fb0d59)))))) (q (q (q (q (q (w 0x62411c43b98bea 0xef627d8a748473 0x4ba0c1c5a30305 0x180c04a412f83b2) (w 0x4a61a68128812b 0x9aa06ec33101b9 0x11ec1c540b7816e 0x34e00180d283b3)) (q (w 0x172135c4f50ac9 0x1762b684e9046a 0x1e3a11ac0d11051 0x3bc5c7434d822e) (w 0x2da21c5c11b0232 0x275456743c387b6 0xe2c03380631306 0x119c0b78671070a))) (q (q (w 0x7fc25d438b88da 0x1d7408b875e879b 0x14bc4b68948879f 0x1bfc02e43f18c06) (w 0x12bc2d181a90346 0x17627e86df1042 0x6a608b804d0f21 0xfde114823109c5)) (q (w 0xce1bc803306ed 0xfe644086931051 0x100c1f483eb0635 0x268c45e43fb8812) (w 0x46c03282488817 0x184c4d1865300cb 0x21542bc8a7d0c22 0xafc16380ef01d6)))) (q (q (q (w 0x3960b78b5901ca 0x13d44e7440f8006 0x109e20e8640882f 0x193409a898f06f1) (w 0xde62a4868b0d1a 0x24d2214c1350231 0x2abc03380b90af6 0xf6425240b98236)) (q (w 0xa5c003806c8857 0x6dc14b881080db 0x88c11384e2887b 0x404213873e844f) (w 0x11061718610884f 0x189c1c1c57f0705 0x14a41e18683021e 0x113e2bf829d0a5a))) (q (q (w 0x1cb4301825f15c9 0x113c102820d12ee 0x1784024853f07f6 0x15fc2bb829b053a) (w 0x1074388872f0e76 0x1cac42c81e90966 0x8360098733028e 0xaac32486830a4d)) (q (w 0x1cec0f484b3041a 0x21640a387330e5e 0x271c18d41e98026 0x9bc18d420d813a) (w 0x834150829d036a 0x1c9426584f90952 0x1cdc3f6832b0a16 0x1cec44284030802))))) (q (q (q (q (w 0x1cfc39987110e56 0x8c18f420d8202 0x9be1b9837707b6 0xd2c26d89590e71) (w 0xe6c43742a18362 0x1cbc39d807b09f2 0x1cda03dc1010e7e 0x1ec1b6826f0542)) (q (w 0x8b4024831b07f6 0xfac14d829d0bc2 0x1cec106857f0aee 0x4c42c81470e66) (w 0x3da03dc1e90e56 0x1cdc3f6850b03be 0x1b8430182550d82 0x8240e740f78e22))) (q (q (w 0x3dc1b680dd0676 0x1b8430182550d82 0xbac17487110e76 0x73e39582e50e5a) (w 0x1cb40e784fb01ed 0x1ccc395807b05ca 0x11bc080873f0026 0x1cfc32080130e66)) (q (w 0x17f443140138202 0x47c536873280f7 0x1cb207bc4270e6a 0x4c3a080f71336) (w 0x93207bc4270e6a 0x40621387350026 0x128c25283d90715 0x5bc395872f0e76)))) (q (q (q (w 0x1ccc02a84a2839f 0x404396816f039e 0x109c39a80f70d82 0x1684370843c80ab) (w 0x15423d80130e82 0x3de39984270e6a 0x1c4414b83ef0121 0x109c39a80130e82)) (q (w 0x1cb40b7809181ee 0x10da07bc1010d82 0x16841e88081074e 0x15423d80130e82) (w 0x3dc213873501fe 0x40610f83b68103 0x1d044a285f91301 0x73e21387350026))) (q (q (w 0x29840e783b500d9 0x4c3a080810202 0x26448784270e6a 0x3dc388807504c2) (w 0x1b401b812280db 0x98407b80750132 0xcf407b81730e22 0x1cd408f873308de)) (q (w 0x11bc45a80f7084e 0x1cd407b811f0e66 0x6740e2406d884e 0x7ac03680ff00e6) (w 0x1cb4005825f026e 0x1d0438886e10122 0x11ec21387350026 0x694005c0f700aa))))))) (q (q (q (q (q (q (w 0x1d04005815d143a 0x2e37087110026 0x1012009c1610171 0xf442fc4055863e) (w 0xb241df877c80db 0xe743a387c90bbe 0x226c204857707d2 0x20623784a101a2)) (q (w 0xb540bf893704b5 0xb543018baf04be 0xb3400540918df2 0x3de16a800a8173) (w 0xb5400582370e8d 0xa5207fc2bb021a 0x40639e82d5034e 0x2a2208fcaeb024d))) (q (q (w 0xab209bc4af09fa 0x6762db826d05d2 0x279a0d2c04d0699 0x124c4ca41c582de) (w 0x77e083832e839f 0xc3a0f4c2d50989 0x15e411941eb85f2 0xbac11585430366)) (q (w 0xa7c1148b9a841b 0x2e1210fc2670fba 0xfa4013839d01de 0x454253811b07d6) (w 0x31447388d311d6 0x1e62114c16308de 0x5ea115c7a5022e 0x45c3c8417b8656)))) (q (q (q (w 0x1eac00542338f3a 0x14bc0bf8572846f 0x1e72126c60309fa 0x6943cd41a98352) (w 0x15341ad84ea84b7 0xa7e46681da84df 0x9d613a80db0525 0xe2150c27b0719)) (q (w 0x124069403988fa 0x246444b8283055b 0xa6a166c26705ca 0xab6133829d055a) (w 0x2a16ac1051361 0xa3c005431b92f6 0x2aec14385d2851f 0xa1e2de847507ea))) (q (q (w 0x1df2197c3310e35 0x36c3ad433b865a 0x424085868e867b 0xd3616f84408213) (w 0xe2e35188dd1749 0x2cda1c6c6eb0015 0x9e438d43a7891a 0x2a7c38e42798d7e)) (q (w 0x9e21dac4b3030a 0x18141da851514ce 0xf2c48b89d884f3 0x14bc0bf85730ad6) (w 0x9e438f850912b6 0x26d213cc6050dba 0x266c27843b5820a 0xede39482790e4e))))) (q (q (q (q (w 0xefe18a8b3b0621 0x15f42bd84b511ad 0x3044c143cb8196 0x58c034815f0236) (w 0x27544c18a4482bf 0x8520adc15b0182 0x29f21e8ca85014e 0x89e0a78309044e)) (q (w 0x5dc04b8a5f00ed 0x1b4086835d078e 0xf8428e407784c6 0x5dc0ac8097091e) (w 0x1dc1b2805300b6 0xd2c036838b04c6 0x566043849e80b7 0x56c433435d8e3a))) (q (q (w 0x12944e885e307b2 0x56e0b1884d131a 0x262404b813515a1 0x56c510871302ee) (w 0xb741b2804100a6 0xd74426805b00ee 0x1c84391871702c6 0xedc1c5826300da)) (q (w 0x16e13c87270696 0x1c7c27e83810129 0x1274073406d87fe 0xef41b9806307b6) (w 0x1c8c242806d0662 0x1b613c8727076e 0xf6c18f89d5155d 0x262c1b9806307b2)))) (q (q (q (w 0x1de198819f077a 0x11bc25083d70499 0x1c5c03680770e3e 0xd2c02d86dd0e46) (w 0xefa036c2790e4e 0x245c0d580ad05ea 0x5dc24f871d06b6 0x16c1c583010dba)) (q (w 0x1c6c13c87270696 0x1a2c0fb405b80da 0x1b61ec849d0c9a 0xe9a03bc2c50849) (w 0x1b7414b81b70146 0x177411340e78b42 0x56e426866d0cf2 0x1ca40cfc40f0e25))) (q (q (w 0x1c7436e87230dd6 0x1c5c0ac80770016 0x1de02d871502de 0x566390837f0e4d) (w 0x7de2a986c90bd1 0x682126c4810855 0x2cda0d0c391091a 0xa1407a435b892a)) (q (w 0x3d6183830b044a 0x114a1aec04d0f25 0x13e40f343658c06 0x30c14241e786a2) (w 0x66c005438b82c2 0xa36146800a8337 0x2a148c2910015 0xa4c00540e181c2)))))) (q (q (q (q (q (w 0xa5614a800a8527 0x2a06bc0d70015 0x38c00540db81b6 0x9ce139800a81c7) (w 0x2a168c2d10015 0x69c00541a38346 0x6be13d81ae834f 0x2a1c8c8ff0015)) (q (w 0x253c00543a78efe 0xf1e4a9800a877b 0x2a1f7ca010015 0x2bc400543f58f7e) (w 0x10963e8800a8807 0x2a120c2410015 0x2094005442788c2 0x11065a7800a887b))) (q (q (w 0x2a227c9ab0015 0x2cbc0054453930e 0x1186405800a88b7 0x242a231ca3f0015) (w 0x9ec02f446784f6 0x486090800a80bf 0x2a13dc27b05f5 0xc0c00542ef85de)) (q (w 0xb6e16d800a85f7 0x2a181cb350015 0x2b6c00541cb8396 0x17602e800a88e3) (w 0x2a23ecaed0015 0x24400541e983d2 0x406080800a8123 0x2a13ac2750015)))) (q (q (q (w 0xa1c0054137826e 0x2e19e800a850f 0x94202857f11ad 0xdfc3c84025804e) (w 0x1a41be40278f2e 0x173c29284fe867b 0x5dc19e86b086fb 0x97c0b1829f0472)) (q (w 0x86438e850f0c0a 0x249c3d3429f821a 0x1684502448189d2 0x81610283cc8917) (w 0x179a1e6c60104a9 0x124e2d085c1091a 0xeb42c78b6b0525 0x180c41a894907e2))) (q (q (w 0x2c6433843ad81ee 0x43e063810f0c1a 0x107424fc04d0b8d 0x12b62c482908943) (w 0x1c7225ac603077d 0x1d9a0a0c75f0282 0xefe30183bf122a 0x2c8225ecaff0f19)) (q (w 0x43415644bf869a 0x130e133828105ca 0x17fc26182bb06f9 0x13dc565882f0b06) (w 0x27643cd837f0f3a 0x22c21bec7a307fe 0x249221ec43d0166 0x11cc25386b107ae))))) (q (q (q (q (w 0x11bc0b4843d074e 0x2b2c4ec879b06fa 0x1d7c1ff87a30df2 0x1e3456f87a286fb) (w 0xf321bec74b06fa 0x1c741be87a30df2 0x8b4118888a86fb 0x1e9437c8a1c8463)) (q (w 0x172c22043cd8e3a 0xf1c23e834305f6 0x2a341d342fb8346 0x13043588005048a) (w 0xaec17d87e70d2e 0x1c740d18403084e 0x160a080e10df2 0x100c1de850b0bb5))) (q (q (w 0x1415d871d0346 0x91428581dc800b 0xbdc0d180050c76 0x1d7a002c71d084e) (w 0x1c72002c0050122 0x1d7c0ba82f900f6 0x1ae18f806a80f7 0x45416082c90ce5)) (q (w 0x8640ae82670502 0x1dc43cf815d0422 0xc4a048c74b0d9a 0x1d2c17c809101fe) (w 0x3dc0f540918d9a 0x6cc12f85fd0122 0x1d7c03d874b0df6 0x2462a5879d0a7e)))) (q (q (q (w 0x1d2c0b280ff0d99 0x1d7c03d80910f36 0x228c2488a028123 0x17b42b8892701ff) (w 0x3fe1f080fe8283 0x1a320d9c25f11e5 0xdc405781191306 0x25f40168a5306ce)) (q (w 0x1dc427d84ab082e 0x15bc292874b0bae 0x129453486b101fe 0x1e6a057c5ed08f6) (w 0x1e740d980af0a16 0x24417c81410a0a 0x1b343af85fd04be 0xbca03dc71d00f6))) (q (q (w 0x1e8c37c80918b32 0xbb203dc75f00f6 0x11d4057c7a70a5e 0xf440558b3681ff) (w 0x1782055ca85042a 0x123c1ad41418462 0xf7c02d83d48367 0x6cc59b80ab010a)) (q (w 0x1ca202dc4b10e3a 0x2ac38e41b38fca 0x1b741df40ab8962 0xcf435181eb82ee) (w 0x16cc4ba805a8423 0xd9411b845708ee 0xb74178873d05ea 0x3dc1db86dd1416)))))))) (q (q (q (q (q (q (q (w 0x23740af811e80b7 0x844389805b0d46 0x1c5c39182150356 0x16e1db830102c6) (w 0x69c1eb848903f5 0x11942318917094e 0x189441a858b0b1e 0x6ac297817f1292)) (q (w 0x47e07b83010dba 0x30c08d81eb11b9 0x16e0b1805b023e 0x1c740738297122d) (w 0x1c8c0cf40e78962 0x16c38a80e70e52 0x8ec113872080b7 0xb5433685a30696))) (q (q (w 0xcac48b8a43142a 0x10ec1f983910482 0x5a44c685d7109a 0x1afc38b8723020a) (w 0x39e258871d00b6 0x39c162823b060d 0x1c740d981690bae 0x39e02d86bf0962)) (q (w 0x1a842e9827b050d 0x197c25784750b7a 0x2a14055852f0b46 0x1afc21d84f3042a) (w 0x2ae258871d00b6 0x15c0ba873d02a5 0x293a02bc1070866 0x15c2c187f114e2)))) (q (q (q (w 0x7cc3b980d90272 0x2b420a8413157e 0x1a841f986dd06ca 0x39c38a843b0356) (w 0x1c7402d86bf0156 0xd2c58140578962 0x4140ba82d5024a 0x20341b789230656)) (q (w 0x1c5402b8917092a 0x1afc21d80ab01ce 0x12c438e86dd00b6 0x16e21c887880af) (w 0x245a055c0570e4e 0x17cc4b7812d0aa2 0x15c39386dd0b32 0x614515895a81cf))) (q (q (w 0x9e438a81690e3a 0x39c48280570e4e 0xf4c2b440e78156 0x14bc4ad89170792) (w 0x1c9c2ff80e70a12 0x2ac38e818500ae 0x2ae15e826880af 0x39e02b8a6d0e35)) (q (w 0x20d407b80810e25 0x1c6c38b87230356 0x22ac073871500ae 0x39e0ff88808103) (w 0xd6421b80411471 0x168c26a841d0696 0x10c34487128083 0x8c0b4882a823f))))) (q (q (q (q (w 0x26c098860d0042 0x8602b871b0e2e 0x1a24202809d01f5 0xd7c21b871307ca) (w 0xdd408f80210cfa 0x1c5436a85a3083a 0x434338832b012a 0x10432d86310c52)) (q (w 0xd141cd864d0cd6 0xfc0c18447020a 0x11fc29784cb0cbe 0x15c38d87230e2e) (w 0x11ec24284af06fe 0x1782010c6dd0102 0x127420085770476 0x14bc265832b0042))) (q (q (w 0x15c38d80810bae 0x12bc29f80950e2a 0x842a587288043 0x1024068805c8043) (w 0x12bc265832b08de 0x14bc02b871b0042 0xc84169864c8043 0xa7402481b90c7e)) (q (w 0x3dc14740238536 0x10606582ac807f 0x8202ec66b0161 0x1b74056402189fa) (w 0x88c2b340958442 0x16cc24d852f0ba6 0x25438a82e70bc2 0x25601087210a86)))) (q (q (q (w 0x8ec2f085b30391 0xf6c1b9409d8bae 0x29418340b1865a 0x2c441c8169014b) (w 0x1c8c08284370696 0x1c8427c847b0e2e 0x121423f80570e36 0x1dc21640fb8bba)) (q (w 0x1c9c02b86bf088e 0x3ea03bc58d0b06 0x13e403b858d0b06 0x3ee23d87210e4e) (w 0x9b41c182ff10d1 0x288431580fb0e26 0x41421b834b0162 0x160c2c68077021a))) (q (q (w 0x107423d87170e46 0x1c6c390872709f2 0x7242ee85d900ae 0xff203bc09d0bba) (w 0x11bc15d80f701a2 0x1dc38a81ab106a 0x25402b871b0102 0x1c844ad872709f2)) (q (w 0x140c455852f0042 0x231a010c0570e36 0xcb4553407780ae 0x206016819907d2) (w 0x12644580490fb9 0x252429781f7074d 0x5a425383d70bea 0x16ec01084650dba)))))) (q (q (q (q (q (w 0x1c6c08b871d0b42 0x175c1db871500ae 0x34416283fc812b 0xedc38a80570e36) (w 0x8423280950bae 0x1f603e83fa812b 0x226c20481470101 0x34430783fd040e)) (q (w 0x119425987170e46 0x1ca402b871b0042 0x6d40114081812a 0x1c4c0f282a5054e) (w 0x1c5c39183010596 0x29f2011c0570e36 0x1c540b48b871176 0xefa011c7230046))) (q (q (w 0x4c438a814902ba 0x8c0f0820b058e 0xfec04084b30dba 0x19b41f585770afe) (w 0xcb432d865d0c62 0x1c8c47383e90812 0x1c6c0108465028e 0x1c5c04a872900ae)) (q (w 0x5a41df87148047 0x784098814b02ba 0x1df41c1409d8dba 0xfa432686290452) (w 0x47e5c3814e81f7 0x8c04e80fb0e25 0xfa4196865b0c62 0x1c8c473840907d6)))) (q (q (q (w 0x11940a381170e2e 0x1c6c04a87290042 0x4040ab402380ae 0x5740b484590e2a) (w 0xe6c1e189d708f2 0x8408280810dba 0x15c38d81170e3a 0x2060ba83be8043)) (q (w 0x29f204ec7150dba 0x287c07dc3090af2 0x5a453682e50d8e 0x156c3898021013a) (w 0x1c5c39180230166 0x15c38d80950e52 0x10241ce85608043 0x25644782928047))) (q (q (w 0x354185822509ad 0x193402e409d82de 0xdec023860680bb 0x65c4e580b10c6a) (w 0x221401483eb1376 0x262c44881470812 0xad4036805c808f 0x12e41b6857508da)) (q (w 0x56202ec98b09fe 0x8438f821509ee 0x4e062801280db 0x1c5c197806d05f9) (w 0x1c6c23780210e3e 0x11a062c16900ae 0x374458820901a2 0xedc197806d00ba))))) (q (q (q (q (w 0x1c8c23780c50e2a 0x1c7c02b871b0e2e 0x92c010c0770042 0x15e19e86b2808f) (w 0x9f44fa89e100d5 0x1b619883cb032a 0x1b203bc7e90d99 0xcc442f88c10d6a)) (q (w 0x1b613384ab045e 0x612062c0491705 0xbac0a0410180ea 0x107402682ae8273) (w 0x52656580208283 0x181a0a9c50b0041 0xe5a075c0eb01de 0x3ac47a8b61008a))) (q (q (w 0x1163e586350c7a 0x112075c46f0e91 0x1d4010404584ce 0x12e02580fc80eb) (w 0x2cc14782bb0d8d 0x19c4c1812682af 0x56608d8115109a 0x1624417816f02ae)) (q (w 0x17fc3b8879f0b56 0x1b34010874b0a1e 0xb140abc5a506fa 0x57c440874a82bf) (w 0x820abc18f02ae 0x1dc3a5415f8c12 0x16aa03bc5a506fa 0x57c2068077095a)))) (q (q (q (w 0x55c010850f0bfe 0x7540dd869680ef 0xc0c2c489e9084a 0x1be42d5800b05b6) (w 0x1d1a005c50f0bfe 0x160c2e882bb0432 0xdf428785ff11b2 0x55c03b800b0b4a)) (q (w 0x82005c0210e96 0x16941be800b113a 0x160c565871c8017 0x3da03bc5ff0ba2) (w 0x2c3af8077053e 0x1de2d2837d0d9a 0x110c206829f007d 0x1b3456586090b12))) (q (q (w 0x2c3af85a506fa 0x172005c02100ee 0x1414010403f8662 0x1de03d87a480bb) (w 0x820abc1dd0041 0x1c4010415f8336 0x41e083812b00e3 0x41a095c50d0041)) (q (w 0x6fc010410782ea 0x6660d180208307 0x7a2046c08d0e01 0x66e0ba81810c06) (w 0x820cfc46f0f2d 0x6f401041a383a6 0xf0c33c84a2834f 0x6ce37b80208357))))))) (q (q (q (q (q (q (w 0x6d63e08059010d 0x4341bf808d04a9 0x227a0dec0210c02 0x1bc20dfc5bb0b42) (w 0x10c183838b044a 0xb1408d81150616 0xecc50141c98186 0x16ec1b441d388aa)) (q (w 0x78624f874a83bb 0x796156804907f5 0x28920f4c50b1029 0x7ae0a9832913d6) (w 0x7220f9c1d70041 0x19dc12f86e902de 0x2caa103c3230632 0x81c1a3884b070e))) (q (q (w 0x65420b852503e2 0xcac191869b16b6 0x277430841958cfe 0x14ac4dd868308fe) (w 0xe841d284a683e3 0x5bc26f8a5303e2 0x65430186e9040f 0x82425583190cee)) (q (w 0xcac34d841716b6 0x65634a867f0646 0x840ca820705dd 0x12ac20b8b5b0412) (w 0xcac18c86770d36 0xd2422586950cfe 0x5320cac3230d2e 0x536301826300ba)))) (q (q (q (w 0x178442c89b310dd 0x534374866f08a2 0x290415a839b003a 0x168c33183470b66) (w 0xc6433b819509aa 0xd2422586950656 0xc8c33283230d2e 0x1c2c02d8348829b)) (q (w 0x16e1918697029a 0x19120a6c50f0041 0x23604680bd0a0a 0xc8c02d81958042) (w 0x81e0ca832280b7 0x82e02d804d0691 0x75c13080690039 0x81c0c489eb00c2))) (q (q (w 0x82c38580210a1e 0x33c34d42118646 0xc8c105870b06fe 0x1a6a067c05b0422) (w 0x19fc290820b89ee 0xdfc105421189e6 0x1b92105c0cf0cfe 0x82c3c3820f0dc6)) (q (w 0x81c06784f30422 0x16e0f5832300b6 0x56a067c15103e1 0xdac25284dd08fe) (w 0x2d7c06784b906e2 0x1a6c25584df14a6 0x18413081d70a0a 0x61c0b5811b003a))))) (q (q (q (q (w 0x5bc20e86650312 0x840c686950cee 0x1bb433f83190dd2 0xa4200ec0bd00b6) (w 0x62c00e80b30186 0x1c2a00ec0bd030e 0x76010801d0cea 0x28c19985b90731)) (q (w 0x2e0434a40cf8b32 0x1bd434c80cf02a3 0x1a5c27381170e16 0x7605e86e9003a) (w 0x19dc3fd80c302b1 0xbbc372810d0632 0x8400e8301011a 0x2f60868194811b))) (q (q (w 0x33e38581ed0041 0x2343878117069d 0x139c067415b803a 0x1c3c0ad86f50896) (w 0x24400ec01d011a 0x1e1c026834e811b 0x56434c408d811a 0x58c18c86770186)) (q (w 0x24409080208123 0x2360468695003a 0xb7408e8b291115 0xa0415d883f062e) (w 0x8412f8829031e 0x2cc0cd82670c06 0x14bc04584d08123 0x1a6404889228117)))) (q (q (q (w 0x1e1c02686970876 0x16c0468913037a 0x741c48395071e 0x16c194808a811b) (w 0x1a6403c89228117 0x234347805b0876 0x1c1c56f802080f3 0xe3c03c8697009a)) (q (w 0x1e600e8389072a 0xe4423882a90d2d 0x74193805b00f2 0xa240a8869880f3) (w 0x142405740918a1e 0x2343478091030a 0x13438380790d3a 0x741c4838f072a))) (q (q (w 0x1a5420786988123 0x2be19286770916 0xf6433889830d31 0x11ec25184a508d2) (w 0x3a4033884d015e 0xc6433b8ac10236 0x7403c869d02de 0x24434b808d0d1e)) (q (w 0x28841c68694819f 0x2bc0748119026a 0x129c1ed84a308f6 0x1a3c0b783190cee) (w 0x1e434e80b5011a 0x106423280910d2e 0x7419380cf0166 0x7a4010409180b6)))))) (q (q (q (q (q (w 0x33e02d8329015f 0x45402182c50139 0x19dc067867f0236 0x234347816f0632) (w 0x1e434e80910186 0x236074881280f3 0x1a6c045806d0cfd 0x23421985a30d32)) (q (w 0xe5428c8327064a 0x32c00e838f0712 0x1e408684470d02 0x7a433f406d8b4a) (w 0x16c19484fb0042 0x1a02036c06d0117 0x1a3a046c07903de 0x1b4489808d120e))) (q (q (w 0x741c78389072a 0x16740a4406d8042 0x14640368707011b 0xe3c1c4839500f2) (w 0x23428c406d803a 0x741c78389072a 0x45c121409180f2 0x33e08b835c813b)) (q (w 0x68200cc0190039 0x6041fa401d8b42 0x54624182648243 0x34a012c0c90049) (w 0x12ac13540c98196 0x56e12b802081a7 0x820b5c25d0041 0x984010418184be)))) (q (q (q (w 0x61e1278020830b 0x82039c0730041 0x6ec010406f80de 0x62e0ea80208313) (w 0xde2010c1db0041 0x27d410e418d8a2e 0x27742f285750556 0xb94198881f0f92)) (q (w 0x26ec0b483c2832b 0x168c34d8b5b0412 0xfc0ca83c103b2 0xe3434a898b0d32) (w 0x66c34783310116 0x45c03683190cee 0xe241c783950a32 0x1e4340867f0032))) (q (q (w 0x8a201fc0910f0e 0x1e434083190cee 0x2bc34c803f0d3a 0x133a01fc05b0652) (w 0x4740ab405b8332 0x16e0a9805a80db 0x30c162813d0391 0x15b2045c16100f3)) (q (w 0x6f43b1409182a6 0x7ea057c37f0da2 0x134a08ec15b030e 0x23d209ec531067e) (w 0x15ec07988e909b2 0x68602686ca832b 0x1074150804d0465 0x72606c803e8377))))) (q (q (q (q (w 0x19520eac12b114d 0x14c54b41d780e6 0x56c0ab404f809e 0xb4015882880a7) (w 0xb6037808e8057 0xc2047c4830385 0xea40fb40318b42 0x14d40ee85cd074e)) (q (w 0x154c24941c38b76 0x16840e183a7134a 0x23220ecc031052e 0x34410b81db82a6) (w 0x11d44c9875d08ce 0x1c232852f091a 0x7760b281d90062 0x76c0c788290e85))) (q (q (w 0x2694051875d01a2 0x1c232852f03ba 0x5940ec8031052e 0x3c00a80188063) (w 0x3a401d8992801f 0x1ad45504015892e 0x6625581c116b6 0x1440fd815f02ad)) (q (w 0xb5c5d7403b8312 0x62c03981ae80a3 0x6be44581b10042 0x14bc42983811069) (w 0xc3c15d83fc8383 0x11bc0e081af05ba 0x1d5c02e83ff01a2 0x1460c080510336)))) (q (q (q (w 0x1cc11c806d1419 0x55c0c583f30876 0x60400687990cbe 0xfc2028c05100ba) (w 0x102415d87af0656 0x20a40c783fd1162 0x1b60cd80d108de 0x6c40eb80e911e9)) (q (w 0x10ec49f81a3007e 0xf744a8892282af 0xfc35c80d9035f 0x55c030807300ea) (w 0x1e6421d810700b2 0x1443ab806d001a 0x702028c19b0302 0x68a036c17f09fa))) (q (q (w 0x8dc0c4840d009e 0x163c139803f0ba2 0x113c14a828d01c6 0x13e0c080f704ea) (w 0x55e02e81a708d5 0x4400b801b007d 0x12a453b856a8023 0x1742a78157030e)) (q (w 0x5fe53c8a248037 0x54c299815b0ae5 0x54c0cc84d28337 0xee01d818a8347) (w 0x1c60388073007d 0xe32039c5c90eb9 0x262c00c40bd817a 0x7bc05e81e08383))))))))) (q (q (q (q (q (q (q (q (w 0x17d40a980f883af 0x70619881c081f3 0x2f43ce879b0786 0x21c00180f915fe) (w 0x120ecc16903ae 0xf9c08b8aff017a 0x42002c1d703b2 0x168414b801d0386)) (q (w 0x96a0ebc00f0bea 0x5bc07c83c30382 0x75c366879d0ee2 0x21c2d2844703de) (w 0x11ec4b541c1800a 0xea40cd812f14da 0x1c0b282970022 0x94c1f384f30bea))) (q (q (w 0x4be00e85a10bae 0x45c09784f90f39 0x140e085a5088e 0x4be22681f4800b) (w 0x19b416f81451465 0x99c4b1812f1072 0xaf443b89ce825f 0x1fdc183830906ce)) (q (w 0xa2c4bf853f05ba 0x4bc25384a308f6 0x12ac5298b5f045e 0x1db43c980f90f1e) (w 0x99c52b85f50b42 0x2f43a4816909f2 0x2582097c0050f22 0x108c5584145840a)))) (q (q (q (w 0x6942558b5f047e 0xd442eb80f9049a 0x1db40b480f989f2 0x143c8812f0f1a) (w 0x1e4c03c81d6825f 0x1694223816f0eda 0x66e002812f0d96 0x5bc0cd80f90f19)) (q (w 0x1db43c8812f0d96 0x543a14005800a 0x744c08447017a 0xe6c05889a50696) (w 0x22843b0898b0032 0x16942fa82970062 0x13e403986e90eb2 0x16002875d0ec6))) (q (q (w 0x258425f88c3043d 0x3c1c6401585be 0x1b2c1c987488033 0xc64cd8004803b) (w 0x14180811700f5 0x210c00e40738062 0xd4427c81810bfa 0x1403987910f1a)) (q (w 0x57c02940058062 0xcac2c98094803b 0x42018c4d3099a 0xe0400340538922) (w 0x152c2fa81be800f 0xa6203dc00500e7 0x15ac1ef81d311f6 0x2e7435881850ae2))))) (q (q (q (q (w 0x1e6c19884fb0036 0x1b9c43a800708f6 0x152c2cf81170bea 0xf3c03d800500ba) (w 0x174128400780f6 0x1e0038005001e 0x17d40e184930021 0x69c010401b852e)) (q (w 0x186a010c05d030e 0xd7c0c1806f0216 0x56c0d8848080f7 0x1de424c84911116) (w 0x17d4373887505ba 0x3c02e854b0b3e 0x11840038749000a 0x1022003c00f000a))) (q (q (w 0x171204ac28302f6 0x154c1d340b184e6 0x6e2d081650036 0xebc3a382bb04e1) (w 0x11dc05484130166 0x3e64448a7c817b 0x6dc085c4750021 0x4be2d080a3052e)) (q (w 0x56e0cc815303e5 0x1d0a0bdc16d080d 0x1e60b0800300f2 0x5f40b0c40b0545) (w 0x3c09780068307 0x69606f803e8337 0x1e620cdc4970335 0x1e620d3c76b03de)))) (q (q (q (w 0xc7405b41bf88de 0x28840358637026a 0x960318025090a 0x12941ec837100a9) (w 0x1d441ab804480ab 0x10841a580250776 0x2ba420e847b085e 0x19c3e280e90786)) (q (w 0x152012c0cb0236 0x142012c0250c2e 0x1b640d3800f0c06 0x14441fe40458336) (w 0x406888b10c1e 0x18e4443849d00fa 0xf0c001866d1442 0x6022847f090a))) (q (q (w 0x1d9416e81750969 0x1d4436983050bc2 0x114000851b0a2e 0x8f418b4001801e) (w 0x5e43018097096a 0x600088ea808b 0x1ef40df8a1107f5 0x19c03183c3004a)) (q (w 0x43406184470236 0x60cd85a50002 0x9616286c701d5 0x1460cd8799094e) (w 0x27e202ac00f0101 0xb845c380bb0406 0x14418380f5093a 0x1543ae82c50ede)))))) (q (q (q (q (q (w 0x287c242865b0c62 0x2634426876d0f26 0x128a028c19b0f32 0x960cd8799004a) (w 0x61401280450eb9 0xf5c1ee86af00ea 0x960078051094a 0x1b2c06181590e91)) (q (w 0x1e643c9876d004a 0x1d42000c19b0002 0x9628d8517060a 0x79416e86030625) (w 0x1160a386d302ba 0x18a4204802b0c15 0xc0248b110082 0x1d5a015c0bf04ce))) (q (q (w 0x1543a140418336 0x58c00081690d86 0x5a400040518002 0xb740b5830c80c7) (w 0x157c01586b90576 0x10740df81a702ce 0x142015c15d0336 0xcea035c0010286)) (q (w 0x79420483e90592 0x51c068889b0abe 0x15403ec0030eca 0x144031802b00d6) (w 0x112040c41d0002 0x2243a3816b0576 0x1ac03e808101a2 0x144000841d0056)))) (q (q (q (w 0xae000816300c6 0x5a436580550eb9 0x6000802b02c6 0x3c3a189d300d9) (w 0x40f7895d121a 0x34429780948057 0x11627983e708de 0x14632f818f0469)) (q (w 0x14429c80550321 0xac57f8267008a 0x12dc3d440518002 0x197c001822911a6) (w 0x11402888d7031e 0xae000802b04ce 0x2b444082c50eb9 0x1d2432f8381031e))) (q (q (w 0x1e442d184af02ae 0x4015897109f2 0x28c0e74001801e 0xae00785a1036e) (w 0x242022c92b0d6d 0x1b1c3aa40518a5e 0x1e5c01587c1058a 0x18e046846508de)) (q (w 0x20a035c9830851 0x1ee40ac407d892a 0x30c0b187850103 0x23436b87550107) (w 0x24401587c08123 0x2340cf808d08ca 0x2564cd87c08123 0x73455f81070391))))) (q (q (q (q (w 0x10743cb83f314f6 0x244232846f021a 0x24432c80630ed2 0x1d54041809480c7) (w 0x125c09740838dae 0x1da416286c70f82 0x281c0154091801e 0x2bfc3cb402b852e)) (q (w 0x2463b48091012b 0x107407e809f0295 0x10c033878500c6 0xb140b78acf0236) (w 0x20c3b480910186 0x3c0fd40438dae 0x20e007873c80c7 0x1dd2048c00f04b1))) (q (q (w 0x3c1d3409f801e 0x2e600780b8816f 0x114a05fc00f1039 0x3c22d40cb801e) (w 0x2b600780ac81a3 0x4b207ac00f036d 0x3c27740fd801e 0x476007811c820f)) (q (w 0x1b201dc00f0075 0x3c027406d801e 0x3e007801a809f 0x1fd41da80d900e1) (w 0xb14363401b820a 0x10c02a8768825b 0x2ec06680088087 0x1b1c3e0400984ce)))) (q (q (q (w 0x10c04a82c50056 0x1d52015c08d0eaa 0x1b5c01587a31516 0x15cc1d58b9e8087) (w 0x46a04ac6a10ad6 0x30c0b78483006a 0x10a01acae301da 0x27a076c76900aa)) (q (w 0x11e1888315008e 0xd9405680831331 0x1f0409680ec825f 0x51e06c81a48287) (w 0x216a0a1c1430ea9 0x217403187070562 0x3d405f87310b0e 0x2a1c05185bb100e))) (q (q (w 0x50c29180bf8bea 0xee207ac47b01da 0x41c1ef8085005e 0x17d405180bf140e) (w 0x5cc23d8143030a 0x45c3cb80f50d6e 0xbe021802b0f46 0x28c2898a2b017d)) (q (w 0x1e5c0b48143005e 0xac3d180ed022e 0x24416b8082805f 0x4b43a74043808e) (w 0x1dac0de86d8808f 0x1b2c0de875c8123 0xbc015800a817f 0x3d61be86cc81db))))))) (q (q (q (q (q (q (w 0xbc0a48a8b1635 0x5dc021414381da 0x3b457081428087 0x10c0bd86a68287) (w 0x17fc06181430e86 0x3cc43f4143805e 0x343ab818b04ce 0x3b40a681810366)) (q (w 0x2a2c076414b805e 0x50c0a5874302cf 0x52e08b80ec8287 0x162c51241438286) (w 0xc01a416b94e2 0xd607681430ea2 0x25bc07e85510215 0x28c08180a30b32))) (q (q (w 0xbc3a480350eae 0xbc2ff814b02ce 0x3b611684e0806b 0xdfc05780470f6d) (w 0x16c2023c02f006a 0x2be54985850f2a 0x1a7a07ec5ff005d 0x1b1424180430266)) (q (w 0x24407e85b1087e 0x3d4017814d017e 0x1b0a048c02b006a 0x53458686d906a6) (w 0x3d40488047005e 0x2fe07e802b006a 0x2fc3cc83530e91 0xd407a80470122)))) (q (q (q (w 0x45c01781b30056 0xae015803501ea 0xbe001816302b1 0x11ec20f40358186) (w 0x4015404794d2 0x2fe2d1874e8123 0x1d0a07ec13f0065 0x44407e407980f2)) (q (w 0x5b41ee804681fb 0x10e3018042808f 0x1e32081c1630235 0x1e2088c02b0002) (w 0x30c0bd86a70086 0x66c3ce4035806a 0x10c35c40798f6e 0x1dc015819b067a))) (q (q (w 0x22c3b540c38602 0x1d7a09fc02b0336 0x22e061813f0116 0x22a020c0410e95) (w 0xdda01ac0350006 0x15a025c1190096 0x1ef401287650086 0xac01a879f0336)) (q (w 0x15e01581bb006b 0x22e3b5819b0ebd 0x5fa023c069008d 0x66c3de406982a6) (w 0x44c08140c38f3e 0x79c27c88830af6 0x43a081c02b06a2 0x23c2d389470a82))))) (q (q (q (q (w 0xeec55684f90906 0x40c0158a3706a2 0x12ac31c8338811f 0x19c08986130afa) (w 0x1f3c08a811b01e2 0x58c0158aad09f2 0xfb44e6818c80cf 0x23a44a3892907ee)) (q (w 0x13e40798b51032a 0x40e0158aad06a2 0xfb41e280ed0319 0x251c4a589290af6) (w 0xac556835109f2 0x3f40e88b6281db 0x31c08180ed01e2 0x21c1a8808f00ce))) (q (q (w 0xd404e802b09f2 0x19b201ac02b00ae 0x21344c68a1f0856 0x15c021808880af) (w 0x1b4c001864f0087 0x6c4137801080cf 0x2b414d847708ea 0x15a047c22105d6)) (q (w 0x11d4056409d82d2 0x12bc297815705da 0x2b62d1805d014e 0x10e36980030085) (w 0x190a033c03500cd 0xa6c02481b90086 0x244047806705d2 0x1b64361826700ba)))) (q (q (q (w 0xac01a86d10336 0x10e01a86cd0d8a 0x19e30180ad00d9 0x64c036c2c91101) (w 0xd436180670d9e 0x1b3436886c50086 0x27408f4043806a 0x1b4c0018067858a)) (q (w 0xd4366819b0db2 0x25da047c02b0086 0x1b0c056c2c301ce 0x66c36c808f018f) (w 0xac02180350d9a 0x552021c03500be 0xa7424a808501d2 0x11d416e80110566))) (q (q (w 0x26c097831308ee 0x15c309815d0112 0x1b643698003090e 0x99c30180350336) (w 0x16d411782bb0056 0xaec03486cf0956 0x6044148747031e 0x13e410680910c06)) (q (w 0x66c36c86c50086 0x17e13380350056 0x14fc1aa87cd07f1 0x14bc05d80cd0ad6) (w 0x1b4c00186cf02a6 0xac01a804309f2 0x3345a18008810b 0x1b6436980030176)))))) (q (q (q (q (q (w 0xac01a86cd0336 0x17c04284ab045e 0x180c0c08267041a 0x1b64362804309f2) (w 0xd401586cd0336 0x1b6202fc0350d86 0xac366819b025a 0xd4361803500be)) (q (w 0x27c2aa80fe80bf 0x1a409e816b0ad6 0x64c36781530a5e 0x180c0c08035031e) (w 0x1b0c036805e80d3 0x17c366809100d2 0x17a034c0350d8a 0x66c36c8069018e))) (q (q (w 0x17e01a86cd0056 0x13e402f80870341 0xd601a802b0086 0x225a021c4770215) (w 0x1e6a02fc2e5018a 0x1e7a034c7af0336 0x1c115406d819e 0x21e0038798810b)) (q (w 0x434001800915f5 0xb940248267006a 0x226026802a8013 0x2e74047c2d90d4d) (w 0x51c082843108f6 0x168c21d83f303be 0x24604480350e96 0x99c13f818f0cbd)))) (q (q (q (w 0x2b1a04fc091058a 0x11ec21d83f30b46 0x9243738b9d0f4a 0x89416e834d0ca6) (w 0xd40b4876f029e 0x244061826712c6 0x27c03482c50056 0x242034c02b0112)) (q (w 0x6a034c069025a 0x41450a401b8876 0x77c0a384150086 0x1d7c21d83f30b46) (w 0x1a60448069006a 0x1a4048c0550069 0x4e42fd879a80d3 0x2ac0c7805f0cbe))) (q (q (w 0x12408880c9059a 0x8ac17280ad0c8e 0x43402e806d079e 0x1a426a8007006a) (w 0xac03480010056 0x401581e10122 0x52024c02b00d2 0x2204014814f0176)) (q (w 0x99c00182c50502 0xac02480790f3e 0x7fc31d40158112 0x1d7c00a82c31102) (w 0x5d41e640158112 0x1d2c01a8089002a 0x120c29e40158112 0x54004875e80bf))))) (q (q (q (q (w 0x78401a80550112 0x6d43cc40158056 0x78427c805e80d3 0x1694034802b0352) (w 0xac0248015000a 0xac0f08015097a 0xd402a83ce800b 0x184a002c015000a)) (q (w 0x193c10f84bf13c6 0x2ec18582df03fe 0x1ef40018169029e 0xa43db826714ae) (w 0x22c16288810e8e 0x107402080490336 0x1aa200ac02b000a 0x1c403a80d9035e))) (q (q (w 0xd4002843b00c2 0x5cc328837280bf 0x10ec49181250656 0x2c942e94061820a) (w 0x5c15d80431506 0x37c0a38747101a 0xd2c05e80610166 0x10ec218842f0b06)) (q (w 0x5e01a810507e6 0x6140b983b10059 0x2a43548413028e 0x125451381330086) (w 0x10ec02f801708f6 0x1d0c01a800507e6 0x107400a8009002f 0x2cc0474009800a)))) (q (q (q (w 0x19c01a8285048e 0x41451481690616 0xc00b80250012 0x5400280350876) (w 0xac00080048013 0x4b448640098012 0xf8c00480490056 0x164004802b0092)) (q (w 0x140cd80490012 0x6c00040098056 0xac01a8009000a 0x1ebc41087b68003) (w 0x54c1e38a24800b 0x407080010332 0x18c00080b08013 0x29c0ab805b1262))) (q (q (w 0x42d184af026e 0x2ab401c818c802b 0xd444cb82e303c6 0x5e079812909f2) (w 0x27436380f90611 0x13a00dc2e502d2 0x6c362802b8c06 0x66400a80a10da2)) (q (w 0x66c36c86d30006 0x24000804d0d9a 0xa4a016c0090d86 0xd600085d30822) (w 0xd2c33381350065 0x2d421b86490ce2 0x1ad44c6884d0182 0x58c017807d0212)))))))) (q (q (q (q (q (q (w 0x1b1c3b283e30ec6 0xc1f983ff0966 0xcac2548585002a 0xd407b82bb0686) (w 0x54c512858b0b26 0x40cc852f0346 0xf5c29f80508067 0x10dc1a5837309ba)) (q (w 0x1402c807d038e 0xd405b81870066 0x164c254832b0686 0x28940d185850b16) (w 0x12cc2978153002a 0x40cd83f30332 0xc01280e4800b 0x16002802c8067))) (q (q (w 0x61c0c4806f02b5 0x86c02540398002 0x19c431981350262 0xb84426898d070a) (w 0x26c3a1816901aa 0x1a9c35a8039007e 0x1d3c020890d008e 0xaec07b80b70006)) (q (w 0x12a41958343006a 0x68c2c2858b0b26 0x14bc0a98015144a 0x41f98199009a) (w 0x1601680050ea2 0x175400d84350f49 0x13e401a80f7016e 0x6a42c2858b0b26)))) (q (q (q (w 0x54c32f8a250346 0x1dc403681990a5e 0x784000804d000a 0x40154005800a) (w 0x164c0d68034802b 0x54c0d18a250b16 0x6643b482e50a5e 0x1d5400787c10002)) (q (w 0x6e002800103aa 0x6c00081990029 0x1b5c5c08754802b 0x1400a87a30012) (w 0x254168811c8037 0x14bc0a985f502ca 0x2aa43aa402b8002 0x1114015402d8166))) (q (q (w 0x6c3e080150012 0xa5200dc0050ed2 0x407b8199005a 0x2436b87a30036) (w 0x2ba002c015000a 0x16002812b0bfe 0xc2004c39f0231 0x162c0d6800108be)) (q (w 0x1b2a00ac52f144a 0xec01f80d7119e 0xb44059803d030e 0xef41e3832b016e) (w 0x142978a250346 0x6e00081530332 0x1c3cc82e50389 0xa4c1678b6a8057))))) (q (q (q (q (w 0x28940d185930056 0x66400284b30fde 0x52015c00102a6 0xac0a9819905ca) (w 0x1ef411440158002 0x14003802b002a 0xae00280ea802b 0x129c24288a90045)) (q (w 0x1d44020802b0946 0x1400180150e92 0x5600d810d02de 0x45c0038b810f31) (w 0x1d5c0a885008047 0x1c01187490ea2 0x56002801b002a 0x14011c1990759))) (q (q (w 0xae002875d0002 0x6641d687650451 0x1400180150056 0x1d0a015c0010036) (w 0x54002802b0046 0x58c04040158002 0x45c00787a28047 0x1f0400080050f2e)) (q (w 0x143cb82130046 0xc00d8755021a 0x144ec400f802a 0x45c0054005801e) (w 0x56000828c801f 0x36a00dc00101ad 0x407140238002 0xb600081968057)))) (q (q (q (w 0xb42018c00104e5 0x407b40358002 0xf600088328073 0x2da024c0010721) (w 0x418d404b8002 0x14600083ee809f 0x2e200cc0010031 0x446a40598002)) (q (w 0x17e000844e80b7 0x342030c0010195 0x40e540678002 0x1b6000893480d3) (w 0x382037c00104e9 0x425640718002 0x1f6000812080f3 0x4a040c00102bd))) (q (q (w 0x400e40138002 0x6000803a803b 0x1e5a01dc00f06c1 0x6c01f4087810e) (w 0x216042803a8037 0x5a404e80fb029d 0x22e369808985ca 0x10ec082845d1419)) (q (w 0x141f980710092 0x22e001808b0093 0x22e04580490d85 0x22c3c980890e91) (w 0x12436b408b8006 0x1d2c3cf8088811f 0x1b12045c0030116 0x22c3ae875f0092)))))) (q (q (q (q (q (w 0x194c0b880648117 0x192c30880ef1306 0x9410082bf0b2a 0xb9442a83070af2) (w 0x12ec19a802c80cb 0x29f44d985750972 0x114418380a5137e 0x1a1c31c816f109a)) (q (w 0x16fc15b82b88123 0x55c02580630062 0x12a4255874f017e 0x29f40fe8277040a) (w 0x24416e82e7170e 0x1d343a8895d013a 0x141f980030066 0x2463dc80e48067))) (q (q (w 0x2134060806b024d 0x2443aa406b805e 0xce04580030066 0xc01980650e91) (w 0x1d2a019c08b02de 0xc0b7803300ca 0x2d403540338116 0x1d0c0b18765005e)) (q (w 0xbe001808b0066 0x8e011802b007d 0xae00180250111 0x1a1c45c85a90801) (w 0x129c24289cb0cda 0x3ac0b4898d14da 0x941ff802b0e9a 0x96002802f0006)))) (q (q (q (w 0x14012802b12b9 0xae23681f8804b 0x48c03f80370035 0x5cc03a80970132) (w 0x11cc1eb86b7030a 0x1b5c082846f094e 0x6e012802f02d2 0x15e441c8337119d)) (q (w 0x1b1c15f82c70612 0x216410989fd090a 0xb9400d810d02de 0x943aa87b90f5a) (w 0x6e0028003005e 0x184402b813b0339 0xb411086350c72 0xa410482bb0096))) (q (q (w 0x374448804f1162 0x1d943b081911142 0x1d0c001800508de 0x6e017801b0ed2) (w 0x1d7c3cf87710111 0x6e00d874b0036 0x9601c81810745 0x20429b862f0029)) (q (w 0xe430180250106 0x2a00dc01b002b 0x1da2005c01b011a 0x2c241804d06c6) (w 0x10741b183ce8037 0x6e00d800b0906 0x12c031803100d1 0x7602e8021003a))))) (q (q (q (w 0x5a400e81010089 0x120c02687690f6a 0x76002800b0036 0x1e44172805d0c8d) (w 0x86005841d079e 0x84026801d0dad 0x6e00581170036 0x45c20e8b810835)) (q (w 0x745c08768803b 0x1d5200dc00b0036 0x6e005801b0942 0x2c34172884f0da1) (w 0x120c0a685ff00b6 0x7600d800b06fe 0x3cc241887100b5 0x7600d801d0016))) (q (q (w 0x7401383630eb9 0x6c00785a50906 0x1b0a00ec00b083a 0x1d240a685ff161a) (w 0x6144bc89108043 0x129409983d70d4e 0x5240b18b1b0e9a 0x140058483029a)) (w 0x1074007801d0042 0x5c00b0036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1044937379943841927),(1,67),(2,229),(3,17114497145),(4,9150233644879124307990),(5,1572991),(6,139649050722388),(7,16711860309),(8,14631420108),(9,31435797935126604023341081),(10,193),(11,311997463706380300447109275673),(12,2089175),(17,14295408774),(19,116556286443604),(21,468429892288618528),(26,1548475),(29,117661972234325),(30,1116976830227611732),(31,9798992004),(32,69277353426998),(33,14832804046),(35,9076766473640684494865),(36,14430150809),(37,1548462),(38,14295179351),(40,2089133),(41,140202699505868),(42,1581209),(44,17114341536),(46,1908967),(47,16577429668),(48,17114579164),(51,17114579092),(54,10773366968939539103748),(55,117110606168211),(56,14295441557),(57,17114652887),(59,117656200593472),(60,16577233044),(61,127008022601863),(62,17114775745),(66,117661972283477),(67,136353669955668),(70,2040023),(71,1117010919383040024),(73,2150158270771006118240176891420676),(81,17114505421),(97,69277353599062),(105,4464575992126815543303),(106,35738289143833),(122,117655797940248),(131,140754602811564),(139,712789),(160,83571004596248),(162,8194355954599401345564717844193329),(164,2040054),(166,2040041),(176,14942159967518860713990),(190,30238717452295),(193,1823994136660017177),(194,1450129),(195,1450159),(205,17114521721),(213,2555846081157053626461673446981664),(217,2089209),(223,139652204839005),(240,14362288182),(301,125358687854692),(315,35738154827801),(432,136353804877944),(459,10847144912743133528070),(623,3837386693622905561120),(649,1148554259388268664),(828,311992929939422362203222278210),(965,1144039658134085701),(1002,1144039658134380649),(1043,9371972879436846129237),(1061,125358352932996),(1062,630816),(1221,6107603012),(1229,17114521793),(1266,990910129817288852),(1279,127008023109777),(1313,57179906801696),(1319,130307430326404),(1321,468430992672677920),(1334,6308929601),(1342,1819512527936528430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721609 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1d5200dc1410dad 0x54005401d83c2 0x1412d87ac8017 0x4e19880128043) (w 0x1b5a012c0030305 0x82014c76900aa 0x143d687af0336 0x66c36c40218016)) (q (w 0x1264029402d8d9a 0x1c43d280670146 0xb2017c00b0092 0xbe017802d8016) (w 0xbe017808f01e9 0x1f0403380a30a25 0x6c026803d0016 0x262a00dc3ff005e))) (q (q (w 0xac52986790f16 0x13d4003816914da 0x45c25580030186 0x2c00d8021010e) (w 0x643e0402b800a 0x6c04380850056 0x51406a401b8016 0x34c0b08a7d04ee)) (q (w 0x13d4255816f09be 0x182015c00b0186 0x41c02180110922 0xbe05185f500a2) (w 0x2c001802b0081 0x107400b801c8057 0x6c01080030056 0x643d140178016)))) (q (q (q (w 0x6600580170f82 0x6420e802f06c1 0x5e00580170f82 0x1bc2b6854f0095) (w 0x1401f884b149e 0x112404983968033 0xd0403680110afa 0xcac5218019003e)) (q (w 0x27fc0c2804313ca 0x9431c864300ba 0x1ae403d8023109a 0x1f540b7804702fa) (w 0x168c043800d07e6 0x1ef400b87b70f4a 0x46002800b0f5e 0xb43d28049010d))) (q (q (w 0x290c0d540198016 0x1ef44c581bf02d2 0x1f543c5800b07fe 0x1400580030032) (w 0x443ea80128033 0x1ebc3ab80030032 0x21a001c0050016 0x209a008c00b009a)) (q (w 0xc00880050016 0xc01780068007 0x5c03987b48007 0xc00587a30f82) (w 0xc01787c0800b 0x107404240118016 0x1400b8011004e 0x2001c00b0006))))) (q (q (q (w 0x8c0258035030e 0x5340a4807900be 0x2c3cc800d0006 0x3a000c0030366) (w 0x60018001011a 0x2c00080150ed5 0x66c02680768007 0x1600580030002)) (q (w 0x43b4899b0005 0x5dc0798008801b 0x16400687a302ba 0x1401487690eaa) (w 0x2c04380030002 0x1c4cd8768800b 0x14000800307fe 0x141ff80070076))) (q (w 0x6cc3b540058006 0x60058001000a 0x4002859900f9 0x6) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h20 h28 h36 h44 h48 h58 h59 h62 h64 h78 h79 h91 h92 h100 h112 h120 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721609 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1078 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 Z3303 126)⟩,⟨Z333,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u48 Z2387 48),Z3774⟩,⟨Z542,Z1606,Z2677,Z4004⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4093⟩⟩,⟨⟨(R u1 Z36 1),Z1129,Z2188,Z3378⟩,⟨(R Z429 u137 137),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3899⟩,⟨Z606,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),(R Z4027 u20 20)⟩,⟨Z923,(R u37 Z1908 37),(R u121 Z3037 121),Z4128⟩⟩,⟨⟨Z88,(R u85 Z1171 85),(R (R Z2270 u100 100) u112 112),Z3501⟩,⟨(R u14 Z470 14),(R u14 Z1506 14),Z2568,Z3923⟩,⟨(R u14 Z684 14),Z1756,Z2823,Z4049⟩,⟨(R Z983 u91 91),(R u37 Z1969 37),(R u121 Z3143 121),Z4166⟩⟩,⟨⟨Z141,(R u120 Z1227 120),(R u101 Z2322 101),Z3611⟩,⟨Z501,Z1557,(R (R Z2618 u59 59) u179 179),Z3984⟩,⟨(R u14 Z789 14),(R Z1812 u100 100),(R u120 Z2889 120),Z4071⟩,⟨(R u21 Z1046 21),(R u120 Z2053 120),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1083 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u79 Z344 79),Z1322,Z2399,Z3817⟩,⟨(R u79 Z551 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2684 120),Z4011⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u121 Z2938 121),Z4101⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1140 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3424⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),Z2488,Z3903⟩,⟨(R Z615 u92 92),(R u101 (R u65 Z1704 65) 101),(R (R Z2775 u56 56) u62 62),(R Z4033 u20 20)⟩,⟨Z929,(R u101 Z1933 101),(R Z3099 u122 122),Z4142⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1205 u20 20) u56 56),Z2276,Z3519⟩,⟨Z474,(R u14 Z1517 14),Z2586,Z3927⟩,⟨(R (R u14 Z693 14) u142 142),(R Z1762 u100 100),(R Z2830 u56 56),(R Z4054 u91 91)⟩,⟨Z1018,(R u101 Z1986 101),(R u126 Z3200 126),Z1018⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1242 57),(R u48 (R u14 Z2333 14) 48),Z3641⟩,⟨Z512,Z1566,Z2642,Z3988⟩,⟨(R u48 (R u14 Z793 14) 48),(R u36 Z1821 36),(R u120 Z2906 120),Z4076⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),Z3259,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1104 85),Z2161,Z3323⟩,⟨Z401,(R (R Z1338 u92 92) u122 122),(R u79 Z2424 79),Z3824⟩,⟨Z567,(R Z1655 u92 92),(R Z2697 u100 100),(R Z4017 u20 20)⟩,⟨Z900,(R u101 Z1895 101),(R u121 Z2942 121),Z4117⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1144 21),Z2219,Z3446⟩,⟨Z455,(R u85 Z1481 85),Z2537,Z3908⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1726 36),(R u120 Z2791 120),Z4037⟩,⟨Z936,(R u101 Z1938 101),(R (R Z3104 u92 92) u122 122),Z4148⟩⟩,⟨⟨(R u65 Z117 65),Z1216,(R u37 Z2290 37),Z3525⟩,⟨(R u14 Z478 14),(R u126 Z1533 126),(R Z2592 u122 122),Z3933⟩,⟨(R u79 Z759 79),(R u36 Z1773 36),(R u120 Z2840 120),(R Z4059 u91 91)⟩,⟨Z1031,(R u101 Z1997 101),(R u126 (R Z3207 u122 122) 126),Z1031⟩⟩,⟨⟨Z175,Z1256,(R u48 (R u14 Z2344 14) 48),Z3665⟩,⟨Z521,(R u79 Z1582 79),Z2646,Z3992⟩,⟨(R u48 Z797 48),(R u36 Z1831 36),(R u120 Z2910 120),Z4083⟩,⟨(R u85 Z1065 85),(R u57 Z2083 57),Z3263,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1109 85),(R Z2168 u122 122),Z3328⟩,⟨Z405,Z1358,(R u79 Z2428 79),Z3866⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1659,(R u37 (R u21 Z2719 21) 37),(R Z4021 u20 20)⟩,⟨(R Z906 u20 20),(R u101 (R Z1904 u69 69) 101),(R u121 Z3026 121),Z4123⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),Z2252,Z3495⟩,⟨Z463,Z1496,(R (R Z2562 u58 58) u178 178),Z3917⟩,⟨(R (R Z669 u69 69) u78 78),Z1730,(R u120 Z2795 120),Z4043⟩,⟨(R Z959 u20 20),Z1958,(R Z3129 u62 62),Z4156⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R u101 Z2311 101),Z3551⟩,⟨Z489,(R u126 Z1544 126),Z2610,Z3939⟩,⟨(R u79 Z775 79),Z1791,Z2850,Z4065⟩,⟨(R Z1039 u92 92),(R u48 (R u36 Z2016 36) 48),Z3225,(R Z1039 u92 92)⟩⟩,⟨⟨(R u14 Z261 14),(R Z1282 u91 91),(R (R Z2377 u78 78) u112 112),Z3752⟩,⟨(R Z533 u15 15),(R u79 Z1589 79),(R u36 Z2655 36),Z3998⟩,⟨Z820,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2925 57),Z4089⟩,⟨(R u85 Z1073 85),(R u121 Z2102 121),(R u120 Z3295 120),(R u85 Z1073 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1079 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R u120 Z3305 120) 126)⟩,⟨(R u79 Z334 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u48 Z2388 48),Z3810⟩,⟨(R u79 Z543 79),Z1609,(R u120 Z2678 120),Z4006⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1882 37),(R u121 Z2935 121),Z4094⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3412⟩,⟨(R u65 Z434 65),Z1447,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R Z3900 u20 20)⟩,⟨(R Z612 u92 92),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),(R Z4028 u20 20)⟩,⟨Z924,(R u37 Z1910 37),(R u121 Z3039 121),Z4130⟩⟩,⟨⟨(R u1 Z90 1),Z1180,(R (R Z2271 u100 100) u112 112),Z3505⟩,⟨(R u14 Z471 14),Z1511,Z2579,(R Z3924 u91 91)⟩,⟨(R u14 Z687 14),Z1758,Z2824,(R Z4050 u91 91)⟩,⟨(R Z984 u91 91),(R u37 Z1970 37),(R u121 Z3144 121),(R Z984 u91 91)⟩⟩,⟨⟨(R u36 Z150 36),(R u120 Z1228 120),Z2325,Z3612⟩,⟨Z505,Z1558,(R (R Z2619 u59 59) u179 179),(R Z3985 u91 91)⟩,⟨(R u48 (R u14 Z790 14) 48),(R Z1813 u100 100),(R u120 Z2890 120),Z4072⟩,⟨(R u21 Z1048 21),(R (R Z2059 u100 100) u112 112),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1084 21),Z2154,Z3319⟩,⟨(R Z349 u69 69),Z1331,(R Z2408 u15 15),Z3820⟩,⟨(R u79 Z556 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2686 120),Z4012⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R u121 Z2939 121),Z4102⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1141 21),Z2213,Z3425⟩,⟨(R u65 Z446 65),(R u21 Z1461 21),(R u57 Z2490 57),Z3904⟩,⟨(R Z616 u92 92),Z1712,(R (R Z2777 u56 56) u62 62),(R Z4034 u91 91)⟩,⟨Z930,(R u101 Z1934 101),(R (R Z3100 u92 92) u122 122),Z4143⟩⟩,⟨⟨(R u1 Z103 1),Z1213,(R u37 Z2278 37),Z3521⟩,⟨Z475,(R Z1522 u62 62),(R Z2588 u122 122),Z3929⟩,⟨(R (R u14 Z694 14) u142 142),Z1765,(R u120 Z2837 120),(R Z4055 u91 91)⟩,⟨Z1022,(R u101 Z1987 101),(R u126 Z3204 126),Z1022⟩⟩,⟨⟨(R Z162 u20 20),(R u57 Z1245 57),(R u14 Z2336 14),Z3644⟩,⟨Z515,Z1571,Z2643,Z3989⟩,⟨Z794,(R u36 Z1822 36),(R u120 Z2907 120),Z4078⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),Z3260,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1105 85),(R Z2164 u122 122),Z3325⟩,⟨Z402,(R Z1339 u122 122),Z2425,Z3825⟩,⟨(R (R Z587 u44 44) u140 140),Z1656,Z2700,(R (R Z4018 u20 20) u91 91)⟩,⟨Z901,(R u101 Z1896 101),(R u121 Z2943 121),Z4118⟩⟩,⟨⟨(R u65 Z64 65),(R Z1154 u151 151),Z2220,Z3449⟩,⟨Z459,(R u85 Z1487 85),Z2541,Z3912⟩,⟨(R u79 Z656 79),(R u36 Z1727 36),(R u120 Z2792 120),Z4039⟩,⟨Z954,(R u101 Z1939 101),Z3105,Z4149⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1217 120),(R Z2299 u173 173),Z3545⟩,⟨Z479,Z1537,(R Z2593 u122 122),Z3934⟩,⟨(R u79 Z771 79),(R u36 Z1774 36),(R u120 Z2841 120),(R Z4060 u91 91)⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),(R u126 (R Z3209 u122 122) 126),(R Z1036 u92 92)⟩⟩,⟨⟨Z181,(R u121 Z1268 121),(R u14 Z2347 14),Z3666⟩,⟨Z522,Z1583,Z2647,Z3995⟩,⟨(R u79 Z808 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2911 120),Z4084⟩,⟨(R u85 Z1066 85),(R u121 Z2093 121),(R u126 Z3291 126),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1110 85),(R Z2169 u122 122),Z3352⟩,⟨Z406,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2429 u112 112),Z3868⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),(R Z4023 u20 20)⟩,⟨Z920,Z1905,(R u121 Z3027 121),Z4125⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),Z2253,Z3496⟩,⟨(R u14 Z465 14),Z1500,(R (R Z2563 u58 58) u178 178),Z3920⟩,⟨(R u14 Z672 14),Z1732,(R u126 Z2796 126),Z4044⟩,⟨Z968,(R u37 Z1959 37),(R u126 (R u121 Z3132 121) 126),Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1223 120),(R u101 Z2316 101),Z3560⟩,⟨Z495,(R Z1547 u78 78),Z2613,(R Z3981 u20 20)⟩,⟨(R u79 Z776 79),Z1808,Z2852,Z4066⟩,⟨(R Z1040 u92 92),(R u48 (R u36 Z2022 36) 48),Z3227,(R Z1040 u92 92)⟩⟩,⟨⟨(R Z270 u5 5),Z1288,Z2382,Z3753⟩,⟨(R Z534 u15 15),(R u79 Z1595 79),(R u36 Z2661 36),Z4001⟩,⟨(R (R Z829 u78 78) u112 112),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2926 57),Z4090⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),Z3297,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1080 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3308 120)⟩,⟨(R u79 Z335 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u48 Z2390 48),Z3813⟩,⟨(R u79 Z545 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2680 120),Z4007⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z4097⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1131 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3417⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3901⟩,⟨Z613,(R u101 (R u65 Z1698 65) 101),Z2753,(R Z4029 u20 20)⟩,⟨Z925,(R u37 Z1913 37),Z3052,Z4132⟩⟩,⟨⟨(R u1 Z91 1),Z1182,(R (R Z2274 u100 100) u112 112),Z3506⟩,⟨(R u14 Z472 14),(R u14 Z1512 14),Z2580,Z3925⟩,⟨(R u14 Z690 14),(R Z1760 u100 100),Z2826,(R Z4051 u91 91)⟩,⟨(R Z988 u91 91),(R u37 Z1972 37),(R u121 Z3150 121),(R Z988 u91 91)⟩⟩,⟨⟨Z152,Z1235,Z2329,Z3613⟩,⟨(R Z506 u78 78),Z1560,Z2639,(R Z3986 u91 91)⟩,⟨(R u14 Z791 14),(R Z1814 u100 100),(R u120 Z2898 120),Z4073⟩,⟨(R u21 Z1050 21),Z2064,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1085 21),Z2156,Z3321⟩,⟨Z353,(R (R Z1336 u92 92) u122 122),Z2420,Z3821⟩,⟨Z565,(R Z1653 u92 92),Z2688,Z4015⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R u121 Z2940 121),Z4114⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1142 21),Z2217,Z3427⟩,⟨(R u65 Z449 65),(R Z1470 u157 157),Z2511,Z3905⟩,⟨(R Z617 u92 92),(R u36 Z1723 36),(R Z2778 u62 62),Z4035⟩,⟨Z932,(R u101 Z1936 101),(R (R Z3101 u92 92) u122 122),Z4145⟩⟩,⟨⟨(R u1 Z104 1),Z1214,(R u37 Z2281 37),Z3522⟩,⟨(R u14 Z476 14),Z1527,(R Z2589 u122 122),Z3930⟩,⟨(R (R u14 Z695 14) u142 142),(R u36 Z1770 36),(R u120 Z2838 120),(R Z4057 u91 91)⟩,⟨Z1027,(R u101 Z1995 101),(R u126 (R Z3205 u122 122) 126),Z1027⟩⟩,⟨⟨Z172,(R u57 Z1248 57),(R u48 Z2340 48),Z3661⟩,⟨Z516,(R Z1577 u15 15),Z2644,Z3990⟩,⟨(R u48 Z795 48),(R u36 Z1824 36),(R u120 Z2908 120),Z4081⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z3261,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1106 85),(R Z2166 u122 122),Z3326⟩,⟨Z403,(R (R Z1340 u92 92) u122 122),(R u79 Z2426 79),Z3854⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1657 u92 92),(R u37 (R u21 Z2710 21) 37),(R Z4019 u20 20)⟩,⟨Z903,(R u101 Z1898 101),(R u121 Z2944 121),Z4119⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),Z2221,Z3488⟩,⟨(R u14 Z460 14),(R u85 Z1490 85),Z2551,Z3913⟩,⟨(R u79 Z657 79),(R u36 Z1728 36),(R u126 (R u120 Z2793 120) 126),Z4040⟩,⟨Z956,(R u101 Z1940 101),(R u57 Z3117 57),Z4151⟩⟩,⟨⟨(R u65 Z126 65),Z1219,(R u101 Z2304 101),Z3546⟩,⟨Z483,(R u126 Z1539 126),Z2594,Z3935⟩,⟨(R u79 Z772 79),(R u36 Z1775 36),(R u120 Z2842 120),(R Z4062 u91 91)⟩,⟨(R Z1037 u92 92),Z2009,(R u126 (R Z3210 u122 122) 126),(R Z1037 u92 92)⟩⟩,⟨⟨Z184,(R u121 Z1271 121),(R u126 Z2361 126),Z3668⟩,⟨Z528,(R u79 Z1587 79),Z2649,Z3996⟩,⟨(R u79 Z809 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2923 57),Z4087⟩,⟨(R u85 Z1068 85),(R u121 Z2096 121),(R u126 (R u120 Z3292 120) 126),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1111 85),Z2170,Z3359⟩,⟨(R u1 Z408 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u48 Z2437 48),Z3870⟩,⟨Z602,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),(R Z4024 u20 20)⟩,⟨Z921,(R u37 Z1906 37),(R u121 Z3028 121),Z4126⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),Z2259,Z3498⟩,⟨(R u14 Z466 14),Z1501,(R (R Z2565 u58 58) u178 178),Z3921⟩,⟨(R u14 Z674 14),Z1737,(R u126 Z2797 126),Z4045⟩,⟨Z969,(R u37 Z1960 37),(R u126 (R u121 Z3137 121) 126),Z4160⟩⟩,⟨⟨(R u65 Z130 65),Z1225,(R u101 Z2317 101),Z3602⟩,⟨Z499,Z1553,(R (R Z2615 u59 59) u179 179),(R Z3982 u20 20)⟩,⟨Z777,Z1809,Z2858,Z4068⟩,⟨(R Z1041 u92 92),(R u48 (R u36 Z2029 36) 48),Z3231,(R Z1041 u92 92)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1305,(R u48 Z2383 48),Z3756⟩,⟨(R Z538 u15 15),(R u79 Z1599 79),(R u120 Z2674 120),Z4002⟩,⟨Z830,(R u37 Z1873 37),(R u57 Z2927 57),Z4091⟩,⟨Z1076,Z2112,(R u120 Z3299 120),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u21 Z1081 21),(R (R Z2142 u58 58) u170 170),Z3317⟩,⟨(R u79 Z343 79),Z1319,Z2394,Z3816⟩,⟨Z547,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2682,Z4008⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R u121 Z2937 121),Z4098⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1133 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3422⟩,⟨(R u65 Z440 65),(R u21 Z1452 21),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R Z3902 u91 91)⟩,⟨(R Z614 u92 92),(R u101 (R u65 Z1703 65) 101),(R (R Z2774 u56 56) u62 62),(R Z4031 u20 20)⟩,⟨Z927,(R u101 Z1932 101),Z3084,Z4141⟩⟩,⟨⟨(R u1 Z92 1),Z1196,(R (R Z2275 u100 100) u112 112),Z3517⟩,⟨Z473,(R u14 Z1514 14),Z2583,Z3926⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1761 u100 100),(R Z2829 u56 56),(R Z4052 u91 91)⟩,⟨Z1016,(R u101 Z1985 101),(R u126 Z3199 126),Z1016⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1239 57),(R u48 Z2330 48),Z3632⟩,⟨(R Z510 u78 78),Z1562,Z2641,Z3987⟩,⟨(R u48 (R u14 Z792 14) 48),(R u36 Z1819 36),(R u120 Z2903 120),Z4074⟩,⟨(R u21 Z1052 21),(R u57 Z2067 57),Z3258,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1103 85),Z2158,Z3322⟩,⟨Z400,(R (R Z1337 u92 92) u122 122),(R u79 Z2421 79),Z3823⟩,⟨Z566,(R Z1654 u92 92),(R u120 Z2691 120),Z4016⟩,⟨Z883,(R u101 Z1894 101),(R u121 Z2941 121),Z4116⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1143 21),Z2218,Z3428⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),(R u121 Z2516 121),Z3907⟩,⟨Z618,(R u36 Z1724 36),(R u126 (R u120 Z2790 120) 126),Z4036⟩,⟨Z934,(R u101 Z1937 101),(R (R Z3102 u92 92) u122 122),Z4147⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1215 120),(R u37 Z2284 37),Z3524⟩,⟨(R u14 Z477 14),(R u126 Z1530 126),(R Z2591 u122 122),Z3932⟩,⟨(R u79 Z754 79),(R u36 Z1771 36),(R u120 Z2839 120),(R Z4058 u91 91)⟩,⟨Z1028,(R u101 Z1996 101),(R u126 (R Z3206 u122 122) 126),Z1028⟩⟩,⟨⟨Z173,(R u57 Z1251 57),(R u48 (R u14 Z2342 14) 48),Z3663⟩,⟨Z520,(R Z1579 u15 15),Z2645,Z3991⟩,⟨(R u48 Z796 48),(R u36 Z1825 36),(R u120 Z2909 120),Z4082⟩,⟨(R u85 Z1064 85),(R u57 Z2080 57),Z3262,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1107 85),(R Z2167 u122 122),Z3327⟩,⟨Z404,Z1353,(R u79 Z2427 79),Z3865⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1658 u92 92),(R u37 (R u21 Z2716 21) 37),(R Z4020 u20 20)⟩,⟨(R Z904 u20 20),(R u101 Z1901 101),(R (R u121 Z2945 121) u122 122),Z4121⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1157 85),Z2222,Z3491⟩,⟨Z462,(R u85 Z1493 85),Z2557,Z3915⟩,⟨(R u79 Z660 79),Z1729,(R u126 (R u120 Z2794 120) 126),Z4042⟩,⟨(R Z957 u20 20),(R u101 Z1941 101),(R u57 Z3118 57),Z4153⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1221 120),(R u101 Z2310 101),Z3547⟩,⟨Z488,(R u126 Z1541 126),Z2607,Z3937⟩,⟨(R u79 Z773 79),Z1785,Z2849,(R Z4064 u91 91)⟩,⟨Z1038,Z2011,Z3211,Z1038⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z1280 121),(R u126 Z2372 126),Z3670⟩,⟨Z532,Z1588,(R u36 Z2650 36),Z3997⟩,⟨(R u79 Z811 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2924 57),Z4088⟩,⟨(R u85 Z1069 85),(R u121 Z2100 121),(R u126 Z3294 126),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),Z2181,Z3375⟩,⟨(R u1 Z417 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u48 Z2444 48),Z3895⟩,⟨Z604,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),(R Z4026 u20 20)⟩,⟨Z922,(R u37 Z1907 37),(R u121 Z3036 121),Z4127⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),Z2265,Z3500⟩,⟨Z469,(R u14 Z1503 14),(R (R Z2567 u58 58) u178 178),(R Z3922 u20 20)⟩,⟨(R u14 Z683 14),Z1755,Z2806,Z4047⟩,⟨Z972,(R u37 Z1961 37),(R u126 (R u121 Z3138 121) 126),Z4161⟩⟩,⟨⟨Z139,(R u120 Z1226 120),(R u101 Z2320 101),Z3610⟩,⟨Z500,Z1554,(R (R Z2616 u59 59) u179 179),Z3983⟩,⟨(R u14 Z788 14),Z1811,(R u120 Z2886 120),Z4069⟩,⟨(R u21 Z1044 21),(R u120 Z2047 120),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u48 Z2385 48),Z3767⟩,⟨(R u79 Z539 79),(R Z1601 u91 91),Z2675,Z4003⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1874 37),(R u57 Z2928 57),Z4092⟩,⟨(R u21 Z1077 21),Z2117,(R u126 (R u120 Z3301 120) 126),(R u21 Z1077 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
