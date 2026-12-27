import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2023085 : Store4 := (node (node (node (node (node (lf 57349) (lf 100616656707719) (lf 745551) (lf 1007699)) (node (lf 92919001391241) (lf 16040452263) (lf 1728595) (lf 3309863)) (node (lf 30238247673863) (lf 105015642742935) (lf 15101321431) (lf 10940022812)) (node (lf 2214830105) (lf 35738289143856) (lf 1071984270166769830) (lf 117659958689846))) (node (node (lf 4630585349) (lf 792726454291169416) (lf 7315496973) (lf 1126034062429536434)) (node (lf 113809185431687) (lf 97318524493969) (lf 51682885648454) (lf 3244363)) (node (lf 819738705199775878) (lf 9224227824150620029082) (lf 141302345474265) (lf 12080021539)) (node (lf 35736342700049) (lf 1153027620231151776) (lf 1958123) (lf 14362001475))) (node (node (lf 1105927) (lf 1925307) (lf 6375989319) (lf 16040845503)) (node (lf 14161207443) (lf 1466419) (lf 123709622509721) (lf 3219847)) (node (lf 119307817394325) (lf 95507501207548606221221916) (lf 15504023779) (lf 15435874339)) (node (lf 319523) (lf 827461) (lf 1067481769849749676) (lf 15772336214))) (node (node (lf 13355901063) (lf 15906349229) (lf 6510223437) (lf 3293443)) (node (lf 86321931657363) (lf 270245118056103956) (lf 123709890863261) (lf 85772107743256)) (node (lf 33537050976269) (lf 4362592311) (lf 1892455) (lf 1376363)) (node (lf 125906229469349) (lf 98531217821735768159698950) (lf 62129856946257) (lf 125906229469349)))) (node (node (node (lf 1204357) (lf 127005338427527) (lf 1794253) (lf 679987)) (node (lf 9887797121271134789636) (lf 8781505959783715618958) (lf 6107619411) (lf 3309867)) (node (lf 47832446984211) (lf 104465886920854) (lf 1008928926708973774) (lf 105563585773596)) (node (lf 2214797329) (lf 35738154827808) (lf 132506789404841) (lf 12214689846))) (node (node (lf 4630814725) (lf 1044931881915957384) (lf 14027432077) (lf 1007675)) (node (lf 6493974569610265067656) (lf 106114751766697) (lf 119311441748167) (lf 3318163)) (node (lf 13745439023113) (lf 4362575931) (lf 141302345441489) (lf 12885426211)) (node (lf 88521223381137) (lf 1597507) (lf 7584194661) (lf 15302418532))) (node (node (lf 2617434119) (lf 4094042157) (lf 16040730831) (lf 140753462083774)) (node (lf 1677893651) (lf 3959873587) (lf 1794139) (lf 10939924496)) (node (lf 7969714099905612644488) (lf 106115557138605) (lf 59930162274341) (lf 1925283)) (node (lf 1368227) (lf 6778560517) (lf 62129856700463) (lf 15033262176))) (node (node (lf 1140924423) (lf 3288719399) (lf 6510223377) (lf 3211529)) (node (lf 99516339658901) (lf 134702322458773) (lf 123160135041180) (lf 98966247473176)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 60480052543558) (lf 105565196386356)) (node (lf 125905692565637) (lf 127008023044231) (lf 62129789829168) (lf 125905692565637)))) (node (node (node (lf 1335431) (lf 8486322024707295297670) (lf 1925327) (lf 2007251)) (node (lf 112710479126669) (lf 62125695688721) (lf 14698569875) (lf 3309873)) (node (lf 47832446984199) (lf 4094124059) (lf 6510329888) (lf 123155772080156)) (node (lf 6509830161) (lf 106115691323553) (lf 131957033582760) (lf 13087801408))) (node (node (lf 13221568645) (lf 10994736881380318609442) (lf 15906611405) (lf 999532)) (node (lf 7674638256168252850312) (lf 132504104607917) (lf 122609976631495) (lf 3244397)) (node (lf 13745371906056) (lf 35738221977629) (lf 8302034753247350751392) (lf 1335363)) (node (lf 123705863938193) (lf 811075) (lf 7315693645) (lf 1925187))) (node (node (lf 9597689991) (lf 7315365933) (lf 13893165199) (lf 17248821441)) (node (lf 1946361877) (lf 12148170899) (lf 14967087323) (lf 105562780467216)) (node (lf 972865490711117960) (lf 864795044787683500) (lf 59380406452260) (lf 12215189558)) (node (lf 55528894341157) (lf 1630279) (lf 132507192058031) (lf 15301697636))) (node (node (lf 1677860873) (lf 7449468967) (lf 123709085573265) (lf 3326229)) (node (lf 810731505810817156) (lf 1098977826827436180) (lf 6510338135) (lf 117657945423896)) (node (lf 2214813719) (lf 12953575599) (lf 131407277777095) (lf 123157382692916)) (node (lf 1368103) (lf 4765294601) (lf 141303419314353) (lf 1368103)))) (node (node (node (lf 873787397950718084) (lf 128104984289447) (lf 1679437) (lf 2056371)) (node (lf 918828892453707908) (lf 62126769446929) (lf 5503483924) (lf 3211591)) (node (lf 118207768879239) (lf 16845873339) (lf 123710025179297) (lf 15771861020)) (node (lf 53328528777241) (lf 141300197728433) (lf 909419) (lf 126456722931776))) (node (node (lf 11074183301) (lf 1925293) (lf 1695823) (lf 17248936159)) (node (lf 3422724115) (lf 132504104607889) (lf 999917878962176150) (lf 3244399)) (node (lf 119307280507029) (lf 4362575901) (lf 9445746396616225063072) (lf 15033172003)) (node (lf 123708011454617) (lf 1859779) (lf 132507057823917) (lf 123159664394326))) (node (node (lf 10134610055) (lf 12684992677) (lf 1712209) (lf 3187075)) (node (lf 1946329093) (lf 33538661720085) (lf 14967070875) (lf 125353990062096)) (node (lf 119857237680274) (lf 1564735) (lf 8707908163813707907236) (lf 14362673238)) (node (lf 99517413531813) (lf 5839052807) (lf 16040911023) (lf 15772467302))) (node (node (lf 92919001325703) (lf 11879702671) (lf 132506252353681) (lf 3326245)) (node (lf 30238247673875) (lf 34088551858214) (lf 12913153249393756520526) (lf 10201423896)) (node (lf 6375858209) (lf 1581121) (lf 131407143297191) (lf 15772057652)) (node (lf 10847144907794593103878) (lf 4698177544) (lf 9445818464107209818288) (lf 10847144907794593103878))))) (node (node (node (node (lf 548871) (lf 127005875314855) (lf 12175328519692063703106) (lf 1007667)) (node (lf 684626317392527492) (lf 12819226767) (lf 712787) (lf 3162411)) (node (lf 47830433718279) (lf 104465887019174) (lf 15101321423) (lf 11275567132)) (node (lf 2214830097) (lf 35738289143840) (lf 1071983720075411622) (lf 123157516910646))) (node (node (lf 1409392645) (lf 1044931881915957412) (lf 14027432133) (lf 16443547829)) (node (lf 113261375783055) (lf 132503030849705) (lf 51682885648406) (lf 3293515)) (node (lf 963870385950048390) (lf 1548349) (lf 141302345474257) (lf 12080930868)) (node (lf 53328528744465) (lf 9445602264933595480224) (lf 1925347) (lf 14362894422))) (node (node (lf 1543577607) (lf 1053944579064430754) (lf 7449862223) (lf 140754267521246)) (node (lf 7748434236364146507923) (lf 3691421747) (lf 15034163414) (lf 83572547584016)) (node (lf 119307280490633) (lf 106115557187765) (lf 8634112179769926238370) (lf 15436374118)) (node (lf 417827) (lf 565253) (lf 1957999) (lf 131955757547606))) (node (node (lf 13356032135) (lf 15906218125) (lf 7583965261) (lf 3326211)) (node (lf 99516071190675) (lf 32988905898004) (lf 123160135155916) (lf 10200834072)) (node (lf 86322065875085) (lf 4362592303) (lf 61029808365607) (lf 1925288)) (node (lf 125905424130181) (lf 127008023109831) (lf 62129856946225) (lf 125905424130181)))) (node (node (node (lf 1335429) (lf 127005875298439) (lf 1925325) (lf 67076786634802)) (node (lf 86321394720901) (lf 1450033) (lf 5839151123) (lf 3326251)) (node (lf 3691175943) (lf 855784546461073558) (lf 1843297) (lf 10469531676)) (node (lf 4362346521) (lf 106115691421873) (lf 132506789388457) (lf 15772074038))) (node (node (lf 9463472261) (lf 1044931881915941000) (lf 14832738501) (lf 2056411)) (node (lf 7674566190327676371080) (lf 97318390276241) (lf 122610110881991) (lf 3342687)) (node (lf 18143619751945) (lf 4094124085) (lf 123709622460577) (lf 12886237248)) (node (lf 106113677893785) (lf 565315) (lf 62129722662989) (lf 15435874371))) (node (node (lf 4764917767) (lf 7315267629) (lf 14027448463) (lf 137454927200446)) (node (lf 1946329107) (lf 3691405331) (lf 6376087635) (lf 11275468816)) (node (lf 972865490711134356) (lf 106115557138589) (lf 59380406698052) (lf 16107044899)) (node (lf 1466531) (lf 125907840311429) (lf 13503521126143666798638) (lf 15772418144))) (node (node (lf 1677795335) (lf 4228259887) (lf 7583965201) (lf 3178765)) (node (lf 99516071190661) (lf 846776247694688404) (lf 1826911) (lf 100065759117336)) (node (lf 8117414157133615939732) (lf 12953575611) (lf 60480052543526) (lf 12080144436)) (node (lf 125906229436549) (lf 963883583311200390) (lf 62129789599792) (lf 125906229436549)))) (node (node (node (lf 1597575) (lf 97318121824421) (lf 1794243) (lf 2007219)) (node (lf 112711552868493) (lf 35737416605713) (lf 5570600981) (lf 3178813)) (node (lf 100615582834835) (lf 12819341499) (lf 53332622835744) (lf 125354795368476)) (node (lf 6510092321) (lf 141300197744817) (lf 131957033566376) (lf 117660629778496))) (node (node (lf 10000375941) (lf 1433773) (lf 14832738445) (lf 8188166204)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 118211661586583) (lf 3309933)) (node (lf 17593863946248) (lf 4362575925) (lf 9445746397716005191840) (lf 1597603)) (node (lf 123708011454621) (lf 1614019) (lf 7315693613) (lf 1597547))) (node (node (lf 10134560903) (lf 11879686309) (lf 14966972559) (lf 141303419248833)) (node (lf 29138736029701) (lf 12550856883) (lf 14832853203) (lf 13087408144)) (node (lf 1269787) (lf 864795044787683484) (lf 130307497681061) (lf 12886278208)) (node (lf 55528894275589) (lf 5839118407) (lf 16175194319) (lf 15772450916))) (node (node (lf 9739988966106397196292) (lf 7449600047) (lf 132506252353741) (lf 3178789)) (node (lf 810733704834072708) (lf 9002857884217955877012) (lf 6510338127) (lf 123155503644696)) (node (lf 4228128795) (lf 12819325111) (lf 131407277777063) (lf 125356405981236)) (node (lf 56628540203047) (lf 5436399625) (lf 9445818464107210014928) (lf 56628540203047)))) (node (node (node (lf 1089541) (lf 97318121808009) (lf 5436448837) (lf 1859795)) (node (lf 1140973575) (lf 11215908654132681342992) (lf 5503483924) (lf 3342663)) (node (lf 118209782161559) (lf 12819325083) (lf 141302345490641) (lf 131951865233436)) (node (lf 35736342732817) (lf 141300197728417) (lf 876643) (lf 12885778496))) (node (node (lf 13221666949) (lf 1433763) (lf 5436465223) (lf 17248936127)) (node (lf 10134659219) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3309935)) (node (lf 119307817394327) (lf 4094074925) (lf 1859683) (lf 15033720928)) (node (lf 123708011454609) (lf 1613893) (lf 132507057627309) (lf 125358687682646))) (node (node (lf 11208351879) (lf 11611185293) (lf 6510223439) (lf 3195139)) (node (lf 3557007381) (lf 32988906012708) (lf 16846119067) (lf 126453501706256)) (node (lf 119859250954395) (lf 35738356244535) (lf 9003056068993060733092) (lf 15033761888)) (node (lf 95119098552453) (lf 6912794631) (lf 16040714415) (lf 131956831289446))) (node (node (lf 84122371432581) (lf 16040468655) (lf 1080987069898670284) (lf 3162407)) (node (lf 1677910023) (lf 34088551858198) (lf 123710025195735) (lf 15771828248)) (node (lf 6375858199) (lf 35738356260913) (lf 1071984270166999238) (lf 131953475846196)) (node (lf 100617059377319) (lf 5369282568) (lf 9445818464106941382832) (lf 100617059377319))))) (node (node (node (node (lf 9518817198302440767492) (lf 127004935774343) (lf 1695949) (lf 811091)) (node (lf 756688309476966532) (lf 16040583343) (lf 745555) (lf 3195179)) (node (lf 47832447000599) (lf 104465887019158) (lf 14967070935) (lf 98966515908636)) (node (lf 4362346525) (lf 292768064666468384) (lf 132506789404901) (lf 125356540198966))) (node (node (lf 2483200005) (lf 8560081976655523119240) (lf 14832771277) (lf 2056315)) (node (lf 113261375774854) (lf 106114751783057) (lf 47834259308566) (lf 3342667)) (node (lf 1253401) (lf 35738222026805) (lf 123709890896033) (lf 12214255651)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 2056427) (lf 15033172035))) (node (node (lf 2617319431) (lf 1417261) (lf 14027448519) (lf 140754267521214)) (node (lf 1220629) (lf 3959857203) (lf 14564376728) (lf 85771570872336)) (node (lf 119307817394313) (lf 106115557187741) (lf 1876069) (lf 1925155)) (node (lf 811043) (lf 6778560517) (lf 62129856897103) (lf 125359358771296))) (node (node (lf 7305658333200028598407) (lf 8707709976289488437388) (lf 62128917192781) (lf 3350935)) (node (lf 99516339626131) (lf 103915996881045) (lf 123160135155868) (lf 10939990040)) (node (lf 103914386137229) (lf 4228341815) (lf 56631493189671) (lf 16107503728)) (node (lf 99517413499013) (lf 118211393151111) (lf 62129722499121) (lf 99517413499013)))) (node (node (node (lf 1597573) (lf 6715398561535624495238) (lf 1695939) (lf 2056437)) (node (lf 95117487743109) (lf 35737416622097) (lf 14698602707) (lf 3178801)) (node (lf 5838659591) (lf 4228358203) (lf 53332689952801) (lf 13087506460)) (node (lf 6509830169) (lf 106115691421857) (lf 131957033582820) (lf 131953610063926))) (node (node (lf 10000343173) (lf 483375) (lf 15906480325) (lf 2056379)) (node (lf 7674638247921714299016) (lf 132503030833321) (lf 122610110881943) (lf 3342691)) (node (lf 144128933447761928) (lf 4094124061) (lf 141302345441441) (lf 548899)) (node (lf 123705863938201) (lf 581699) (lf 7584194637) (lf 15436636262))) (node (node (lf 4765048839) (lf 4094009381) (lf 14966972615) (lf 17248952545)) (node (lf 3556941843) (lf 12282405043) (lf 8255168603) (lf 98965710602256)) (node (lf 972861642219094152) (lf 106115557073053) (lf 59380406698020) (lf 16107462768)) (node (lf 1859747) (lf 112163408068740) (lf 16175194343) (lf 131956428636256))) (node (node (lf 13745036271621) (lf 7449485359) (lf 62128917192721) (lf 3211535)) (node (lf 99516339626117) (lf 1098981675319574692) (lf 53332690034775) (lf 105563317338136)) (node (lf 8117414157133615939724) (lf 106115691372719) (lf 56631426072614) (lf 13087703092)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 62129655382064) (lf 6641602578041397330052)))) (node (node (node (lf 1335443) (lf 128104447402149) (lf 1925339) (lf 2056419)) (node (lf 112710479093893) (lf 62126769446957) (lf 671812) (lf 3309885)) (node (lf 118207768879251) (lf 12685107379) (lf 6510215200) (lf 126454307012636)) (node (lf 18143888220177) (lf 141300197744801) (lf 1925227) (lf 123158187999296))) (node (node (lf 11074117765) (lf 1417379) (lf 15906480269) (lf 999484)) (node (lf 1204243) (lf 132504104607913) (lf 122609976533143) (lf 3342701)) (node (lf 17593863929864) (lf 35738221912093) (lf 9445746397716005126304) (lf 14362001443)) (node (lf 106113677861009) (lf 1630403) (lf 110016382146554406048989228) (lf 1925315))) (node (node (lf 11208302727) (lf 12685025453) (lf 16040714383) (lf 141303352131776)) (node (lf 1677893637) (lf 12282388627) (lf 16846135515) (lf 117657408552976)) (node (lf 120407060603027) (lf 864795044787617948) (lf 9003074085041039229124) (lf 1376323)) (node (lf 10773132750418740527108) (lf 6912860231) (lf 16175194287) (lf 131956697071716))) (node (node (lf 84122371432583) (lf 11879702695) (lf 123709085556881) (lf 3227941)) (node (lf 1237015) (lf 1098981675319459988) (lf 6376087639) (lf 125354526933016)) (node (lf 4228128791) (lf 12819292335) (lf 128108608413863) (lf 126455917625396)) (node (lf 56628540137479) (lf 5436383241) (lf 9445818464107210014896) (lf 56628540137479)))) (node (node (node (lf 1409359877) (lf 128104984289445) (lf 7315529805) (lf 1859763)) (node (lf 9961593105863934074886) (lf 11216124826914795126800) (lf 557076) (lf 3162443)) (node (lf 118209782145171) (lf 16845889723) (lf 141302345490593) (lf 1376291)) (node (lf 53328528777233) (lf 869299194305052832) (lf 1007723) (lf 15772155968))) (node (node (lf 13221798021) (lf 1532079) (lf 6376005711) (lf 17248805055)) (node (lf 14161191059) (lf 8855234388183685070992) (lf 999917878962077846) (lf 3252619)) (node (lf 119307280507017) (lf 4094074909) (lf 6913040483) (lf 15301640227)) (node (lf 1335331) (lf 630853) (lf 130307497500845) (lf 126458199326806))) (node (node (lf 13355835527) (lf 15906218149) (lf 7583965263) (lf 3227907)) (node (lf 3556941829) (lf 32988906012692) (lf 9224371956933029675162) (lf 15771762704)) (node (lf 119859250946194) (lf 4362592315) (lf 9003074083391570215076) (lf 15302197348)) (node (lf 125905692598437) (lf 56630151012359) (lf 8855513644349823500462) (lf 16107044971))) (node (node (lf 92918464454789) (lf 12819226791) (lf 1008921229322190992) (lf 3211559)) (node (lf 3691192343) (lf 30239925518358) (lf 15101321435) (lf 131951596797976)) (node (lf 279240770828025870) (lf 35738356260897) (lf 1071984270166999206) (lf 105565330604086)) (node (lf 96218610196615) (lf 5369266184) (lf 9445818463007429755056) (lf 96218610196615))))) (node (node (node (node (lf 1106053) (lf 127005875364007) (lf 1679555) (lf 811059)) (node (lf 1155085) (lf 16040452239) (lf 679955) (lf 3244331)) (node (lf 3691175955) (lf 100617260679318) (lf 14967038159) (lf 100066027552796)) (node (lf 6509830173) (lf 35738289045536) (lf 128108608659625) (lf 126456051843126))) (node (node (lf 4630683653) (lf 1044928033423917192) (lf 15906513101) (lf 1007707)) (node (lf 2951695242168969035784) (lf 132504104607919) (lf 51682885550102) (lf 3211615)) (node (lf 18143619768341) (lf 35738222026781) (lf 141302345474209) (lf 12215148598)) (node (lf 53330676293649) (lf 1153027620096835744) (lf 1941613) (lf 15033983072))) (node (node (lf 4764803079) (lf 3288703013) (lf 14966989007) (lf 140754267390142)) (node (lf 29138736029715) (lf 3557187603) (lf 15034163352) (lf 9663963152)) (node (lf 720660063086346376) (lf 103916399665309) (lf 59930162520133) (lf 1335403)) (node (lf 1351843) (lf 6778626117) (lf 62129856897071) (lf 126458870415456))) (node (node (lf 1122313) (lf 1433647) (lf 7584096337) (lf 3178761)) (node (lf 86321931657349) (lf 134702859460757) (lf 121510666272924) (lf 11275534360)) (node (lf 6936696433977169445004) (lf 4228309039) (lf 61029808136231) (lf 100067638165556)) (node (lf 125906229502117) (lf 127007486173319) (lf 62129789829200) (lf 125906229502117)))) (node (node (node (lf 1204359) (lf 8486285992611741450374) (lf 1794255) (lf 2007267)) (node (lf 95118293082253) (lf 62126769446959) (lf 14430134419) (lf 3244337)) (node (lf 5838921751) (lf 4094124083) (lf 6510329936) (lf 117658213859356)) (node (lf 4362346513) (lf 141300197744829) (lf 128108541542568) (lf 12885450816))) (node (node (lf 11074084997) (lf 876591) (lf 13758931085) (lf 8255283261)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 119311441649815) (lf 3178861)) (node (lf 17593863946260) (lf 35738221977645) (lf 9445746397716005191888) (lf 1597475)) (node (lf 106113677893777) (lf 680003) (lf 7584194605) (lf 876611))) (node (node (lf 2582715319200744800263) (lf 7315234853) (lf 16040714439) (lf 17248952513)) (node (lf 29139004497941) (lf 12550840499) (lf 549490837693284378) (lf 100065222246416)) (node (lf 972865490711134344) (lf 103915996946589) (lf 55531914428452) (lf 12080971828)) (node (lf 1351717) (lf 125357547602052) (lf 132507192058063) (lf 126459138850916))) (node (node (lf 1677795333) (lf 4228243495) (lf 132506252353743) (lf 3178773)) (node (lf 702645114753925252) (lf 1098981675319574676) (lf 6510338139) (lf 13087473688)) (node (lf 8117414157133615890572) (lf 12953575607) (lf 60480052314150) (lf 117659824472116)) (node (lf 8412526040113556504708) (lf 5436399685) (lf 132507192074449) (lf 8412526040113556504708)))) (node (node (node (lf 1597587) (lf 97318121824393) (lf 1053962173398220994) (lf 2056403)) (node (lf 112711552966797) (lf 62125695672337) (lf 671764) (lf 3350935)) (node (lf 100615582834823) (lf 12685107355) (lf 141302345490649) (lf 10469859356)) (node (lf 35736342732825) (lf 106115557105825) (lf 893035) (lf 125357211287616))) (node (node (lf 13221601413) (lf 1532077) (lf 8707854109071898083468) (lf 884796)) (node (lf 1543675923) (lf 132503030800529) (lf 999917878962176198) (lf 3211631)) (node (lf 88520954929301) (lf 4362575917) (lf 9445746397715736690848) (lf 14362632278)) (node (lf 123705863905425) (lf 1728707) (lf 132507057823949) (lf 16107724912))) (node (node (lf 13355786375) (lf 15906250925) (lf 8781650092566125265038) (lf 3162371)) (node (lf 3556974613) (lf 1482805) (lf 14832853147) (lf 123154966773776)) (node (lf 120409073885339) (lf 864795044384964764) (lf 9003074085041039229092) (lf 1597608)) (node (lf 10773348923200854310916) (lf 6912925767) (lf 16040911055) (lf 15435915366))) (node (node (lf 92918464454791) (lf 12819243183) (lf 132505178579089) (lf 3309861)) (node (lf 1677910035) (lf 1499191) (lf 6376054863) (lf 126454038577176)) (node (lf 6375612439) (lf 864796144299327662) (lf 131407143526599) (lf 12080472116)) (node (lf 10846928735012479320070) (lf 5369282628) (lf 8892402629997261095088) (lf 10846928735012479320070)))) (node (node (node (lf 2483101701) (lf 128104984289417) (lf 7315497029) (lf 1728691)) (node (lf 96216999387271) (lf 106114751783081) (lf 1761367) (lf 3195211)) (node (lf 118209782145159) (lf 16845856923) (lf 123709890961617) (lf 1376419)) (node (lf 53330676293661) (lf 1153027620231151792) (lf 1941739) (lf 131954281152576))) (node (node (lf 7231862348606289805445) (lf 1925295) (lf 7449747535) (lf 16846282943)) (node (lf 10403111059) (lf 8855301943827497320592) (lf 999917328870719638) (lf 3187075)) (node (lf 88520954912905) (lf 4094009373) (lf 106993846205060452603936802) (lf 15302156388)) (node (lf 303139) (lf 6778626117) (lf 1080994218401956012) (lf 14362173526))) (node (node (lf 11208417415) (lf 12684992653) (lf 62128917192783) (lf 3252619)) (node (lf 83417800140907063963435012) (lf 29140413874196) (lf 123709890977949) (lf 131951059927056)) (node (lf 1286173) (lf 35738356211759) (lf 9003074085041038983332) (lf 15436415078)) (node (lf 99517145063557) (lf 56630687883271) (lf 1974385) (lf 16108052592))) (node (node (lf 92919001325701) (lf 11745419407) (lf 1080978823360118928) (lf 3227943)) (node (lf 5838675991) (lf 34088551759894) (lf 123710025162959) (lf 10469269532)) (node (lf 1318945) (lf 35738221944865) (lf 1044962122311188646) (lf 13087719478)) (node (lf 127005338443943) (lf 745549) (lf 1007715) (lf 127005338443943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6143f0c3610705 0x1f961eb84a08fc7 0xbae175861305e9 0xbd607681e5069e) (w 0xbaa3f3c2cd0609 0x128a3f4c0ed03be 0x180424a47eb8906 0xf042a847ed8c62)) (q (w 0x90a3f8c5a90fdf 0xb723f9c36b06e2 0x1fde16187f581ae 0x12da3fcc34b05dd) (w 0x181c17e47fb8a0e 0x35c09747fd8ada 0x1564307855e8fff 0x196433981d68ab3))) (q (q (w 0xe722afc0050cae 0x18742be4801842e 0x201630b86429007 0x5a40b7831702b9) (w 0x20260388132900f 0xbea405c6090945 0x203e087880d8586 0x1292408c483092d)) (q (w 0xb72409c483021e 0x14f42b44815819e 0x20663288532902f 0x15fa40dc6050a9d) (w 0x120c24c481d8406 0x7843e98242903f 0x90a410c1c703b2 0xb0c16f48238552)))) (q (q (q (w 0x209e15a83a6904b 0x1a8a414c359070d 0x8c420186890d52 0x20b610083069057) (w 0xbaa417c2b5073d 0x1994345483183b2 0xdbc182468b8462 0x20d610083089067)) (q (w 0xc1241bc0e1028d 0xb34177483985aa 0x20f612982429077 0x90a41fc2030b01) (w 0x182424d484186e6 0x1dc40dc87689087 0x1ee40dc8792908b 0x212615a822a908f))) (q (q (w 0x212e0d681ab0f29 0x8c2426c61f060d 0x10ac20b46898d12 0x14dc29c844d09a2) (w 0x12440aa84dc909f 0xaa40ec822a82ab 0x214615a83a48923 0x7240e583070e4d)) (q (w 0x21562d4863690a7 0x54242bc0b10da9 0x1af432e485981ce 0x2176002868710b7) (w 0x15542ad825d0b7d 0x95c12e822a90bf 0x216c350425d8b7e 0xb6a42dc403000a))))) (q (q (q (q (w 0x181c17c48618586 0x219616182f890c7 0x198a433c27f0149 0x18142a546638cca) (w 0x1882434c4950ccb 0xeec2aa486b85a6 0x21be169824290db 0xb7a438c0db092d)) (q (w 0xda41d04873839e 0x21de1e0879690eb 0x1e321f5c3b507d5 0x145243cc7850b52) (w 0x16ec20b487b88ce 0xed42fd85f5088a 0x17ec12b85f290fb 0x22062f985c110ff))) (q (q (w 0x1272441c62d0485 0xf0424a48858782 0x22260688704910f 0x222e31a8601092d) (w 0x197632f865d0009 0x197e16f8609092d 0x18d2446c3c10ee5 0xf043c2488f8666)) (q (w 0x224e20f86309123 0x188244ac2cd05d9 0x7fc1214897863a 0x226e0c685149133) (w 0x8c244ec0d71049 0x169c318485d90ba 0x22860f38894913f 0xccc06b860305b9)))) (q (q (q (w 0x1d4c3a7888f911e 0x229623383f69147 0x192a343c6870461 0x180431848a786b2) (w 0x17fc2a548a9892e 0x22b60bf81349157 0x90a350c6a10805 0xd1c12148af8686)) (q (w 0x1e7438488b1869e 0x22d630086349167 0xf041fb48b7892a 0x22ee07e812e9173) (w 0x21245ec5bd0aad 0x96417748bf805e 0x230e06b82de9183 0x1b2a444c0d71111))) (q (q (w 0xeec24c48c580e2 0x232607e82fe918f 0x195e32c86570009 0xe7232cc0c505dd) (w 0xdbc32248cb8646 0x220e2d28882919b 0x233e0df81c31185 0xbfa468c2030ea5)) (q (w 0xd6417f48d386c2 0x235e16182fc91ab 0xfaa46cc6190c95 0x23c05748db80c6) (w 0xb74301863491bb 0x2346468877c91bf 0x2a4058809108f5 0x20405848e18352)))))) (q (q (q (q (q (w 0x23961b0886491c7 0xb72473c48310e1 0x23ae19e88e981b6 0x143a476c06707f5) (w 0x31424b48ef88ce 0x23ce43b849491e3 0x18ca47ac5a90c61 0x2a247bc5af0676)) (q (w 0xc5c1a848f984fe 0x8341b9864a862f 0xd460e4823d0c5a 0x22ba47dc1930a21) (w 0x9641aa48af8692 0x238e15b88e291fb 0xd4e1a9823706ad 0x155a1abc3330fed))) (q (q (w 0x18d247fc55b085a 0x181c2a64901867a 0x17ec21385f49207 0xe8415288ae920b) (w 0x3443834907874a 0xe9c15787f29213 0x15042bf490b8742 0x243e2ec8242921b)) (q (w 0xe8413d82550579 0x13ec25b4911874a 0x123c25d4913891a 0x206c24c4915823a) (w 0x94c17549178782 0x6cc0b74919874e 0x247628086469237 0xd34121491f86de)))) (q (q (q (w 0x21dc24c4921868a 0x24960d983a69247 0x249e0308063060d 0x15f2494c1cf05d5) (w 0x1540a7492b8a82 0x54401782f0925b 0xa9c1d2492f81d6 0xe9c1b689209263)) (q (w 0x46c4294933874a 0x11bc27f8536926b 0x9d408b820e926f 0x24e618183050392) (w 0xc0a49dc5a90c65 0x24f61b786450ae6 0x24fe25d8575060d 0x25060a7802d0295))) (q (q (w 0xbc4177831311f9 0x250e13a83a491fb 0x90a4a2c3d7094d 0xdbc181494786d2) (w 0xb401782ea9293 0x252e0628928805f 0x83248fc651123d 0x253613e830100be)) (q (w 0x12924a7c4c1029d 0x314175495187ae 0x20f613b883c92a7 0x16424aac0570afd) (w 0xc42ad49578b06 0x160c30a864492b3 0x183c30e82ec92b7 0x257e23583fc92bb))))) (q (q (q (q (w 0x2586307861d05e1 0x1fcc1d2827b0c89 0x259621a809892c7 0x12f2331c6630009) (w 0x16142bf49678a02 0xd641d049698a82 0x250c181496b8646 0x82c183494386da)) (q (w 0x21061ba884092db 0x25be31181eb05e1 0xc0a4b8c5c30c89 0x9f418349738502) (w 0x15aa4bac2cd0fce 0x230417849778a7a 0x25e628084b89183 0x192a494c3231251))) (q (q (w 0x9d4184497b8b86 0x25fe23585ec92fb 0x2ca4c0c8410fcd 0x14f42b6498388f2) (w 0x1f9a4c3c3d7130b 0x220c322498986de 0x15402d80a89317 0x3c00380ee931b)) (q (w 0x24d617b893481df 0x19124c7c27b1105 0x15042bd49918c32 0xdb44be83a49327) (w 0x265612b855692fb 0x220a4cbc3390e0d 0x266632486470baa 0x191a4cdc3390e29)))) (q (q (q (w 0x180c31282fb06b2 0xd2415883a6933b 0xb341688122933f 0x219e02d88669343) (w 0x17724a6c1c91299 0xed41f645dd8b42 0x150e1dc854287db 0xf3a1e6c3b30799)) (q (w 0x72410643cf8766 0x8460e48210841b 0x16fa107c1c9041d 0x167c2e045bf8b3e) (w 0x7b60e381ec8b83 0x20f20f7c1c703dd 0x3a43fc483d838e 0x16d62cb85b48ff3))) (q (q (w 0x7e20fbc1c103ed 0xeb41f041f98382 0x7560df81d487c3 0x14fa2e5c5990b95) (w 0x6fc0eb453f8b36 0x22ce39588b283af 0x213a469c10f11a5 0x8e443e484f8766)) (q (w 0x9762cf825c90fb 0x122afc1bf0abd 0x196c00246618cc2 0x196e3418230800b) (w 0x100a118c6850461 0x1a7c20146838d3a 0x1a7635184028d0b 0x14fa201c6a50805))))))) (q (q (q (q (q (q (w 0x1afc33d453f8d5a 0x196e35f865a8cf7 0x12341c6bf0d05 0x1b0411840058d82) (w 0x1a1636086848463 0x19fa33ac6bd0ce9 0x1aa4330467f8d7a 0x1a76354869c8cc3)) (q (w 0x19c233cc6970cf1 0x1ed400c46718d2e 0x103620680188d2f 0x621dbc3b70031) (w 0x1cbc00c43b38766 0x1a8e3d980188d3f 0x621d4c3a90031 0xee400c43b5876a))) (q (q (w 0x101e20380188773 0x62209c4130031 0x1ea400c46a58eae 0x1ab63c880188d53) (w 0x6235ec7b70031 0x1dfc00c46bf8f46 0x1cbe3d680188d83 0x62377c6ef0031)) (q (w 0x1db400c47578f4e 0x1b4e36980188edb 0x105a00cc70d0031 0x1ccc20b4017802e) (w 0x3600684168e1b 0x1c32009c013082d 0x1d2434b44178e92 0x150e0e685428d2f)))) (q (q (q (w 0x1a8a34fc1bd0d3d 0x1cc41d446a38e8e 0xee60e683b88753 0x1a9229fc1c50a7d) (w 0x1cfc35446a58e3e 0x1ab639586ac8d53 0x1afa35ec74d0d79 0x1c9c36046bf8e6e)) (q (w 0x1c363a1872e8d83 0x1d5a377c6e50ddd 0x1c8c3b6472f8e76 0x1b2636486d28e67) (w 0x157200cc7010031 0x2172369c6370b4e 0xbea3abc2c7058a 0x17ca3b6c361021e))) (q (q (w 0xb723bfc5b708e6 0xb4417847918586 0x210418247a383c2 0x1ea608b83048f4f) (w 0xa643d6c5a912fd 0x1ed61eb87748f67 0x1ede2c485cd0be9 0xe1a4d1c2c30ed9)) (q (w 0xce438249a58532 0x11bc29749a78666 0xdcc41e49a98a06 0x200c11482270606) (w 0x26ae10185cd0b12 0x26b62e685891005 0x26be08b81130d49 0x1cca4d8c3390fc5))))) (q (q (q (q (w 0x15f24d9c1170226 0x26de2e689b58406 0x251a4dcc3710749 0xe9c1d082a5055e) (w 0x26ee16082fa928f 0xbb24dec1a510f5 0x121442d49bf8072 0x240c17d485b890e)) (q (w 0x2706068849c9207 0x153a4e1c46707f9 0x31430282eb039e 0xb724e2c49d092a) (w 0xa9412149c79086 0x3e432e49c9855e 0x27361ac839c9397 0x273e22f84650805))) (q (q (w 0x14424e8c6170975 0xb2442e49d389de 0x165c2cc85e893ab 0x276602083b893af) (w 0x3e44edc2cb05f5 0x277e014849c93bb 0x278606480f7025d 0x1ab24f1c60905f5)) (q (w 0x27960068013002e 0x179a4f3c08b0165 0x119428a49e98b4e 0x124e249860a88cb) (w 0xbea4e5c1011395 0x16a42a549eb81fa 0x165c2ce863293db 0x1a4e349834093df)))) (q (q (q (w 0x1cf24f8c36f0739 0x27d60df89f38fe2 0x18c24fbc36f0c95 0x18a431a49f98b3a) (w 0x1252196c32d13f7 0x1c224fec3af0756 0x196c34649ff81a2 0xe7c1a489988d1b)) (q (w 0x280e327836f1403 0x2816135826905fd 0x18da4fcc59713f1 0xf1c4344a078492) (w 0xca44fd4a098b62 0x282e025856c93f7 0x2836136826912ed 0x15a2507c53d0a99))) (q (q (w 0x282a508c4410886 0x3f40994a0b8092 0x285632e868e9427 0x152a50bc5cd0bf5) (w 0xdbc1cf4a198a7a 0x28762e686489437 0x18ca50fc53d1415 0xf41d948ab9156)) (q (w 0xca41ae83829443 0x5c00986a89447 0x92c5034a25801a 0x289e2e68580940f) (w 0x2792510c1c71441 0x107443449e58f3a 0x18943254a298836 0x28b61b183869457)))))) (q (q (q (q (q (w 0x28be2cb859b0a95 0x28c620d841d0fd9 0x28ce34e86b30b69 0x192c4a6c94d097d) (w 0x217619b885c946b 0x28de2e882070af9 0xdbc50182b11331 0x4c35f4a038c9e)) (q (w 0x28e63e08017001a 0x125251dc6150c95 0x1fcc4cc4a3d890a 0x1fcc4c54a3f8c9e) (w 0x262e32782b1054e 0x14421e2c3c507f1 0x123c25f4a41887a 0x23261b088c89487))) (q (q (w 0x90a522c5a90bd9 0x190a523c2b1054e 0x71c1764a498b4a 0x16845244a4b8396) (w 0x293630c82f09493 0x3d4527c3d1097d 0x12fc30d857e94a3 0x295619188b694a7)) (q (w 0x16a44344a57938a 0x296615c83a690d3 0x296e380834b1495 0x83252ec6270c61) (w 0x297e2bf857b0502 0xbba2a1c5a30a85 0xa142ee49bf937e 0x298e24783b694c3)))) (q (q (q (w 0x5ba440c5d31101 0x17543224a658122 0xfdc220851294cf 0xa345164a6988b6) (w 0x29ae0688496945b 0x152a536ca0d070d 0xbea2d8c3bf0b62 0x29c607e8a6f86c2)) (q (w 0x1452508ca110a25 0x1a3414e4a419482 0xd7c0f982f88d1b 0x29d60fa82fc94e7) (w 0x1a2434386611396 0x10fc21d856894ef 0x1ab2508ca11087f 0xfda53cc07700fa))) (q (q (w 0xac0574a7b87a2 0x17342fb402b8162 0xa4c1c44a7d8b12 0x29fe27985128527) (w 0x18da540c1fb0605 0xf0452b4a838b4e 0x2a1628284b694af 0x752543c17b0a21)) (q (w 0x16244db4a89849e 0xf2406a849c936f 0x192c2e1856a9517 0x2a3631a86250bfe) (w 0xfb2547c3330c65 0x2a4e2b88a91889e 0x18422684b507d5 0x2a5e05f815c952b))))) (q (q (q (q (w 0x1396274840909c9 0x292274c0e905dd 0x246202cc45300b2 0x246632887f30692) (w 0x126a54cc055041d 0x17344c546658cca 0x2a6e1e083f89317 0x255254ec05707d9)) (q (w 0x11a4365495580aa 0x2a8608d84b8953f 0x18c1408579041d 0x2a9623385129547) (w 0x39c553c07b02a1 0x46c42684ba9553 0xd344b189209557 0x2ab603d86a492c7))) (q (q (w 0x2abe2e283d50ad1 0x2ac64cf87f30741 0x2a0a559c4f10fd5 0x187417585570646) (w 0x3ac311896f03d6 0x52c0298150956b 0x2ae61a6839c956f 0x2aee2dc81e70aad)) (q (w 0x2af607080e70d49 0x51a55fc5410aad 0x25ca560c0e700f6 0x3943524973850a) (w 0x2b161e089c09587 0x81c2ec89911291 0x2b260c68510958f 0x1a82565c53d13d9)))) (q (q (q (w 0x2b3e0ea8acd8cea 0x192432389731105 0xf042a74ad19082 0x228256ac53d15a7) (w 0x3b45614ad7869e 0xcdc50383889587 0x27740f989d495b3 0x125a4eac2ff05f6)) (q (w 0x70c17c44cb8996 0x4142524adb8382 0x2b7e03f885895bb 0xe1a570c0cf025d) (w 0x17543244ae386c2 0x2b9e0c3851095cb 0x60445d4ae989e2 0x2bb623c853495d7))) (q (q (w 0x190a577c1e105d5 0x2544034af18b9a 0x2bce109857c812b 0x174c57ac5030c91) (w 0x2be631187a295ef 0x1e4257dc1ab02b1 0xd6417d4afd867a 0x75a580c0fd15ff)) (q (w 0x113425d4b038cea 0xb0c4f5444d8972 0x2c1e0408146960b 0x21ea584c3330705) (w 0xc6c3234b0b8326 0x6cc29a431f863e 0x12dc03084b8961b 0x2c461f284bc961f)))))))) (q (q (q (q (q (q (q (w 0xd84589c193070d 0x2c5e1e6855a962b 0xfda58cc1ad0a65 0x29843234b1b88b2) (w 0x31416e4a618c86 0x2c7e19882dc963b 0x2c3a590c60305f5 0xb0c3054b238c2e)) (q (w 0x2c9e1a58aee964b 0xd84594c18b0705 0xb4424780c29657 0x14ba061c11501c6) (w 0x4645884b2d8a02 0x2cbe13185be9623 0x1372598c5410ab5 0x1922599c4fd0c56))) (q (q (w 0x17aa59ac4470892 0x16fa59bc29908d6 0x12345874b3984c2 0x2cf630686429677) (w 0x2ca59fc33305b5 0x2d0e23b8b418122 0x1a325a2c2c31029 0x1562346c7af0e5a)) (q (w 0x174c2fd472d839e 0x2d1e27885108f5f 0xe0a5a4c3ed096d 0x3d45374b4b8326) (w 0x2d3624684b894df 0x14da5a7c203044d 0xd641c04b51836e 0x172e13885ca96a7)))) (q (q (q (w 0xc1a5aac36f0611 0x15c5554b578406 0x188c1784aab80aa 0xbc25adc2cd16b3) (w 0x2d7631181e101c6 0x7b25afc5010c85 0x7845ad41ed84b6 0x1014237888096c3)) (q (w 0x202c17e48818c9a 0x12e41f48a6296c7 0xb3c1764a63897a 0xa7c4114b6583c2) (w 0x2d9e24184a49047 0x15a42b6827103ed 0x2dae2a0881c96d3 0x2db606680dd0cc5))) (q (q (w 0x3400980170ddd 0x202c17d4b6f8df6 0x2b860c08ae096e3 0x2a123abc75705b9) (w 0x6442894a85891a 0x130c0a54b7388d2 0x46c26084bc96eb 0x2de62de855c96ef)) (q (w 0x1a1a5b5c58716d5 0x93c31b4b039606 0xa1c22a85dc96f7 0xcec5bd82da96fb) (w 0x250e30c894296f7 0x19441d0892112c6 0x134252496386de 0x2cfa5bfc11105fa))))) (q (q (q (q (w 0x2225c0c1bf0386 0x1e8c34f40898842 0x23ea210c07900fe 0x80c18147a389e2) (w 0x2e16075896e9707 0xb3408b81130d3e 0x2e260f0871c970f 0x2a025c5c1d91081)) (q (w 0xf5c2b64a8186da 0x20b25c6c1c50382 0x6140974b8f823e 0xce40c283829723) (w 0x2e562808b769727 0x3ac5cbc2010d3d 0x2e1c5b08b5d060e 0x2b4c39e4b87859a))) (q (q (w 0x2e1e0e281bf170e 0x2e660e281bf15a5 0xe0c07a83590609 0x314191818b025e) (w 0x188c0f08b6105da 0x2e1c3718b990e7a 0x2e7638e8b9b859a 0x7ec10a88af05d9)) (q (w 0x1ca44a48745037a 0x188c38e82cd173a 0x193c4fa874a842b 0x7ec10c88af073e) (w 0xdbc4a482150e3a 0x1d140de8b9d0e52 0x3ac34f4215859a 0x150c44b49f581c6)))) (q (q (q (w 0xba40ec81e10486 0x1cf2174c745037a 0x225e37f8623158a 0x8ac0cb80670269) (w 0xbb445782550e52 0xba41b98243112e 0x6f405e80e50dfe 0x2e1c37182150e8a)) (q (w 0x80c3f38975018a 0x26fa174c2cd060e 0xdcc1218255112e 0x77c076802d0456) (w 0x1f9c10082e90d3e 0x1d140de830712ea 0x2e1c3718215059a 0x77c016822685d3))) (q (q (w 0x14c5c5822686e7 0x6f418083730d3e 0xdce05d82150e8a 0x26fc3a5862313e5) (w 0x2e4439488af056a 0x3b401686ff0456 0x17c0fd869f03be 0x3d405d83730606)) (q (w 0x6fc3a281bd05d2 0x2e1c3718215059a 0x2fc5cb4215818a 0xda419087e70606) (w 0x18340ef81d90486 0x6f445782ef05d6 0x1ca410a82cd0e8a 0x2e6c3948a811736)))))) (q (q (q (q (q (w 0x13ac2514215859a 0x81c49542e98c96 0x85610a871c86e7 0x225e23c81b70161) (w 0xbc2495caab029d 0x70417e49f38c3e 0x2e1e07e8aab8386 0x2b6a5c5c2150e4a)) (q (w 0x15dc25f4b9186c2 0x13ac32445778c42 0x2e6e21683cc972f 0x7140e184830c15) (w 0x8545c88724973b 0x89c0ff88ae9723 0x161c57781e10842 0x6f452b873d0c46))) (q (q (w 0x27d45c887290e8a 0xf325cfc71d07d2 0x155c2ad874b0b6e 0x15040f08ab508ce) (w 0x1cf428786230b0e 0x2e8638e84eb1732 0x2e6439e85871569 0x12fc08c81150d3e)) (q (w 0x2ad65cf871d1742 0x2e862608501096d 0x2e7c5d08ab50e71 0x10864fa8420956b) (w 0x125c0628b8905e1 0x187c2408a570e7a 0x145255acab50c22 0x2e1c3714b8988d2)))) (q (q (q (w 0x2ad610a8725156a 0x70c0e0810f05f9 0x1cd410a8725170f 0xd0c5b24ab5956a) (w 0x13ac4774b658c46 0x2e843258739173f 0x2e342b6873507a2 0x2ad43a081c50382)) (q (w 0x27d417886190c3e 0x78431181fd0502 0x188c03c842093eb 0x88413e89f48843) (w 0x2d9441181e10842 0x1d140de8b910e52 0x13ac1f7850e93eb 0x12fc24e856d0e72))) (q (q (w 0x187c40887351742 0xbb402f8063018a 0x27d4457821115de 0x7140e084210442) (w 0x208c0f08623042a 0x6f45c8872916ca 0x71655a87410e8a 0x71410acb8b0dc5)) (q (w 0x8ac2108214838b 0x208c0e2874b0b16 0x1d140de81e116ca 0x71638e8b910e52) (w 0x267c45787f31261 0x2e6439e42159562 0xdbc42841c5838a 0x15f422783ea8843))))) (q (q (q (q (w 0x45c03c81468e7b 0x1fc16a869e8e83 0x80c3a08147060e 0xad42c482288d3f) (w 0x1a7e34f871c9263 0x1c824fac5c30bcd 0x2d1a558c1c51702 0x6342894ab5831a)) (q (w 0x11b415986c6968f 0x1ce43a585ed0e3a 0xe744b1864f0516 0x2e74317836f0742) (w 0x36c19186ff0356 0x2ac416f82db0e52 0x6fc3a281bd0386 0x2e1c39281c50e42))) (q (q (w 0x1b1e1e88b6a8c5f 0x2e060e288cf0e41 0x208a317c62f0dc6 0xc8c1cf487590ea) (w 0x119c278850e970f 0x2e3622385389717 0x5425c8c3330c6d 0xbf43924b9980fe)) (q (w 0x70c0e080f50236 0x23b20e0c62f0e6a 0x3140a5462f87a2 0x23b601e83cc8e6b) (w 0x2e760db84790a6d 0x21d25d0c6250c8d 0x6f44be89331242 0x25ac16d41bd8e8a)))) (q (q (q (w 0x70c0de872515b6 0x1c740e28721037e 0x23ac37f81c10356 0x1ca40e181c50e42) (w 0x233c37141bd9562 0x6f60e28721037a 0x2a6237fcab10e51 0x51c18482751002)) (q (w 0xc8c1b789f10d3e 0x70c16f80c505b6 0x1ca40df81c50e42 0x5d456d41bf9562) (w 0x7040df87251556 0x1bfa0dfc17f0dc6 0x1454233874b0c9e 0x6fe0de8739037e))) (q (q (w 0x6f60de86510dfd 0x6f60de8b81037d 0x14fa0dfc4eb1549 0x10d459741c18762) (w 0x71632689a88387 0x28b229fc62315ad 0x1044440469f831e 0x85632782148dc7)) (q (w 0x2d7237fc1ab12c5 0xdd4563471d85a2 0x1c960e982de8e43 0x2852394c64d15d9) (w 0x1a360de829d0d1a 0x9b413588630ad5 0x1d1608281308e73 0x2e723a5c7d31449))))))) (q (q (q (q (q (q (w 0x125a400c5010982 0x80411348638c0a 0x1c079487580f2 0x16ac2a54881801e) (w 0x12fa1dfc605077e 0xb2c17e48cf891a 0x224c24a49638212 0x18d4013885c9127)) (q (w 0x21760de8497092a 0x6f432b866f01bd 0x25f60758aa692d7 0x26a608a80e30295) (w 0x2856234819d0a29 0x1b7a512c2810441 0x145436fc46708d2 0x2a66089872e945b))) (q (q (w 0x2a9e0c381910d89 0x243e2c185a1121d 0x4c00680170d91 0x2e342994aab8dba) (w 0x424088896a9563 0xf0c42d4ac7820a 0x6f42d68497093a 0x2b6e28084be95af)) (q (w 0x2bb623984e10a69 0x2cbe13482710bd5 0x18d25aec2031291 0x6841494b81866e) (w 0x17c03184bc8527 0x14c02b84bc971b 0x3fc27a84a2973b 0x1fd616287f49747)))) (q (q (q (w 0x2e9623a84710019 0x3fc5d3c18b0265 0x195e0de86569753 0x216a002c1bd0009) (w 0x6f4331485b837a 0x19760de865c8cc7 0x1a22330c1bd0cc1 0x6f43454689837a)) (q (w 0x1a1e0de86868d17 0x8c232dc1bd0cb5 0x6f44154231837a 0x272e0de89ca9057) (w 0x275253bc1bd14ed 0x6f43ab49d5837a 0x2db60de8b6c8eaf 0x7e20dec1bd1605))) (q (q (w 0x1a22581c6610d02 0x19cc0eb4bab8cc2 0x80c2c3857c975b 0x2041104baf8a82) (w 0x2ece0f882209763 0x53a5dacb6d0805 0x7da5dbc1a90102 0x17aa5dcc6870cfe)) (q (w 0x4c3974bbb88ce 0x2ef63e58017001a 0x24925dfc6630805 0x6bc1d149259242) (w 0x123c08e84b89783 0x16a42ae86f49787 0x2f1630e86130b4e 0x2f1e131826102dd))))) (q (q (q (q (w 0x52244cc1c91131 0xc125e4c119173a 0x12f25e5c61f0236 0x157a5e6ca6307da) (w 0x157e16d82dd004a 0x1ec4e4808d0151 0xfb42e6847e979f 0x95c1d14bd1888a)) (q (w 0x7a42ac4bd384c2 0x7c123875683d3 0x4bc09a82e30206 0x8141f4857e8207) (w 0x2f5e05b896a97ab 0x145424b845b10b5 0x21ba5ecc3bd0786 0x21be18487a703f6))) (q (q (w 0x7a25edc0db11bd 0xc1c3d385750b7a 0x21043254bdd8796 0xcc619888e897bf) (w 0x2efa474ca490019 0x3640658be1877a 0xf4c2418811092a 0x41417d4be387b2)) (q (w 0x1e2a5f3c2c317cb 0x80c2c14be986de 0x2fb6106858297d7 0x2fbe3ef82b50ec5) (w 0x102c2aa88ed0aad 0x160a476c5a30b3e 0xcf438c4bf183e2 0x2fd62ac87d297e7)))) (q (q (q (w 0x2ebc0f888650f15 0x16a43e985870afa 0xd642d185a10bda 0xacc555846b0516) (w 0x1f7c20584150822 0x16142be4bf7856a 0x2fde5fb876297f3 0x22541608be50f15)) (q (w 0x8745794bfb85da 0x15ea579c5a30b42 0x16845fec57d00c6 0x249c2c14bff8b46) (w 0x30062d185a10416 0x53c2418add16dd 0xfa402b80610f82 0x1054208840b07a2))) (q (q (w 0x301610c87629807 0x168c2d08c030b06 0x300e600878b17fe 0x51c603c0c51021) (w 0x15c03087c1098a 0x300c602858307d2 0x2ffe2d185a117fe 0x10543118a570e95)) (q (w 0x1a5a3a5c4110816 0x26fc1778621017a 0x1de2601c5a30b4a 0x1bea3a5cbf70e96) (w 0x1d2c6014c0981d2 0x1de41c5839117fe 0x8143b1474b97ee 0x168c2d083e90b06)))))) (q (q (q (q (q (w 0x302e08787ea97ff 0x29242758bff0f82 0x2fdc3bc82cd0f16 0x2fb25ffc74b0726) (w 0x51c0a88af3095e 0x8fc2d080eb05d6 0x2dba5f6c02f0b46 0x10442058bed1602)) (q (w 0xb343c582c1082a 0xb445ff86970716 0xe445fb87790e96 0x8341f5858297db) (w 0x1bec07582eb15e6 0x1a5c5f687c117ca 0xb44166878b17fe 0x2fdc3bc874b0582))) (q (q (w 0x168c208823f0b42 0x1d8a3a5c38b06b2 0x3ac5f2c2eb03be 0x2fde08d830697db) (w 0x188c2ae81e10ec5 0x168c2cf8a570fa6 0xe2c5f6840b079a 0x10442848a4897db)) (q (w 0x20343c54a49882a 0x53c07a811717ff 0xe441ac876300f2 0xb72606cbed0ef2) (w 0x52c06280e117e6 0x2fa416182fb01ea 0x2fb43bc839106b2 0x5425f4cc0d0d2e)))) (q (q (q (w 0x1a5a5f9c14f0176 0x1c62606c113022e 0x1f043b18adf11ce 0x25045f687790236) (w 0x2bfa607c39117d2 0x2fa41c8894101ea 0x1e2c5f687790586 0x64428a4aff981e)) (q (w 0x1e2a5f6c46b17d3 0x1f041eb836f1026 0x2aac5f687cb0982 0x2bfc5f787630566) (w 0x1f6420a84110816 0x62409a4aff8e96 0x624062812e97df 0xacc10e8aab05d6))) (q (q (w 0xd6458287790ec6 0xdbc3c580fd0716 0x104420a8aff16de 0x16bc2a6438b8816) (w 0x89c4ea81cf1042 0x624099806700da 0xacc15a8aab0fbe 0x181c3b181f103ea)) (q (w 0x2c144f582ff0ef2 0x8fc1b7878b01fa 0xd643d885950482 0x104420a8aff16de) (w 0xe2c3a587d90816 0xe2e06b813080db 0x19123a5c3030f15 0x20aa4eac5a10b4a))))) (q (q (q (q (w 0x6445524aff8b5e 0x16842d2864b09d6 0x3046284864a981f 0x27543288c0f1779) (w 0x102c20a84111556 0x1d8c15a87df0566 0xec1e6406d80da 0x188c175855d1557)) (q (w 0x303e2d1859f0816 0x304e17e860915b9 0x51a60ac0f516cd 0x303441c4c1781ce) (w 0x3ac34b48398d2e 0xf043e94c1981c6 0x24b602f892c9837 0x2fd260ec11b029d))) (q (q (w 0x2fd62cf83bb0782 0x10f45df4c1f839e 0x308e0c9879c9843 0x1f4c3ef84671489) (w 0x1d8c14585870b12 0x20842ab4a458f96 0x167c120823f0fa6 0x16844da4c258b46)) (q (w 0x302438c49b58b46 0x6943bc82eb1813 0xe1c4328323033e 0x15f41ac81f10702) (w 0x26d43c5864b15e6 0x16842d287cb148a 0x1b43ce828b0b46 0x39434b4a458ec6)))) (q (q (q (w 0xce4175871901da 0x192c1ac83810646 0x1e7414585a10b4a 0x1d8c109820500da) (w 0x4144f18adc984f 0x1684613857c93c7 0xccc1c04c278b46 0x1b43ce828b1853)) (q (w 0x16842d288a69857 0x309c6158778914f 0x278c3e04c27914e 0x3a41da86fb07d2) (w 0xf443a487e901ca 0x30ac0c287189857 0x160c199877905d6 0x8642d185a115e6))) (q (q (w 0x309c1c08323070e 0x1e74453828b0ec6 0x213425c4af380da 0x62c414864a984f) (w 0x16842d2811b0df6 0x1e2c036879d0516 0xccc4e34c2b95e6 0x30be06b83c1185b)) (q (w 0xb3426087790df6 0x1e746158b57184e 0x1f4c1018a4500da 0x2bcc3c585a1175e) (w 0x30a43bc4a458ec6 0x30ae18482cd06b2 0x29141f580611802 0x2bcc3c582030b06))))))))) (q (q (q (q (q (q (q (q (w 0xa2c2d184110b42 0x29163b1806d0f3a 0x1e741458c2b16ad 0x1e2a579c76300da) (w 0x12843048af30eda 0xf44275806d0f3a 0x1f040318a45152a 0x2c543e54af387d2)) (q (w 0x1e74522828b0a02 0x30ac49f4c0180da 0x30043c58203136a 0x2bcc1f584ab0962) (w 0x1e741458411152a 0x12c6522876300da 0x24fe2d185a117d5 0x9043a48239121d))) (q (q (w 0x8642bd4a458b46 0x1d8c2d185a1148a 0x3d409744b18962 0x13a419c8718948b) (w 0x196409744e98646 0xdf427486fb020a 0x1966036879d0646 0xb6c16082c30e95)) (q (w 0xeec45b474b839e 0xd643a5855915e7 0xa2c2cf83330702 0x1e723a5c06d0f3a) (w 0x192a5f5c06d0666 0x30062d085a50a02 0xd64615c1930f96 0xa2c5f583810712)))) (q (q (q (w 0x128a5f5c06d0f3a 0x24ec1c4860102ea 0x192c3ef84eb0666 0x16941ac86450c9a) (w 0x1b43ce828b0b42 0x1b43ce828b1852 0x1e741458b129863 0x30ce61887cb00da)) (q (w 0x30c461983591821 0x1d2c3e98beb0f82 0x105420885a10b4a 0x2fae0ef86968e97) (w 0x142432688550fbd 0x16842d286450c96 0xa2c5a984150822 0xc0a5a9c06d0f3a))) (q (q (w 0x188c6124c11859a 0x43c1744c258fa6 0x16842d2878b06ee 0x30c60368241047e) (w 0x1bec619c18b070d 0xc1c3f48359181a 0xce438c8c310606 0x1e7414586130906)) (q (w 0x30c6191877900da 0xc1c24180f512a1 0x1f0425887d9059a 0x1bec1eb89e2986b) (w 0x12c43ec84e90cb2 0x1db2274c06d0f3a 0x30d43c584e90582 0x1e743e08b531862))))) (q (q (q (q (w 0x1d2c3bc8c2500da 0x8fc1bb8c2a89d3 0xd841c382f70482 0x1966036879d0516) (w 0xb345c78beb044d 0x1e2c1668307023a 0x13a43a587790cb2 0x46c5d386fa8cb3)) (q (w 0x2d4e166830701ea 0x1bec03b81a10db9 0x2fae07280e90d2e 0x65c36e80810df5) (w 0xbac5f587190336 0xe041c38323005e 0x86c5a9878b06c2 0x1de4274865900ce))) (q (q (w 0x1b43ce828b0e96 0x1b41b0879c832f 0x196608d830889d3 0xe041ac84e90f16) (w 0x13a6036879d0516 0x1d2e2d085a516bd 0x2d4e192832f0d15 0xbb417880e906a9)) (q (w 0xc0a5afc2410472 0xd645894beb8c26 0x2c4e036879d0516 0x30220cbc1970ec5) (w 0x2c4c3224c09833e 0x1a5a589c5a10b4a 0xa2c1c34c2b81c2 0xe2261ac06d0f3a)))) (q (q (q (w 0x6fc3254c378666 0xd643ef85a10b4a 0x2c4c2f88c23186a 0xf32589c06d032e) (w 0x26840a34c238816 0x1c4be803b0982 0x15740db8b5f1846 0x26862d1859f0c46)) (q (w 0x2d841918b2b0f15 0x1b43ce803b181e 0x168c2cf86230aba 0x15744d086fb079a) (w 0x168c2cf840b0c46 0x62c3ce49a180da 0x30540a34b5f80da 0x1e2c1608302981f))) (q (q (w 0x303c062879105ba 0x1bec27487c107ae 0xe040bf835916be 0x26843bc83330712) (w 0xaec10f821d0b1a 0x8fc11c85f1057e 0x1f64036879d0516 0x2c4c3e581970962)) (q (w 0x16941ac8644843f 0x3fc3f542bf8b42 0x1bec6188bfa89d3 0x1de438c82eb01d2) (w 0xe0419183330672 0x1b43ce82bf0516 0x1f040cb8763043a 0x2c4c3e5821f0e96)))))) (q (q (q (q (q (w 0x87e2c58762832f 0x83e02a8217041d 0x17c65c683010421 0x15624d0c06307d9) (w 0x1f02589c2190426 0x2fee2608b5f87ae 0xafc0a885170c95 0xe04062817f06b2)) (q (w 0x120c19984990712 0x1e7414585a10b4a 0x12c411f820f00da 0x65c3b18b130776) (w 0xd64600420f8b3e 0xccc3e083811627 0x8646128779041e 0x1b43ce828b0ec6))) (q (q (w 0x842107c7d3032e 0x1f042808b8d16ee 0x26141e88bfb07ae 0x65c0f8823f041e) (w 0x259a107c4b10fb2 0xd6461942198236 0x1bec14584c51802 0x3056036879d041e)) (q (w 0x1f2a611cc05032d 0x17c44b34c15982a 0xf5c3e085011802 0x104411f89851342) (w 0x12c43ec819703e2 0x271a258cc150f96 0x35c19982e3183e 0x1bec47686230ef2)))) (q (q (q (w 0x1b43ce87cb041e 0x65c60284b10fa6 0x12c60e782da841f 0x18d445b860317ea) (w 0x23b431187790666 0x17c6036879d1846 0xe22476c5c71055 0x1e74107828b0326)) (q (w 0x1b43ce833300da 0x1e740c9820e92cf 0x314442420f80da 0x1de42f887d305d6) (w 0x65e0cb821312ce 0x65c191820f0711 0x1d8c036879d0516 0x65e0d28c0880db))) (q (q (w 0x6641d3834b0e31 0x271a107c06d02fe 0xf0443445f181ae 0x2fd602e83ec92cf) (w 0x167c32787b70ec5 0xf0424c4c0580da 0x145260ac0d71813 0x83e22c87cb041e)) (q (w 0x1b741eb807107f5 0x83c3a584790f82 0x17e460287d908b2 0x193c036859f0b42) (w 0x16842d288cc841f 0x1d2c5af83fa919b 0x102c36e847d00e2 0x144a23ec4590822))))) (q (q (q (q (w 0x27ac0c68359172e 0xb0c23e84790f96 0x17e422c820f0ef2 0x1f64036859f0b42) (w 0x193c466878b180a 0x11f603789ca841f 0x83e3ef820f0f39 0xff41e0821f0fa5)) (q (w 0x1b7403884590bea 0x167c2d085f908f2 0x1bea10fc7df00da 0x2a242a5420f841e) (w 0x69428a4a898a9e 0x17dc22c86fb16bf 0x1f7c036859f0b42 0x223c1074b97841e))) (q (q (w 0x2b3c2a74c058df6 0xf0451e8a8b15b2 0x16c40d287b10b2a 0x162c3e9853d1422) (w 0x30143b181a50fbe 0x2e5e10786fb172e 0x15f43c581f11191 0x168c2d08589136a)) (q (w 0x1f7c5cb87d90ec6 0x19824dac6fb041e 0xf0451e4b97943e 0x1f7c32687ca980b) (w 0x308e32d86ae983f 0x1b724dac9b5183d 0x6940d087cb08f2 0x87c28a87ca983f)))) (q (q (q (w 0x26d42fc8459183e 0x1f7c036859f0b42 0x2042107c6fb041e 0x1bea10fc7eb024e) (w 0x194446649b589d2 0x1f0458987ca919b 0x2d5c1f64b13936a 0x1a5c308811d15b6)) (q (w 0xb343f48b8f1806 0xccc19c87790e32 0x1e740c583830646 0x1bec20885a5123e) (w 0x26d43e087cb0ec6 0xf044f64b139626 0x188c2ae4c1f8a7a 0x30c63e98821184b))) (q (q (w 0xcdc61ac2950701 0x300432883769873 0x1f2c120823f0e96 0x26d658989b50f82) (w 0x2a92589c1a51611 0x83c4da86fb031a 0x2a960c586fa936b 0xc9461dc28f1055)) (q (w 0x1146094c3d865e 0x1f62609c105008e 0xf441ef893f927e 0x32406a8b670cc6) (w 0x1d8c37d87b1024e 0x282452e840287bf 0x2d9c3e984410b52 0x31409383df16c2))))))) (q (q (q (q (q (q (w 0x26d43b187b10b2a 0xe9a1efc20f0df6 0xf7c24b4c3f8ca2 0x198a1efc7c10906) (w 0xeec6184c41809a 0x297451e85a91863 0x168c2cf8241047e 0x240a621c20f0ec6)) (q (w 0x73c41083590b52 0x1e741a582eb073a 0x3140688719154a 0x1d8c0368241047e) (w 0x1bec082817f041e 0x207c1f887449207 0xf7c3c58add1206 0xf7e37d87c10906))) (q (q (w 0x288c1c38c391875 0x1694325835909ee 0x13ac3d885950b42 0x1f4c5048c43136a) (w 0x1de43b180c516c2 0x6cc61f481f841e 0x1b440f879d0696 0x1bec06887190ef2)) (q (w 0x9cc5038688903f 0x179c2f686291642 0x1a8451885ad1126 0x110460986610cba) (w 0x1e2c0828add0266 0x165406480d5103e 0x310c24189b50f62 0x207e37d820f0ef2)))) (q (q (q (w 0xf7c40f80ff025d 0x1de437d87c10f96 0x207e118867c87bf 0x2a943ce88cd0f95) (w 0xd6432886489207 0x1e74481878b17ce 0x26d427585a1154a 0xf7c37d87c10f96)) (q (w 0xa3c06b81029207 0x1ec42ca83330712 0xf7c10786fb0f82 0x23343ce41039206) (w 0x882081c7cb0206 0x19443ce83330962 0xd640f880670c92 0x4145f382fd0266))) (q (q (w 0x240c081878b0586 0x1b42d087c107be 0x26d427587630df6 0x11041fb41038f96) (w 0x1e74328874a87bf 0x12c608187cb154a 0x179a1efc43d07bd 0x1f4c21e84430b52)) (q (w 0x300c355862309f2 0x310c191828f0d16 0xe0c1c38c391446 0x1d8c2ca82cd171e) (w 0x12c424f820f136a 0x19443ce8c0106b2 0xddc3e581030e96 0x8fc3a58c010ca2))))) (q (q (q (q (w 0x12c608187cb0482 0x2ca2355c81f03f1 0x19441ac879d0666 0x12c43bc874b1802) (w 0x40e37d87cb0206 0xbac0e787f11041 0x1e2c07e812f018a 0x19541c7818d06de)) (q (w 0x16842d286430c96 0x1d8c2ef8241047e 0x40c28589b509d6 0x229a107c20f0df6) (w 0x27da258c9b509d6 0x1e2a3f8c5a10b4a 0x2c4c3ce87f1160a 0x40c10787790962))) (q (q (w 0x40e4da84eb0df6 0x261460c8b610fa5 0x83e08181f10402 0x20aa258c4831125) (w 0x2e7434b45b38b66 0x1bee081814f1282 0x40c0708bdb0e31 0x25040a5892d0d2e)) (q (w 0x306240fc1030612 0x40c0a5814f00f2 0xf445fd893e9127 0x83c3ec49038206) (w 0xc1c3b1890316ae 0xc04487420f859a 0x254417483eb0fb2 0x8e410780f5022e)))) (q (q (q (w 0x9043a485a10b4a 0x120c24f85a30822 0x19342fc420f8206 0x1ecc1fe87df08b2) (w 0x1a5c38e87d30782 0x1e4040807f0dba 0x1b42cf85a100ce 0x146432142e98206)) (q (w 0xfae2d085a50a5a 0x229c48781f105fd 0x2fec3f587d909d6 0x51c60780f507a2) (w 0x301c1f5876305d2 0x1d2411c820f0f16 0x1e7408185a30482 0xd560d68354841f))) (q (q (w 0x2d5c0f889870fb1 0xd5417543eb860e 0x303403f81df02a2 0x1d8c5b087d307d6) (w 0x40c1208239059a 0x26c438c4355980e 0x5421f5c103035a 0x1e2c1f5876305d2)) (q (w 0x40c1078c0706aa 0x1292107c79d0f96 0x16543f584f517c6 0x1e2c08784830f62) (w 0xe9c1a58719119a 0x40c0dc806d0ca2 0xe0a107c7cb041e 0x2d9c250817b02ee)))))) (q (q (q (q (q (w 0xba624187631206 0xba41aac9a30f15 0x83c3bc879d0666 0xd6440742e98f96) (w 0x19443c589d507d7 0x1de43e582e9119a 0x63c1c142e9841e 0x2edc1ac86dd0a33)) (q (w 0x6b456f8c0d103e 0x1b723a4c1030666 0xa6460680590056 0x147428d87df103e) (w 0xd6415f864b0c9a 0x1c640c283830712 0x169419987630e92 0x40c036823f0b42))) (q (q (w 0x24ea015c7790f3a 0x2dec2af86870c52 0x12432e87b10b2a 0xe0443282fb04d2) (w 0xb0c16d80250f62 0xd5202cc3330f22 0x1de43e5879d0056 0xe92015c2e9041e)) (q (w 0x2334328878b07d6 0x83c3bc802b0372 0xae3e5810300da 0x306430881ad11f9) (w 0x2f0c49384b90df6 0x130410c82cd0236 0x194460085010206 0x90411f83770e96)))) (q (q (q (w 0x83e3a586511802 0x5fc0db89a50db9 0x140408d8bc30df6 0x19343ef81030982) (w 0x30041ac86510f3a 0x33402c42198e96 0xccc10c878b0f22 0x30041ac820f0ef2)) (q (w 0x194432687df0f3a 0x1f2c01587c10e96 0x16623486dc8057 0x15aa107c17f0a21) (w 0x1f943ec42198bfe 0x168c2418655136e 0x142c24f8a4909e2 0x1fc215fc7630056))) (q (q (w 0x105420882bf0a12 0xafe015849f0a16 0x8ac11085890421 0xd560878ab285d3) (w 0xafe15f878b0056 0xfae13782730ad5 0x14261c181930055 0x40c08d87e706b2)) (q (w 0x51a28dc2bf0f82 0x1a5c062807f041e 0xb0416a820105ba 0x1d8c28ec3050612) (w 0x1f04081811b0056 0xd6428d8779057e 0x146e3ce85090f3a 0x146c3c583610a11))))) (q (q (q (q (w 0x30c445b45098f3a 0x167c120823f14ae 0x147228dc7630b46 0x1f041ac802b0236) (w 0x1de40818763057e 0x2dcc36e451d8a36 0x1d260a386fb8102 0x314015810302fe)) (q (w 0x1b740da8b068e97 0x1d2c28984690f97 0x1d2e06281030056 0x1a5c0f8807f0441) (w 0x3d408c811505fa 0x73c3a5810300da 0x1e2c161879105b6 0x1d8c15f87c10a3a))) (q (q (w 0x147628d87790a12 0x50c11088851041 0x1b4120823f018a 0x83c01541438206) (w 0x1c7460d83fc8fb3 0x1e436e869708d2 0x40c033807f0102 0x67436e47e58056)) (q (w 0x1c6404c8511131a 0x3ac0748c190286 0x8e444987e5028e 0xac3ec806d0816) (w 0xb04419419d8206 0x1f2e5b987ca903f 0xec2ae88850fa5 0xc1410086131072)))) (q (q (q (w 0x40c2d1859f0612 0xb840e787cb06de 0x207c081802b0e96 0x73c37d822085c3) (w 0x219416d81f10b47 0x1b4170878b0586 0x146c3bc851d0056 0xb8628481030ec6)) (q (w 0xb8407a811b17fd 0x147415f87c10206 0x1442170c51b0ef2 0x1f4a0cbc02b032e) (w 0x65c577850994ae 0x1de43b182e10646 0x8841608872832f 0x1e40368201171e))) (q (q (w 0xccc170451b8206 0x1d8a0cbc79d032e 0x2f9434b419d833a 0x67408c81151832) (w 0xc8c15f87c10206 0x9442f6419d85c2 0x1b43ec89f08a3b 0x1bee0cb82e10646)) (q (w 0x1b406285a31049 0x7c43a4802b0206 0x1f641ce835910ca 0x1e2c015810300da) (w 0x1de417083230df6 0x168e0cb8763033a 0xbec1ac87d90739 0x65c170832300da)))))))) (q (q (q (q (q (q (q (w 0x46c3c582c301ea 0xafc3e081030b46 0x27120cbc19d0ef2 0xf0440d419d8782) (w 0x40c0738c2a85c3 0x1bee30488708b47 0x16428a47498662 0x40c0bf81b500b3)) (q (w 0x1694325474b8056 0x16960cb84eb0b42 0x1660bf81a900b1 0x40c07487e5028e) (w 0x168a3e5c02b0ec6 0x2e2228dc0c50a36 0x20436e87d3834e 0x1f660158103028e))) (q (q (w 0x1f6401580590205 0x1d8c15f87c10a36 0x8fc1bb85a480b3 0x1de402c851b8482) (w 0x142202cc79d0f96 0x119c3ef85f70b16 0x167c2d0851508b2 0x1e740cf876300da)) (q (w 0x142601580590e32 0x1c6428487490ef1 0x1fc202cc79d00b2 0x7c4432450989d6) (w 0x73c1ce822106b2 0xb0c16e88250646 0x168c03c85090f16 0x6ac0cb806d018a)))) (q (q (q (w 0x293c1fd459f8206 0x1b7434b8469091e 0x19c03f808100f2 0x1f2c3bc859f028e) (w 0x13ac15f87c10356 0x40c02c802b032e 0x2634553459f8ec6 0x1654449814317b2)) (q (w 0x12743b1806d0f62 0x3064020802b018a 0x8e420580eb0132 0x12e20a1c59f0206) (w 0x125c24081430282 0xafc3e08103018a 0x51a0a1c19709d6 0x1640a1874b0fca))) (q (q (w 0x65a0a1c7630206 0x2bf202cc0590a12 0x50c3bc823981b6 0x1e2a0a1c59f0e32) (w 0x5aa02cc14300b2 0xe3c1208a970b46 0x1a5c27588e9072a 0x102c2088119022a)) (q (w 0x169408d851b082a 0x40c15f87c100b2 0x2c436e4143832e 0x61c28a845908da) (w 0x1d8c03f81430e32 0x294285806d09c6 0x1f7c2d28395047e 0x1a5c27588e90c9e))))) (q (q (q (q (w 0x102c2088119022a 0x146c0158197082a 0x1f0408180590236 0x37432e402b857e) (w 0x110c21e85ea80b3 0x40e0d089a480db 0x18d20a1c04b17ad 0x189c31a416b8672)) (q (w 0x8fe5d18402832f 0x9063318c050805 0xafe26f84e113c9 0x1f72205c6290c65) (w 0xfc409844118bce 0x3fc2418499094a 0xf64331823e882b 0x32406a87610eaa))) (q (q (w 0x1fac24184a50882 0x12541de841501fe 0x7244c0423f8906 0x105601582cd060e) (w 0x2efa205c3290815 0x15fa284c3c307a6 0xb34183451b8416 0x16742cd860a8b2b)) (q (w 0x1686311883a8b3f 0x168e2c285cd1325 0xac1b7872b1081 0x1e5a319c30b0b4b) (w 0x1bd439f87130dfe 0x1a5e01587850f8a 0x1b761ae83630d0d 0x50a38cc6030c61)))) (q (q (q (w 0x1fac24a84a1004e 0x2b9c0a1c9fd0906 0xef41ec85088e93 0x12940868b6c8a13) (w 0x120c1de85090806 0x13dc27a874b819a 0xd601a81ec8ec7 0xc0a086c10d0949)) (q (w 0x19120f6c1cb0392 0x17345fc47798b9a 0xdbc323478b8a82 0x4361ec810c8f3b) (w 0x276a1ecc5850aa9 0x24641d041098212 0xf623d8c02b0372 0xac3f943d98a82))) (q (q (w 0x90e01582428f83 0x22c23e5c02b109d 0xac42f47d98056 0x1f9601588ae8fbf) (w 0x24ca3f8c02b1241 0xac41e47f38056 0x207e01588409037 0x241a410c02b1301)) (q (w 0xac3d348398056 0x20f601589aa8f4f 0x251a006c02b0019 0xac48548418056) (w 0x217e01589c8909f 0x5a009c02b0025 0xac51f40178056 0x224e015891890e7)))))) (q (q (q (q (q (w 0x852453c02b148d 0xac4c542158056 0x22c60158ad0915f 0x208a37fc02b0dfd) (w 0xac5d248238056 0x23a60158924919b 0x2f3a481c02b17bd 0xac44c49078056)) (q (w 0x21be015886e9133 0x182a015c02b17b9 0x193c3bd490b8592 0xe9413d87e49233) (w 0x1ec632881b90f62 0x37a485c6291215 0x100c3388951016e 0x1c42490c02713fa))) (q (q (w 0x1922492c1ab0372 0x24ce44987b18f62 0x1fe249dc00d0e65 0x1ea400c47f98c46) (w 0xb343118b8511fa 0x1a223d4c7070e26 0x252436048fd86be 0x1fbc4948636927f)) (q (w 0x1a4e32d86928fdf 0x1f3211fc23f0dcd 0x209a494c6510c9e 0x221a413c34b0366) (w 0x7244a449478906 0x1bb406b84969303 0x26043f849878ed2 0xe84323829f0c32)))) (q (q (q (w 0x6cc1b78651074a 0x35c44487670ee2 0x224c32887b09303 0x1fba3d8c71f0eb6) (w 0xb0c5bf47ef8b52 0x6e447887b09127 0x1f023d8c4830eb6 0xe941d3898b8692)) (q (w 0x1f943e083a0931b 0x26364c6829f0552 0x2bbc068834b0e35 0x268e06287d50dfa) (w 0xc8c1788bc50c6d 0x1bd457781e10c46 0x1f1459387109357 0x26d606286f301a2))) (q (q (w 0x3fc06485090949 0x12544fe83bb1356 0x26ae062823f0906 0x2bbc4dbc34910e5) (w 0x26da4e2c6e50dea 0x1c4c3118aef14b6 0x268c41389c501a2 0x13ac27a86511356)) (q (w 0x251c11f89b5018a 0x2bfa413c81109e2 0x18dc1338629083e 0x268e19187f10c6a) (w 0x1ba44d5c7630929 0x26d6413848313fa 0x5c49dc0131275 0x1dac27a8508936f))))) (q (q (q (q (w 0xe9c15487c0938b 0x271456e49c98742 0x260406480d7092a 0x8fc27584f1136a) (w 0x155a413c483104e 0x26062c581dd0b72 0x1ec2413c8271021 0x1d8a3d8c4eb09e2)) (q (w 0x1ec44dac74f13fa 0x209c2418497092a 0x71c5ac873e8f63 0x6e449949c58396) (w 0xeec36949338ca2 0x2bbc4b08323092a 0x13c43e281e10c46 0x3144e289330906))) (q (q (w 0x26ac3bd493389d6 0x24924d5c9fd0906 0x276e42289d581b6 0x88c3db80790421) (w 0x7742dc89f78456 0x1dcc391858b0f82 0xdc41b782b50c9e 0x16e42c589f6947f)) (q (w 0x1fc43e0871303ba 0xdc41b782b50c9e 0x1cfc2c5822293ef 0x36c4fb81c70392) (w 0x276c1d383a5147e 0x26ac32782b509e2 0x251c41387b11266 0x268c5f187049357)))) (q (q (q (w 0x1e743b384f71026 0x22dc31a8625099a 0x1dc432889c90646 0x204e4fe84eb0e46) (w 0x13dc241874b0929 0x276c40989fd09ea 0x251c49989ab09e2 0x15623a5c8270f62)) (q (w 0x162c0ee87b18b72 0x209e19186d29027 0x7843118aef12c2 0x440e4893e9267) (w 0x24fe00a81cb0016 0x26623a5c74b1021 0x1e3c3b149a38b4a 0x12541dd89330ed2))) (q (q (w 0x1d4c3cb80c50906 0x1d2e40889470e96 0x26ae00680170d49 0x276e3e088230749) (w 0xe9c1d083691045 0x16962d2864693ef 0x1d9c51fc0d70dd5 0x27ec56c8688948f)) (q (w 0x293e045803e9493 0x29241c4826b0705 0x296e5c887669493 0x2a5e33180470949) (w 0xb6a499c9330f09 0x2a5c5d44aa58c06 0x2a5e24180c901fe 0xd8408489b101bd))))))) (q (q (q (q (q (q (w 0x100c3388a970dd6 0x125401384f713fa 0x2044241874b05ae 0x12941f884949567) (w 0x13d45594ad18906 0x24cc2a288909567 0xeec40880c50ea2 0x37a56fc483092a)) (q (w 0xd844d886710212 0xd7c17f46718806 0x25ac337804d0cb6 0x1a2c0e040df81be) (w 0x182c1af85470aca 0x37c05c810912c6 0x2e0419c8ac7094a 0x19c42668a5d032e))) (q (q (w 0x27ec56f80df89ee 0x9c16b89fd0e96 0x4944088483092a 0x42462084a48383) (w 0x100c1b0810f11a6 0x7060e08ab28213 0x151e25886030ed9 0xf1c1dd80c51266)) (q (w 0x1d42337c483092a 0x1d2c0e0866f0a8e 0xfbc2f541c19022 0x1ac413882410b6a) (w 0xbfc026865d10ba 0x2b44099837d06fe 0x133452e81971702 0x161c59841098212)))) (q (q (q (w 0x27f43b187668483 0x120c0e08495092e 0xb6c2a4855e8cdf 0xb0c5c8833316f6) (w 0x125424b80cd1126 0x41408446718906 0x1ba427b80c915ba 0x120c24b8495004e)) (q (w 0x37a084c74b13f6 0x19bc3388109024a 0x125c24a802713fa 0x1d2c0e089fb0906) (w 0x107c2a38a5a81bf 0x1d2c0e0849501be 0x91c1c040df8906 0x1a22084c2db0abe))) (q (q (w 0x1bd20e0c325065e 0x100a2a3cb61110e 0x1d2c27b866f952e 0x120c24a802713fa) (w 0x179c3ea46719022 0x22c4481864d0b86 0x189419182eb03b2 0x12c44e287c50c6e)) (q (w 0x19c41e3841b083e 0x13ac11f8b610a8e 0x125440880c509e2 0x12c606f82cd0906) (w 0x1e9a2a3c3390e05 0x2d6c4b781e7135e 0x120c38f88870eba 0x37c1668811018a))))) (q (q (q (q (w 0xc0c17a881e8ce3 0x1f3c3a082030d52 0x32c3d48921035a 0x1a84086865d016a) (w 0x251c4e287c509ee 0x13c41bc867116c2 0x9c4fe80c505ee 0x1d2c4088483092a)) (q (w 0x49406f82cd05ae 0x120c24a83bd0962 0x35c3b840b589ea 0x1d8c37444b18de6) (w 0x120c24a89fd1022 0x4a41fd4671816a 0x19bc220843d094a 0x125401389fd0ce2))) (q (q (w 0xef43a588110906 0x19be27a8483092a 0x1524338caa50c69 0x1ac65c883330a93) (w 0x1ac635885451119 0x120c24a80b51369 0x1b1c3ba47419022 0x32c05b8921094a)) (q (w 0x120c350810d0cba 0x13d41de8773004e 0x1ac409289fd09ee 0x20442418495016a) (w 0x37c33787410e96 0x204424a89fd0ec6 0x71c17840b58906 0x14f42a740df8396)))) (q (q (q (w 0x1bf406b877a821b 0x1b8406d86e889eb 0x60409744f79112 0x19be2d485508a9f) (w 0x90631181e10481 0x20c2358c6511319 0x1b1e1ba881f0fb2 0x276a3a0c18f0d85)) (q (w 0x19444e48345069a 0x1d2e08b8834868b 0x1d8e07080e70e5d 0x1ea615182ad0485) (w 0x20c61b781ed0689 0x1bb441ac1b30689 0x1df242ec6e50dc2 0x1c9c3a88707068a))) (q (q (w 0x1c0c37f8752868b 0x212c1a248938e3e 0x1c221a2c50b0e0e 0x1e62469c1b9035a) (w 0x78444a492196d6 0x87c3a449338c46 0x87e05a88110a22 0xdbc43782a91571)) (q (w 0x291c0bf80f50dca 0x14443f580d709ee 0x261c16b823f1022 0x2d410f82d70906) (w 0x2d460580b511f6 0x1fac07a8988843f 0x1d263a787510ea6 0x2dd24a3c44f0c85)))))) (q (q (q (q (q (w 0x2044062851102fe 0x21ba4b1c50b093e 0x3d44b1486f903e 0x87e05a821f0fd6) (w 0x3400b80130031 0x261e040814892c7 0x1baa42ec85d0de5 0x3fc37549099212)) (q (w 0x262407f86ec935f 0x3fc37449b581ea 0x2d43f589af136a 0x1ac24dac0b51816) (w 0x1c9c3be87670372 0x2d8447949db8f06 0x26242418811018a 0x1d244ed87eb01ea))) (q (q (w 0x296e07a87ea948f 0xdbc1d282a910de 0x1da439187710ca2 0x291c3a489db108a) (w 0x2d410f89b51816 0x26d607f86f28e93 0x20443f580ff0285 0x26be4d787ea93b7)) (q (w 0x1bdc0c28a0d0709 0x1a1c06883390dea 0x2d5c12289db06b2 0xb344378b610fce) (w 0x8fc3a489fb135e 0x1284025865d018a 0x120c24a8027016e 0x3d442989fd1022)))) (q (q (q (w 0x1faa1c2c0b50fd6 0x3b43774853936a 0x1ba24d7c6e101ca 0xe1605a838509d2) (w 0xe12274c627099d 0x29221c2c0b51816 0x27f406c8661030a 0x120c24b8339016e)) (q (w 0x276e13482f8936b 0x49424b89b50285 0x1fac24184a10096 0x20b6166882c8287) (w 0x1fc36c871d0d91 0x20a236cc0790102 0x43c3c148298516 0x1d240a18384936b))) (q (q (w 0x2d44294143816a 0x1d8c5ba4385843e 0x1d2c47389250e22 0x1d6c3ca849f06de) (w 0x1d263f589b514b6 0x19740bf86dd0705 0x31405b80dd16ea 0x14223a5c33301ea)) (q (w 0x120c16e8499058e 0x9143a542c7832e 0x1cec3d2878310de 0xccc163810f01ea) (w 0x12c3ad87a5093e 0x1d243f584830942 0x87c0a18385016a 0x21c407f885c8097))))) (q (q (q (q (w 0x120c05a87eb043e 0x125211fc143047e 0x27f41c2c4830a12 0xb1c05b8333032e) (w 0x120c25089fd0666 0x50c11f80b50fd6 0x1c543a186fe816f 0x221c34b8b6b0f32)) (q (w 0x49424183d107ae 0x120c1a288930942 0x50c06d821f016a 0x2d4605804b016e) (w 0x2de16a8b568097 0x1b12025c04b1021 0xe1210fc1ad036e 0xccc0cb82c7019a))) (q (q (w 0x4c4d5423f93fa 0x12c11f84a0858f 0x12e05a84830286 0x17aa05ac3690485) (w 0xb345ab41438b8e 0xd7c1478386847f 0xb0c19982dc868b 0xe1613781f886d3)) (q (w 0x88205ac36d0169 0x7ba1ebc1fd00f2 0x120e11082290b16 0x198a250c3c317c1) (w 0x89a284c0c901aa 0x14d234bc2050b0e 0x19fc35046ff88de 0x1d2e12681d68e93)))) (q (w 0x1fc2025c9f90095 0x1fae4fb87f3053e 0x15fa39ec73d0afd 0x70c01f4811924e) (w 0x95440f403f8ab2 0x1a4a429c3030442 0x2a043f2485d84a2 0x1127))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,4685803656946319455745399667736709),(23,103366240837765),(26,98967322140813),(31,594281345004011761899538546821),(37,87),(44,14647012061239258005510),(54,62128782958640),(68,9887945740058838016004),(74,544759511306622050728527675525),(90,869299743725289634),(91,1040432130579153043),(97,968373436022988947),(111,134152566628500),(119,85772108734599),(129,508942496181723153),(132,2028404388097684947838993942331398),(134,56631627382820),(161,508963388110798895),(170,9224371956933029240979),(181,8187813917),(203,745532),(206,12617949285),(222,32040223829836485148057604),(223,122603130593312),(224,14905446628856040955950),(225,16108069005),(226,1085491220020134095),(234,1315079681447600132),(235,1315106069726666756),(244,8707908163811694452869),(246,12752183459),(247,1026919682631049348),(251,1324087980348203014),(252,1324114368627269638),(262,819750800968704134),(263,10805321822),(264,1035927981531652230),(266,1085473625216401568),(268,67627347927078),(271,1013398437112283152),(280,1769972931565568044),(284,3691421725),(287,1040432131384615062),(288,1040457421158785193),(289,102266259734690),(302,8855504636049311998088),(329,292766964148019217),(351,8302030241949530955840),(355,119860593524904),(368,6778675236),(372,596742111554383391329491157126),(373,103366241058964),(378,99517413433477),(395,864795044384964763),(399,140752388055195),(406,483357),(408,35737685082141),(418,508942495712141344),(424,8781650081018635673734),(425,105565801316508),(426,6510272567),(427,35737819324441),(436,35737819324436),(441,8781695141208258961583),(450,1324114369768120326),(453,29138736037896),(468,80273342496835),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(479,62129185644621),(482,55530034888709),(486,13691822212),(487,15302434948),(491,6494042136800291659911),(492,9003096605238333579460),(495,6375989316),(496,12027736550504854511622),(501,56631426015279),(502,126457663250566),(513,15053020595190753755202),(515,923326993851793540),(517,7248289851),(518,932334193106534532),(520,1080924390957080656),(521,986377388634980484),(522,100617462055062),(523,119860593524899),(528,9445818439364641104032),(543,56631426162767),(550,972895731106570390),(562,62128917159968),(574,14647012062339038109705),(577,596741507091464576815783280772),(584,8560158544446727987336),(585,549493035239882773),(592,32039854985039649364393990),(600,1008905282778824725),(613,6376087572),(626,15034196124),(628,51683154083866),(634,1080962876816883733),(635,98966516727829),(644,1842008533156143110),(652,35738289143825),(653,8560329705973257527431),(654,508950742452011053),(671,1031424932129906845),(673,15436906723),(675,92369446248509),(676,490947889351589941),(679,15944596504596),(684,1062977070777794724),(687,247607957346947703477347958790),(699,5071206587893929989214439466221718),(714,100617462005910),(719,7181320242),(720,1031427681043259540),(721,132506655170758),(722,9445858987704206065728),(728,6778798157),(729,2211045120615058287353740191547438),(730,13429734148748914294828),(735,131957301805228),(736,130307430383788),(741,1648379043718479911),(750,1080995317645164718),(760,37387422310425),(791,13355786320),(793,6752310066280509128768),(811,1751936540138848260),(812,968378385771577497),(813,1751958533056086060),(814,1787965337157812228),(815,3557064724),(816,1823994134176776196),(817,1842008532686258180),(818,59380406452244),(823,62129185521700),(824,4026966052),(826,3252517),(828,3350821),(829,3186983),(831,3252519),(833,14352044320389790793794),(834,14499618272979467206722),(835,1783483730447679532),(836,1819512527466643500),(837,1842030525603495980),(838,2271773491464582780496249394085892),(841,262462633392378466706752110620),(843,8523427179288220205191),(846,14942340130748496445506),(847,4362461201),(848,14610298737421724516418),(849,80273342496875),(850,92368775725188),(852,1026900988382969956),(853,32040297616812779986280454),(854,864771401797632064),(856,8301904127414525771936),(862,1080944183911415920),(863,963850593599782998),(864,819735405523927094),(867,57732960210173972947640468),(868,657604719426961424),(873,9003042556542897651772),(876,6678482547141717557264),(878,1783483730917580844),(879,131951059804241),(881,1085495068847775951),(887,684627416702812184),(893,3557187613),(895,77380144799411771899764896),(902,1035908187637710950),(908,884787),(910,1031423831812808851),(912,1153048511153365167),(914,454892702778163205),(916,8892344075504718184593),(918,1062977070777794597),(919,1008886589873487968),(921,810728206269186100),(922,972865490711134229),(924,463901001477644326),(926,8560329705974331129990),(928,684626312559861784),(930,391843405828882440),(932,10884056434532395089986),(933,1315106070867517444),(939,2150098844208105591415719610859524),(945,8264848494286016135264),(950,47833118335026),(956,1153058959735447742),(959,77380144857964065217847501),(965,132506655170726),(968,32989040254996),(974,1153058958460068023),(977,6510272577),(979,824256599887724694),(980,1085469776657326242),(982,62129185357841),(983,9445818460806795878576),(984,8892375604548789969060),(985,62129185497105),(986,1035926876180766772),(987,9445818463007362384041),(992,106115691282594),(997,77379554463061318557016224),(1001,6510092305),(1004,851279847053607069),(1007,73753330478608783041462468),(1008,35738154885152),(1009,35738154885149),(1010,869298644079460514),(1011,104465887043734),(1012,846776247090651269),(1013,77378373722800370482413725),(1014,884804),(1015,99515735351397),(1016,869298643609600157),(1017,77378373722804218773110941),(1018,32989308690457),(1019,32989040255001),(1020,8449478080004806123673),(1021,972895731106570438),(1022,463909248217432086),(1023,29139205824534),(1024,9445818456958974501009),(1025,1071984270166614182),(1026,140753462083795),(1027,66498963579883003948712076),(1028,17593863946257),(1029,51682885394454),(1030,34088551882774),(1031,47832917008437),(1032,70126220951324678992216199),(1033,1085493417432424617),(1034,270245118056046617),(1035,60480052568134),(1036,8302034753247350628512),(1037,105015844151461),(1038,8560329705973257527465),(1039,105015642783906),(1040,824258249155166358),(1041,869296994543542434),(1042,30240126828564),(1043,9003042556542897856676),(1044,105015239254048),(1045,262470492037476332793191841836),(1046,824258248953741447),(1047,9445818439365111021737),(1048,8301904128514037383325),(1049,106115154460822),(1050,1013416030373167261),(1051,5903665252851260743816),(1052,77378373754332164943773841),(1053,1098981675453816980),(1054,1085494516071604360),(1055,8781695141206178586793),(1056,77378373745326065200660625),(1057,4563820564),(1058,6641553030194527731764),(1059,7895931627206777421888),(1060,8892375584755768656008),(1061,725165861937872960),(1062,116010759012502),(1063,9445602263832338890897),(1064,9445818439365110866080),(1065,467996649773923203044710039688),(1066,7584129084),(1067,529901207450737286334504419344),(1068,7969714102104837128325),(1069,32039596730626465721270276),(1070,269902967459890680502558244892),(1071,869296994543485073),(1072,32989040255012),(1073,811028),(1074,34088551882790),(1075,13825794191),(1076,7584129092),(1077,9224471039422762541239),(1078,9003074085041039228997),(1079,824253301151514774),(1080,5503361053),(1081,1085489568940392610),(1082,8560113501852780404871),(1083,125357211033664),(1084,1080989267109191734),(1085,7584096288),(1086,633898146676441616215547707565),(1087,9445818464106941382829),(1088,98966516703367),(1089,138000387637410),(1090,827412),(1091,827474),(1092,98966515687445),(1093,491540),(1094,125356405727284),(1095,4362510361),(1096,125356539945014),(1097,58337644489923969447960738),(1098,1098981675453816996),(1099,72846082459332233862955144),(1100,1040433780048076967),(1101,6510215193),(1102,30240126828569),(1103,1941626),(1104,9003042535651304448173),(1105,105565197238297),(1106,62128917102660),(1107,1085473625552068770),(1108,884756),(1109,59380406452284),(1110,88512363921416),(1111,1085494516742758562),(1112,9445732865473827405986),(1113,7084401004151520624668),(1114,679996),(1115,557116),(1116,6778650694),(1117,30238717452308),(1118,73753035317191154129543332),(1119,756695457309204614),(1120,1098977826827509908),(1121,29140413874201),(1122,92368640614409),(1123,13221117972),(1124,35737819201561),(1125,869299193499615293),(1126,1013429776952729733),(1127,999919528229519510),(1128,1040437078246555702),(1129,1013398437112578076),(1130,105007051751446),(1131,30240126844950),(1132,130856783429811),(1133,117661570228391),(1134,62870636653085369849487502),(1135,4026966036),(1136,4868332964280174423327107244474504),(1137,72845455238512379174199438),(1138,35737819324454),(1140,77379554359460933263442077),(1141,3557179421),(1142,18777597050402363529304283675741339692),(1143,7584096350),(1144,1220690),(1145,125357211140160),(1146,8188207205),(1147,67077793030189),(1148,53199193175658590463164552),(1149,6510329921),(1150,122105418783589787358388268),(1151,9003056068993060806820),(1152,8187715613),(1153,9224444015624163000482),(1154,9445818464106941358256),(1155,3914965619491405717356738423931013),(1156,819740904289386517),(1157,53881573171255),(1158,1044962122512515238),(1159,69823804902881143901438114),(1160,633897844481704544924962390160),(1161,1013430327178879174),(1162,972895730301067411),(1163,6778290196),(1164,1157531219186810932),(1165,68010194790013415992754316),(1166,1153058958661574846),(1167,1126023616330735799),(1168,69218308948382454345678912),(1169,1026926273660190740),(1170,869283249036984348),(1171,109413689344135),(1172,141300197097568),(1173,65289927183388373549236359),(1174,972869339471618183),(1175,73752444805181622010978437),(1176,8892371081156141301896),(1177,1031427681043259561),(1178,118209782243481),(1179,77380144799408473029337248),(1180,69520245214845787398537369),(1181,8043708269822869651508),(1182,77380476876838841680847026),(1183,12953346102),(1184,972865490711134341),(1185,9445863475360914858144),(1186,56631157776406),(1187,1153058958460182727),(1188,106115154460838),(1189,103366240018453),(1190,67103316034428400521511079),(1191,8302003195060381991048),(1192,56630687973398),(1193,103366241058837),(1194,1044962122310688903),(1195,72544330876519807509135526),(1196,73753035317191151377784965),(1197,9445804949457486725286),(1198,124807187701924),(1199,62126970511368),(1200,124806717800596),(1201,981897982155915292),(1202,1067447680156934276),(1203,925797),(1204,1085494519158849702),(1205,163423802254450952530827460612),(1206,1040432131183132807),(1207,1031423832416747653),(1208,140754267127919),(1209,131403921899695),(1210,100617462079638),(1211,60480052568102),(1212,1013428677844287638),(1213,137453853196399),(1214,7969808679346279424133),(1215,62129655119889),(1216,9003096601389706879145),(1217,72846082459336082153635976),(1218,56631627399206),(1219,65288229979346952348926097),(1220,106115154485398),(1221,869299744128016546),(1222,9445602259984517972128),(1223,1130534909989191842),(1224,140753461821619),(1225,1071984270167023814),(1226,73753035317191152250495140),(1227,819740898450972726),(1228,9445818455308029493410),(1229,1035913683047817277),(1230,1153043558652370966),(1231,9445818439364506919072),(1232,126457663250599),(1233,77380144785879529319317568),(1234,508942496181780497),(1235,98966516015165),(1236,7969961813278951940243),(1238,1085494515803168934),(1239,6678405983748827086872),(1240,4362526749),(1241,6752319063033396625460),(1243,981897982156111924),(1244,1153027619291521184),(1245,98410451886102),(1246,62128917061657),(1247,1098981675319574661),(1248,4563640345),(1249,62128917086216),(1250,99516742271076),(1251,37387422310420),(1252,9445602263832808669344),(1253,14647012062339038109700),(1254,869298093987987519),(1255,123314603042287727034376258),(1256,1130522268155822230),(1257,6510305312),(1258,7121168376110975983637),(1259,7584178224),(1260,124804368728071),(1261,279253416822579247),(1262,34088551653395),(1263,2483191813),(1264,2147688467),(1265,391851654649405465),(1266,981897982156210240),(1267,62870636594536924620849285),(1268,130299712094288),(1269,34088551858201),(1270,62129185767492),(1271,876604),(1272,869298094457880736),(1273,1098994319703179412),(1274,131399223705680),(1276,107),(1277,532539),(1278,67),(1279,864776894657273877),(1280,633898146085970150077003858082),(1281,8892330548760434614434),(1282,30239858483222),(1283,401453),(1284,827469),(1285,56631425687559),(1286,56631627227183),(1287,59380540940324),(1288,463924644199129120),(1289,30238717452296),(1290,6509797393),(1291,9445818460808339390640),(1292,59380540940356),(1293,1153027620096893104),(1294,1153054011261960382),(1295,56631627014151),(1296,108312969494662),(1297,4362559520),(1298,8818336396986193051784),(1299,1085495069048881318),(1300,6778658893),(1301,130856783429755),(1302,131951059804192),(1303,7181475908),(1304,663629),(1305,2271899778577775274351287710793772),(1306,619041958920279965994392551591),(1307,8892375605650314944687),(1308,981902380337037398),(1309,130857119236286),(1310,745540),(1311,819738698689454101),(1312,6510207008),(1313,999917328065020051),(1314,83015275585556),(1317,134153036538019),(1318,1130537659036631188),(1319,59243416400319521383055493),(1320,999917328869679127),(1321,70126220933327874010955926),(1322,1548356),(1323,1482853),(1324,9445818439364976574609),(1326,884827),(1327,70126220951332925597876358),(1328,9445858997602965242062),(1329,69823657410009289765077124),(1330,66498484090639526938181777),(1331,1153058959735111855),(1332,53331616104480),(1333,5503164441),(1334,3800484178484821090336),(1335,83017490423858),(1336,35737819299865),(1337,463906499438460975),(1338,463901001544548359),(1339,144296838723706290810476723457673614475268),(1340,7084310912915574169664),(1341,13355319364),(1342,8892393620047616409769),(1343,53331683303456),(1344,869295345343258793),(1345,1941564),(1346,120411020517574),(1347,53330542067735),(1348,10773353456489376153604),(1349,6778200069),(1350,999903577793593382),(1351,67077457584181),(1352,131407076188294),(1353,131407277514886),(1354,14966907031),(1356,67706598095883976588689504),(1357,6778568712),(1358,126457663250569),(1359,92368641204305),(1360,8191327264458147291289),(1361,131404995559591),(1362,67623992074276),(1363,85771571437601),(1364,7969714102104837202053),(1365,13691822229),(1366,6198795139783477764230),(1367,62129319985231),(1368,9445746396616225054880),(1370,6510272537),(1371,972865490711117959),(1373,73753367372096930460377261),(1374,756691059329900678),(1375,9003074085041173471396),(1376,5903665252851260727429),(1377,815243902068105350),(1378,6778232857),(1380,6510329881),(1381,62129320009796),(1382,10810269458237556883522),(1383,2150158270771006118238528899162116),(1385,6778798116),(1386,6913040420),(1387,34156176271745788751806470),(1388,4362444832),(1389,1013428127752831126),(1392,29139004497942),(1393,35737819283488),(1394,1153054010657718447),(1395,6510329885),(1396,6510272541),(1397,30238516125716),(1398,77380144799411770892746909),(1399,1031427680908943508),(1400,1153058959735447774),(1401,1613884),(1402,1153052361591742654),(1403,1153054010859184318),(1404,1031423831812767891),(1405,8043649699386536173714),(1407,2292182188181057955849465059819566),(1408,105007051849753),(1409,30830043577577798159613956),(1410,34088551882777),(1412,35738289086496),(1413,7584096321),(1414,77379554490089513994952861),(1415,999917878962176135),(1416,8191327264457945718919),(1418,53330676473904),(1419,73753035317191154062360708),(1420,77379554490089514531528857),(1421,14026326084),(1422,81917643235378),(1423,292763116192899092),(1425,1130525566757953671),(1426,549493036112338997),(1429,35738154885145),(1430,9445746396616225120464),(1431,62127776063527),(1433,1013430877135978650),(1434,140751515803838),(1435,62129789476881),(1436,131957301805245),(1437,999919528296767623),(1438,140753931976926),(1439,35737685082148),(1440,62871706577752443885592712),(1441,72845344589573134576918664),(1442,270246217769000985),(1443,53332622835737),(1444,69521425955105635693084806),(1445,53330676531260),(1446,999919528296767638),(1447,8560329682331811217544),(1448,77379554490087314971369617),(1449,15089914069593136472110),(1450,106115154362518),(1453,1031424932129833108),(1454,1040437629077045417),(1455,53331683188761),(1456,1031424932129874068),(1457,423386197419933718),(1458,1031430430090764457),(1460,10847149439983603335174),(1461,1040457421293019305),(1462,1842008535035191302),(1463,981897982155882520),(1464,423386197889835030),(1465,6510329873),(1466,8265105203313335517332),(1467,8302034750497363517593),(1468,73752924623204367514050724),(1469,3557179437),(1470,131957436235919),(1472,8187813933),(1473,1040435979809603753),(1474,1031423832416788613),(1475,1153027620231053373),(1476,6509821969),(1477,7584096343),(1478,999917878961823879),(1479,968374537145360519),(1480,7248289845),(1481,4362584093),(1482,1013428126947401881),(1483,122407539720160235898421252),(1484,7969754636150751002757),(1485,15906414724),(1487,14966202465),(1488,140752388079739),(1491,35735805804552),(1493,262463237744553761983627837444),(1494,1747451633954234372),(1495,1071983720276615337),(1496,6494015113553259995281),(1497,792726454156722215),(1498,262470492037476332792856092678),(1500,32038674285319895036256262),(1501,62129789739056),(1502,1008926177124515936),(1504,77378373754336014173970577),(1505,999917878961954963),(1506,59243969834169126936748056),(1507,8744747577974843482260),(1508,67103352950413652806238343),(1509,968389931113570457),(1510,549710667369995814319500083332),(1512,8818485031718827982982),(1513,9445800424966601416864),(1514,8560329705974398263431),(1517,4026966045),(1523,391847256133115929),(1524,6510215185),(1525,134702926586022),(1526,7584096273),(1527,13745237663752),(1528,1071983720075411495),(1529,972865490711109768),(1530,126457663250575),(1531,968374537145335961),(1534,1071984270166999175),(1538,827483),(1540,6778667028),(1544,104465887043750),(1545,391843405828792327),(1546,55530840563737),(1547,5903665252851260653701),(1550,7969961814378463568008),(1551,7584145509),(1552,2150170653798360943369593620054020),(1553,1643872141999194156),(1554,8707894651363544965284),(1555,8191327264456335212694),(1556,35738289086512),(1558,37387757854740),(1559,55529699713049),(1561,35738289045529),(1562,508942496182009901),(1563,35737685065760),(1564,62126769553453),(1566,18777495598732707710884520403325591601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2023085,get4 s2023085 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2023085 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224a473c4eb12f5 0x17442be4893859a 0x193c15a8a008ba3 0x26d60d7839c9357) (w 0xbaa34bc9550d2d 0x100a4fbc0e90fb2 0xec5cd4a018a12 0x2bfa523c55b0aae)) (q (w 0x138400b4a498b5a 0xf343ef4a5b89be 0x1fae0d987ea952f 0x291a53dc45914f5) (w 0x24ea559caef12ba 0x138449dc4df14b6 0x2b1e03886cc9573 0x2b460bf81b10266))) (q (q (w 0x4ba56ec33310a9 0x1ac0984adf8316 0x7744ca822495fb 0x2bfe33b81d6932b) (w 0x22da583c029138d 0x249c1da4b138782 0x2c9e2c38b4e9643 0x2ca622c828b0bd5)) (q (w 0x2cc615985870455 0x1b725a7cc230b69 0x16e42fe4b578cba 0x2d9e3f889c896b3) (w 0x2dfe0d587f1074d 0xe925b3c1ab16cd 0x2d9e5b38371053e 0x2e6e0e381c90445)))) (q (q (q (w 0x2d9a5cec17f074d 0x7d45d54b678356 0x2e960d389a49747 0xb7416f832f03ad) (w 0xaac15082429753 0x23f61ad88fc976f 0xc1a5dfc6070ad1 0xeac2504bcf8176)) (q (w 0x128622f850e8757 0x15f25ebc05f0afd 0x9ec2ee4bd98bb2 0x2e6e15a8b9a84f7) (w 0x1d2e44e874b0fed 0x2f6244ec1e11565 0x137244cc2431132 0x2ace308860d02ae))) (q (q (w 0xaea55fc585157d 0x2f6605980ab04f2 0x15725eec2c51055 0xb0c1984bdf84b2) (w 0x70614781c08663 0x23b21b9c5d906e5 0x141446748ed8b8a 0x2e161668b84919f)) (q (w 0x20c2400c64d1001 0xebc42d48318366 0x216e4fe896a875f 0x241a210c64f0841) (w 0x165c52449078016 0x2276311889c92d7 0x1ce2476c59911d9 0x2c015473983e6))))) (q (q (q (q (w 0x241e0da89068057 0x2b5a524c33d17b5 0x1c409a4ad78b2e 0xc2a5f0c1a117b7) (w 0xa2c5d94be38c32 0x1b9c06887029767 0xa54147868a97cb 0x2fee21183cc97f3)) (q (w 0x2ffe3d4887d1131 0x7240e685cd0af9 0x187416988989803 0x80c40f83031807) (w 0x72c0e48306980f 0x303610382429817 0x7061c181c1070d 0x2072607c2770485))) (q (q (w 0x1a2240ec3b9076a 0xb72193c327066a 0x167c11842c5858a 0x7e4581867d0916) (w 0x7c609824d061a 0xbf43a2879104de 0x27f4161882517ce 0x91c1c44231820a)) (q (w 0x129a19ac32f05c6 0x44608882fd009a 0x1b72245c1a11011 0x55400b459f852a) (w 0x122624484a28cfb 0x2da3a2c2990d95 0x115403240b78226 0xc0a1f3c3e70b06)))) (q (q (q (w 0x43c4a24be78c3e 0x304e0ec82ec928b 0x2bd260cc4fd15e1 0x6544044af586e2) (w 0x2bd62ed8af49837 0xeda056c0ad0d95 0x3140984c23882e 0x1db430489509857)) (q (w 0x254623085148edb 0xc0a618c5a7141d 0x292c3914c3b8416 0xe0c14a88fc9497) (w 0x7c446a4c3f8712 0x30fc1a2832691ab 0x24843be43278d3a 0x7245d886c89243))) (q (q (w 0x540058011038e 0x3106022865c9763 0x10462cb85990821 0xc9a043c08702dd) (w 0x176c144432788ca 0x109c21185548513 0x31160db85309887 0xfe21e2c06f0789)) (q (w 0x4143b64c4780de 0x15ec46d857c820b 0x236e1018c108edb 0x1772624c0790e5d) (w 0xa042bc844f889e 0x192430b8be3097e 0x23e41104c4b8c8e 0x22c0ef89f70542)))))) (q (q (q (q (q (w 0x23e604081a90016 0x90a626c4d709c5 0x18b451b857b10fa 0x22bc32286150c56) (w 0x21f61b7864f0b9a 0x14d2517c3c1145d 0x214c1754a378362 0x313e166820303be)) (q (w 0x31463ee84670821 0x314e3bb8a8f0f35 0x264a3e8ca2f0fa1 0x194c58645cf8b9e) (w 0x28be30884b69327 0x5ee0bc817b025d 0x229a62ac481097d 0x2a3a62bc39f0642))) (q (q (w 0x107c2da4c598b4e 0x69e0d3851298b7 0x15f42bd80630419 0x317e58783ec98bb) (w 0xfea630c0d70269 0x1dca631c13314a2 0x1b42632c88d0cca 0x4d2633c18b0312)) (q (w 0x13f43ce4c69918a 0x31ae1e08a188f3b 0x4bc0c48ae10d89 0x160c0e48c0c98db) (w 0x24d439b4c0d8a82 0x31c630d84b698df 0x31ce222801307d9 0x138a63ac475058d)))) (q (q (q (w 0xf8c2bd4c778c56 0xcf45a24c798bae 0x16bc2d4855e968b 0x4cc00e812e98f7) (w 0x2b644fd868698fb 0x3206025876e98ff 0xeba229c4530145 0x127424b80430042)) (q (w 0x15b2641c12f026a 0x287c0998045008e 0x28165028386990b 0x4cc16480451755) (w 0x281417d82ff18fa 0x187c25b4a0593ba 0xed41db84b698fb 0x32260258792990f))) (q (q (w 0x90c44183151279 0x1c841d283a104aa 0xb4c453431586de 0x18a4313896a8e43) (w 0x322e0ed8220927b 0x972646c5b11055 0x11ac36b425d8062 0x31642ac4c8f8bd6)) (q (w 0xb8c16e81cf0c06 0x1fc40e4c598666 0x2dc101822710ea 0x21d603f8c48816f) (w 0xad44118b650b19 0x105a624c221044e 0x12c39b4c9189be 0x325626085369927))))) (q (q (q (q (w 0x14c2648c4e11921 0x109420b4c9788ea 0xfda20bc5370a66 0x20ac21fc43f07aa) (w 0x326e06f87229933 0x1ab407489b10031 0x4400586c10e46 0x63c3644c9d802a)) (q (w 0x188c52b86a8993f 0x2c00a8c9d1936 0x24d437287230022 0x2c02586bf0dca) (w 0xbf264dc011002a 0x19740eb81f5143e 0x1d1c39886870cea 0xa76347829c993b))) (q (q (w 0xbec38f80f5130d 0x1b242608791018a 0x5fc0c9818f0e76 0x1ab435f83610706) (w 0x12c63786c10586 0x54008800b0dca 0x33402c468f9936 0x326c199868e80b3)) (q (w 0x4400580150d5a 0x7d41ed856e8d1f 0x12141f5882a930f 0x31be3a387310c0a) (w 0x1b2264dc3c10d51 0x54033808112be 0x14524afc0110016 0x133a650c50f02f2)))) (q (q (q (w 0x189c27789d302e6 0x328451889cf18de 0x1d1c3988b7b0d16 0x133e1b383650586) (w 0x6ac3c880db0031 0xad441783a50646 0x1b941ac864f0e3e 0x4400a800b0d1e)) (q (w 0x32741d7890a905f 0xff420e81d103a6 0x14f41e08c6b15a6 0x162c11086a900ce) (w 0x42c0f98b9b056a 0xbec432871f020e 0x1d1c0e481c7105e 0x5400582c30d1e))) (q (q (w 0x189c59241d38022 0xef41d58565075e 0x19c4af83fb0786 0x71c5d8822108d6) (w 0x74c3a687470392 0xbec085810710ca 0x1596372871f0586 0x24f41fb849315ad)) (q (w 0x17ac4bf85630ace 0xa2c15986c908d6 0x1c7c08581f30aca 0x1a3c39882fb10ca) (w 0x4400a800b0586 0x3242249c1d30e9a 0x14cc32485370892 0x1c0426086510a02))))))) (q (q (q (q (q (q (w 0x133c475873b124a 0x1afc161868f0dca 0xd640e9874d0096 0x2c00880150926) (w 0x124e22283ec83a7 0x324a267c0c502a1 0x2c36086e5126a 0x74e0e980150022)) (q (w 0x158e24b83231169 0x188c2b2c0c51496 0x1c8c52b873f138a 0x20be06285628acf) (w 0x71c0e5856505e1 0x74c2b345658e46 0x159e279850e83a7 0xad43a685c50bd5))) (q (q (w 0x7240e382210516 0x541fd80670d4a 0xf5422d80110016 0x105a485c68f03a6) (w 0x324c2608501150a 0x242c39d81b90ca2 0x10e41f686e50d1e 0x74e2b0801103a6)) (q (w 0x105e32885011929 0x23fe0e681c711fd 0x1922485c5570b7e 0x26f434749358caa) (w 0x72c4a4495f86f2 0x1b044af872b0392 0x2716008800b002a 0x242a4fac9f50b05)))) (q (q (q (w 0x8d60e681c7046a 0x54485c9670d51 0x1cca592c0110016 0x1b9438087f9101a) (w 0x634650818702ee 0x4400581cb002a 0x16b43f64b9b8a2a 0x119c5cd4bb1877a)) (q (w 0x23bc4e2895f0e56 0xb5c2b2495f964a 0xb9c3f786a88acb 0x5400585650c46) (w 0x326c24e42e78022 0xbac52580c50c46 0x2c17382d7038e 0x22aa173c011002a))) (q (q (w 0xd6418545658b52 0x4bc1c186c101ea 0xeba455c18b1656 0x6841c449c588ba) (w 0x194448e4a4b8532 0x19ba48ec9eb06b2 0x21543028c0905b2 0xb9c39983c113da)) (q (w 0x2c9600880150016 0x14cc48e84c10dc9 0x183438081b31922 0xb0c11a8c7911d6) (w 0x14040e6893f0b0e 0x2c9439f86a50ca2 0x1afc17387330bbe 0x4400a800b0096))))) (q (q (q (q (w 0x12fa11ac95f0e76 0xd6430b8649089e 0x8ec09089eb123a 0x74c09286510a02) (w 0x4400580150e1a 0x1cec2ef82c305ee 0x1afc173873312be 0x4400a800b0096)) (q (w 0x22aa11ac235127e 0x4400581cb002a 0x1a3c06b83330392 0xb9c39982350d5a) (w 0x8d600880150016 0x12dc260818b0ddd 0x140411a83b7076a 0x8ec0c98bbc8477))) (q (q (w 0x8d4203840d0826 0x30fc19b88fc8477 0x1aa460f870c85cf 0xb9c3608b6111b6) (w 0x1ccc06286a306b2 0x1ac33086a501ae 0x4bc06480d50266 0x8ec1db8adb01ea)) (q (w 0x140464384c10dde 0xb9e1d48235076a 0xa5414783290d0d 0x197417383870706) (w 0x32406a813300d6 0x3d426086ef025e 0x1a8c2808adb190e 0x8d41db83b50752)))) (q (q (q (w 0x6fc25f42e78476 0x8d41db83b50236 0x6fc4de86ee837f 0xb9c5de823b037f) (w 0x8d42098407081a 0x179452e89ce889f 0xe0c194868b0a2a 0x1a8c1a28387052a)) (q (w 0x113c360823b0752 0x101c20682e7177a 0x113e1b082350826 0x2ef422781bf0d81) (w 0x104c203840d05ce 0x19820dfc23b046a 0x168211dc0c901aa 0x34439989630696))) (q (q (w 0x2ef2173c0c501ae 0x101c2068501173e 0x12da227c2350826 0xedc1da844f098e) (w 0x1686092850b046a 0x784316890f0b21 0x230417887df0c42 0xb0c0f887330c46)) (q (w 0x328417d82ff0582 0x119c08d81390d82 0xee42ef85a116de 0x101c209840d0766) (w 0x113c25f80f5096e 0x168611a83b7076a 0x6044b188310d49 0x3d409082e7025e)))))) (q (q (q (q (q (w 0x16845de84c10dde 0x104c20681bf13ca 0x113c25b84bf080e 0x242c11a83b7076a) (w 0x113e0258a3885cf 0x104c203840d05ce 0x119c45c45a1846a 0xf4c3a481f88e03)) (q (w 0x15ec101859283f3 0x13ec58743d38b06 0x1d260dc88188b27 0x18ac3168bff0af5) (w 0x2bc42e685890c2a 0x80411048198c9a 0x18c430088869157 0x38c07586be91b7))) (q (q (w 0x20b608b882c9217 0x247608981170d7d 0x24fe03c807f0d7d 0x257e29e83eb14d9) (w 0x173a170c2e10929 0x112c05445cf87c6 0x26f60d789638166 0x226a536c2a50fe1)) (q (w 0x2f5c52f4b2588ce 0x944125838894bf 0x1ac080813296df 0x2ec05f81669737) (w 0x2f5e26b815c973f 0xcfc5ffc5af0c6d 0x2cfe1618b3e987f 0x5a60b4831702dd)))) (q (q (q (w 0xe2201cc0391731 0x2d3218bc3390336 0xad411144fb89f6 0x321e3268a1698df) (w 0x26da649c1150975 0x111e2688447084a 0x134623a8471136d 0x25620484e10129)) (q (w 0x191264ac2870149 0x11742f349119222 0x46408a87329937 0x29660d78a58993b) (w 0x328e2378473136d 0x24dc576893b0a65 0x7be15481ee9277 0x155c2ad842d04b9))) (q (q (w 0x9ec1cf425d83c6 0x1fc41d1427b8c8a 0x6ac4dc8b7e994b 0x329e0c3870496ff) (w 0x2102654c8f50ee5 0x105a3f9c7f314da 0x29b61bc8771108a 0x17f42158bdf0b1d)) (q (w 0x2f7e2db83d88b1f 0x32ae5428b3b07d9 0x3252656ca150d99 0x1ac32e445588aa) (w 0x13046404c9580de 0x32c60c98514995f 0x1d9a659c19f0a29 0x226c3b84cb59362))))) (q (q (q (q (w 0x4ca65bc6e908b2 0x32e637484bd01ea 0x32e43b780ff0265 0x11c436680710312) (w 0x147c3748447088a 0x29145a64cb9996e 0x13dc02581810ede 0x32e44db84df0e0a)) (q (w 0x111c3748cb70a3e 0xe45984cb7884a 0x22e43b9874f00f6 0x1d9c1e889b10ed2) (w 0x2d3455084b7193a 0x134c382804b0ede 0x11644db847f09be 0x147c65b8425088e))) (q (q (w 0xa5c64640398a4a 0x17fc31386290522 0xa462d488f50bda 0x1dcc2a085870af5) (w 0x11643bb876b0522 0x1b3422284490872 0x1dec01c874f08e2 0xa4620784e28073)) (q (w 0x109401c829788f6 0x328c26a8af08073 0x134e01c84470a46 0x1dc247ac64f15e1) (w 0x23d43b484591962 0x109426984e309aa 0x1f8a01cc4470072 0x116444d44d3934e)))) (q (q (q (w 0x226e3278b7e89ab 0x2cc615c86e90e46 0x2cc4646c1930ed1 0x135422c8515194e) (w 0x13540c886cc89ab 0x2f2226ac4590a2a 0x124c54248819102 0x24ec65188811663)) (q (w 0x148c29284470a3e 0x32c601c84d50ee2 0xf6c65bc3d50755 0x125c24e83fb090e) (w 0x32c437484f700e2 0x328c49d86cd0992 0x148c28f852508f2 0x11643bb84d50ee2))) (q (q (w 0x135601c8775088e 0x15a444084f710c5 0x23b454283d10926 0x1c145d8832d187e) (w 0x111c3b584c909be 0xe43ba84d50ef6 0x20143fd45258a4a 0x26dc63984491103)) (q (w 0x109422385230a4a 0x135421282970072 0xe428f82968073 0xe6640842509aa) (w 0xa5e22484451101 0x222c27b8b951969 0x12c3b7833902be 0x111e27b888a888b)))))))) (q (q (q (q (q (q (q (w 0x2f3430f802b136d 0x1c8c08d8aa109f6 0xfa41f18501195e 0x22d424a888d196a) (w 0xce4222815f088e 0x15a2015c04b0ede 0x17fc313844791da 0x1dd461f89fb0c6a)) (q (w 0x1dac22283d10056 0xce445a8495077a 0x1dc42338cb28057 0x282c53a402b8056) (w 0x3f4444812e89ab 0x1345dc452582fe 0x24ee1b087669103 0x125253ac2b91781))) (q (q (w 0x16142e74bc1877a 0x2f361b08b4a8b9f 0x4ee25f813b096d 0x279a658c45b0a1d) (w 0x32bc49649e780fa 0x24b61bc8771108a 0x3ca04cc25f0131 0x51c003800f02be)) (q (w 0x32da12fc05f00f2 0x12742b68487090a 0x51c0628863092e 0x1043bb87050356) (w 0x1dd402f81f100f2 0x6d46564cb3840a 0x97e4968cb304be 0x2382496c72316cd)))) (q (q (q (w 0x1b32144c09f0512 0x142c1b8828917d2 0x120c382877b08ce 0x1e40038233053e) (w 0x2fb4366428984be 0xe7415a82b30ef6 0x1c8c14487f10356 0x7743e042898e0a)) (q (w 0x1e414483930442 0x1c14391892d04be 0x8a40f782268513 0x7bc327858c83df) (w 0x97c03c80070512 0x2f520f7c705125a 0x1dca144c5410b0e 0x12c3b7828912ce))) (q (q (w 0x97c0f789310ef6 0x327464041ef80f2 0x7bc3b88caf029e 0x1e400387050356) (w 0x464079814683df 0x14ca079c007001e 0x320212fc5370072 0x7bc0af807901e6)) (q (w 0x211450a81ee81e7 0x3cc0da86cd06f2 0x3541d7849481e7 0xb5408e830683df) (w 0x24b626987048907 0x1404498c65104bd 0x32ce2c585f6995b 0x892126c24d0aa1))))) (q (q (q (q (w 0x9241c34cb58406 0x68e0d18808996f 0x2982404c0fd0ecd 0x32540994cb98c56) (w 0x28763278a1c9977 0x14c265ec2491409 0x32543504cbf8362 0x12ae255864a9983)) (q (w 0x6b400480e70129 0x38c0f38b5a812b 0x32145d54415882a 0xf32506c53d141a) (w 0x3192217c037085e 0x19925d5c7730b52 0x303a332c3c10b52 0x12ea607c31304aa))) (q (q (w 0x1c3a54ec44d153a 0x1dbc632c6f1019e 0x33c60d86cc9987 0x3dc07d8b569837) (w 0x3dc07d865c96af 0xd8c1ae865a81ef 0xa16142830a998b 0x1f9a663c3131075)) (q (w 0x188c05e8cc70182 0x20ec05d87e68183 0x3043108319063a 0x30631182cd0a82) (w 0x79c2ab82611129 0x188c2a082070486 0x2f3a18cc0c1002a 0xbca18ec319059a)))) (q (q (q (w 0x188c0f3855704c2 0x2f3c4b98242979f 0x30418c857d063a 0x3061668541002a) (w 0x188c0f58a4712dd 0x150410588108633 0x2074352431d859a 0x150418c80c1063a)) (q (w 0x188c55d40c1859a 0xc762d086bc8633 0x2c5a28dc3e90a35 0x30400581c711fe) (w 0x1d32060c6230a82 0x16f440f45a1846a 0x16142c387648b7b 0x120c17346bd8182))) (q (q (w 0x3042ba8c1085cf 0x16142d085bc9023 0x15722dec8110182 0xb9c31181eb0796) (w 0x3042ba85410b7a 0x1572173c6bd07d2 0x25bc4df803b1672 0x15042418b2103d6)) (q (w 0x16142d08623059a 0xee17380c10aea 0x11641fa88ad0a69 0x15d6025875885cf) (w 0xee01d80c10b0e 0x90c60682070509 0x3042c285a1059a 0x25cc60642078076)))))) (q (q (q (q (q (w 0x23041a187e5050b 0x168431182cd1076 0x16f601d80c10b0a 0x204606085870ea5) (w 0x207631181e716f1 0x188c05a87e51141 0x20ee08b896c816b 0xb3461d89730169)) (q (w 0x160c06085850b42 0x228601d85410416 0x16843f389750169 0xa12456c0c10b0a) (w 0x26fc1a187e50692 0x228445680bb063a 0x168431182cd0b7a 0x2ee01d80c10b0a))) (q (q (w 0x123c48a8adb098d 0x2e1441d831c850b 0x16f60608585059a 0x20ee1a3834f040d) (w 0xec08e84150509 0xb3446087a6850b 0x19142808654882b 0xc2c2b9820b06a2)) (q (w 0xb34103881f0c5a 0x3042c285a10b0e 0x2f9444542078176 0x161c191883b06a3) (w 0x79c103483b8182 0x188c166883b05e6 0x161c3ac82850b7a 0xe0a41dc0c10096)))) (q (q (q (w 0xc8c64a83890b3e 0x62c179813313c2 0x3d408f831d03d6 0xa142de86e71076) (w 0x12c4fc87550eb2 0x1af42c28623059a 0x222a142c0c10b0e 0x38c2de459f8672)) (q (w 0x207424088c68b7b 0x175c31f82c70c42 0x160c18588cf040e 0x167c3818ac30416) (w 0xb342a0804b0eb2 0x3042c3803b0c46 0x1b9a01dc285018a 0x16f401d80f515be))) (q (q (w 0x3042c38285018a 0x2ee05d88108077 0x30607280ed0639 0x1b5a01dc03b0175) (w 0x23ac38740bb831e 0x81e24284e881db 0x20aa105c2d31035 0xe0c31b826b083a)) (q (w 0xa1656c89fb0712 0x27d2274c30d10b9 0x14ec25283d107de 0x12962a8854d0c0a) (w 0x1e543cf88190ea5 0x162438f454d8e56 0x74c2a8c7431802 0x18fe11a874d0b7b))))) (q (q (q (q (w 0x31bc2c588870e7d 0x71c4f586090e3e 0x18fc11a874d0392 0x1f041b7872706b2) (w 0x8d42a8874c8c7f 0x26142e588168aa3 0xf6c284849c8b97 0x100c34286b70b96)) (q (w 0x2824602853d087e 0x11e451b46b78782 0x188c52a82f28d7b 0x127406280d70e46) (w 0x1adc39f81c70396 0x1cc43a382350aa2 0x188c41382f28e9b 0x72c06280d70e46))) (q (q (w 0x20461dd81cd038e 0x22a439185a71849 0x7360e681c7111e 0x732413c1b10e51) (w 0x1adc39f83bb1022 0x1cc43a382350aa2 0x736347872b0e9a 0x8d617d838505f9)) (q (w 0x195c11d84871811 0x1ac03786730cee 0x7be0f7849c870b 0x1ba43bb846307de) (w 0x7da2a8c3d507b6 0x1ade116830d13d6 0x1a1c1a0826f1865 0x15bc2b486070d6e)))) (q (q (q (w 0x16bc3bb85e50bc2 0xa3c0a145e194ba 0x5f235bcc7f0287 0x8b41868311013a) (w 0x4ac09486b70682 0x18d42f083fb00e2 0x100452e86270b5e 0x1a0432e80d10eee)) (q (w 0x14336823b0d2a 0x27606a80c90ed6 0x281c59786b70535 0x17ac2b780710256) (w 0x100c22e85c507f6 0x14245d88777013a 0x1a4406a80c90cba 0x1cca04ec76b0476))) (q (q (w 0x30042d040c9891e 0x4ae14184528253 0x24720bec65115e9 0x8dc483429b8236) (w 0x114e1a48c128623 0x1e7220bc1b9082d 0x12342c945e18c56 0x19b62478c928b27)) (q (w 0x2d214bc507052d 0x45c49540b586da 0x13a62cb84e886db 0xb82348c00b189d) (w 0x37c20a42e18782 0xc9e0cf832681bf 0x292142c9f90509 0x9e605980ab04f2))))))) (q (q (q (q (q (q (w 0x2e4433885a70e59 0x5ba20ac3330776 0xd601a816904b2 0x1cb60e18bc702d1) (w 0x3172398c59718a5 0x17de2fb857d04ea 0x1cfe326862b1831 0x1d1e0c583371409)) (q (w 0x26623a6c4df1325 0xcdc149479d903e 0x18fc0e6881e8527 0x220c13a857c9023) (w 0x1944586483b8c2a 0x192446a857c90bb 0x22b6006831c9143 0x10de04b85bb086d))) (q (q (w 0xbea40ac33d1029 0xbaa187c30f061a 0x140458748c181d6 0x7845fd85f6918f) (w 0xf6455f854103d6 0x14c21ecc6230b0a 0x2d2246ac47109fe 0x23ae30b84051646)) (q (w 0xaea28cc3330a31 0x15ba11ec237047a 0x29ba15dc26f04e6 0xa5c29b49078586) (w 0x14cc2128536922b 0x24ae62f8a2e923b 0xaf24b6c61517e1 0xe8412a89111286)))) (q (q (q (w 0x285a15ec36f074a 0x183452649118c9e 0x25ce30889f29287 0x125c24284870755) (w 0x123c4bc4993893a 0x28024dfc4c1022a 0x27ce29e83db0b62 0x17024facaa30955)) (q (w 0x198a21ac263086a 0x2e6c09982cb00de 0xdbc3b380fd13d6 0x2806374876b06b2) (w 0x191c3128b870c69 0x1ddc27784031402 0x1dec15c864f0ed6 0x1aec2e58a329403))) (q (q (w 0x13cc25046bb8d3a 0x128631a8637127a 0x239e28788e70bd5 0x195c12286af18b5) (w 0x9c3ce80410c6e 0xfb444388b70196 0x111444588b50ece 0x1c8c20289a709a6)) (q (w 0x1c1432685df0ed6 0x164c58889b6888b 0x26dc1f6891289a7 0x103c27381c48d5f) (w 0x97c0d684d30d5e 0x2114498493d8c9a 0xc5a498c7710ed2 0x184449543178532))))) (q (q (q (q (w 0x11c42c986ae9257 0x1a22357c4d108ea 0x13cc41549a78476 0xa462028290940f) (w 0x1ad420185b514b9 0xf8c27f8b76942f 0x161c0ee80b6946f 0xf4c32084be816f)) (q (w 0x1ccc64083e907a7 0x190639180b703b6 0x1b340408bb70441 0x2dc3b986410f66) (w 0x2134184872310de 0xb5430e8b550ed2 0xc1c4d6877b05a6 0x1f464546418406))) (q (q (w 0x32041e983e90e66 0xe1c14582990d9a 0x1874426872310de 0x1dec184835905aa) (w 0x1da432086e90316 0x80c18389ad16aa 0x77434b87328c83 0x26b4320858704ba)) (q (w 0x21bc309861d05aa 0x9761018723060e 0x95c041803103d1 0x2dc1118b270556) (w 0x161c0308c0703ba 0x1da205bc20316d6 0xff20f4c2a90916 0x2dc3bd846b111a)))) (q (q (q (w 0x88c2c4872304ba 0x1f437486cd03d2 0x3d4101806700fe 0x1eb436641e984ba) (w 0x8843bd828b0556 0x2dc3b98203107a 0x1da2320c72304ba 0x1a5e16a8949174e)) (q (w 0x7a44d987330dd2 0x80c320806700a6 0x1cca0f4c25d01ea 0x3d403380530d2e) (w 0x1292320c9b30dd2 0x6fa252c76f0b52 0x3d42528483023e 0x1ccc08f84a4837f))) (q (q (w 0x6fc3b48b5d05aa 0x76c320883d0ef6 0x3d410181e9039e 0x1c8c12e80b70ee6) (w 0x176454a864a816f 0x18741698243121e 0x2dc40f8b830c32 0x2de12e82030e46)) (q (w 0x6fe121888310d5 0x7a625f85790c95 0x140412ec8fb0ee1 0x2dc3a744a589d6) (w 0x254450388fa816f 0x15e60c989d31446 0x14f44bb8c851771 0x183430a89810ee6)))))) (q (q (q (q (q (w 0x1924323874f0b86 0xbdc3bb835906c6 0x62c391879d048a 0x2832320c0b70eea) (w 0x10bc13246979516 0x1d3c2dc881303ba 0xa2c19186970ee6 0x278432083870706)) (q (w 0x1ddc374818b1446 0x91405b87750ed6 0x1906391864d0f3a 0x97c0d684451279) (w 0x2dc32686410982 0x3ec28444458a02 0x1a8464a81350266 0x18c2284c9e10806))) (q (q (w 0x16d4134826d0432 0x20ac1b1895f070e 0x1a743598a2315b2 0x274c4a88a410c83) (w 0x1ddc22287710326 0x177c05b87750ed6 0x2c2c3bd44459902 0x46c4a04697888a)) (q (w 0x187c59081ad0982 0x13044df8b951542 0xfbc35b46b38e46 0x2ec43bb81ef013a) (w 0x11741ea83fa8d6f 0x35407d80f70d6e 0x62c3b581350266 0x15bc59781f68f5b)))) (q (q (q (w 0x7de2e2845d07aa 0x7dc1d786b7092d 0x1ac64a86610d02 0x62c4f087ad00de) (w 0x1dc45d886b30dd2 0x1dac3bb84a50d2e 0x1c14640877505ee 0x2dc222877b0056)) (q (w 0x2544520850883ef 0x16e4659444593a6 0xa161428514894b 0x9b42b745098672) (w 0x1a0615d838704d2 0x18c207fc0ff094d 0x1cca20ec50f083a 0x10843a74697906e))) (q (q (w 0x7dc3b48bed0ef6 0x171c1348bba8d67 0x1dec1918a8d0942 0x1dac159842113e2) (w 0x1acc36680b70eea 0x7dc3b4836f09d6 0x2a8430c89f48d6f 0x2f2c4198b55097e)) (q (w 0x1d3a3d6c36f0236 0x119c48c46b78d6e 0x143c0c387050fe6 0x1acc36687230a22) (w 0x1ace35b81f70ed2 0x1aca222c18d0889 0x118450046b7841e 0x13ac279851508ce))))) (q (q (q (q (w 0x1acc36681b502fe 0x2e2435b81f70ed2 0x2a72359c6b302fe 0x53c4a08733017a) (w 0x46c422836d0296 0x2f6c36640bd8982 0x5fc0d981bb09ee 0x1c14562877286db)) (q (w 0x1c8c3a787eb1302 0x1ba40fb87690ca6 0x185465189a314da 0x247c2f085010c1a) (w 0x1c8c329804b0ede 0x7dc3b486b30ee2 0x1dbc3da80fe8d6f 0x2f207fc4eb0a02))) (q (q (w 0x3204359877103ee 0xdb43b840bd816e 0x1ba40fb87690d66 0x1214223436d817a) (w 0x125c4318c3f065a 0x2ec43b5870509ee 0x194407f8648888f 0x7dc3b485c306de)) (q (w 0x1ba405b86b30ee2 0x1fcc15e40ff817a 0x164215ec651106a 0x13de2aa855d03c6) (w 0x1dc439182bd088d 0x1dec0fb87690d66 0x2f405b87750d6e 0x19441d247b386da)))) (q (q (q (w 0x15442f5828b06da 0x1da435987710f66 0x3fc3ba80bd03ee 0xdbc05b86b70ef6) (w 0x15b205bc1f70ed2 0x120430282fd14a2 0xd7c32d40bd8c12 0x7de327885081ff)) (q (w 0xdb63b88ab50dd1 0x1c122a8c64f16cd 0x1d3c391855115d2 0x1da21b6c36d0ee2) (w 0xdb63b8836d0f46 0x1dc20cfc19f0a11 0xdb61b6877b1716 0x1da42a88ae70e09))) (q (q (w 0x1dc43a7872304ba 0x974477877a84bb 0x2b243b8425d8ee2 0x1ba212ec25d0dd2) (w 0x1dc43b58777088a 0x154443d877a8d67 0x1acc3a787710e46 0x30241e88c548d6f)) (q (w 0x2b642bc47a39172 0x1dec1a2876b0eee 0x1d9c38286b70ed2 0x12fa2bcc771016e) (w 0x13ac22880a10192 0xdb43b78c9d04ba 0x99c05240c98d66 0x1324467882b00ba))))))))) (q (q (q (q (q (q (q (q (w 0x327404880c9136e 0xadc47189e70166 0x11a436680810352 0x254428a8459087a) (w 0x1da42bc89fb15b2 0x1dac3bb87050d6e 0x1acc12e874f0ee2 0x259202ec36d0ede)) (q (w 0x2fd4467426384c6 0x13261b6876f136e 0x21cc2bcc9b10ed1 0x98c53e84c90126) (w 0x2dc3b387230192 0x1740af825d09d6 0x20415b80b311c6 0x1422049c6b30e9e))) (q (q (w 0xce40cb8515087a 0x24c01981468193 0xadc35980810166 0x6d42bc40338e9e) (w 0x1acc05b87670066 0x1dac064403380ba 0x1763b8805d04ba 0x24e15a85891221)) (q (w 0x1dc40198b890d99 0x32622c85148067 0xba2019c7710066 0xcc64e807f03b6) (w 0x3cc15a88730466 0x2dc391805d0ed2 0x13ac1b6876f0e9e 0x1dc2019c6b304ba)))) (q (q (q (w 0xac3b4405d88ce 0x1dec02e851484c7 0x1dc2019c7710066 0x1a5a02ec033191a) (w 0xacc4de808b193a 0x2fb40c386cd0e0a 0x1dc4019877b02fe 0x174079836d0ede)) (q (w 0x1282174c74f0d66 0x29413383711196 0x1b3438282b311c2 0x1dec3b58bed030e) (w 0x5fc02e80f30ee2 0xba43a786b30066 0x1ccc1e88a4285d3 0x19c03f83fb193a))) (q (q (w 0x1d3c02e80f305d2 0xdb43b786b309d6 0x1dc412e80330a1a 0x1c8c2a88ca680bb) (w 0xcc359874f0ee2 0x1dc40198c8d00ba 0x1404260825e8067 0xcc326804b0ede)) (q (w 0x3ce0d6892c80bb 0xcc05b876700ba 0x32bc019425d8ed2 0xdb605b893a85d3) (w 0x205c1ea888d03dd 0x15141eac53d0b62 0x261c12e86e90eee 0x12863ba80b70ece))))) (q (q (q (q (w 0x132659580fd0e8d 0x1ddc391899906b2 0x1ba405b87670ed6 0xcc280864d04ba) (w 0x15410845098ed2 0x162c0ee82230456 0x12843b9450d855a 0x1d3c05b85090a1a)) (q (w 0x1dd2250c5d50b86 0x2dc3b78767020a 0x1ba43b484a1020b 0x41437444a184ba) (w 0x1dca082c76904ba 0x17e42c585a718d6 0x18ac3d48ca30bf6 0x41428086430c5a))) (q (q (w 0xcc391864d0942 0xff2082c7750e9e 0x17e422c8479158e 0x1dcc4468c6b0b4e) (w 0xa2c61944a18066 0x1734651836d0bf6 0x4142c4864d0e7e 0x1da412e86e90e9e)) (q (w 0x27cc44241058066 0x31ac602843f0d76 0x177c3b58777111a 0x1dd43b9853d0b62) (w 0x14043918873048a 0x318a12ec1050066 0x1b3424680710312 0x140422c84791946)))) (q (q (q (w 0x2d6412e436d8066 0x1c8c43982b10ca6 0x97608280330a02 0x261c3bb83d50ee5) (w 0x162c3ba80b70ece 0x206401c85c304ba 0x12c3b785010e46 0x128212ec0330e9e)) (q (w 0xad4439825d094a 0x1dbc28088190eea 0x194c3a787230096 0xe601c8033020a) (w 0xdb442e85250a69 0x12c3b785010072 0x1d9c01981050ca6 0x40457e4039816e))) (q (q (w 0x1721b6c99304bb 0x142c0828379108a 0xe601c86e90066 0x17603881890265) (w 0x63c4d241058d9a 0x2dc3b383d586c2 0x128636680390ef6 0x1c1460d81bb0af1)) (q (w 0xcc0bf8ad1025e 0x2812252c0b70ece 0x14261b0818b1872 0x77432387c10ed2) (w 0x1c8c2aa85590c1a 0x2dc3b3876b0eee 0xcc28080390ef6 0x48446745259902)))))) (q (q (q (q (q (w 0xfdc4db800907a2 0x14941dd8423079a 0x31e42e185e70b4e 0x150414485871142) (w 0x1dec280874f024a 0x320401c80b70ece 0x752292c4590066 0xff42f68249070a)) (q (w 0x16a442a866f01aa 0x14943b98bab111a 0xe43bd84590ed6 0x24c4079825e8a4b) (w 0x142c05b876705d2 0x3ce0198c810a02 0x97e07985250dd1 0x1d9c3b587770a11))) (q (q (w 0x1da401c877b016e 0x1496019825f0ca2 0xf4400d8c4107f5 0x1a1c59d89130e66) (w 0x2cbc16582c909a2 0xbfc17d8c390d9a 0x1ba44df836107aa 0x194429487690a4a)) (q (w 0x1d9c3b5877704be 0x32040198501016e 0x97e22c80390ef6 0xb2e64086af0065) (w 0x24c416583d50d99 0xcc280850b05d2 0x2dc3b3825f1902 0x412292c0390ef6)))) (q (q (q (w 0x1494374825f0596 0xb2e02e86e8820b 0x11c465c45258a4a 0x14a429286cd09a2) (w 0x140401c825f020a 0x32e2082cc810066 0xfc424e425f881e 0x1ba444484470262)) (q (w 0x272223c0390ef6 0x1ac4c981ef07e2 0xfc601c877b0eee 0x1a5434481430681) (w 0x1ddc1ed83ef0476 0x50e01c877b0ed6 0x1d9c3fe81f50139 0x27601c877b016e))) (q (q (w 0x2741ed814303dd 0x26dc21c83f10262 0x16bc223815f09c2 0x14d431a8631061e) (w 0x4143bb84a51762 0x267407986e90eea 0x97c05b87670ef6 0xe40198c810a02)) (q (w 0x1c14444854e813b 0x20142c3894c81e7 0xf8c45085830c92 0x3ca0a1c5410bae) (w 0x14d465481431572 0x2dc3b3899d094a 0x1dec64080330a02 0x27604e81050072))))) (q (q (q (q (w 0x27437482e916a1 0x4140198c810a02 0x1dec0158704813b 0x2aa439940f38072) (w 0x14c407984e109a6 0x140417489bf036e 0x3ce3b48c810066 0x1da407985090dd1)) (q (w 0x1dac3bb809d0ca2 0x1dec01980b70ece 0x128404ec1050072 0x1da453682ca81e7) (w 0x41404e86cd01e6 0x27664080330a16 0x2022079c0fd0dd1 0x125a082c09d016e))) (q (q (w 0x25e424081ad0e6a 0x320404e80f505d2 0x41608286e90066 0xe43bd8cad04c5) (w 0x41438280331902 0x50c26080f28287 0x320404e80b70ece 0x211407941438066)) (q (w 0xcc28580b70ece 0xe43bd81430056 0xae0828705013a 0xaa019c45117e9) (w 0x140c37f4039842a 0xe943908938813b 0x3ce3f2802a816f 0xaa082c0fd00b9)))) (q (q (q (w 0x330c3c8414396ca 0x1cdc3f287f10056 0x28e2131c323024a 0xc62165c4fd0a06) (w 0x191a174c5410b0a 0x184406f43198c56 0x29c19180868683 0x1c409a80c51496)) (q (w 0x28ca043c2990342 0x2221f8c82b051e 0x8e12881610046 0x97a044c20d12ad) (w 0x9f410841618a0a 0xbf41378ba284bf 0x2d32223c2c3101a 0x40461044518a0a))) (q (q (w 0x121c24280210836 0x14440978515026a 0x66406884971382 0x18fc44183208333) (w 0x1bec40a441b8486 0x25442798c828943 0x12960c680d70a22 0x134608f811d0639)) (q (w 0x1702269c5010f39 0xbc01545098862 0x149606b865e805f 0x1ef22bcc04b0e1d) (w 0x280c01545b18096 0xc5618a887c8cbf 0x1ee20f2c1e51181 0xc943fa46958096))))))) (q (q (q (q (q (q (w 0x11ee224847a8d2f 0x2a3a1e5c3cb0019 0x120425b46af8c06 0x23bc44383d109d6) (w 0x10a423d46b38e02 0x11ee23a85388853 0xb7235bc18f0d9d 0x6cc15e46af8d5e)) (q (w 0x1b365eb81668d77 0x1ba627084df0019 0x12220b3cc4d02cd 0x46418e448989da) (w 0x1bee0338bd889db 0x31d237fc4ed14c5 0x14cc29c8ab109fa 0x4545314539836e))) (q (q (w 0x262c41c46ff8dfe 0x296c1da4701909e 0x27fc24b46e98dd2 0x346114705857e) (w 0x151e2a387528e43 0x1c8e3c983390e1d 0x137c399c0131159 0x1cca39ac4e114b6)) (q (w 0x6c423d4733802e 0x1d1e23a8cbe88f7 0x1d3e6388a5f0979 0x252a3b3c0fd174d) (w 0x2154332866f0646 0x4c39047698782 0xc9619286aa8e43 0x1112355c32b0d55)))) (q (q (q (w 0x5fc45d476b93fa 0x1dc61b08b088edf 0x183451789471255 0x1dd61dd8c588ee7) (w 0x14bc29b81ad09cd 0x3fa3bbc40f080a 0x62c3a940ff86b6 0x11ee270847a8ef7)) (q (w 0xaa1a5c34b0055 0xa5c39a47018e02 0x79c1a482ec8f53 0x198433b874a8f67) (w 0x1ed60c3887a8cef 0x2a7c28a47e58eca 0x1f9410a817f036a 0x29240cc802b0dce))) (q (q (w 0x66638f87610eaa 0x1b9a3f2c46917d1 0x189444f47eb96fe 0x1faa3fac6430bf2) (w 0x1d5443982b1088a 0x193c381871f0ec2 0x2ed44c947eb8eca 0x143c0b8820708b6)) (q (w 0x10643b087550a22 0x1a72402c2c70216 0x5cc344820708b6 0xd9c288850f16f6) (w 0xb0c402880d06ca 0x1d540d582150056 0xb1c20c871f0ec2 0x6bc15c8b40842b))))) (q (q (q (q (w 0x19c2898459118a 0x1b9c0c680fd0266 0x141c28282c7042a 0x1c0c3b287eb09d6) (w 0x1d843aa8444842b 0x32840bb880c8573 0x119c3f5c50f0a2a 0xb040bb82fa900b)) (q (w 0x1fe428785151942 0x3a43f7875d08ce 0xae437388050056 0x5de0cc8703042a) (w 0x1d843aa894503f1 0xbec3008367083a 0x128c24484a716c6 0x13c4087880b0222))) (q (q (w 0x20ca088c1770eb2 0xd3453a417785aa 0x13ac327879d0d96 0x1454288876508d2) (w 0xdbc38f818d10f6 0x1d9432787f28333 0x143c5b984670d96 0x1b9c0d587ad09d6)) (q (w 0x66638f87510332 0x4ba0fcc4eb0a21 0x1f9c07a86e717ca 0x1eb437384a10056) (w 0x61c381836f03f2 0x15d43a881990e06 0x1c7c15e41118222 0x4443ad81b30bbe)))) (q (q (q (w 0x17442786ca8333 0x1fc426086e701fa 0x1cd4025817d0eb2 0x194438f85370a6a) (w 0x4443ad81b30bbe 0x15d20bec1990ea2 0x1d6c0be82158a02 0x8543ad417d8222)) (q (w 0x217c47442158222 0x58432181570bb2 0xb1c246862b09ba 0x174365847508e2) (w 0x147c26086e701fa 0x1d6410a86510e3e 0xaf6088875b0096 0x1d6415e87a90a65))) (q (q (w 0x19440be82150096 0x4443ad81b30bbe 0xe8a0bec1990ea2 0x1d74191881d131e) (w 0x10ac562802b1116 0x18ac273890117ca 0x1b9c32386150c4a 0x140420b85350c92)) (q (w 0x4443ad86510e3e 0x6662ba817d0e06 0x105c3738be515d5 0xdbc3a8804b0eb2) (w 0x1c0c088875b0332 0x2924380419982fa 0x147c212829708fe 0x1c0c2ef86510e3e)))))) (q (q (q (q (q (w 0x12c3ac819902fa 0x312a0ccc1110eb6 0x22ec3a8836f148a 0x1c0c2ef86510302) (w 0x4443ad850102fa 0x13043738be5042b 0x1d6428081990a66 0x4443ad86510096)) (q (w 0x8543ac419982fa 0x1b9c0be804b17ca 0x4443ad81990372 0x280c630802a82fb) (w 0x1c40c481050ea2 0x12c3ac85010e3e 0x4443ad817d0eca 0x18542c782c68333))) (q (q (w 0x28741d18bd30c1a 0x17841b7891f15ee 0x1c7c43982b10ca2 0x1d64280872908f2) (w 0x4443ad81bb0096 0x269a10ac17d0eca 0x1d7a15ec1f303ea 0xaf40f8875d0f16)) (q (w 0x18241648497110e 0xe941ac89eb05fe 0x6ec10a875101fa 0x1d843aa81990d96) (w 0x21cc15882450ca2 0x12c3ac85010e3e 0x4443ad817d0eca 0x1cfc59d8b308333)))) (q (q (q (w 0x105c49b8473058e 0x66437384c10372 0x194402587590a02 0x5f43b281110eb6) (w 0x5f64a9802a8223 0x1a920ccc2071055 0x11f40974215891e 0x15c24942c9826a)) (q (w 0xcc04788dd0152 0x1d4c2a387e2883b 0xda4015447d8e06 0x4443a980c501d2) (w 0x128e1b084c88913 0x54455b81151559 0x9144cc44a78296 0x3a6074802a8993))) (q (q (w 0xaa26ec33311bd 0x141465544f18fce 0xb44015451f881e 0xcd45ee82dc85a3) (w 0x9ae1c1838904d6 0xe2454782471549 0x2272299c32f16de 0x194414b45378b0e)) (q (w 0xd3c015458f882e 0x7660ec802a869f 0xaa176c2ed0055 0xbd401542f185e2) (w 0xbbe177802a85eb 0xaa1a1c3430055 0xbcc01543498692 0xbae175802a85e7))))) (q (q (q (q (w 0x3c22f0c7e90055 0x39401540f185ae 0x38e071802a81cb 0xaa075c0eb0055) (w 0x77c01546238c46 0xb36166802a83bf 0xaa167c2cf0055 0x7840154347868e)) (q (w 0x79e0f3802a83c3 0xd4a0f5c1eb0055 0xb94015435385ae 0x1246248802a85cb) (w 0x228a394c8950055 0x22cc01547a985ae 0x1f663ec802a8f5b 0xaa3f3c99f0055))) (q (q (w 0x208401547e99312 0x1fe64ba802a8fe7 0xaa404c92f0055 0x2574015480b92de) (w 0x20764b0802a9027 0xaa410caf90055 0x14fc01548379586 0x20e6577802a8a7f)) (q (w 0xaa061c0c30055 0x2d6c015483d96c2 0x1c7638e802a908b 0xaa427c9a90055) (w 0x295c015485192fa 0x21be5c2802a90d7 0xaa2cac5950055 0xb5c25847ef8fde)))) (q (q (q (w 0x21f64d5802a8963 0xaa444c8930055 0x8fc015488d935e 0x906120802a847f) (w 0xaa27ac2d709e9 0x1ac401548939266 0x22564c6802a8d63 0xaa363c6c70055)) (q (w 0x27dc01546d98db2 0x114e229802a913b 0xaa44fc8f90055 0x1a4401548a19892) (w 0x5a616b81688d23 0xaa416c82d0055 0xb5c01a40b5816a 0x1cc616b8730806b))) (q (q (w 0xaa06fc0df0055 0xec01540c18182 0xb5e16b872c8077 0xaa1ecc3d90055) (w 0x25cc015472d9286 0x22b6460802a9147 0xaa459c90b0055 0x79401543418682)) (q (w 0xba6174802a83cb 0xaa0cec19d0055 0x1ecc01547698ed2 0xae29b802a8f67) (w 0xf261e488430e49 0x14de24c86091185 0x1e02010c021003e 0x29c43c947259176)))))))) (q (q (q (q (q (q (q (w 0x130428f4843835e 0x60406887249183 0x238634e8afe9197 0x6e437880d10ac5) (w 0x1eea471c1b30af2 0x1d6444988e990d6 0x6e437888cb11f3 0x238c0d985791492)) (q (w 0x232c39b86b09197 0xb0c41a80ec8d63 0x1d643c087370d62 0xd941b38688906b) (w 0x2c1c17148cb8cc2 0x39c52748e381ba 0x1ac635887589203 0x1ac452488310af1))) (q (q (w 0x153a358c8350eb2 0x108c2ac454f81a2 0x1ee2211c5b70bfa 0x28d42c048318d62) (w 0x175c41f86150c36 0x16061f1850718f2 0x159637a85650df9 0x188631682cf0c41)) (q (w 0xd1e167834705e5 0x209a41fc81d0ab5 0x192a27ec4fd09be 0xe21cac643072a) (w 0x1414321490b836a 0x21dc4f6490f8c56 0x77465a49198f2e 0x19f444c8bb70242)))) (q (q (q (w 0x27943ef862b1566 0xeec23a85410b0e 0xfdc36887090f2e 0x19c0388a491172) (w 0x2064298813108b2 0x1cac097875302fe 0x12dc1e880d7024a 0x322a33ec4b901ea)) (q (w 0x14a40ab85a5176e 0x244c246862b1666 0x22c15f8279119a 0x1cac0bf81810e12) (w 0x9e608e8a79023e 0x4bc06280d70d21 0x1743688a7904f2 0x9e608e80f50a02))) (q (q (w 0x175c2c1853b1231 0x1d4c468892104f2 0xbdc268879f0ac2 0x19f4062869084f3) (w 0x11741d787051246 0x2a6c45c806b1452 0x6c280879b0f2e 0x19f439a87088b4b)) (q (w 0x29e42d2803b15c2 0x1e7c280805d0da2 0x134408e811f01ea 0x12cc25783e307a2) (w 0x265213cc75304f2 0x300c1da81dd12b2 0x12ce2a0861305aa 0x15622d2c45d1981))))) (q (q (q (q (w 0x12741dd82e713d2 0x7745248709057e 0x12cc18586330c76 0x35c3958baf0b86) (w 0xefc2d242e7847e 0x1e8c54d8487090a 0xfa417387971246 0x1e3c2c08a5307a2)) (q (w 0x8fc06b85010f36 0x161c332879685cf 0x234411f80d705ce 0x1e7c17b82790ea6) (w 0x22e41df89c484f3 0x1e6c3cb8923078a 0xebc1d58c4685cf 0x1214243845d08c6))) (q (q (w 0xf0c33b82408757 0x121c1d583f70776 0x3e411a43ab8a8a 0x1d2c339867b0cae) (w 0xeec1e182410586 0x1e3c3a983ab0932 0x151412e85610f36 0x1d4a173c25d05ce)) (q (w 0xeec43b82418482 0x118c0f743ab81ae 0x1e6c1d583f708ba 0x1df41e8879f05ce) (w 0x1e5c1dd82408757 0xeac0358a9b07f2 0xf443be82e701ae 0x46c1a042418f3e)))) (q (q (q (w 0x6dc42842e79542 0xeae28089148683 0xefe34286a709f1 0x121c17c84d51195) (w 0x1b340b743c58c12 0x12ce11b834d08c7 0x13e625d8517097d 0x5c60b8817305f5)) (q (w 0x140420b84250e91 0xad43278a1a82e7 0x145e14d87e8884b 0x6ac4238a150e1d) (w 0x13bc34e45a58f26 0x18ce28a851108c2 0x6d428a84690da9 0x3fc5d6467782fe))) (q (q (w 0x3745a5886101ff 0x1a46437829a8cfb 0x1a9e1998415116d 0x1d621e2c6050789) (w 0x1b3631f82eb03b2 0x2dd2382c33d0ce1 0x1c1438784b3173e 0x206c12d83a70ca2)) (q (w 0x1b341b5863f039e 0x1c165f686d48967 0x21940f882210102 0x1d6415485510f86) (w 0x1b3431f83590e6e 0xbdc41a87b90966 0x1b3616180ec8967 0x1f0c3da86510f71)))))) (q (q (q (q (q (w 0x1c3c3ac89c90c9e 0x882259c7370966 0x7c43ac82a9127e 0x209407081cf10ca) (w 0x31431f83590d9a 0x11b442b47498966 0x88402d851508b2 0x1d640ec82a9127e)) (q (w 0x38c38787c3030e 0x1d2407480391166 0x1cdc25986b10f72 0xd34366405b8c7e) (w 0x18fc1b8805b01e6 0x1ed43dc405b8e6e 0x1cdc3f8870f0d62 0x9c4139886488db))) (q (q (w 0xacc38287b884e3 0x11b41d0839d0ca2 0x9ce02d81f70f86 0x145428781791019) (w 0x5e63dc8b7501ea 0x18dc31485a90379 0x5e20dec63516f6 0x119c19182c3163a)) (q (w 0x1b6426741798f72 0x130c50a886b1116 0x1ee40bc834b0e1e 0xe941ce86510646) (w 0x7dc3e18273053e 0x1d6202dc75900b6 0x2ecc1c341799072 0x1e04160836105f2)))) (q (q (q (w 0x784449807905da 0x1c3c0c288b30c46 0xc8c3ac817901d2 0x7de074815082f3) (w 0x6140a380e90e1d 0x13c43c0427382fe 0x9cc1c1835906c2 0x9ce38e893f02f2)) (q (w 0x48e45988450245 0x1e0414583610701 0x48c02f81170442 0x78438e893f04e6) (w 0x1e0202fc75902f2 0x16c3c9412380b6 0x1a44182417980be 0x1e4c39b82cd016a))) (q (q (w 0x19dc0bc40b580be 0x1ac43dc80b50f02 0x83a02fc05f0f26 0x1cdc50e831509d6) (w 0x2d61b788310c9e 0x1e4c0da85a50da9 0x5e421080b682f3 0x193c39b836f016a)) (q (w 0x48a05ac7c30f26 0x2d63c980b502f2 0x68a05bc3af1829 0x319442186d501fa) (w 0x1e0416186f10ede 0x48c13183a28247 0x1bc43c082c31602 0x193c35887b910d6))))) (q (q (q (q (w 0x1e4c05a87c3056a 0x1bc2091c7c30baa 0x41436a41a384c6 0xe8c40a870f1086) (w 0x1f0c3278b010346 0x68e3c082c30de2 0x68c0a1850d0485 0x17342ea81230f76)) (q (w 0x1e4c15a80b50e6e 0x7e432441238f86 0x193c44a817f0c7e 0x31439241a38e6e) (w 0x68c0ec834905d6 0x22540bf86b10f72 0x1bc43e187370c9e 0x7e622c8b468347))) (q (q (w 0x83e32484eb0bf6 0x1bc20fcc4eb03f1 0x272c35c4263831a 0xfbc1fa85cb0266) (w 0x286450780291422 0x169c3c087a10a7a 0x144c3e181f90bf2 0x1eea0fcc64909d6)) (q (w 0x1ef413181f90b16 0xb0c580820f0b12 0x48c35887b90346 0x1f0c3c9864f056a) (w 0x1d6405a86f10f02 0x1fc4250870e8247 0x264454041a38e6e 0x109444481a30baa)))) (q (q (q (w 0x1cdc091836f0eb2 0x1bc43e187930c9e 0x2a0c2ac40b5816a 0x68e3278a668247) (w 0xbaa0fcc81f0c89 0x98e2a9820f9672 0xc12139c4d109e1 0x193457b43158582)) (q (w 0xe0c3b28359074b 0x1d4c2a383170336 0x11a40d3419b8e06 0x44447d8752834f) (w 0x23142358c62875f 0x5ac38181b10d96 0x1644621853502fe 0x189447584c10dce))) (q (q (w 0x1d9453086150c2e 0x1a1a0b5c4050a02 0x1a7c24580d501ee 0x1b2c6348a230526) (w 0x5fc3aa8761104e 0xd462a3835081ef 0x14d426086e701ee 0x1d4c0b584730a5e)) (q (w 0xb1a0b5c5610a02 0xfbe26088c1038a 0x1164163848d18c5 0x231429a809d0342) (w 0xd4441380f70d96 0x1d4c2b083ef0dce 0x21c365409d8a02 0x116414b84710a56))))))) (q (q (q (q (w 0xa4c5ab848a81ef 0x31a436580d50206 0x3dc29a817f0362 0x3de28087550ec2) (w 0x3dc37384c11631 0x14e436540f78a02 0x3dc1a8819b0982 0x2743b28161058e)) (q (w 0x2763a9856102d6 0x6dc28f88d5058d 0x6dc64b80f78982 0xc5c36583510982) (w 0x5ae28087530e06 0x186c4638493096d 0x6b429885911886 0x29a0cdc5010982))) (q (q (w 0x2314235897f0046 0x19ac011c6cb18d2 0x40c1498a4b198a 0x1d1c36587450342) (w 0x29e37387530ec2 0x1a02043c46b010d 0x81c09a882b07e6 0x5b40b78153018a)) (q (w 0x40e19183370652 0x40c1c485e50c6d 0x65c415410388ba 0x1d843bd810282a7) (w 0x1b2c04884190eaa 0x1d940b58753010e 0x4441d7875b0c9a 0x8dc37d41038ac2)))) (q (q (q (w 0x3943bd815d026a 0xccc0b6816f018a 0x318a0aec7530646 0x2df4033864b0c2e) (w 0xa2c1ac80af0166 0x5743bd83890706 0x21c36580910206 0x1b9c053852d0a52)) (q (w 0x14043a984090336 0x274326876502d6 0x158408883af0eb6 0x155c1ac8a3a810f) (w 0xa2c12982570702 0x2ac0598bd916fa 0xb5c13140a78ea6 0xc4016855b0ab2))) (w 0x13e2042c085117e 0x14c02b8a970c36 0x29c085000e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,238704525488234501),(17,663586641254558875295838109721),(21,1040457420621815860),(23,103363288014900),(25,15436669071),(26,544751651923758013832393556021),(28,1085473623941316660),(29,127008962437172),(31,594281345004011761899538546821),(37,87),(41,1575588020411793979574756518812562028566889429492370178185),(44,1787965339506745350),(45,7896075746246969180215),(46,1677901841),(47,1031441972680376372),(54,62128782958640),(67,604183958291974290734328897630),(68,4868367634763368555444451891544198),(73,1085494517749522601),(74,1013422626637553797),(76,918838238302544004),(78,5192901042493304092785465059770471),(83,182604401660234544169897131174918687182872720675242044),(86,62870636630557474967060496),(90,117655261069376),(91,262473816583480265874381783044),(93,1008885487811174433),(94,8191322699277344890918),(96,1080950232232017972),(97,968358592548855860),(100,14026547232),(111,1098978924459884596),(113,84122639949876),(114,86321663205428),(116,86321931657268),(117,84122639835188),(118,963856087936049202),(119,85772108734599),(120,684629066775560245),(121,869298643609600052),(123,569520428266164027858223308945),(127,262473513872351470606270898180),(130,3691192337),(132,2028404388097684947838993942331398),(134,56631627382820),(136,1581224),(145,1044961020786016316),(148,15571148963),(149,122608365469839),(157,8191322758108935364761),(161,1031430430090666036),(169,262466865186185473316020928556),(170,9224371956933029240979),(176,1153053461439013079),(179,554663938278502418191620407436),(180,544751652071309446774061629493),(181,569520428266164021261153566833),(184,30239925477403),(185,8302007728900069138585),(187,106115154231443),(188,963858841211682880),(189,52231030382612),(190,103365099290645),(203,745532),(204,2150168174291320401284026761314330),(206,12617293876),(207,3579073717151499558941),(209,1126032410947338415),(211,53332622712849),(222,279806487626563736916606623748),(223,73752813870670235114504354),(224,122105677222655503794348064),(225,16108069005),(226,1085491220020134095),(230,1573027),(233,10939588632),(234,1315079681447600132),(235,1315106069726666756),(236,95119098552372),(239,92919806599220),(240,125905424130100),(242,846771847970201652),(243,125905692565556),(244,619039843300095640392799936662),(245,125905155432500),(246,12752183459),(247,3911061066183365304326),(251,7969714102104837128244),(252,9445858996500299088034),(259,6308978714),(261,860288146155643045),(262,819750800968704134),(263,8855504620653464682548),(264,1035927981531652230),(266,968389929636774020),(268,67627347927078),(271,1013398437112283152),(280,3763527634444456501268),(282,10847144912743133528070),(284,3691421725),(285,1823994134646661126),(286,1080969476235993256),(287,1040432130579152948),(288,72544072468961695472549913),(289,102266259734690),(294,486444289657118765),(302,30238247649287),(303,1035932929870848134),(309,17614096554156082120668584334258864148),(312,61026586763311),(313,8855405533766356074548),(316,594281042625068489440999505945),(317,633900866833313711629301956796),(322,29319771890905084387098656),(324,1040457422433755271),(328,15034196175),(329,35737148006417),(331,1153040266292764879),(333,824242854582845526),(334,14610325736477352624144),(348,11275083801),(349,56629546967087),(350,2150190453584585946951140925186069),(351,8302030241949530955840),(354,32989308690452),(355,119860593524904),(356,14647012062339507888148),(357,1013432526067826774),(358,12282388532),(359,12550823988),(360,12013690932),(363,594282855829226870262306340917),(368,827428),(370,103914923008052),(371,67103352950426297189957684),(372,1085494519158644788),(373,103365100077108),(374,1098981675118133300),(375,1098981675118002228),(376,1098976176620339252),(377,9002857882567748780084),(378,95118292983860),(391,33539064520726),(392,7121222419309793493125),(394,104465886789683),(396,140752388317374),(398,131951194325124),(399,140752388055195),(402,2150187977402386592745276683116550),(403,2292174757820739149429402396712989),(406,483357),(408,35737819324445),(410,292763115857379348),(416,8302007694811181654068),(417,106115557187636),(418,508942495712141344),(419,9002853371271070253108),(420,106115557072948),(421,106115556941876),(423,103915459944500),(425,105565801119797),(426,6510272567),(427,35737819324441),(436,35737819324436),(438,477424445145948180),(441,1044962122512392367),(450,1319610220586147849),(453,29138736037896),(458,1126030763626078369),(466,132506252337342),(468,80273342496835),(469,9445746394417134690464),(471,11275083870),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(479,262472306053458114634320543810),(482,262474421230812479030577905668),(484,55528894136325),(485,1031444175261311109),(486,13691822212),(487,15302434948),(489,39881525674734889878969592007154393238),(490,62126769496081),(491,6494042136800291659911),(492,72846562344937014544482356),(495,6375989316),(496,12027736550504854511622),(499,69823804943402543954854023),(501,56631426015279),(502,126457663250566),(504,148380726276937133354443399985792811409452),(513,15053020595190753755202),(515,923326993851793540),(517,7248289851),(518,932334193106534532),(520,16107003984),(521,986377388634980484),(522,1044961012262379573),(523,1013428127618572441),(525,58337607573913975198597274),(526,69520577224711166858862737),(529,77380144830940816575168676),(532,1080995317242536077),(535,1613965),(538,15906668685),(539,72845898136035275568423069),(543,56631426146372),(546,58280626372633),(547,17614360195764928077464281604348329988),(550,972895731106570390),(551,119861130412236),(552,120411020517526),(553,9002880400566489784372),(554,16040190086),(561,56826376431345253139759244),(562,62128917159968),(573,9445746394416463192209),(574,105564391833655),(577,118209782268051),(580,756691059329900599),(584,8560158540048412770356),(593,477417848747515929),(594,58280626266137),(595,65289927115834379138662545),(597,9224444012877531635902),(600,1008889885857587221),(612,9445818455308029411373),(613,6376087572),(616,1080982120351064196),(617,77380144799407921125752994),(618,463924641380319239),(622,4362510356),(626,15034196124),(628,32945590051500394952376348),(630,8855405513423243591812),(632,104465886789684),(634,1080947480969256981),(635,604187283428341608515708158085),(636,9482639882014462361750),(637,1013430327178879126),(638,1085491219952541841),(644,130307430523052),(651,7121267455305194324020),(652,35738289086481),(653,8560329705974398378119),(654,508950742452011053),(655,126458535805143),(658,3557064729),(665,35737685041184),(667,306273914135453716),(671,1031424931592904756),(673,15436906723),(676,490947889351589941),(678,8523395666731722342464),(679,1946361878),(680,8892199931175691853977),(684,1062977070777794724),(687,247607957346947703477347958790),(689,1548308),(690,8855464059663072854040),(691,6510215247),(698,1753256),(699,5071206587893929989214439466221718),(700,14362574876),(704,1044962121573064887),(711,8302007728900203356313),(713,1013430327178879111),(714,100616455241780),(719,4362313748),(720,1966243),(721,132506655170758),(728,15436791910),(729,2211045120615058287353740191547438),(730,13429734148748914294828),(734,16174571544),(735,131957301805228),(736,130307430383788),(743,1085494519158989007),(744,8892375605650314879142),(750,1080995317645164718),(752,846769649215381556),(760,37387422310425),(763,4888650045273936100151234779332776),(784,1099002567986733108),(785,16443547700),(791,13355786320),(793,14942340134596787060768),(799,12953575596),(800,2271892350030476208432896532815904),(811,1751936540138848260),(812,968378385771577497),(813,1751958533056086060),(814,1787965337157812228),(815,8892330548760434458676),(816,1823994134176776196),(817,1842008532686258180),(818,7584129044),(822,972895730300821651),(823,62129185521700),(824,4026966052),(826,3252517),(827,7896075746796725084246),(828,3350821),(829,3186983),(830,2150183035313783613623945958621205),(831,3252519),(833,14352044320389790793794),(834,14499618272979467206722),(835,1783483730447679532),(836,1819512527466643500),(837,1842030525603495980),(838,2271773491464582780496249394085892),(839,12886237208),(841,262462633392378466706752110620),(842,15034138720),(843,35738087759897),(846,14942340130748496445506),(848,14610298737421724516418),(849,80273342496875),(850,92368775725188),(851,127558717284405),(852,1026900988382969956),(853,262474118187642284387105824774),(854,864771401797632064),(855,486424497910882324),(856,123709421002838),(857,972895724596142177),(859,819734301381148705),(861,8855450571411897467037),(862,77380144799411771899355281),(863,963850593599782998),(864,819735405523927094),(867,57732960156126928792879156),(868,657604719426961424),(873,9003042556542897651772),(878,1783483730917580844),(879,131951059804241),(881,1085495068847775951),(884,68010231742054406217244806),(887,684627416702812184),(895,594281042514392541241344729220),(896,9445602249538553389108),(902,1035908187637710950),(908,884787),(912,981900731069595794),(913,963875883843239997),(916,1098981675453677620),(918,137999716352052),(919,1008886589873487968),(920,105561304424501),(921,131956026753228),(922,1080987620459790493),(924,56628540219439),(926,8560329705974331129990),(927,132506655138011),(928,684626312559861784),(930,756683909819277361),(931,68010268698602297154052241),(933,10773348929249241931780),(934,72846082666534104833990813),(935,574474001885826456845374898344),(939,2150098844208105591415719610859524),(945,8264848494286016135264),(947,35737819095048),(948,7584129076),(949,7114334233),(950,8781695141208057888974),(951,88514377228308),(952,35737819324448),(953,9445836474106733330647),(954,8560320612453413462036),(955,77379554490087314971811993),(956,1153058959735447742),(959,77380144857964065217847501),(965,132506655170726),(968,32989040254996),(974,9445818455307559731362),(979,824256599887724694),(980,105564390989849),(982,7084401000295847854108),(983,9445818460806795878576),(984,8892375604548789969060),(985,9003042538399747907636),(987,9445818463007362384041),(992,106115691282594),(997,77379554463061318557016224),(1000,1867883),(1001,6510092305),(1004,851275997957562420),(1007,73753330478608783041462468),(1008,35738154885152),(1009,35738154885149),(1010,794641),(1011,9445818439363969941556),(1012,106115154231348),(1013,53331683106869),(1014,884804),(1015,81371444584500),(1016,869298643609600157),(1017,824253300681654324),(1018,9445818464106270294192),(1019,32989040255001),(1020,100617059221556),(1021,972895731106570438),(1022,463909248217432086),(1023,29139205824534),(1024,1085491219684073617),(1025,1071984270166614182),(1026,62128916979765),(1027,66498963579883003948712076),(1028,73752444791660927054290996),(1029,1031422181135917108),(1030,34088551882774),(1031,47832917008437),(1032,12819292332),(1033,124807187562548),(1034,29140413816857),(1035,60480052568134),(1037,105015844151461),(1038,124805576818740),(1039,105015642783906),(1040,1031417233333706804),(1041,869296994543542434),(1042,30240126828564),(1043,8892344075504718160017),(1044,105015239254048),(1045,262470492037476332793191841836),(1046,824251650810110004),(1047,1548437),(1049,106115154460822),(1051,756691059061342260),(1052,1031427680103465012),(1053,75868876875959185482023074),(1054,1031424931324395572),(1055,73753035317174658703458356),(1056,77378373745326065200660625),(1060,8892375584755768656008),(1061,725165861937872960),(1062,116010759012502),(1063,7969961801733610037300),(1065,467996649773923203044710039688),(1066,7584129084),(1068,7969714102104837128325),(1069,15717068780756244143063044),(1070,8302034753246813757597),(1071,869296994543485073),(1072,32989040255012),(1073,811028),(1074,34088551882790),(1075,13825794191),(1076,7584129092),(1077,827444),(1078,9003074085041039228997),(1080,5503361053),(1081,1085489568940392610),(1082,8264902537481343279200),(1083,125357211033664),(1084,1080989267109191734),(1085,7584096288),(1086,72845971855449327846834228),(1087,9445818464106941382829),(1088,32039153918684608174850087),(1089,138000387637410),(1090,827412),(1091,827474),(1092,7121294493398116614196),(1093,491540),(1094,5608481308422950846488),(1095,4362510361),(1096,125356539945014),(1097,1031427681043161140),(1098,9445602253386978426932),(1099,72846082459332233862955144),(1101,8892199935023982551193),(1102,6420205617060791918644),(1103,6235706646177697013812),(1104,569510754977818516934074892340),(1105,116009483796532),(1106,62128917102660),(1107,1085473625552068770),(1108,884756),(1109,6752301057431852613767),(1110,846766900167876660),(1111,1085494516742758562),(1112,9445732865473827405986),(1114,679996),(1115,557116),(1116,6778650694),(1117,30238717452308),(1118,73753035317191154129543332),(1120,1035951624051941529),(1121,29140413874201),(1123,1013428677844287623),(1124,35737819201561),(1126,1013429776952729733),(1127,120410953269398),(1128,1040437078246555702),(1129,1013398437112578076),(1130,68010194893611054184792209),(1131,30240126844950),(1132,130856783429811),(1133,884837),(1134,62870636653085369849487502),(1135,4026966036),(1136,2150183033198643116707902099070980),(1137,4026966021),(1138,35737819324454),(1139,9224227782912893386800),(1140,125358687567924),(1142,279808000370424893023302664236),(1143,7584096350),(1144,1220690),(1145,125357211140160),(1146,1126032413497737409),(1147,67077793030189),(1148,963873686631923764),(1149,6510329921),(1150,14905446628856175190060),(1151,1099005867796832419),(1152,59243416400322270162124933),(1153,9224444015624163000482),(1154,9445818464106941358256),(1155,83017490423861),(1156,819740904289386517),(1157,8892199927326797078580),(1158,1044962122512515238),(1159,140753462059223),(1160,8892375605649107067056),(1161,1013430327178879174),(1163,6778290196),(1165,68010194790013415992754316),(1166,9445746397715736666272),(1167,1126023616330735799),(1170,869283249036984348),(1171,109413689344135),(1172,141300197097568),(1173,9039940546092263465166),(1178,8855509135252101005502),(1188,106115154460838),(1191,8302003195060381991048),(1192,6510190624),(1194,1044962122310688903),(1197,9445804949457486725286),(1199,463926291318824992),(1201,7637744768020833730696),(1203,925797),(1204,1085494519158849702),(1205,34156176199688194714189870),(1206,1130534363857469479),(1208,140754267127919),(1211,60480052568102),(1212,1013428677844287638),(1213,137453853196399),(1215,62129655119889),(1217,72846082459336082153635976),(1218,56631627399206),(1224,140753461821619),(1225,58279350927366),(1227,819740898450972726),(1228,9445818455308029493410),(1229,1035913683047817277),(1232,126457663250599),(1240,4362526749),(1242,7121298999746992775313),(1244,1153027619291521184),(1245,98410451886102),(1247,123709487784083),(1249,62128917086216),(1251,37387422310420),(1252,9445602263832808669344),(1254,869298093987987519),(1255,123314603042287727034376258),(1256,1130522268155822230),(1257,6510305312),(1258,7121168376110975983637),(1259,7584178224),(1260,124804368728071),(1261,279253416822579247),(1262,34088551653395),(1263,2483191813),(1264,2147688467),(1265,391851654649405465),(1266,981897982156210240),(1269,34088551858201),(1271,876604),(1276,107),(1277,532539),(1278,67),(1284,827469),(1285,56631425687559),(1289,30238717452296),(1291,1010192925890979660409793429548),(1294,1085494518689046718),(1295,56631627014151),(1296,108312969494662),(1297,4362559520),(1298,8818336396986193051784),(1299,1085495069048881318),(1301,130856783429755),(1302,131951059804192),(1303,1103503968993730758),(1304,663629),(1305,2271899778577775274351287710793772),(1307,8523409190181364228249),(1309,130857119236286),(1310,745540),(1311,819738698689454101),(1312,6510207008),(1315,9003056068993060470933),(1316,434205),(1317,508942496047505425),(1319,59243416400319521383055493),(1322,1548356),(1324,9445818439364976550033),(1326,884827),(1328,9445858997602965242062),(1330,66498484090639526938181777),(1332,53331616104480),(1333,5503164441),(1337,463906499438460975),(1338,77380144655278989489971345),(1339,144296838723706290810476723457673614475268),(1341,14027382852),(1343,53331683303456),(1346,120411020517574),(1347,53330542067735),(1348,10773353456489376153604),(1349,6778200069),(1352,131407076188294),(1353,131407277514886),(1356,67706598095883976588689504),(1357,6778568712),(1360,8191327264458147291289),(1363,85771571437601),(1365,13691822229),(1367,62129319985231),(1374,756691059329900678),(1375,9003096605238333579428),(1376,5903665252851260727429),(1378,6778232857),(1381,62129320009796),(1382,10810269458237556883522),(1383,2150158270771006118238528899162116),(1385,6778798116),(1386,6913040420),(1387,4169455095903124881414),(1388,4362444832),(1389,1013428127752831126),(1390,62129185497141),(1392,29139004497942),(1393,35737819283488),(1394,1153054010657718447),(1398,77380144799411770892746909),(1400,1153058959735447774),(1401,1613884),(1405,8043649699386536173714),(1409,30830043577577798159613956),(1410,34088551882777),(1413,7584096321),(1416,8191327264457945718919),(1417,827452),(1418,53330676473904),(1421,14026326084),(1423,292763116192899092),(1424,7342628397935618048132),(1425,1130525566757953671),(1426,7584096281),(1428,114910844297326),(1429,35738154885145),(1430,9445746396616225120464),(1431,62127776063527),(1433,1013430877135978650),(1434,140751515803838),(1435,62129789476881),(1438,140753931976926),(1439,35737819324452),(1441,72845344589573134576918664),(1442,30240126771225),(1444,69521425955105635693084806),(1445,53330676531260),(1447,277331515939669825596911108140),(1449,15089914069593136472110),(1450,106115154362518),(1451,262463238002884740209696759812),(1455,53331683188761),(1460,10847149439983603335174),(1461,1040457421293019305),(1462,1842008535035191302),(1464,423386197889835030),(1465,6510329873),(1467,8302034750497363517593),(1469,3557179437),(1470,131957436235919),(1471,9445602257235269099673),(1472,8187813933),(1478,999917878961823879),(1479,968374537145360519),(1480,7248289845),(1481,4362584093),(1482,1013428126947401881),(1483,122407539720160235898421252),(1484,7969754636150751002757),(1485,30238717452295),(1486,1153027620096835617),(1487,6936696433976968110220),(1488,140752388079739),(1490,508960088569397265),(1492,88255274473445787856699396),(1495,1071983720276615337),(1496,925773),(1501,62129789739056),(1502,1008926177124515936),(1503,60480052314163),(1504,671821),(1505,999917878961954963),(1506,59243969834169126936748056),(1508,67103352950413652806238343),(1510,53330676514871),(1512,8818485031718827982982),(1514,8560329705974398263431),(1516,4868293345967529398097962876371080),(1517,17593863929873),(1519,9003096602489420095684),(1520,35735805788177),(1521,1130507972356915350),(1522,92369446961173),(1523,116011228913830),(1525,134702926586022),(1526,7584096273),(1527,13745237663752),(1529,972865490711109768),(1531,968374537145335961),(1532,15089945617330784911409),(1533,14027366532),(1534,1071984270166999175),(1535,7583793197),(1538,827483),(1541,12282257558),(1543,105016045478050),(1547,5903665252851260653701),(1550,7969961814378463568008),(1551,7584145509),(1555,8191327264456335212694),(1556,35738289086512),(1557,81915294171144),(1558,37387757854740),(1559,55529699713049),(1560,130299040931876),(1562,508942496182009901),(1563,35737685065760),(1566,18777495598732707710884520403325591601),(1567,7583670301),(1570,68010268698602297355346065),(1573,77380107892408975294390422),(1576,16107004001),(1579,5192915901399372249449100794413210),(1580,8560320682272401825812),(1582,71939646596776408078729384),(1587,105562780213273),(1589,7248601189),(1590,5756032698482457493524),(1593,1035947775090065607),(1595,138003743482060),(1596,1044962122311327951),(1597,279807394542320903619929587718),(1598,999917878962077875),(1601,3911061066180949385236),(1603,8892375605650248040624),(1604,14362869824),(1607,8264789925498010206256),(1608,1013431426018992285),(1610,1787965337627672585),(1612,17614360275002762773116353418545709100),(1613,62129789829199),(1615,5387097861545668386849),(1618,633883637795466583818462560413),(1624,6510329935),(1627,292768064733552672),(1629,14647012049694654382098),(1630,17613609744134922034277388468646780950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2023085 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1344042c4a30ea1 0x5763aa87610207 0x170c11e881b0955 0xf4401985690162) (w 0x40c27c40338ac2 0x185430d853b0066 0x22c0e187df0ab2 0x164402980a7085e)) (q (w 0x14043aa87610a62 0x292c36581b1024a 0x19343b2816b0ea6 0xb1a053c561013a) (w 0x40e29484710a3e 0x1d4c52586cb014e 0x2742b0864d0eca 0xcc0ae84f8814f))) (q (q (w 0x156430a861b0a76 0x10bc04581c30fbe 0x164408181b10ea6 0x1562019c64d0ac2) (w 0x5bc12982571556 0x14c01980b317b2 0x6c408185310b22 0x19343b2816b0a02)) (q (w 0xc8c0928561013a 0x171c32d4033814e 0x1d840118b370cd6 0x8e36581a10e8a) (w 0x29c19b83290066 0x27432687650ea6 0x201c01b84f68067 0x1fec55e86a50c36)))) (q (q (q (w 0x230423f8c731622 0x1d1422c85ed0b4e 0x26fc0d680f70a62 0x21c01986e70982) (w 0x274326876502d6 0x140408887530ac2 0x14c201bc3af0eb6 0x6b44608a2f18e6)) (q (w 0x2f82029c5010982 0x1014495408781ae 0x21c37384c100a6 0x14042b08a490e06) (w 0x35c3ba85f080a7 0x1d1c07b408b8666 0x164404586e70982 0x1b2c5248703104e))) (q (q (w 0x140401b862300a6 0x1d6c08887530ac2 0x21201bc575075e 0x1d4c029c7550ec2) (w 0xea053c6e70222 0x1b9c08880a70f52 0x3de01b875f014f 0xb1a081c1110ea5)) (q (w 0x173439f864d0efe 0x12c3ac85cf0b0a 0x1d4c47d875a82bb 0xdc3af811102ba) (w 0x20340f58a4e8337 0xeec1b0847d0912 0x11441e880f507ee 0x14c403d88cd150a))))) (q (q (q (q (w 0x130438f85010dfe 0x1d6c0db83790aea 0x1d7c0cd876511de 0x1d1a0d0c0f7006e) (w 0x13ec38182c70a02 0x235401d811b1492 0x14c20e1c1b70982 0x1d440d084590a02)) (q (w 0x1d6c26081b70386 0x15d407b876511de 0x3de01b875f0336 0xec199818f0711) (w 0x1b2c3a283d50ea2 0x1d7c0cd876501ee 0x22da01bc103006e 0x179c1bf85a710da))) (q (q (w 0x1d942338bbb0a2a 0x150435386230b9a 0x1a9c01d40f78b86 0x28ac318419b8ea6) (w 0xeec45287648343 0x6842d3855507b2 0x317413e86a70c46 0x15ec2be83d10336)) (q (w 0xdc275875301ee 0x326a0cdc1110a82 0x29745d883bf0886 0xdc3aa87610eca) (w 0x5742d3819b093e 0x2b20aec19b0eb6 0xfdc1fc846b00ce 0x17dc13a827f0eca)))) (q (q (q (w 0xf442be8bfd041a 0x35c29b40ad8af6 0xec5e184c10dce 0xf45108bfb015a) (w 0x155c1dd842f039e 0xdc275815d0aaa 0x15045fe819b0eb6 0x2b62608aa0807b)) (q (w 0x1d6c01b84eb014e 0x57601e86110336 0x574106827d0c95 0x2ff42be803d0c1a) (w 0xf62a0803709d6 0x25407384a708fd 0x13040d686ff0a62 0x1c0c2e68c79014e))) (q (q (w 0x13ac38f86231492 0x66c3ad8541006e 0xd42ab415d807a 0x6b437f80e705ae) (w 0x4442e680a70982 0x150401b84eb0e3e 0x57401e819b0eb6 0x2c6a01aca490e06)) (q (w 0x6dc2ad85310776 0x1bfc36583d103d6 0x1d942608b370e9e 0x4442e680a70ea6) (w 0x170c0ae80350076 0x1c7c0cd875b007a 0xd62a0803709d6 0x1bfc48988cd0a61)))))) (q (q (q (q (q (w 0x1c7c05384c1036e 0xd42c2803709d6 0x274c2798326807b 0x6dc0d4875b0e06) (w 0x5763aa876102fe 0xd42c2887b0ec9 0x66e08887530326 0x1d6c26083410dfd)) (q (w 0xdc275871f0336 0x24d20cdc0350b0a 0x6862858ba506b2 0x29c0cd83d50d95) (w 0x1d4c01a85850eca 0x1d920cdc7510222 0x70e088875307aa 0x6dc1f48abd094d))) (q (q (w 0xf6053803d0982 0x51a053c0c506d1 0x12fa03ac0750232 0x20320dbcac1042a) (w 0x18bc0db420d86c2 0x29c03a8907028e 0xcc438184eb02ba 0x1b9a03ac76508ce)) (q (w 0xf43ad80750572 0xcc438181c30d96 0xd42c280370336 0x1d63a881110ea6) (w 0x2d2c4a88c3d070d 0x1d8427784f30326 0x1d4c3b280370eaa 0x131a053c75b0076)))) (q (q (q (w 0xc0c1848c7d0236 0xd6449a85710ae6 0xdc275803d014e 0x1d408880350b0a) (w 0x1d401d8a490e06 0x114404a8720807b 0x26fc0568a370dfe 0x46c0d0875b0982)) (q (w 0x21c59b86e70b86 0x2924381803d0d96 0x4443a980750076 0x1d9401b84eb0e3e) (w 0x311201ac0350b0a 0x164c1f6403d8982 0x11841fb40759226 0x32dc1c14087877a))) (q (q (w 0x2f042ef8a32814f 0x19c40cb8591049e 0xccc3538b91116a 0x5762a287550ec2) (w 0x13bc0cdc1930c81 0x4443a987550ec2 0xf6c00e885a8343 0xff424e848716be)) (q (w 0x2f042308087033e 0x682043c3ff077a 0x1d540ae80871616 0x1d4c01a875f006e) (w 0x2c2c3b2415d8222 0xdc279815c833f 0x274326859082bb 0xccc2d386230aaa))))) (q (q (q (q (w 0x4443a986350c62 0xd43af815d0eb6 0x17fc29d83bb0343 0xd43af856907be) (w 0x6de01b84410886 0x17c40cb83bd077d 0x188c26083330dce 0x1d543b0809d0ee6)) (q (w 0x1d4c24f803709d6 0x6dc0ae875b0222 0x299204ec0350ebe 0x5ac01180330362) (w 0x3142668b8113f6 0x105431181970646 0xefc51e85910996 0x27432687651762))) (q (q (w 0x1d543b0849f036e 0x1d6c0888753006e 0x8e01a875f02ba 0x1b9c42d89bf13b1) (w 0x7ac30580b90046 0x169c0d085590a76 0x297420a83bb0786 0x121426684cb147a)) (q (w 0x5ac5d8815f077e 0x27432687650b22 0x1d4c0ae875b036e 0x1d8424f80350222) (w 0x8e2ba80370eaa 0xce081859f0e05 0x1d4c17389b10ea1 0x2f9426081110a02)))) (q (q (q (w 0x1c0c5248033018a 0x1562019c04b0eb2 0x28f419983bb03d6 0x169c2d7896b02a6) (w 0x1d1459b897f0b8e 0x27ec3aa87610d96 0x1d7c2c884a71762 0x26fc3528abd0872)) (q (w 0x19343b284ff1622 0x138426f82c70756 0x1d640d684c10046 0x115a01ac0330096) (w 0x28dc2c1808904fe 0x15041f18c790bae 0xeac3268523006a 0x1d6427f84c11622))) (q (q (w 0x137c16381ad0096 0xd6011803309c2 0x190a01bc0530dcd 0x1f6431a86250bb6) (w 0x312a029c71f0646 0x79c269881109a2 0x1044c9408983d6 0x1d840628837013b)) (q (w 0x123c08e84be8173 0x14c04482ea82bb 0x1d6427f871f006e 0xde43d480b90096) (w 0x137c16384390dce 0xd4011852109c2 0x176c48140378066 0x1f641a786350c4a))))))) (q (q (q (q (q (q (w 0x1a940f582eb0646 0x1b9c3d4871f1786 0x1b9c3aa8761010a 0x47c042405386f2) (w 0xdc02983e5097a 0x12c3ac84ff0172 0xb1c21c87550ec2 0xcc3d484e109be)) (q (w 0xde401a86e70046 0x12141de8acc8067 0x125c24e802903ae 0x203201ac0d70a4a) (w 0x40a01bc8650092 0x2dec33e40338066 0x12619984dd0586 0x16d4287828f00d9))) (q (q (w 0x196c34186b508b6 0x2e440eb86730cf2 0x189c31486711782 0xccc2a286350c02) (w 0x2dea029c4dd01ba 0xccc31a80530c06 0x1d84088875300a7 0x1b6019875b0eaa)) (q (w 0x1d440198bcd0eb5 0x1d6a042c06d0076 0x1a92044c033033e 0x1db45fe84d70186) (w 0x156c07b84e303d6 0x1d6c044858517be 0x1b9c01980230522 0x2262a0806d0c46)))) (q (q (q (w 0x1394217842b02cd 0x21419180890173 0x1f4c36581a901d2 0x8c272875b00da) (w 0x66a042c6e70066 0x21c044c4ef09e6 0x23ec3aa876109e6 0x10c42158554810f)) (q (w 0x1644530861518ee 0x13ac04385df0caa 0xde4042875f11f6 0x1b431180230522) (w 0x111408180330eb6 0xcc3ad87550ec2 0xce02c89928047 0xccc5c88549116d))) (q (q (w 0x21606282f280db 0x1ca043c34b05d5 0x1a8433483df034e 0x35c0668059000a) (w 0x11c2d58a3d110a 0xf22002c46707ee 0xf7c658404781ba 0x754339868301ef)) (q (w 0x12741708337004a 0x28f403688b71412 0x1d543b081110ea6 0x446011875d0782) (w 0x1d720afc2510499 0x22da0b3c0231412 0x12720b5cc2d05b2 0x100c33c8a89004a))))) (q (q (q (q (w 0x43421f816b147a 0xf043aa87610a7a 0x4360b380230eba 0x7c0cfc3e11535) (w 0x19e434c8a890002 0x2b4c24284030d0a 0x10ec54d40018c0a 0x13040fb41a187fa)) (q (w 0x7541c286e7035a 0x40d08067003e 0x1814569854b049e 0xf0424f87550ec2) (w 0x4443ad80230eba 0xf0424a810d02ce 0x1d72086c0230eba 0x40c086802300da))) (q (q (w 0x292443541038aea 0x40c38180230eba 0xf623a803c8047 0xbaa081c29f0045) (w 0xf0437a410d83be 0x3f402e86c48223 0x12741b6811082cf 0x1140268a9a8223)) (q (w 0x27f41618108834f 0xb3436383028213 0x70e41e8022836f 0x8a0fbc1dd0045) (w 0x47c06042158b16 0x2b7401186c7047e 0x2e4c37085df0dca 0xd641b786ed0dea)))) (q (q (q (w 0x1b8211ec04b0de2 0xfec22c8a4911ba 0x89422a83d100ce 0x2ebc5b581dd0512) (w 0xa2c01182030b0e 0x5fc0c786c31852 0xccc02586f10706 0x1bb41ac823d0076)) (q (w 0x8f6372881f06de 0x15ac2b4828f1101 0x29741e388ed0bd2 0x14f42d48acb0816) (w 0xbdc37c89fd0dea 0x1174415423f8dda 0x23b42f485e7051e 0x8a126c6f913fa))) (q (q (w 0x2e4419182519126 0x75c16d42638c6e 0xd3c55783c30c0e 0x23c33a82650646) (w 0x8c361868703ba 0xa2c14c828f07e2 0x169c2a286f90bd6 0x9d64fe824511da)) (q (w 0x8fc3768c290a7d 0x207c122823d0dee 0x9f61ac836f0dca 0xc8c13a840102a5) (w 0x774047826513f6 0xa3c2f280230d86 0x16b413e828b0532 0x1be44fe82630b4e)))))) (q (q (q (q (q (w 0x8f437b823f0dda 0xdbc372881f048a 0x164026856882a7 0x237c34385ff0432) (w 0x13619989fb0c6a 0x75c1ee8bbf05b5 0x77633a80dd00b2 0x30a414785e30099)) (q (w 0x14fc026c6f913fa 0x1bdc11f86ed048a 0x1b9440f8245047a 0x126a10cc35906de) (w 0xb3431181e7010a 0x18dc5c886010646 0x1bb40a982190c62 0x91411e86f7047e))) (q (q (w 0x54e1b786e5103e 0xd640a98b930dc1 0x204a0a9c36f0dda 0x140c3fa41e78646) (w 0x2cc02880a508aa 0x11e4326808f11ba 0x63c14586f30d86 0xe0c1c0817f0326)) (q (w 0x18ca10ccb930dc2 0x12c378423d9482 0x1b94363888d171e 0xccc01182cd0dc2) (w 0x1bb41ac8b930432 0x1b9440f837506de 0x8a0a9c1530dfa 0x220c47342038406)))) (q (q (q (w 0x1bcc14582a5055e 0xdbc37286bb073a 0x1bb211fc1af0dfa 0xd34471886101fe) (w 0x98e12286f90646 0x3e607c81010cad 0x235c1c580450469 0x1d2c339867b01f2)) (q (w 0x2e605c816e81f3 0x1532080c04b0f01 0x29ea11ac7950a02 0xfa13ac5310776) (w 0x6e45cc427d8796 0xb0c07c427f8982 0xa4604080228513 0x1fba14cc5890045))) (q (q (w 0x16c3c0851701d6 0x1e4c02f87bb016a 0x8a0bcc37902f2 0x21ac3e242a583be) (w 0x8842c8827c8573 0xa042ec85d50a0a 0x9f632286470bb6 0x9f2115c22b0045)) (q (w 0x3cc1cb838d0736 0x202c0f5861905d6 0x3ac00581510572 0x7ac43a802283d7) (w 0x12b40a340098012 0xa04322864b0736 0x1fc14f82210e5a 0x3cc3e0802303be))))) (q (q (q (q (w 0x7ae075800b0692 0x7ac13ec10d0045 0x260bc800901d6 0x3ac004827f0045) (w 0x74c386400982f2 0x140401c863f143a 0xc7432987e7024a 0x7ae26081b9109e)) (q (w 0x1fbc01188210f89 0x38c39d80390f9a 0x5e400481eb0e5e 0x56c26c831884ff) (w 0xb1e1a1838d0736 0xae216dc1d90045 0xb1c17782e78c46 0x30c1bc827f1096))) (q (q (w 0x7ac39780e305a2 0x8a004c00902f2 0x9fe0a781eb80f2 0x2282163c2050045) (w 0x22e43e2802303c2 0xf441f4805700c6 0x19218bc46b0022 0xe343228281050e)) (q (w 0xbb409f80f30736 0x187c30880111146 0xb940f5814c827f 0xc9e22980228503) (w 0x4fc14088f105dd 0x12ec308861f0902 0x106a09fc11913a2 0x24a2129c2530206)))) (q (q (q (w 0x94c1764281862e 0x229a129c60d0c32 0x94c13d8c57059e 0x7641104253873e) (w 0x94c31f83910046 0x53406282810ac6 0xf941f4805700c6 0x3c2288afb027e)) (q (w 0x5e400481190022 0x1f12007c1b50dae 0xbac0e7883915aa 0xf9a09fc023071a) (w 0xa0c09d80a30c36 0xfa408c80650256 0x6d409f87c7058e 0x5140a081790012))) (q (q (w 0x73c56a412b801e 0x8a09fc2eb0277 0x9ee3e2825383c2 0x1f12140c2eb027e) (w 0xf5c0f081cf05c2 0xa0407983970046 0x256a0f0c0110f8e 0xe6c1048065050e)) (q (w 0xbba104c01101e6 0x28a140c60f0c3a 0x1941f38583050e 0x6d41048281058e) (w 0x51409581e107d2 0x2408c800f0282 0x56420d400f82f2 0xcb461f86888147)))))))) (q (q (q (q (q (q (q (w 0x222c06c80cb0cc2 0x1c4413380390f9a 0x27f4191834b01e6 0x6743e240cb8f92) (w 0xe7401188230286 0x32e02080110196 0xbb206cc3931391 0x50c16787c50276)) (q (w 0x18c31e84be8257 0x76422988a10c3e 0xe9c173812b0486 0x464008807901b2) (w 0x882095c0230ac2 0x366102801101b2 0x31406c81cf122d 0x1e401581470f8a))) (q (q (w 0x46409587c70046 0x245c13d402b8196 0x73c0f58147018a 0x3641eb802281b3) (w 0x32c08c802b04ee 0xae0bc8009001e 0x32c01583490f81 0x3e0048011001e)) (q (w 0x3c0dc84c104fd 0x260bc80090232 0x21a007c1d30e85 0xb44178402b81d2) (w 0xd240f2408781c6 0x36608d87e88197 0xc840a380bf09d9 0x208c10d82cf0c5a)))) (q (q (q (w 0x4340ec87c1073a 0x3a41a581ab0056 0x2894325402b8b42 0x1cb425680f30732) (w 0x1fc5cc810d0f82 0x46418e80cb03be 0x4362d08895022a 0x12fc2ec85db07d9)) (q (w 0x2a9c288412b8c96 0x136c0ad413b89d6 0x3cc1c7813b0256 0x30c24785a10686) (w 0x1f041ce412b863a 0x4ac17581d90436 0x51c03c807f0102 0x168444a802b021a))) (q (q (w 0x18842bb8542821b 0x192095c62d059e 0x186c2548bd516fa 0x196316864b0256) (w 0x192095c50502b1 0xb3c1768213043a 0xf941f485dc80cb 0x192c0328611097e)) (q (w 0xb3c31683210256 0xe74411829f0286 0x187c3d940658b42 0x18c2c684bf0c46) (w 0x7642488221040a 0x18e31f863d0726 0x3cc172839907ad 0x1e40a7806300ca))))) (q (q (q (q (w 0x3ac071831d0232 0xac2d08895021a 0x6d40bf8a2c8057 0x4ec439402b8056) (w 0x764031c90b0aa2 0x2e32032c02b038e 0xe3412f82eb0282 0x5fc28884eb10fa)) (q (w 0x8842c481c90072 0xad406c80651092 0x2401181790056 0x3663f286c880cb) (w 0xfb41b5862d0ef1 0x19b4228844d02b6 0x30c01c8551028a 0x36400a8115091e))) (q (q (w 0x193c03280790102 0x5e401180090056 0x2c065806280cb 0x8c0bc802b00ca) (w 0x21ac35440098012 0x18e08d87f88057 0xc82032c61f05d9 0x8840114079859e)) (q (w 0x3660ff80228197 0x2982086c1870a29 0x45658886ff1646 0xbba095c0eb04f9) (w 0x2209dc60d0c32 0xb6c31f40098096 0x1e0c5f686ce8283 0x1c440c186d68287)))) (q (q (q (w 0x208c0114145954e 0x5e6444802282b3 0xc44059844b0149 0x1ec0da8233055e) (w 0x60e1138022814b 0x141c63c861511e9 0x16242138bbd033b 0x1cec45787b70126)) (q (w 0x8c2e6864f121e 0x23d44b682fe8127 0x2dc44f184eb07a2 0x173440780090de6) (w 0x24c3dc810f06b2 0x2ef2049c36f0f06 0x22bc4828911166a 0x24c322862b0e76))) (q (q (w 0x24e14c864f0b9a 0x43e32288291209 0x9920dac11b0fe5 0x13042c741d38562) (w 0x796068888a83c3 0x7b418181fb0fb1 0x2e7c23141ed859a 0x7fe11b834f011e)) (q (w 0x90c37780bf00f1 0x7ec0ff85e10276 0x1b1c0db84f103da 0x22aa05fc6e1111a) (w 0xc0c40f82ab03b2 0x8c05f820100ee 0xb340c2818f0d86 0x2fe1bc868f02fe)))))) (q (q (q (q (q (w 0x12c387811b129d 0x76444e81850e22 0x4ee040817f0466 0x225a0dbc89f0af1) (w 0x1cbc20682b710ce 0x6140db8081063a 0x6d43f983030226 0x1a3c166813b103e)) (q (w 0x2fc416819306f2 0xc040f685788103 0x22b40a388530236 0xb3407581df00fe) (w 0x1b1c2bc413b82fe 0x13040a241b789e2 0x38c0a586c7036e 0x4ec64f811309e2))) (q (q (w 0x2040c2882d02fe 0x8c05f83790d1e 0x62c37940818316 0x12c36a40bf8326) (w 0x516025829a8277 0x8a05dc1930175 0xa440a3414b971e 0x6de43586f4830b)) (q (w 0x8a0a5c2cd0295 0xb6c39441d98402 0x20ac4e78a7e83bf 0x7b60c9832f16a6) (w 0x264c64a8a0b0261 0x2abc24383bd0d42 0x218c24b849d0996 0x8063c4876a83ff)))) (q (q (q (w 0xf32102cb5f0dd5 0x1ab2104c3b311fe 0x10ac19180191236 0x3c44e3833d0116) (w 0x188c21783cd01ae 0x8261dd81250412 0x6e44b48bfb0f95 0x1a3c00784c10ca6)) (q (w 0x72418e82090dca 0x6e618e82150766 0xf3a0e4c64d1659 0x89401141b98372) (w 0x86e10a831c8413 0x6e410ec04b0d7d 0x127419180848373 0x2afc0074085916e))) (q (q (w 0x21424e85a701ae 0x2e2007c1cb0fda 0x6437281ab085e 0xcf406280d70d5a) (w 0x22dc24e83230666 0xeec18e800f0c46 0xecc1e781b91442 0x21609285bc801f)) (q (w 0x220dcc5010595 0x167439841cb93aa 0x8960d48ac08443 0x1d1a113cc910dd1) (w 0x1ec480427789c2 0x5ce260817280f7 0x134a0d1c3710345 0x168437f427b8c9a))))) (q (q (q (q (w 0x9fe2cb8b4e84fb 0x2b8a140c623107d 0x1c05242838316 0x2962cb8a32800f) (w 0xc62143c3330d5d 0x92c1f8429f8f82 0x8606a80208497 0x8a154c2a90045)) (q (w 0xab401142ab8556 0x76e0ed8022855b 0x8a157c2b30045 0x161c01142b1856a) (w 0xad615b80228567 0x8a109c2130045 0xa8401142a38546 0x85e10b80228543))) (q (q (w 0x8a03fc07f0045 0x1dc011407d80fa 0x7ee0fd802280ef 0x8a0fec1fd0045) (w 0x88c01141e383c6 0x8e11480228447 0x8a61c38cbd0705 0xed447d8adb0e5d)) (q (w 0x5d454342b7876e 0x188c129855a82eb 0x12dc2608120858f 0x127c13d81b915b6) (w 0xc742d1870c8597 0x84410442e5876a 0x7dc25b8121027a 0x6e456d8233055a)))) (q (q (q (w 0x8462d1849f0596 0x7c435682b10045 0x3d409e88d70d4e 0xed418e84b7097e) (w 0x3c10d82c7076e 0x226c356413d8772 0x12b452482b70032 0x8a15bc4eb063a)) (q (w 0x12ec07a88d703e2 0x1b2415a8291056e 0xb1c09e84eb16e6 0x2ef436083b9001e) (w 0x104c1db821b0422 0xc741da8407081a 0x4f422286ee827b 0xea43518211177a))) (q (q (w 0x10342098407076e 0x4f618e83b50436 0x86c16386a30949 0x84637783b9001e) (w 0xed425d829b0279 0xada14dc49f076e 0x46c18484bf0426 0xed414d813d1022)) (q (w 0x156c0fb82c7076e 0x84e10d83b9001e 0x46c41986a70d59 0xb1c1098613027a) (w 0x4f61dc800f0436 0x3c16581f70f61 0x101c1db83b5063a 0x846108872f0436))))))) (q (q (q (q (q (q (w 0x842109c2030afd 0x35c0ea413d827a 0x57c54588850cf2 0x282445b840305c2) (w 0x26441814211947a 0xa6e1588b7e8437 0xac15bc215058d 0xae18e800f0772)) (q (w 0xb8445b82d91109 0xb6635482cb8782 0x214015821d027a 0x35c45442e7863a) (w 0x4f40e385590b4e 0x1bbc18e8215001e 0xed42bd413d85ce 0xee418e85cd0252))) (q (q (w 0x71e06b88848253 0x4a209ec13d05b1 0x872094c31d0532 0x284c377421d827a) (w 0x302c1db42d985ce 0xb643608501097e 0xbbc60583b485df 0xb64360813301ea)) (q (w 0x4ba16cc2e70dde 0x91407a86890476 0xedc1da827b15b6 0x1c340e6895f1446) (w 0x1ac35183a90252 0xee410e82b70d52 0x1bbc16c831d001e 0x1b02007c6ad05ce)))) (q (q (q (w 0xea4356800f0946 0x3e17386ef0d46 0x2cc219834b0131 0x194c0dd8535074e) (w 0x11e4033821d001e 0xb6403886c9056a 0x140418e82e70dde 0x1b241a58a58801f)) (q (w 0xc740c081890032 0x3c10e82e70dde 0x1ab200cc31d0ca6 0xb9c37780190316) (w 0x65c142400f801e 0xaa00cc515087a 0x6c44c1402b843a 0x7c16f4099856a))) (q (q (w 0x822098c0d30262 0xaa16cc2ad03ee 0x2ca16fc07f0906 0xb9e04682ab00fa) (w 0x90a177c1d90055 0x2522180c2ad0546 0x8542fe43118406 0x11cc2db82b10ca6)) (q (w 0xc762e28c9a862f 0xb3c17d885f1399 0x14405742fb8582 0x45c01540518166) (w 0xaa057cbf3029e 0xc22059c0af03d6 0x30d2190c1d9023e 0xf5436b432f865e))))) (q (q (q (q (w 0x2fda1a0c84b0352 0x25c44bb43518406 0x2d5441981f10c32 0x7645aa436b86de) (w 0xdbc1394117822e 0x1d8c58f871084e7 0x80c16f436d818a 0xc1c105802285bf)) (q (w 0x7ec121420b8612 0x1e9c40f82d30612 0xc7618e86a0860f 0xdd610182990045) (w 0x78c0ec8a99060d 0x854115802303ee 0xdd43e389770f8a 0xa343e686d70522))) (q (q (w 0xa2c1368269051e 0xd8c1c0426d8e76 0x1a136c33304da 0x7cc4324007811a) (w 0x2092046c7c70012 0xb12013c029004e 0x44c0bb428d8656 0x60e105818282ef)) (q (w 0xb161818c0f0445 0x1c443f882a71371 0x1cec3c880db0396 0x1f1206dc0090646) (w 0x1fc115821506d6 0x90c12c81170e5e 0x186416981a3114e 0x1e0c0bb811b1066)))) (q (q (q (w 0x24c3e3873b01b6 0xdbc18a82dc81b7 0x68c0fd8be28397 0x72c06787110fe2) (w 0x33e1b783230e76 0x6240338b430dad 0x35c097838b02fe 0x2b943158507177a)) (q (w 0x1c443f882a70346 0x1cec06780f515c2 0x5e41b780db0de6 0x73c61840678e76) (w 0x11dc39687c50bf2 0x31408286d7042a 0x6045de88bb120a 0x68c2ea85050a0e))) (q (q (w 0x3cc43988a70e22 0x1cec1a483430696 0x19c3c180930f8e 0x1f12067c0db0de6) (w 0xd9410a8a7703a2 0x141c5de8b05120a 0x68c2ea8ae50c56 0x1fc413382a706e2)) (q (w 0x218406380d30e22 0x33c3c882c3168a 0x36c37980670f06 0x1cec3e487a50646) (w 0x1b5a033c0930f8e 0x20341ac8a7500ba 0x3f416188150e22 0x1bcc39d829a80bb)))))) (q (q (q (q (q (w 0x31c11c8710818f 0x33e158839e818f 0x22ea02ec05d018d 0x18fc0bf82db02fa) (w 0x1cec158839f0072 0x17602e80090de6 0x1e0c063c36f019d 0x22ea02ec06700ba)) (q (w 0x19e376818d01ae 0x8aa067c36f0641 0x7f402a824305b6 0x174c14b85fa80ab) (w 0x1dcc30c832681a7 0x174c283839510e6 0x7ec10d40db8072 0x504175417d8baa))) (q (q (w 0x3642e84141873e 0x11cc4f241818532 0x16e415685fc8347 0x7140d141cb842a) (w 0x68e26088c10392 0x2c84308811f15b5 0x1eb417a87290056 0x8cc166872b0e12)) (q (w 0x47c07282ea823f 0x1dda08fc7090f5a 0x94c2ac41c588de 0x231c5a441d1842a) (w 0x10e401a41fd8a02 0xcec0e38709057e 0x1e3c06b88df067a 0x8cc08f421b8f36)))) (q (q (q (w 0x69c1ed8984823f 0x14f4504843f03de 0x7be3cd88770f2e 0x1734643887f1075) (w 0xb6016808284b3 0x20e0b081730e65 0x1ccc23f8007053d 0x130420b817304fa)) (q (w 0xa5e28085a103c2 0x22f20ddc1bb0e01 0x1ccc2ec824303ee 0xc64324860d0c5a) (w 0xa6e2a085a10c8e 0x90c07982a9073d 0x191c324862d0bb2 0x20e0f0808281e7))) (q (q (w 0x3400b80130439 0xa9e0e38784853f 0x2bb215fc1c70e25 0x230414f42d38366) (w 0xb6437a41e183c2 0x170c1e88057102e 0x243c4678bd10bde 0x15e28084fd0e9a)) (q (w 0x10bc4e3832303a5 0x7dc2dc85590776 0x74e51f82a7042a 0xa7a0b9c17303c1) (w 0x14041d286470c56 0xa7e0d98ca483c3 0xaa02ac0550445 0x3600b8013001a))))) (q (q (q (q (w 0xac4488890508de 0x4e2e6873f0532 0x5e23985bb0bf1 0x5400580110439) (w 0xc56211800c85b3 0xa2c05884290151 0xc9e2e18b7d0bd6 0x8760f5807f0439)) (q (w 0x96c4b188670151 0xa44155822b0046 0x82c0ed82ee8047 0x44c07180de8417) (w 0xb3440480b281c7 0x165407582ee8167 0x1baa06fc0e301be 0x32a089c7830402))) (q (q (w 0x7020ecc1d900ee 0x96e5ab82018cc2 0xbbe3d584450ded 0x1bb219ec18d0ffd) (w 0xd963c78343888a 0x1e121b5c7a10889 0x1df43c6896700a6 0x65c520828486e3)) (q (w 0x27f40c982858666 0x5740ec86ac86eb 0x13ac1558225083a 0x64447787090da2) (w 0x14540fb817f030e 0x1e7c4b384670f2e 0xdc408d830706ea 0x5764fc89fd0b42)))) (q (q (q (w 0x77433a86071751 0x23b44158687155e 0x2ec06281848323 0x644511828d02fe) (w 0x238c1228bb1032e 0xccc60f826d060e 0x1e543e687830236 0x16844fc815d0f8e)) (q (w 0x14c3dd415d93fa 0x14e4fe804b00da 0x61634a8c890442 0x2c2c3c6415d82ba) (w 0x95411541dd8efa 0x30c015807f0256 0x188c44e858d02b6 0x52c06f823705b6))) (q (q (w 0x168408d81b500c6 0x30c0ee87828187 0x56e0ae865502c2 0x1a54025887b0f85) (w 0x322408081dd8102 0xa120adc15d02b6 0xdd41b2415d93fa 0x8436e820084ab)) (q (w 0x4d419a8c9501f6 0x12c40c589e1025e 0x1e943ca87cd0de6 0x8060ad89f904aa) (w 0x1a546448c5100a5 0x1dcc19181de80a7 0x144427580191162 0x77e04082cd13fa))))))))) (q (q (q (q (q (q (q (q (w 0x77a12acbf90805 0x2c9437641df8b42 0x1c420efc1df0f3e 0x70c19180c103ca) (w 0x1bcc60f87c504a2 0x52c0ef87c70f9a 0x56c0898201098e 0x77464441df8caa)) (q (w 0x56c089820103be 0x776124851c82b7 0x2f32024c06d0091 0x20143cf41df8666) (w 0x77e0ad81df0403 0xccc56e81070abd 0xd840fa880d065e 0x1f1c3ca87cd11ca))) (q (q (w 0x56c16189fd03be 0x119c04487da83bf 0x64c47d89510a2a 0xd9639686428113) (w 0x22662889fd0111 0xa4419380e906c9 0x61c36882530e12 0x2fb43cb84eb02fe)) (q (w 0x195443588ef0a2a 0x77c044879f08ce 0xbc407a89ba864f 0x94c1a080e9028e) (w 0x26c43e287110c46 0xf5436b82910ed2 0xc9c3ca87cd06c2 0x8a20efc15b03be)))) (q (q (q (w 0x8a64fe836101fa 0x27f4044879b0685 0x2a4425b408983be 0x191c32486171646) (w 0x1bcc3e48228864f 0x2243ca80bf0f2a 0x8aa044c15b03be 0x85412982b50522)) (q (w 0x1c4a0adc7850d9e 0x18c12882db113a 0x21ac042815b036a 0x6a405740638fa6) (w 0x130c08087230522 0x4ac3e980630daa 0x144400c83230672 0x12c4fe808902ba))) (q (q (w 0x4dc05940638326 0x70c06f80e30272 0x94c44e40af8c46 0xe1c39c87150f9e) (w 0x285c345826706be 0x6419c886b13fa 0x14444fd89f9087a 0x5744a88ad90a2a)) (q (w 0x27f404480850bbe 0xeec52a406380c6 0x854129828105d6 0x169c1dd81d08167) (w 0x18e0c9806281bf 0xa12071c36b0de1 0x4de03189fd017e 0x28f452e80df0de9))))) (q (q (q (q (w 0x177c37b819b180a 0x27e44fe844513f2 0x1454288843d12a2 0xc8c06280b881bf) (w 0xeec21788b7093a 0x4e60128ace8173 0x22409b80bf01bd 0x1fc015406380c6)) (q (w 0xd1c15180550456 0x21c10a80e9113a 0xc1a02ac2530c46 0x1df408d822b03ee) (w 0x17fc26a40878e56 0x1a8405280330c62 0x274c052c2c316f6 0x1b4415a8291010e))) (q (q (w 0x254428a845b08d2 0x8543cd878f0bbe 0x992043c2cb0f2e 0x156421780b906a6) (w 0x85415685b903ee 0x1df408d83068173 0x116c2b340bf8e56 0x4de277820681bf)) (q (w 0x4dc0528a310fd5 0x2fc161817101be 0x1e5c043817f0172 0x1e3c04485df0596) (w 0x18c3cc8c890f36 0x291c0f3888a810f 0x94c31180b3018a 0x21c4358797042a)))) (q (q (q (w 0x1e6c1a180630112 0x13a031c0630f1e 0x287c1ed80690136 0x1b7410a80590f8a) (w 0x76c112822b0dae 0x7c409e82dd043a 0xc2419082c105aa 0x1f243d28359060a)) (q (w 0x46c18382ad048a 0xa4405d404f8e76 0x1d8c020875680d3 0x5fc0348147018a) (w 0xc1c122804f0706 0x1f243d2826d0236 0x238c02587b90e76 0x13e52487110666))) (q (q (w 0x23f407f8b97088d 0xccc299838306b6 0x7d40844069967e 0x1514043c8e506c2) (w 0x26e1b480cd0666 0x26c3e283c102d5 0x1e540278783167e 0x26e05782b8809f)) (q (w 0x1cec02a89b10e21 0x26c3c182b900ab 0x13e3e38795009e 0x71c3e282150115) (w 0x20bc128409b8f2a 0x10fc2d940a58386 0x301429e8c6b12be 0x2943e283c11412)))))) (q (q (q (q (q (w 0x1f243d280811446 0x2bc2518782815f 0x26c37987a50f92 0x1f1c3ca804f0de6) (w 0x642027c08900c6 0x30dc299828f1446 0x18e0cb88e313fa 0x2263c68bb10666)) (q (w 0x1ee0f18af300f5 0x9dc3998b11001e 0x1adc044409b8982 0xccc0d6809b183a) (w 0x87446084c10a02 0x9aa044c545137e 0x2684062817f0872 0x2b4426814d029e))) (q (q (w 0x1c1c5d88b950236 0xccc0cb89fd0e36 0x26fc10e84c10a02 0x1e3442a8784815f) (w 0x6b460e87870112 0x13045248333015e 0x522044c9bf043a 0x1a40bf80af920e)) (q (w 0xda406680c513fa 0x26c1ea86da8167 0x1f6c38a88550f9e 0x230410e80890166) (w 0x292428089bf0982 0x18a044c33311c6 0x18e5d8833310aa 0xaac07081d90d7d)))) (q (q (q (w 0xc1c112814703ee 0x1ec0a2409b8522 0x16840c7813b0136 0x15e40d683330096) (w 0x334043407b9492 0x18c03d810106d2 0x1f0c2d888550f76 0x12c19982210112)) (q (w 0x21c44694063809e 0x13040568c1d0902 0x203413781bc80f7 0x3140a480f511ae) (w 0x130447188610f22 0x253a043c2c3043a 0x2092044c9bf043a 0x1a1c339805903ae))) (q (q (w 0x9bc0fa801b0cb6 0x46446b880d001e 0xcec195808901ea 0x1df411c88d3010e) (w 0x26fc60f821d00f6 0x32243cc879f0a02 0x13c4fe80630f36 0x12642408ada8037)) (q (w 0xfac0c8406381ea 0xa1c16e85af0c0e 0x1ee1998197051a 0x21e199835d0321) (w 0x93430383db18f5 0x21c11683eb0576 0x27f403d80cd17fe 0x1ee5d88333032e))))) (q (q (q (q (w 0xa3c0c8804d0815 0x2ec403d8c29065e 0x65c47189fd0dfa 0x1592026c88f0666) (w 0x1342a283c1038e 0x17242f5404d8666 0x1a0c32d845d051e 0xb8c12781d70ce6)) (q (w 0x2ec406b8697050e 0x27f43ed86f710aa 0x238c0268333032e 0x13600d82210666) (w 0x181c47b8aaf11c1 0x65c16e82e30c06 0x1ee5d889fd11c6 0xd4043c863155d))) (q (q (w 0x307c01ac07b0676 0x1e7c37680d70113 0x27f4026879b0f32 0x62c114401b8036) (w 0x54403f800e809b 0x130407481ad1792 0xeec40e86d28137 0x22dc06282530c46)) (q (w 0x265c60f888b0f0a 0x1cca059c78d0f0e 0x87c362803d11aa 0x7f201ec4c107aa) (w 0x222c20280c51146 0x1c4c129803d09ce 0x26fc04d88c10982 0x53a05cc9b10a02)))) (q (q (q (w 0x4640f581150a4e 0xce4095803d001e 0x168460f80b90646 0x26fc04d88c10982) (w 0x26c438d403d8a02 0xf44cd80b88177 0x26c05980bb0ed2 0x6c4df88c10186)) (q (w 0x2a201ec04f0a02 0x3040b2809f00ee 0x1cca059c5a10fb2 0x14405880910142) (w 0x11d423887328123 0x27c12140918122 0x14a402880b1011e 0x244207816100ea))) (q (q (w 0x2aba028c5a100ee 0x18d44fd82550bfe 0x1be44fe83610702 0x1bac37e8bb10dee) (w 0x307c37a80a5032e 0x93203ac6fd0dee 0x10456b409f94ba 0x10606280c1010e)) (q (w 0x125434e8605155d 0x29cc1dd8689147a 0x10417982c1178a 0xce419486e1013e) (w 0x1bac03a8323066e 0x94c3118bb1014a 0x1bf437b8c1f0dea 0x2d5a020c9fd0df2))))))) (q (q (q (q (q (q (w 0x4d4097829500de 0x1d60c583830712 0xa545ab8cbb0d0d 0xe2451180d506c6) (w 0x62c4f080750706 0x27e4fe807593de 0x3040e1886b0fa9 0x27e04f878d0296)) (q (w 0x244316815700f1 0x1dc0d880b300a2 0x112405540518182 0x192c0b18b7d0bba) (w 0x1f64121888300f2 0x1dc02882ab0542 0x30428085a10362 0x104026809e80a3))) (q (q (w 0x1d438d407793de 0x1040f280770e16 0x4cc07d823a80ef 0x1e64f08c95026a) (w 0xeb400183b116d1 0x1f3a001c67f00f2 0x1e63c382510ed2 0xd8c36e80030d11)) (q (w 0xc34340918316 0x2441c3828f0d12 0xcdc19180790316 0x1f52001c9f90652) (w 0x52c12880c1027e 0xc3ed878d0e36 0x15a2001c3390646 0x166c20887d707e6)))) (q (q (q (w 0x27f425187670b32 0x1a1c11d82c880f3 0xdec5cd89d711fa 0x27e4fe835f06fa) (w 0x1a1c11d8c950269 0x27f41a28b9b0d12 0x2ae04389928143 0xaf417f40b184ba)) (q (w 0x2844fe80b1024e 0xcdc194809f13ba 0x1dc03c8002813f 0xe00d803d0082) (w 0x17c37887a100e9 0x12c3e18c1f0f76 0x27c1288100807b 0x17c378803d0646))) (q (q (w 0x16c43df8c1f0f76 0x6c02580030f86 0x169c40e855c8007 0x22dc31b80c50776) (w 0x1e5c12986231116 0x19201ec79f0ed2 0x1e5c46382530c46 0x13040958769001e)) (q (w 0xc8c3cf86ed137e 0x170c46c4041807a 0x92402885e905e6 0x153c34984e90e12) (w 0x41407e83670da2 0x188c12985010f36 0x307c3cb82510efa 0x104191879f0f32))))) (q (q (q (q (w 0x14601e830d06b2 0x1262032c0d10161 0x31461581dd07ea 0x18240f982f30d26) (w 0x27ac18782ff0582 0x194028832301fa 0x94c31182510efa 0xc8c0208c1f0f2e)) (q (w 0x32243cc879f007a 0x6c02780030f36 0x6b448e800c8007 0x193426088c1038a) (w 0x85462c401b8a02 0x28fc2f882a70776 0x13c383801b0dd6 0xf652483330006))) (q (q (w 0x71430f892707d9 0x10626080ad16ee 0x54c32386250c69 0x223c28083330c9a) (w 0x1404001864d0082 0xd6428c4051809e 0x200400d83270d8a 0x2924280864d0982)) (q (w 0x16428c829c80eb 0x1de1c08037048e 0x5fc57681e106b2 0x1bdc3708a7300d2) (w 0x1e4443080cd00ea 0x14401e82c306ae 0x177c47189fd0442 0x140419980030c9a)))) (q (q (q (w 0x1da01eca49009e 0x29cc1b08b3f0666 0xccc2ef82c30f22 0x113a028c04b0f42) (w 0x19341d286470c56 0xa44047809880d3 0x1a41ac85190276 0xb643268aed0f3a)) (q (w 0xf3c21b4069835a 0x2540a283070396 0x1a40dc847309c2 0x1a62bc82d90c9a) (w 0x404034888f0de1 0xf42d88a4900a2 0xf6027804b0006 0x1c4a028c35d0121))) (q (q (w 0xadc1c1833910d6 0x24740e4817f0856 0x7f4006861b08e6 0x6c19381c506b2) (w 0xc32684c11182 0x1a60278501007a 0xe0c1ac84c900a1 0x140432680758316)) (q (w 0x1e6393807793f2 0x342dd809704c9 0x266432382db0c56 0x246280864d074a) (w 0x2ccc2ea831f06ed 0x193424684df121e 0x11bc3d740958a02 0x8541298423001a)))))) (q (q (q (q (q (w 0x257c64c40978c9a 0x22445048c050a7a 0x24404a80970f0a 0x62c02883870516) (w 0xc8c39389fd13f2 0x1e41948337132e 0xf400187870dd6 0x6da03cc069009e)) (q (w 0xd3c0484099814a 0x3d456d409f86b2 0x3142e9812f07da 0x1ca41758611167a) (w 0x193404c80770646 0xb6c040814b0a02 0x27c38a407784f6 0x26615681e50706))) (q (q (w 0xbac17a80e5001d 0x1bdc04c83231336 0x73413d82db00ee 0x13c03c814b0102) (w 0x1de034803d0006 0x11e42e085d30bf1 0x2bb43618097001a 0x5fc0c7828b012a)) (q (w 0x1f8c1c183810dc2 0x1404326899906b2 0xd8410c407985ee 0xe1a03cc0790466) (w 0x26614582b50e82 0xb8421f81390221 0xf045048c050a7a 0x27e37c89fd0dea)))) (q (q (q (w 0x2640488095012d 0x1b8404f82f706c2 0x1e419183370672 0xf402780030dee) (w 0x1da034c06900ee 0x1a3203cc0691656 0xa0c117806f00d6 0x27f42518767020a)) (q (w 0x1be2ef835913ba 0x1bc4cc82ad0121 0x128a037c5010c9a 0x1be4fe806f0e2e) (w 0x3423785d30fe9 0xce4194806e8123 0x1a403c8323066e 0x1dc01e804f0006))) (q (q (w 0x2c008800e80d3 0x13c034800f802a 0x12c02f88e880d3 0x11ec149813a80df) (w 0x1d41c181b900a2 0x12c3df87370c9a 0x1d619188f880a3 0x1d40f280510af1)) (q (w 0x1bc37881010102 0x1314378804d0096 0x1a42d887bf00de 0xc027804b007a) (w 0x14043268040807b 0x12040e888f28083 0x7f421584310472 0x6c0e284e70e12))))) (q (q (q (q (w 0x23040d180410efa 0x1404001864d0982 0x6e01e804f1912 0x794191825103dd) (w 0x2f6a020c2db023e 0x1c2435e86d118ce 0x14652480d70436 0x1cac326827b0082)) (q (w 0x142020c7990a02 0x7ba028c5010c9a 0xad438484fd012e 0x41407e86d10a9e) (w 0x1bb4020877d00a2 0xf464487990036 0xe82001c04f0006 0x88a00dc2a90c7e))) (q (q (w 0x87460b403d83e2 0x33c0bb811b027a 0x1a2a020c1ab0012 0x171c31a8b7b0656) (w 0x15b42b786070bfe 0xcc1ed83fb008a 0x37c27786a10806 0x1e3423388ef1762)) (q (w 0x2fb436240458f06 0xc1c00387110e36 0x5dc08d8041027a 0x27f42d08045019e) (w 0x1e4fc80091492 0x1c3c380410e29 0x1ff2003c0091492 0x1061ed810b03ea)))) (q (q (q (w 0x33402c8c7b0639 0x11616181970f22 0x9c42e280330d0d 0xabc36b846b0bd6) (w 0x114195833b0516 0x2aa019cbb10f92 0xd64046868700b2 0xcec1958033073a)) (q (w 0x20143e480450646 0x2402089fd1762 0x2f040f983c48067 0x198450b832b0d12) (w 0x33406e8b6d0abe 0xb2c06f8b7b1326 0xb0c4fe87cd0fba 0x20144928032809f))) (q (q (w 0x245248041009e 0x20143ed4033800e 0x2400380330f8e 0x314422240078006) (w 0x1f40fd80ca8067 0x8fc09e87f103c6 0x13ac3618bc3055e 0x1bd4477846717da)) (q (w 0x129416586fd0dc2 0x14652480cf0b42 0x1f3437984b10111 0x44c4fc84c700a2) (w 0xaa4051405193fa 0x1634175822b0182 0x474152802f03f6 0x1fa4139894904a2)))))))) (q (q (q (q (q (w 0x33c2d082cd02f2 0x1a60ff88ee805f 0x1f1c3ed8b250ded 0xc089802f00a2) (w 0x14600384c70a3e 0x13e0208805009d 0x21c1b3817b0331 0x2c1414681710676)) (q (w 0x12c445d8bb10fee 0x13c3e487cd0de6 0x302027c2c313fa 0xd2c17580c5013a) (w 0x94c28a81870dc2 0x37c37e86f508ce 0x27f4628886b0066 0xd2c17d82ec80df))) (q (q (w 0x94c3118711035e 0x4143e2854f0dae 0x1f343798c1f01fa 0x13e02785a100de) (w 0x13c3e387d705dd 0x1e001800700a2 0x874183820b0455 0x1c4c0bb811b042a)) (q (w 0x2452482cb0e0e 0x193c158808516fe 0xc8c5ce8950809f 0x3345b6855f142e) (w 0x37c16580411326 0x29245bd87150e2e 0x242ef804f0586 0xac40428b7f13fa)))) (q (q (q (w 0x17400180070c9e 0x13e00180070c9e 0xdbc063817d0fe1 0x14632786eb0dc2) (w 0xb644fc8a49094a 0x1bac05286f480df 0xdbc0e5878480eb 0x13ac22c83270c7e)) (q (w 0x63432785110a2a 0x1be037886b00ea 0x2db40068419142d 0x10410a899301a6) (w 0x27f42ef86f501be 0xb2c4fc82c316f6 0xac44fc82ef088a 0x1bc4fe864f0a3e))) (q (q (w 0xc003804f098e 0x854129831480df 0xac437286f501b6 0x111203ac51f0c9e) (w 0x21ac03a89fd13f2 0x1c02784c700de 0x1c327805d0006 0x1aec37040078006)) (q (w 0xd43c6404f8dd6 0xd606b81c713fa 0xc8c0bf884118d9 0x1c6c07a807b025e) (w 0xd41b786bb1896 0x3c2808651038e 0xd606b8a4913f2 0xd43c386bb0e29))))) (q (q (q (q (w 0x20c0078a49009e 0x6c1d340358ca2 0x13e32881b30696 0x21c4318a0b1325) (w 0x24240388195025a 0x1763c686cf0e0e 0x1baa017c161005d 0x13c017878700ba)) (q (w 0x3c4fc80350376 0x562017c6510106 0xd632383a30c5a 0x197402c80270939) (w 0x219408381f30d0e 0xcac01a8359101a 0x10402283230676 0x2ec437c86f713fa))) (q (q (w 0x194437081b30dfa 0xd6458240418472 0x35c191876f006a 0x194402080358fee) (w 0x4845498ada8083 0xb440778a470c86 0x204c17586190c3e 0x116311850105da)) (q (w 0xd2431a863f1741 0x1bd412980450646 0xbdc37e86f7183e 0x20c0178041009e) (w 0x1c280800f0ca2 0x27e403240458006 0x2f40f9827e80b3 0xcfc1968a6b00b2)))) (q (w 0x1274454841f03ca 0x65436d405981a2 0x34443588bb00b2 0x13c0dd804502ce) (w 0x3c280802f0082 0xc00386510106 0x5f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17614340000019590689638055017951281204),(1,1884352),(2,153825742729892266158186528806388887527428),(3,15436873943),(4,12953264180),(6,14631420108),(7,15101255843),(9,1153054011261984961),(11,77380144857960215316136109),(12,3579096228552499494944),(13,1153027620096843936),(16,29138735931397),(17,1044930232044429457),(19,37936842579973),(21,9798992004),(22,684629066641383558),(23,16108011735),(25,131947905433625),(26,77379443678988786437890073),(27,34088551882759),(28,1085473623941316660),(29,127008962437172),(30,127555161325607),(31,594281345004011761899538546821),(35,6778429445),(36,477434891177746485),(37,87),(38,58278478798873),(39,123708011421748),(40,72844901804660565804810264),(41,1080987070234099765),(42,596756318203556678567417274420),(43,191583958985780361935257143089250014731976849316700184),(45,7896075746246969180215),(47,1031441972680376372),(49,8302003215945397624852),(51,7084234324778437500981),(52,34156065577780992972890132),(54,6778527797),(62,9731907717),(63,10268778629),(64,100609676443681),(69,1044961011993845785),(72,77380144799411771765522608),(73,1085494518823264352),(77,68010268676051859934429236),(83,35738289020960),(87,534838459649439157994536755253),(90,117655261069376),(91,262473816583480265874381783044),(93,1080949679992610871),(100,14026547232),(101,96768164659336),(103,118210453495943),(108,15503581351),(113,963853890255331414),(117,84122639835188),(118,963856087936049202),(119,85772108734599),(120,684629066775560245),(121,77379775851003553894383668),(123,6510207044),(124,252569993594925886658368970756),(128,14362787894),(129,12953460911),(134,6510215197),(135,633900866870243242868195467296),(137,123157517369398),(139,106115154256007),(145,1044961020786016316),(148,127003392000132),(149,103364361756724),(152,238718269719232517),(160,9445602263833278316596),(161,1008906381753720886),(165,118209782014004),(169,105015642619928),(170,9224371956933029240979),(175,55529901105197),(180,544751652071309446774061629493),(185,8486515702033005355061),(186,6510075927),(187,106115154256019),(192,132506655146159),(193,1044935730005196936),(194,123159665180725),(206,8892375605649576943809),(207,98531217889294161086054406),(208,55530639360008),(211,6778314759),(220,123710025072726),(221,9445746381769193693236),(223,73752813870670235114504354),(224,122105677222655503794348064),(233,596745436321743747491377356825),(234,1315079681447600132),(237,11611185285),(240,77380144799407922535186485),(241,15369281669),(242,4026769433),(244,619039843300095640392799936662),(246,153825244086824919354070533238271919956014),(251,15369347237),(252,9445858996500299088034),(256,8855301899839649275957),(257,15503646887),(258,6715299443305320292406),(260,1044931881714614408),(262,35737819324438),(263,8855504620653464682548),(264,3911164650074306789401),(265,1044962122311188663),(267,11879637129),(270,84122438541365),(272,12885778485),(273,127555161342116),(275,8302030241950000717958),(280,3763527634444456501268),(282,8523364141534330748992),(284,3691421725),(286,1824016129711423520),(288,72544072468961695472549913),(289,102266259734690),(293,18112881625602677411431079099828224049),(297,15369281588),(298,2292174755704676234238833057022001),(300,633901169101671124379312455842),(301,1260136394408004138490013392242441727372214276),(303,1035932929870848134),(305,3833803789799705132168349445693464),(314,68010268698602296751726752),(316,594281042625068489440999505945),(318,72544072572557683256926340),(324,30831298046255601398521860),(328,10268844169),(331,77380107932946871176667289),(332,16175145191),(333,633897844223621286122969743550),(335,633893309312767016789217656989),(338,11074052148),(340,12953460909),(342,16174686381),(343,12953460881),(344,16174817457),(345,15638257893),(348,125359358738484),(351,1026906480504438809),(354,70124671231164953828556962),(355,1044961022799544372),(357,827445),(358,12282388532),(359,12550823988),(361,77380144799411770893017245),(363,594282855829226870262306340917),(365,11611185204),(367,8523364136589280223366),(370,8449338449171951157350),(371,936843840987472005),(372,1085494519158644788),(373,103365100077108),(376,1098976176620339252),(377,9002857882567748780084),(378,95118292983860),(384,132503634845858),(392,127006546518194),(395,1085493419378843841),(396,140752388317374),(402,2150187977402386592745276683116550),(408,35737819324445),(410,292763115857379348),(414,53329870921750),(416,67705786457160229979947063),(420,106115557072948),(424,1040449723704950937),(426,6510272567),(427,35737819324441),(436,35737819324436),(438,554643384510183891817174835250),(441,1044962122512392367),(450,1319610220586147849),(485,1031444175261311109),(486,13691822212),(489,39881525674734889878969592007154393238),(490,62126769496081),(535,1613965),(538,15906668685),(546,58280626372633),(552,120411020517526),(554,16040190086),(562,62128917159968),(577,118209782268051),(593,477417848747515929),(597,9224444012877531635902),(600,1008889885857587221),(616,1080982120351064196),(634,1080947480969256981),(644,130307430523052),(653,8560329705974398378119),(684,1062977070777794724),(687,247607957346947703477347958790),(704,1044962121573064887),(720,1966243),(735,131957301805228),(785,16443547700),(799,12953575596),(811,1751936540138848260),(812,968378385771577497),(815,8892330548760434458676),(817,1842008532686258180),(818,7584129044),(823,62129185521700),(827,7896075746796725084246),(833,14352044320389790793794),(836,1819512527466643500),(842,15034138720),(846,14942340130748496445506),(851,127558717284405),(853,262474118187642284387105824774),(856,123709421002838),(857,972895724596142177),(879,131951059804241),(881,1085495068847775951),(908,884787),(913,963875883843239997),(916,1098981675453677620),(921,131956026753228),(922,1080987620459790493),(926,8560329705974331129990),(927,132506655138011),(948,7584129076),(952,35737819324448),(956,1153058959735447742),(965,132506655170726),(1000,1867883),(1008,35738154885152),(1013,53331683106869),(1014,884804),(1016,869298643609600157),(1025,1071984270166614182),(1026,62128916979765),(1030,34088551882774),(1039,105015642783906),(1042,30240126828564),(1062,116010759012502),(1066,7584129084),(1068,7969714102104837128325),(1070,8302034753246813757597),(1074,34088551882790),(1075,13825794191),(1076,7584129092),(1077,827444),(1081,1085489568940392610),(1083,125357211033664),(1084,1080989267109191734),(1087,9445818464106941382829),(1089,138000387637410),(1091,827474),(1094,5608481308422950846488),(1095,4362510361),(1096,125356539945014),(1108,884756),(1112,9445732865473827405986),(1115,557116),(1116,6778650694),(1117,30238717452308),(1121,29140413874201),(1124,35737819201561),(1128,1040437078246555702),(1129,1013398437112578076),(1131,30240126844950),(1133,884837),(1137,4026966021),(1138,35737819324454),(1140,125358687567924),(1146,1126032413497737409),(1154,9445818464106941358256),(1158,1044962122512515238),(1159,140753462059223),(1160,8892375605649107067056),(1167,1126023616330735799),(1192,6510190624),(1194,1044962122310688903),(1203,925797),(1212,1013428677844287638),(1213,137453853196399),(1242,7121298999746992775313),(1247,123709487784083),(1249,62128917086216),(1257,6510305312),(1261,279253416822579247),(1263,2483191813),(1264,2147688467),(1276,107),(1277,532539),(1278,67),(1284,827469),(1299,1085495069048881318),(1309,130857119236286),(1311,819738698689454101),(1312,6510207008),(1315,9003056068993060470933),(1316,434205),(1332,53331616104480),(1343,53331683303456),(1378,6778232857),(1388,4362444832),(1390,62129185497141),(1400,1153058959735447774),(1409,30830043577577798159613956),(1413,7584096321),(1417,827452),(1418,53330676473904),(1428,114910844297326),(1431,62127776063527),(1435,62129789476881),(1439,35737819324452),(1471,9445602257235269099673),(1496,925773),(1501,62129789739056),(1510,53330676514871),(1523,116011228913830),(1525,134702926586022),(1527,13745237663752),(1531,968374537145335961),(1538,827483),(1555,8191327264456335212694),(1559,55529699713049),(1576,16107004001),(1596,1044962122311327951),(1601,3911061066180949385236),(1604,14362869824),(1607,8264789925498010206256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2023085 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xafa020ca4900a1 0xdbc0f0829f062e 0x19440208a4903a6 0x140443982330562) (w 0x1c0b9802f001e 0x15c04840418006 0x203443280f503e2 0x1b84169829f06b2)) (q (w 0xac432886f70472 0x3c28088730466 0x1944020803502e6 0x1c017800f0a02) (w 0xb406540418006 0xe7c0a080ef04be 0x13c1a482db0376 0xac432880090cbe))) (q (q (w 0xbc43980410006 0xc0038501001e 0x2eec441897a800f 0xe7414582a90206) (w 0x7c00e8824801f 0x216200ec0271386 0x434387401f8356 0x45c10e802b003e)) (q (w 0x1efc034401f82ee 0xc00f80e2805b 0x12c3e184670f7e 0x19dc02d401f800e) (w 0x1bc406b802c805f 0x1ef400f8101005e 0xc02587b90f86 0x7e00389fd0986)))) (q (q (q (w 0x7c2ef804b0169 0x7e003800306f2 0x7c016c04b0d61 0x38a00fc0070006) (w 0x1c02587b90f7e 0xb4001801f0012 0x29fa001c003000e 0x9541c4400788be)) (q (w 0x7041b1835d03da 0x27f423280070d3a 0x5fc3b8400793a6 0x1e0c98006803f) (w 0xbac0628c831119 0x22c4191833905b6 0x14542758019087a 0x16844fe84650a22))) (q (q (w 0x6604082cd0bbe 0x1c44017c33903c9 0x11602686fc8083 0xaa028c7230c6d) (w 0x2e00a800b0022 0x4645b83bb0245 0x1b8200ac2af1369 0x1446d402b9492)) (q (w 0x224402389c3000b 0x1df43c687830f0a 0x67a02bc9fd0f12 0x199c597807308ba) (w 0x198c32b8b030d36 0xf540d3880d020e 0x11e02388e506c2 0x1663ca87c50f9a))))) (q (q (q (q (w 0xacc3e880490401 0xacc24f856100b2 0xf0400283fc80b3 0x15a002c01d08ce) (w 0x764fe82b300b2 0x1df43c680070f05 0xfa422a40578f12 0x166433857d0afe)) (q (w 0xc9202ec80500ad 0x2f341348037014e 0x23940c98361162a 0x17462885610f3e) (w 0x51a02ec00300ae 0x3d414883e906da 0x7c440686d70afe 0xb0c472836107aa))) (q (q (w 0x1c442a087cd0682 0x1f12032c7950662 0x1bcc3e68065008e 0x7402b805d0f2a) (w 0x127c4fe80030ac2 0x15e07e8130803b 0x1f44026405d8586 0x1741448545009b)) (q (w 0x1e5202ec0030ac2 0x494089805d00ce 0x1a9a00ec9fd003a 0x1eea02ec0030566) (w 0x1f4402587c3000a 0x1a5408089fd00ba 0x1600e8c89003a 0x80c08d82df0305)))) (q (q (q (w 0x7615985410a36 0x27e400e80070df9 0x19603687d480bb 0xc02e89f9000e) (w 0x19e56e87c480bb 0x17437987cd003a 0xf4445c405d8006 0x213430e879707a6)) (q (w 0x46c5fb801d0612 0x1e7c3ca86ed08ce 0xc002820300ba 0x1e4fc8006800b) (w 0xc02ec2b30115 0xf0453480b680d3 0x10c00387d512a2 0x69409a812f0042))) (q (q (w 0x1e03480d713f2 0x1a400380670f99 0x1e3c2228794800f 0x164fc8005000e) (w 0x1cf44aa80610305 0x80c2a082b3121a 0x160028052800f 0x114430883cb0ab5)) (q (w 0x6b442c402192f2 0x26fc10e8a490e0e 0xc260850104fa 0x78c01080f5041a) (w 0x31e428084c104fa 0x10e00185410566 0x91413180370abd 0x1564217816902de)))))) (q (q (q (q (q (w 0x31406681cf05ae 0x7c1b48b3f0666 0xb0c19886e10e6a 0x15144fe80050dd6) (w 0x1402180030566 0xc2a082b318f2 0x10e56e8784803f 0x2ba029cadd0e25)) (q (w 0xcc402981ad01ce 0x130413e821d0086 0x1bd2033c501137e 0x158403386eb008e) (w 0x7c03289fd0096 0x10a00fc0050006 0x1e32021c05d06ae 0xc00f804306ae))) (q (q (w 0x15fc13a803e803f 0x234c0f880e70e6a 0x3d452488d70e12 0x9f410e81e30042) (w 0x31e428089bf0982 0x4c2010c5410566 0x230c144802900c6 0x84376824101ae)) (q (w 0xb0c4fe85610a8a 0x21a43cb40218efa 0x7c3cf802110ee 0x4200fc0050006) (w 0xacc59f8333039e 0x7c0808c890006 0xa656e87ba8043 0x7c64487c30042)))) (q (q (q (w 0x14a4173401f8096 0xb540df84b905ca 0x158418586130c3e 0x146c1b985010406) (w 0x822010c5410566 0x78c03e85311652 0x6c401084d1095e 0xa6c1138b370d86)) (q (w 0x1bf452481530dc2 0x1604486801d0a02 0xacc2be85c30a36 0x96a00ec5410406) (w 0x4d4097833500d6 0x8606b818b13c2 0xc005805d0039 0x53a00ec005003e))) (q (q (w 0x26fc260811b043a 0x215402986f5035a 0x309a01fca490666 0x1bf2021c4c10236) (w 0x80c2808043007e 0xccc4718020807f 0x7401f89fd13f2 0x86002801f0006)) (q (w 0xfc0108c2f0fa9 0xc002801f003a 0x7413c86ec803b 0x80c00285010086) (w 0xa002c003003e 0x32243e18029000e 0x16025801f000a 0xc00282990d4d))))) (q (q (q (q (w 0x80c4018bf6800f 0x7e44888b6803b 0x8840248b130f89 0x12d418540218666) (w 0x289c2be88031476 0x7c101801d02a6 0x173400383330042 0x223c00180050532)) (q (w 0x235c0ba82f8800f 0x1e2c0f888d10586 0x1e5a00ec003000a 0x1c3ca801d0596) (w 0x11cc0064007830a 0x2bc430a825918f2 0x7639f864d0a02 0x7e40dc82ad002d))) (q (q (w 0x80c2be86150c86 0x5e32682990b9a 0x73c0088b130f75 0x740258333167e) (w 0x12c00b87810016 0x1414c8007003a 0x74644800b0006 0x2c0028299000e)) (q (w 0x236c3c240058006 0x18ec007400790f2 0x2dfa007c00b0c72 0x17643f8800f0036) (w 0x3e0d580030016 0x192c25584b5029d 0xe7415482171106 0x18fc01181428023)))) (q (q (q (w 0x5e00182b30356 0x15ec06c87f10021 0x3c008c1ab0afa 0x1c2a082b3002e) (w 0x1e340898a490e0e 0x3e00280030016 0x5e37e86b30de9 0x88a00dc2b3067a)) (q (w 0x17640df82a903b6 0x131c07a801b1006 0x2fac5f3861d0252 0x33c24186590612) (w 0x3c1b782030622 0x3e00280030016 0x1b5c16e83230029 0x12c407a812f0312))) (q (q (w 0xc2416087110de6 0x80c1888a490cb2 0xc007878306de 0x1b7c3f5400f800a) (w 0x442ec87f1002a 0xaa40fb803c8037 0x7e1ac863f10ca 0x6e15985410036)) (q (w 0x13d446189df0511 0xb2c3ea801b0dfa 0x1c6c4fe82c30ac2 0xc00588051492) (w 0x323a00dc00f000a 0x1fc41ce80150516 0x6ac00885c30bb2 0xacc00f82b30a82))))))) (q (q (q (q (q (q (w 0x1bcc02b82888023 0x1c444b387c50022 0x27f400d87cd1492 0x1584005800f0586) (w 0x84a007c0050006 0x3e2008c3110c3a 0x22a424e85a9004e 0x1eea00ac2c301ae)) (q (w 0xacc025801b92ce 0x44030873c803f 0x1874101836f0612 0x12c3e140118622) (w 0xc0808011003e 0x3b2008c00f000a 0xd54161805b0356 0x54378401f8d2a))) (q (q (w 0x561aa89fd0f86 0x1bcc25882310f71 0x3c008801f002a 0x3e00280030ac2) (w 0x193c487819d0019 0x13ac47a40118b9a 0x169c318850f0c4a 0x24c48885f508b2)) (q (w 0xac432785cd0532 0x3e0028003001e 0x563288013052d 0x7e1888619123d) (w 0x1f4315815501e1 0x23c054873302de 0x2fba010c73508ea 0x16401086cf00e2)))) (q (q (q (w 0x217431f82a9069a 0xacc63c87350536 0x6cc33287850a82 0x28fc3758a490e0e) (w 0x140432880130f1a 0x3c0168015003e 0x1bd200fc003000a 0x8e37e802192ce)) (q (w 0x140400f82b3006a 0x5400586510026 0xc002800f005a 0x2cbc355855e804f) (w 0x20341228459020e 0x18fc42e8865006e 0x31e414d873506b2 0x1be401189670a82))) (q (q (w 0x27f416186fd0056 0x19440098501002a 0x140400f80350ac2 0x3c016800b0ca2) (w 0x160138003000a 0xd42007c86b0f09 0x10b41074015859a 0x188c2ab855b148e)) (q (w 0x7e2a082b304a6 0x1e5a011c015001e 0x660a580190d66 0x1c6a013c0410f29) (w 0x9c00c879f005e 0x4a440f815305ea 0xec241814b0606 0x44c26382cd0406))))) (q (q (q (q (w 0x14001800b0046 0x1fb200cc65513f2 0x155c2ad85a70776 0x8e2a082530c46) (w 0x291c12182cf05e1 0xba412986230302 0x9e14c800b0a82 0x1400c8015001e)) (q (w 0x116c108400f8006 0x8c4488785040a 0x27f43be87830dd6 0xb14394402993f2) (w 0x15f4094860f054a 0xb3410184830296 0x173414c800f0052 0x14001800b0032))) (q (q (w 0x661598022801f 0x200bc4c7002d 0x282444383c101ee 0x27f424f8b0b0faa) (w 0xc2b0801913f2 0x643cb4001800a 0xc000879f12ce 0xddc18c4001800a)) (q (w 0x1ccc11982370a0a 0xb1c63c842d0b7e 0xacc12986230aae 0xbdc00280030a82) (w 0x1f12011c00f0caa 0x1401180298ed2 0x276a000c0010f9a 0x2b6412586890e32)))) (q (q (q (w 0x2c5411e8a4112a2 0x27f40c9836113a6 0x8e4fc886b13f6 0x8c00c886b0f2d) (w 0x8e001800f000a 0x1540f888c90de5 0xae400180050f16 0x8c3ca80050002)) (q (w 0x12c4744001801e 0xc0028019001f 0xb3418840018002 0x7c01980168033) (w 0x1400089fd0012 0x241400840178006 0xac432785cd0532 0x1f3400f80288023))) (q (q (w 0x140008011002e 0x7c00740118006 0x3e0088003000a 0xe4488817f0191) (w 0x3c15882990126 0x14001800b0002 0xc002801e8003 0x14044df809a801f)) (q (w 0xe140d086828023 0x5e01281d50ce6 0xbc38987690e35 0x207c0a982f504f2) (w 0x52c00a83030252 0x1c16682030906 0xc0008005001e 0x3d40f440078016)))))) (q (q (q (q (w 0x7c417c82fd06b2 0x82416086190c3e 0x9841e6803105e6 0x291c21685bf04ae) (w 0x94c31185570ab6 0x3e00185410566 0x1e7a00ac7e10f2d 0x5fc00a87690176)) (q (w 0x1fc09581510646 0x1304008827d01d6 0x13401040118a02 0x5a00ac7d1008a) (w 0x3014332866f02be 0x21dc3768bb110aa 0x142c00a82350f2e 0x3c00887d113fa))) (q (q (w 0x140018501000e 0x1da43dd40078002 0x12c00280030076 0x17c25186f0801f) (w 0x4043df87a1000a 0x6c02587c3001e 0x12c0038c890f86 0x5fc0b68050800f)) (q (w 0x169c0258c89021e 0xc4c32684730be6 0x14243bc84350636 0x21fc12c85f30602) (w 0x1b8c0068473120a 0x1cfc326801d004e 0x2c00385cd0532 0x1e00080050006)))) (q (w 0x1bac3838ac50f09 0x1bf43b486f4801b 0x3140bf800d1176 0xaa41a48141074e) (w 0x1404079801f0c7e 0x1944027802d0026 0x400380090032 0x1800b000a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h62 h64 h79 h92 h106 h123 h124 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2023085 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z970,(R u37 Z1879 37),(R u57 Z2924 57)⟩,⟨Z184,(R u85 Z1168 85),Z2064,Z3505⟩,⟨Z520,Z1384,(R u127 Z2414 127),Z3942⟩,⟨(R u15 Z778 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2645 u123 123),Z4055⟩⟩,⟨⟨(R u1 Z39 1),(R Z1036 u92 92),(R u37 Z1915 37),(R (R u121 Z2945 121) u123 123)⟩,⟨Z333,Z1214,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3665⟩,⟨(R Z559 u79 79),Z1496,Z2473,Z3983⟩,⟨Z794,(R Z1655 u92 92),(R u101 (R u85 Z2742 85) 101),Z4083⟩⟩,⟨⟨Z88,(R u85 Z1073 85),(R u37 Z1969 37),(R u127 Z3257 127)⟩,⟨(R u65 Z447 65),Z1235,Z2256,Z3868⟩,⟨Z604,Z1521,(R u121 Z2516 121),Z4003⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 (R u36 Z1726 36) 42),(R Z2804 u126 126),Z4128⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1111 85),(R u36 Z2022 36),Z3325⟩,⟨Z486,(R (R Z1313 u58 58) u154 154),Z2370,Z3918⟩,⟨Z688,(R u15 Z1559 15),Z2594,(R Z4028 u20 20)⟩,⟨Z924,Z1791,Z2862,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z981,(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨(R Z272 u5 5),Z1180,(R u57 Z2076 57),Z3524⟩,⟨Z528,(R (R Z1392 u92 92) u123 123),(R Z2430 u79 79),Z3946⟩,⟨(R u15 Z782 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2680,Z4059⟩⟩,⟨⟨(R u1 Z45 1),(R Z1040 u92 92),(R u101 Z1935 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z400,Z1219,Z2198,Z3756⟩,⟨Z567,(R u62 Z1504 62),Z2478,Z3987⟩,⟨Z814,Z1659,(R u62 Z2764 62),Z4088⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1078 21),(R u101 Z1987 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u42 Z463 42),(R u57 Z1248 57),Z2276,Z3899⟩,⟨Z613,Z1537,Z2560,Z4008⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 Z1732 42),Z2816,Z4135⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1130 21),(R u36 Z2029 36),Z3352⟩,⟨Z497,Z1334,(R (R Z2381 u106 106) u126 126),Z3923⟩,⟨Z719,Z1580,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4035⟩,⟨Z928,Z1811,(R (R (R Z2881 u52 52) u64 64) u184 184),Z928⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z988,(R u101 Z1896 101),(R u121 Z2933 121)⟩,⟨Z288,Z1192,(R u121 Z2109 121),Z3550⟩,⟨Z532,(R u21 Z1455 21),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3952⟩,⟨(R u15 Z786 15),Z1640,(R (R Z2698 u100 100) u124 124),Z4066⟩⟩,⟨⟨(R u65 Z65 65),(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z404,Z1223,Z2207,Z3813⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1512,Z2483,Z3991⟩,⟨Z818,(R u37 (R u1 Z1678 1) 37),(R u62 Z2770 62),Z4092⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1085 21),(R u101 Z1997 101),(R u127 Z3300 127)⟩,⟨(R u42 Z472 42),(R u121 Z1271 121),(R u101 Z2304 101),Z3903⟩,⟨(R Z617 u92 92),(R Z1548 u126 126),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4018 u20 20)⟩,⟨Z901,Z1765,Z2839,Z4142⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1142 21),Z2046,Z3420⟩,⟨(R Z509 u106 106),(R Z1338 u92 92),(R u15 Z2389 15),Z3930⟩,⟨(R u15 Z725 15),(R u127 Z1588 127),Z2626,Z4041⟩,⟨Z936,(R u36 Z1822 36),Z2903,Z936⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1022,Z1905,(R u121 Z2941 121)⟩,⟨(R Z298 u69 69),Z1202,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3644⟩,⟨Z547,(R u85 Z1482 85),Z2468,Z3956⟩,⟨Z790,Z1647,(R u37 (R u21 Z2716 21) 37),Z4072⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1064 85),Z1958,(R u127 Z3245 127)⟩,⟨(R u1 Z414 1),Z1228,(R Z2219 u123 123),Z3821⟩,⟨Z595,(R u62 Z1516 62),Z2487,Z3999⟩,⟨Z822,(R u101 (R u65 Z1704 65) 101),Z2792,Z4124⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1107 85),Z2011,Z3318⟩,⟨(R u42 Z477 42),Z1305,(R u101 Z2317 101),Z3910⟩,⟨(R (R Z666 u69 69) u79 79),Z1553,Z2590,(R Z4024 u20 20)⟩,⟨Z920,(R u36 Z1774 36),(R u127 Z2850 127),Z4149⟩⟩,⟨⟨Z175,(R u85 Z1158 85),Z2057,Z3496⟩,⟨Z515,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2403 u63 63),Z3934⟩,⟨(R u15 Z734 15),Z1606,Z2639,Z4045⟩,⟨(R Z959 u20 20),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2909,(R Z959 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z971,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57)⟩,⟨(R Z189 u100 100),(R u85 Z1169 85),(R u57 (R u42 Z2067 42) 57),Z3517⟩,⟨Z521,(R (R Z1389 u92 92) u123 123),(R u127 Z2416 127),(R Z3943 u20 20)⟩,⟨(R u15 Z779 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2646 u123 123),Z4056⟩⟩,⟨⟨(R u1 Z40 1),(R Z1037 u92 92),(R u101 Z1932 101),(R u121 Z2981 121)⟩,⟨(R (R Z350 u69 69) u79 79),Z1215,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3668⟩,⟨(R Z564 u79 79),Z1500,Z2475,Z3984⟩,⟨Z795,Z1656,(R u101 (R u85 Z2745 85) 101),Z4084⟩⟩,⟨⟨(R u1 Z90 1),(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z455,(R u57 Z1239 57),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3895⟩,⟨Z606,Z1527,Z2537,Z4004⟩,⟨(R u21 (R u1 Z847 1) 21),(R u42 (R u36 Z1727 36) 42),Z2806,Z4129⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1112 85),(R u36 Z2023 36),Z3327⟩,⟨Z488,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2376 u106 106) u126 126),Z3920⟩,⟨Z702,(R u15 Z1561 15),Z2607,(R Z4029 u20 20)⟩,⟨Z925,Z1808,Z2863,Z925⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z982,(R u101 Z1892 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z284,Z1182,(R u57 Z2080 57),Z3525⟩,⟨(R u15 Z529 15),(R Z1393 u123 123),Z2435,Z3947⟩,⟨(R u15 Z783 15),Z1634,Z2686,Z4060⟩⟩,⟨⟨(R u65 Z62 65),(R Z1041 u92 92),(R u101 Z1936 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z401,Z1220,Z2201,Z3757⟩,⟨Z576,(R u62 Z1507 62),Z2479,Z3988⟩,⟨Z815,(R u37 (R u1 Z1666 1) 37),Z2765,Z4089⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1080 21),(R u101 Z1988 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u42 Z466 42),(R u57 Z1251 57),(R u37 Z2287 37),(R Z3900 u20 20)⟩,⟨(R Z614 u92 92),Z1538,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4009⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,(R Z2830 u63 63),Z4136⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1131 21),(R u36 Z2030 36),Z3372⟩,⟨Z499,(R Z1335 u92 92),Z2382,Z3924⟩,⟨Z720,(R u127 Z1583 127),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4036⟩,⟨Z929,(R Z1813 u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z929⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1016,(R u101 Z1898 101),(R u121 Z2934 121)⟩,⟨Z289,Z1196,(R u42 Z2126 42),Z3598⟩,⟨Z541,(R u85 Z1475 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3953⟩,⟨(R u15 Z787 15),Z1641,(R (R Z2699 u100 100) u124 124),Z4069⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1060 85),(R u101 Z1940 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z405,Z1225,Z2211,Z3816⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u62 Z1513 62),Z2484,Z3992⟩,⟨Z819,(R u101 (R u65 Z1692 65) 101),(R u62 Z2771 62),Z4093⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1103 85),(R u101 Z1999 101),Z3310⟩,⟨Z473,(R u121 Z1274 121),(R u101 Z2307 101),Z3905⟩,⟨Z618,(R Z1549 u126 126),Z2574,(R Z4019 u20 20)⟩,⟨Z903,(R u36 Z1770 36),(R u127 Z2840 127),Z4143⟩⟩,⟨⟨(R Z162 u20 20),(R u21 Z1144 21),Z2051,Z3488⟩,⟨(R Z510 u106 106),Z1339,(R u15 Z2391 15),Z3931⟩,⟨(R u15 Z727 15),(R u127 Z1592 127),Z2627,Z4042⟩,⟨Z954,(R u36 Z1825 36),Z2906,Z954⟩⟩⟩,⟨⟨⟨Z35,Z1027,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨(R u15 Z305 15),(R Z1203 u20 20),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),Z3651⟩,⟨Z548,(R u85 Z1487 85),Z2469,Z3957⟩,⟨Z791,Z1648,(R u37 (R u21 Z2719 21) 37),Z4073⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1065 85),(R u37 Z1959 37),(R u127 Z3246 127)⟩,⟨(R u65 Z434 65),Z1230,(R Z2220 u123 123),Z3824⟩,⟨Z598,(R u62 Z1518 62),Z2488,Z4000⟩,⟨Z823,Z1712,Z2795,Z4125⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1108 85),(R u36 Z2016 36),Z3319⟩,⟨(R u42 Z478 42),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3911⟩,⟨(R (R Z668 u69 69) u79 79),Z1554,Z2591,(R Z4025 u20 20)⟩,⟨Z921,(R u36 Z1775 36),(R u127 Z2852 127),Z4150⟩⟩,⟨⟨Z178,(R u85 Z1159 85),(R Z2058 u100 100),Z3498⟩,⟨(R u15 Z517 15),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2409,Z3935⟩,⟨(R u15 Z743 15),Z1608,(R Z2641 u123 123),Z4046⟩,⟨Z967,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2910,Z967⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z972,(R u101 Z1889 101),(R u57 Z2926 57)⟩,⟨(R Z191 u100 100),(R u85 Z1170 85),(R u57 (R u42 Z2070 42) 57),Z3519⟩,⟨Z522,(R (R Z1390 u92 92) u123 123),(R u127 Z2420 127),Z3944⟩,⟨(R u15 Z780 15),(R (R Z1630 u64 64) u160 160),Z2674,Z4057⟩⟩,⟨⟨(R u1 Z43 1),Z1038,(R u101 Z1933 101),Z3105⟩,⟨(R (R Z352 u69 69) u79 79),Z1216,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3670⟩,⟨Z565,Z1501,Z2476,Z3985⟩,⟨Z796,(R Z1657 u92 92),(R u101 (R u85 Z2746 85) 101),Z4085⟩⟩,⟨⟨(R u1 Z91 1),Z1076,(R u101 Z1985 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z459,(R u57 Z1242 57),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3896⟩,⟨Z609,Z1529,Z2541,Z4006⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1728 36),Z2812,Z4133⟩⟩,⟨⟨Z139,Z1128,Z2025,Z3328⟩,⟨Z491,Z1331,(R (R Z2378 u106 106) u126 126),Z3921⟩,⟨Z714,(R u15 Z1565 15),Z2610,(R Z4030 u20 20)⟩,⟨Z926,Z1809,Z2875,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z983,(R u101 Z1894 101),(R u121 Z2931 121)⟩,⟨Z285,Z1190,(R u121 Z2102 121),Z3545⟩,⟨(R u15 Z530 15),(R u21 Z1449 21),Z2444,Z3948⟩,⟨(R u15 Z784 15),Z1635,(R (R Z2694 u100 100) u124 124),Z4061⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1050 21),(R u101 Z1937 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z402,Z1221,Z2203,Z3774⟩,⟨(R (R Z587 u44 44) u140 140),(R u62 Z1510 62),Z2480,Z3989⟩,⟨Z816,(R u37 (R u1 Z1672 1) 37),(R u62 Z2767 62),Z4090⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1081 21),(R u101 Z1995 101),(R u127 Z3298 127)⟩,⟨(R u42 Z469 42),(R u121 Z1265 121),(R u37 Z2290 37),Z3901⟩,⟨(R Z615 u92 92),Z1540,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4010⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1760 u100 100) u106 106),(R u127 Z2837 127),Z4137⟩⟩,⟨⟨Z152,(R u21 Z1133 21),Z2031,Z3384⟩,⟨Z502,(R Z1336 u92 92),Z2383,Z3925⟩,⟨Z721,Z1584,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4037⟩,⟨Z930,(R Z1814 u100 100),(R (R (R Z2885 u52 52) u64 64) u184 184),Z930⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1019,(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨Z291,Z1197,(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z3603⟩,⟨Z542,(R u85 Z1478 85),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3954⟩,⟨Z788,Z1642,Z2700,Z4070⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1061 85),(R u101 Z1941 101),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z406,Z1226,Z2214,Z3817⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1514,Z2485,Z3997⟩,⟨Z820,(R u101 (R u65 Z1698 65) 101),Z2776,Z4094⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1104 85),(R u101 Z2000 101),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u42 Z474 42),(R u121 Z1277 121),(R u101 Z2310 101),Z3908⟩,⟨Z651,(R Z1550 u126 126),Z2588,(R Z4020 u20 20)⟩,⟨(R Z904 u20 20),(R u36 Z1771 36),(R u127 Z2841 127),Z4144⟩⟩,⟨⟨Z172,(R u85 Z1156 85),Z2052,Z3491⟩,⟨Z512,(R Z1340 u92 92),(R u15 Z2395 15),Z3932⟩,⟨(R u15 Z730 15),(R u127 Z1597 127),Z2630,Z4043⟩,⟨Z956,(R u36 Z1831 36),Z2907,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1028,(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨(R Z323 u5 5),(R Z1205 u20 20),(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),Z3661⟩,⟨Z554,(R u85 Z1488 85),Z2471,(R Z3981 u20 20)⟩,⟨Z792,(R Z1653 u92 92),(R u37 (R u21 Z2720 21) 37),Z4074⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1066 85),(R u37 Z1960 37),(R u127 Z3247 127)⟩,⟨(R u65 Z441 65),Z1231,(R Z2221 u123 123),Z3854⟩,⟨Z600,(R u62 Z1519 62),(R u57 Z2490 57),Z4001⟩,⟨Z830,(R u42 (R u36 Z1723 36) 42),Z2798,Z4126⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1109 85),(R u36 Z2017 36),Z3321⟩,⟨(R u42 Z479 42),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2325,Z3913⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1556 15),Z2592,(R Z4026 u20 20)⟩,⟨Z922,Z1784,Z2855,Z4154⟩⟩,⟨⟨Z179,(R u85 Z1166 85),(R Z2059 u100 100),Z3500⟩,⟨(R u15 Z518 15),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u127 Z2411 127),Z3936⟩,⟨(R (R u15 Z745 15) u143 143),Z1609,(R Z2642 u123 123),Z4050⟩,⟨Z968,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2911,Z968⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z980,(R u101 Z1890 101),(R u57 Z2927 57)⟩,⟨Z247,(R u85 Z1171 85),(R u57 (R u42 Z2074 42) 57),Z3521⟩,⟨(R u15 Z524 15),(R (R Z1391 u92 92) u123 123),(R u127 Z2425 127),Z3945⟩,⟨(R u15 Z781 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2677,Z4058⟩⟩,⟨⟨(R u1 Z44 1),(R Z1039 u92 92),(R u101 Z1934 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z379 u136 136),Z1217,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3752⟩,⟨Z566,Z1503,Z2477,Z3986⟩,⟨Z797,(R Z1658 u92 92),Z2753,Z4086⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1077 21),(R u101 Z1986 101),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z462,(R u57 Z1245 57),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3898⟩,⟨(R Z612 u92 92),Z1532,Z2547,Z4007⟩,⟨(R u85 (R u65 Z862 65) 85),(R u42 Z1729 42),Z2813,Z4134⟩⟩,⟨⟨Z141,Z1129,(R u36 Z2028 36),Z3351⟩,⟨Z496,Z1333,(R (R Z2380 u106 106) u126 126),(R Z3922 u20 20)⟩,⟨Z718,(R u15 Z1570 15),Z2613,Z4034⟩,⟨Z927,Z1810,(R (R (R Z2880 u52 52) u64 64) u184 184),Z927⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z985,(R u101 Z1895 101),(R u121 Z2932 121)⟩,⟨Z287,Z1191,(R u121 Z2106 121),Z3547⟩,⟨(R u15 Z531 15),(R u21 Z1452 21),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3951⟩,⟨(R u15 Z785 15),Z1636,(R (R Z2697 u100 100) u124 124),Z4065⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1052 21),(R u101 Z1938 101),(R u62 Z3167 62)⟩,⟨Z403,Z1222,Z2205,Z3810⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1511,Z2482,Z3990⟩,⟨Z817,(R u37 (R u1 Z1677 1) 37),(R u62 Z2768 62),Z4091⟩⟩,⟨⟨(R Z113 u131 131),(R u21 Z1083 21),(R u101 Z1996 101),(R u127 Z3299 127)⟩,⟨Z471,(R u121 Z1268 121),(R (R Z2299 u46 46) u173 173),Z3902⟩,⟨(R Z616 u92 92),Z1543,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4017 u20 20)⟩,⟨Z883,(R (R Z1762 u100 100) u106 106),Z2838,Z4141⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1140 21),Z2045,Z3412⟩,⟨(R Z507 u106 106),(R Z1337 u92 92),(R u15 Z2386 15),Z3927⟩,⟨Z723,(R u127 Z1586 127),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4040⟩,⟨Z934,(R u36 Z1819 36),Z2891,Z934⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1021,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨Z293,Z1198,(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),Z3613⟩,⟨Z546,(R u85 Z1481 85),Z2467,Z3955⟩,⟨Z789,Z1646,(R u37 (R u21 Z2710 21) 37),Z4071⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1062 85),Z1957,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z408 1),Z1227,(R Z2217 u123 123),Z3820⟩,⟨Z592,(R u62 Z1515 62),Z2486,Z3998⟩,⟨Z821,(R u101 (R u65 Z1703 65) 101),Z2791,Z4096⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1106 85),Z2009,Z3317⟩,⟨(R u42 Z475 42),Z1288,(R u101 Z2311 101),Z3909⟩,⟨Z654,(R Z1552 u126 126),Z2589,(R Z4021 u20 20)⟩,⟨(R Z906 u20 20),(R u36 Z1773 36),(R u127 Z2849 127),Z4148⟩⟩,⟨⟨Z173,(R u85 Z1157 85),Z2053,Z3495⟩,⟨(R u15 Z513 15),Z1341,(R u15 Z2400 15),Z3933⟩,⟨(R u15 Z731 15),(R Z1600 u79 79),Z2632,Z4044⟩,⟨(R Z957 u20 20),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2908,(R Z957 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1034,(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨Z332,Z1213,Z2170,Z3663⟩,⟨Z558,(R u85 Z1493 85),Z2472,(R Z3982 u20 20)⟩,⟨Z793,(R Z1654 u92 92),(R u101 (R u85 Z2736 85) 101),Z4075⟩⟩,⟨⟨Z87,(R u85 Z1068 85),(R u37 Z1961 37),(R u127 Z3252 127)⟩,⟨(R u65 Z443 65),Z1232,(R Z2222 u123 123),Z3866⟩,⟨Z602,(R u62 Z1520 62),Z2511,Z4002⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1724 36),(R Z2803 u126 126),Z4127⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1110 85),Z2019,Z3322⟩,⟨Z480,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2359,Z3914⟩,⟨Z671,Z1558,Z2593,(R Z4027 u20 20)⟩,⟨Z923,Z1785,Z2859,Z4155⟩⟩,⟨⟨Z181,(R u85 Z1167 85),(R Z2060 u100 100),Z3501⟩,⟨(R u15 Z519 15),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2413,Z3941⟩,⟨Z777,Z1620,(R Z2644 u123 123),Z4052⟩,⟨Z969,(R u37 Z1875 37),(R u57 Z2923 57),Z969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
