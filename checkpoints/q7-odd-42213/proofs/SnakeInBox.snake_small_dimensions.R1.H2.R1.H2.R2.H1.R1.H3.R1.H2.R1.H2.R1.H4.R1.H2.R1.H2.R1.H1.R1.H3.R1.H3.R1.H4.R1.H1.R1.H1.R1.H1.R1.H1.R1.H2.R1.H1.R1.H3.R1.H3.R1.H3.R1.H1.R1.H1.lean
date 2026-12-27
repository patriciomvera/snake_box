import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2743026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (lf 101716705222821) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 43433863536647) (lf 1597603) (lf 43433863536647) (lf 43433863536647)) (lf 91880723694654925561987088) (lf 132506252353741) (lf 8523833403)) (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 12953526425) (lf 139103322218715) (lf 3424537)) (node (lf 106113677861009) (lf 69823350956079) (lf 1612349146650951718) (lf 3178833))) (node (node (node (lf 9463472261) (lf 126453501706256) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 7315497029) (lf 140203773452463)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 14430134419) (lf 139105067180221)) (node (node (lf 10537361555) (lf 131955757547606) (lf 10537361555) (lf 10537361555)) (lf 4228341811) (lf 15101321435) (lf 3424553)) (node (lf 29139809902597) (lf 106115489988768) (lf 132506789404841) (lf 3408225))) (node (node (node (lf 11208302727) (lf 125354526933016) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 5436465167) (lf 132507192107217)) (node (node (lf 29138736029701) (lf 105565196386356) (lf 29138736029701) (lf 29138736029701)) (lf 1466515) (lf 14967038103) (lf 17114808542)) (node (node (lf 88521223348365) (lf 16644866148) (lf 88521223348365) (lf 88521223348365)) (lf 35738221977629) (lf 23623114832) (lf 3506485)) (node (lf 125906229436549) (lf 11953940561512599404548) (lf 1941739) (lf 3424615))) (node (node (node (lf 756688309946753158) (lf 123155772080156) (lf 756688309946753158) (lf 756688309946753158)) (lf 11745419407) (lf 1712209) (lf 679987)) (node (node (lf 12147990677) (lf 123158187999296) (lf 12147990677) (lf 12147990677)) (lf 828761849185206420) (lf 14967087323) (lf 3547567)) (node (node (lf 122056529330318) (lf 17047576702) (lf 122056529330318) (lf 122056529330318)) (lf 106115557138589) (lf 1603336999258325028) (lf 3342661)) (node (lf 127004935774343) (lf 118211393151111) (lf 139104396091621) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 1925325) (lf 69826438291503)) (node (node (lf 113809185431687) (lf 15033720928) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 1080987069898670284) (lf 17114816731)) (node (node (lf 1253401) (lf 16107724912) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 139103053766813) (lf 3195163)) (node (lf 303139) (lf 35738356260913) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 10000375941) (lf 138548129792016) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 14832771277) (lf 9372026984762365821102)) (node (node (lf 1204243) (lf 11274838056) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 1728661) (lf 139104999932092)) (node (node (lf 14698111123) (lf 125359358771296) (lf 14698111123) (lf 14698111123)) (lf 16845873339) (lf 140202699612375) (lf 3162411)) (node (lf 55528894341157) (lf 565315) (lf 136904835899561) (lf 3514795))) (node (node (node (lf 11208417415) (lf 131951596797976) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 12322920481182758518798) (lf 132507057660081)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125460) (lf 1843415) (lf 3187075)) (node (node (lf 8117414157133615939732) (lf 15772467302) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 15101206689) (lf 3309887)) (node (lf 8412526037914533249156) (lf 15369543813) (lf 1941613) (lf 3178861))) (node (node (node (lf 95117487743109) (lf 131951865233436) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 6510223437) (lf 2056371)) (node (node (lf 47830433718291) (lf 15772155968) (lf 47830433718291) (lf 47830433718291)) (lf 12416508055) (lf 9224371956933029675162) (lf 3440913)) (node (node (lf 12953329821) (lf 16913465468) (lf 12953329821) (lf 12953329821)) (lf 139101174472861) (lf 128108474179749) (lf 3457353)) (node (lf 8486285992611741450374) (lf 963883583311200390) (lf 139104396091565) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (lf 385069) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 13892968591) (lf 15436374118) (lf 13892968591) (lf 13892968591)) (lf 132503030849681) (lf 1080987069898653840) (lf 2072701)) (node (node (lf 18790686742) (lf 16913031292) (lf 18790686742) (lf 18790686742)) (lf 136901614280873) (lf 123709890863261) (lf 3178789)) (node (lf 1351843) (lf 175926223028272) (lf 1071984270166999206) (lf 3359067))) (node (node (node (lf 13221798021) (lf 10939990040) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 15906480325) (lf 62129856946225)) (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 14832672917) (lf 69827243663423)) (node (node (lf 51131384569877) (lf 131956428636256) (lf 51131384569877) (lf 51131384569877)) (lf 1548349) (lf 14967038159) (lf 3309867)) (node (lf 99517413531813) (lf 1614019) (lf 1117020816129425576) (lf 3375461))) (node (node (node (lf 84122371432583) (lf 10469269532) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 14027448463) (lf 1085498367919390896)) (node (node (lf 12147925139) (lf 15772057652) (lf 12147925139) (lf 12147925139)) (lf 103915996995749) (lf 2040033) (lf 3260675)) (node (node (lf 14966595739) (lf 139653412798566) (lf 14966595739) (lf 14966595739)) (lf 68723570745373) (lf 106993846205060452603936802) (lf 3440961)) (node (lf 56627600613383) (lf 6912860231) (lf 68727060930637) (lf 3244399))) (node (node (node (lf 112711552868493) (lf 11274616867) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 7584096337) (lf 137454121795762)) (node (node (lf 10268893331) (lf 139650862661696) (lf 10268893331) (lf 10268893331)) (lf 101167016493206) (lf 68725718605853) (lf 3277077)) (node (lf 12953329809) (lf 139100905906333) (lf 1044961022799544484) (lf 3195211)) (node (lf 1333091880732508196) (lf 180325276237892) (lf 130307497500845) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (lf 1417379) (lf 5436448837) (lf 140203907735759)) (node (node (lf 1225023082331250702) (lf 16107462768) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 106114751766673) (lf 1761491) (lf 1711436586065690684)) (node (node (lf 6789122479188201341064) (lf 125358687682646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 16980353181) (lf 3309863)) (node (lf 1351717) (lf 106115557105825) (lf 132506789404901) (lf 3293533))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 8707854109071898083468) (lf 13577312605488510795824)) (node (node (lf 29138736029715) (lf 131952670539816) (lf 29138736029715) (lf 29138736029715)) (lf 1482931) (lf 188022327492630) (lf 210015244632126)) (node (node (lf 88521223397525) (lf 126459138850916) (lf 88521223397525) (lf 88521223397525)) (lf 33539064504349) (lf 1843297) (lf 3375413)) (node (lf 125906229469349) (lf 1613893) (lf 893035) (lf 3506533))) (node (node (node (lf 92918464454789) (lf 105563585773596) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 16040845519) (lf 1007699)) (node (node (lf 10268876933) (lf 139650057355316) (lf 10268876933) (lf 10268876933)) (lf 101716973625493) (lf 136354475983000) (lf 3350935)) (node (node (lf 14966546583) (lf 2031851) (lf 14966546583) (lf 14966546583)) (lf 103916399665309) (lf 55531981545509) (lf 3547567)) (node (lf 96218610196615) (lf 56630687948871) (lf 68726792429613) (lf 3408241))) (node (node (node (lf 774704907479523460) (lf 12885426211) (lf 774704907479523460) (lf 774704907479523460)) (lf 35737416572945) (lf 101553901350691461298487312) (lf 8523849851)) (node (node (lf 14429659287) (lf 15033983072) (lf 14429659287) (lf 14429659287)) (lf 12416622761) (lf 68725718491165) (lf 3277079)) (node (lf 106113677893785) (lf 9298023808194401632412) (lf 61029808136231) (lf 3342667)) (node (lf 162730942472228) (lf 22012362820) (lf 9298226494919463764140) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (lf 128104984289445) (lf 1695949) (lf 69826572574799)) (node (node (lf 1216014783430647814) (lf 14362001443) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 91882494582086001678942224) (lf 123709085556881) (lf 17114833147)) (node (node (lf 14429642887) (lf 1925187) (lf 14429642887) (lf 14429642887)) (lf 16711688377) (lf 123709890977949) (lf 3473689)) (node (lf 123708011454609) (lf 1432179870104240174) (lf 128108608643239) (lf 3293521))) (node (node (node (lf 10000343173) (lf 15771762704) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 7315628109) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 17046986878) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 14698569875) (lf 139104127525053)) (node (node (lf 12550643867) (lf 16644751446) (lf 12550643867) (lf 12550643867)) (lf 4228341787) (lf 140202833862863) (lf 3457321)) (node (lf 55528894308389) (lf 106115221553312) (lf 136904835915945) (lf 3440993))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 7449731143) (lf 132507192107185)) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 14430036119) (lf 17114710238)) (node (node (lf 103914654638229) (lf 138553766936676) (lf 103914654638229) (lf 103914654638229)) (lf 68723839311925) (lf 193520556802128) (lf 3522869)) (node (lf 6641602578041397330052) (lf 15369609413) (lf 1958123) (lf 3457383))) (node (node (node (lf 756688309946753156) (lf 125354795368476) (lf 756688309946753156) (lf 756688309946753156)) (lf 16040452263) (lf 6510223439) (lf 1666398938913718322)) (node (node (lf 12147925125) (lf 125357211287616) (lf 12147925125) (lf 12147925125)) (lf 846776247694688404) (lf 16846135515) (lf 3383707)) (node (node (lf 122056126677134) (lf 16644964464) (lf 122056126677134) (lf 122056126677134)) (lf 139101174472885) (lf 1603340847750348836) (lf 3375433)) (node (lf 11745419399) (lf 127007486173319) (lf 132507057823949) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 1695939) (lf 69826438094895)) (node (node (lf 11745239183) (lf 15301640227) (lf 11745239183) (lf 11745239183)) (lf 132503030849705) (lf 1008921229322190992) (lf 17114816699)) (node (node (lf 153933305790484) (lf 2031683) (lf 153933305790484) (lf 153933305790484)) (lf 106115288703145) (lf 15101305037) (lf 3375389)) (node (lf 319523) (lf 1441187619047702576) (lf 127008828350631) (lf 3473751))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 1810629) (lf 1139548160517701820)) (node (node (lf 14698373275) (lf 126458870415456) (lf 14698373275) (lf 14698373275)) (lf 12550824091) (lf 14967070935) (lf 3195179)) (node (lf 55528894275589) (lf 581699) (lf 136905372803241) (lf 3539297))) (node (node (node (lf 13355901063) (lf 16644243480) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 14027448519) (lf 1085498367919587536)) (node (node (lf 10268876947) (lf 125356405981236) (lf 10268876947) (lf 10268876947)) (lf 1387137825643986964) (lf 2040023) (lf 3195139)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33538661785629) (lf 1013431976714698912) (lf 3350935)) (node (lf 8412526040113556504708) (lf 1026932878448541828) (lf 68727060930661) (lf 3309933))) (node (node (node (lf 112709673787525) (lf 16644276252) (lf 112709673787525) (lf 112709673787525)) (lf 35737416622121) (lf 7583965261) (lf 1859795)) (node (node (lf 47830433718279) (lf 131954281152576) (lf 47830433718279) (lf 47830433718279)) (lf 12013854871) (lf 1810525) (lf 3457297)) (node (node (lf 15100813469) (lf 17047683198) (lf 15100813469) (lf 15100813469)) (lf 103915996946589) (lf 130307497435301) (lf 3490121)) (node (lf 1384489) (lf 1035941177349128326) (lf 132507057627309) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 92368640737296) (lf 1335443) (lf 1335443)) (lf 483373) (lf 1925339) (lf 140203907735783)) (node (node (lf 927837190414786694) (lf 1335403) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766697) (lf 1728595) (lf 68727731888189)) (node (node (lf 18790686740) (lf 17046683715) (lf 18790686740) (lf 18790686740)) (lf 106115288604825) (lf 139103322218653) (lf 3309861)) (node (lf 1368227) (lf 175926223011888) (lf 1044962122311188646) (lf 3490139))) (node (node (node (lf 7231862348606289805445) (lf 92369177608216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 13758931085) (lf 1657386792662171728)) (node (node (lf 7748434236364146507923) (lf 126455112319016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 120960373522580) (lf 210015244730478)) (node (node (lf 10478020865789331144716) (lf 16644833376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 35738222026805) (lf 17114587351) (lf 3326251)) (node (lf 95119098552453) (lf 1630403) (lf 1117024664621465768) (lf 3391845))) (node (node (node (lf 92918464454791) (lf 10940022812) (lf 92918464454791) (lf 92918464454791)) (lf 3154436111) (lf 14966972615) (lf 1085498367650955440)) (node (node (lf 86321931657349) (lf 131953475846196) (lf 86321931657349) (lf 86321931657349)) (lf 103915996995733) (lf 1843353) (lf 3293443)) (node (node (lf 14966595735) (lf 16107044971) (lf 14966595735) (lf 14966595735)) (lf 106115557187765) (lf 15504023779) (lf 3473729)) (node (lf 10846892702916925472774) (lf 6912925767) (lf 68727060930605) (lf 3285391))) (node (node (node (lf 112710479093893) (lf 11275624488) (lf 112710479093893) (lf 112710479093893)) (lf 62125695672361) (lf 6510223377) (lf 16712016057)) (node (node (lf 10268893319) (lf 14362001475) (lf 10268893319) (lf 10268893319)) (lf 12349390998) (lf 68725987057741) (lf 3293461)) (node (lf 15100813457) (lf 7084401006900703232156) (lf 1062975421309026468) (lf 3244363)) (node (lf 1333091880732508196) (lf 180325276237892) (lf 139104127393965) (lf 3391869)))) (node (node (node (node (lf 2483200005) (lf 117657408552976) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 6241787981) (lf 140203907735727)) (node (node (lf 1225023082331250700) (lf 2031651) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 132504104607917) (lf 1794259) (lf 1711436586065559612)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 9150449853405299277976) (lf 139103053652125) (lf 3326247)) (node (lf 29140078370853) (lf 869298094524989600) (lf 136904835916005) (lf 3342685))) (node (node (node (lf 4764917767) (lf 13087473688) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 1695823) (lf 1657386792661942320)) (node (node (lf 29139004465171) (lf 16644374568) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 1540278906820018198) (lf 140204578824415)) (node (node (lf 86322065875085) (lf 15301697636) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860085) (lf 193520556802128) (lf 3391797)) (node (lf 125905424130181) (lf 6778626117) (lf 909419) (lf 3539301))) (node (node (node (lf 92919001325701) (lf 10469531676) (lf 92919001325701) (lf 92919001325701)) (lf 11879702695) (lf 14966972559) (lf 1007667)) (node (node (lf 12147957909) (lf 12885450816) (lf 12147957909) (lf 12147957909)) (lf 103915996881045) (lf 1794139) (lf 3416479)) (node (node (lf 87971266216078) (lf 16912449643) (lf 87971266216078) (lf 87971266216078)) (lf 139100906021045) (lf 59930162274341) (lf 3178821)) (node (lf 127005338443943) (lf 47834057990151) (lf 68726792233005) (lf 3441009))) (node (node (node (lf 918828891648401540) (lf 12886237248) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446953) (lf 132506252353743) (lf 8389615707)) (node (node (lf 1237139) (lf 15301640259) (lf 1237139) (lf 1237139)) (lf 12416622745) (lf 12839366271999406604316) (lf 3293463)) (node (lf 106113677893777) (lf 9298010295745849426076) (lf 1612349146651181126) (lf 3490125)) (node (lf 97318121824421) (lf 647245) (lf 1957999) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160357) (lf 1679555) (lf 69826572574767)) (node (node (lf 9731956871) (lf 14362632278) (lf 9731956871) (lf 9731956871)) (lf 91882494649641645491191824) (lf 132505178579089) (lf 16980599003)) (node (node (lf 1761431) (lf 1597547) (lf 1761431) (lf 1761431)) (lf 12416524441) (lf 16980353243) (lf 3490073)) (node (lf 8265006124671490523280) (lf 1432213954964701230) (lf 131407277777095) (lf 3359063))) (node (node (node (lf 11074084997) (lf 131951059927056) (lf 11074084997) (lf 11074084997)) (lf 1532067) (lf 100344827939109294114897932) (lf 140203773255855)) (node (node (lf 7674638256168252850312) (lf 98967321215016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 1810643) (lf 139105000063196)) (node (node (lf 14698127515) (lf 138552827412566) (lf 14698127515) (lf 14698127515)) (lf 12685107379) (lf 15101321423) (lf 3506473)) (node (lf 55528088969221) (lf 869298094524989600) (lf 136905372803301) (lf 3473761))) (node (node (node (lf 11208351879) (lf 10201423896) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 5302181903) (lf 132507192074417)) (node (node (lf 10182728842672787832836) (lf 13087703092) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 33538661720085) (lf 122609976533143) (lf 140204511707358)) (node (node (lf 103914386137229) (lf 139653278580836) (lf 103914386137229) (lf 103914386137229)) (lf 35738221912093) (lf 15101321425) (lf 3211583)) (node (lf 8412526040113757855906) (lf 13758931077) (lf 1925347) (lf 3506535))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (lf 16040452239) (lf 7583965263) (lf 2056419)) (node (node (lf 6641530511650192507012) (lf 126456722931776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163456660) (lf 14967070875) (lf 3211535)) (node (node (lf 10805813401) (lf 138554572243056) (lf 10805813401) (lf 10805813401)) (lf 106115557073053) (lf 125909316706469) (lf 3408201)) (node (lf 15503581351) (lf 127008023044231) (lf 132507057823917) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 1794255) (lf 110620845065368920025317422)) (node (node (lf 13892722831) (lf 15302156388) (lf 13892722831) (lf 13892722831)) (lf 106114751783057) (lf 1080978823360118928) (lf 16846119099)) (node (node (lf 153933305790484) (lf 2031811) (lf 153933305790484) (lf 153933305790484)) (lf 106115288703129) (lf 16980386013) (lf 3391773)) (node (lf 417827) (lf 175926223028284) (lf 131407143297191) (lf 3490135))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 14027432077) (lf 1974385)) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497287824) (lf 1810581) (lf 139104060407996)) (node (node (lf 981886983818403986) (lf 15033262176) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845856923) (lf 17114587355) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 680003) (lf 1117024664621465828) (lf 3162467))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 14966989007) (lf 1085498367919587504)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136010772) (lf 1761433) (lf 3227907)) (node (node (lf 8117414155484147122316) (lf 16644882534) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570810925) (lf 1859683) (lf 3375425)) (node (lf 1368103) (lf 1630279) (lf 62129722662989) (lf 3342701))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688745) (lf 5436448785) (lf 1859763)) (node (node (lf 1252013892092182534) (lf 16644571200) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12349489318) (lf 68725987057755) (lf 3522833)) (node (node (lf 10805780625) (lf 139654889193596) (lf 10805780625) (lf 10805780625)) (lf 139100905971885) (lf 1062977070778040516) (lf 3539273)) (node (lf 26940786663461) (lf 1035945575395639430) (lf 139104127590605) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 132507192058063)) (node (node (lf 1187857) (lf 1925283) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 6107619411) (lf 68726792364093)) (node (node (lf 10268893321) (lf 17047249022) (lf 10268893321) (lf 10268893321)) (lf 136902151184553) (lf 16980353229) (lf 3211559)) (node (lf 1466531) (lf 106115557171377) (lf 1071984270166769830) (lf 3178845))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 15906611405) (lf 1657386792662171696)) (node (node (lf 1220629) (lf 11275165736) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 1761367) (lf 1720444884832075838)) (node (node (lf 10478164998020038606868) (lf 138553498501216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 35738222026781) (lf 17114587343) (lf 3178801)) (node (lf 125905692598437) (lf 1728707) (lf 1117024664621449384) (lf 3424613))) (node (node (node (lf 92919001325703) (lf 92369446043676) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 16040714439) (lf 1085497268139327664)) (node (node (lf 10537345173) (lf 16644472884) (lf 10537345173) (lf 10537345173)) (lf 103916265447589) (lf 2039961) (lf 3318163)) (node (node (lf 14966595727) (lf 16108052592) (lf 14966595727) (lf 14966595727)) (lf 106115557187741) (lf 8634112179769926238370) (lf 3506497)) (node (lf 10847144907794593103878) (lf 5839052807) (lf 62129722466349) (lf 3342703))) (node (node (node (lf 112711552835717) (lf 12080021539) (lf 112711552835717) (lf 112711552835717)) (lf 35737416605713) (lf 7583965201) (lf 16712007864)) (node (node (lf 1253527) (lf 14362894422) (lf 1253527) (lf 1253527)) (lf 11946737814) (lf 53332555702301) (lf 3211543)) (node (lf 15101075617) (lf 9298023808194401697964) (lf 1062977070777794724) (lf 3260747)) (node (lf 162730472685604) (lf 22012280900) (lf 8855504637150434525356) (lf 3416479)))) (node (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 7315529805) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 2031779) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 1728659) (lf 1711436585126035516)) (node (node (lf 50029725442067) (lf 14362173526) (lf 50029725442067) (lf 50029725442067)) (lf 1531963) (lf 9298167940976811278492) (lf 3375401)) (node (lf 24741763391493) (lf 106115490054320) (lf 128108608659625) (lf 3318163))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 5436465223) (lf 1657386792527724592)) (node (node (lf 15944596496389) (lf 138549740404776) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 188022327394326) (lf 140204511707358)) (node (node (lf 103914386186389) (lf 15772450916) (lf 103914386186389) (lf 103914386186389)) (lf 68723570860061) (lf 193520556802128) (lf 3424565)) (node (lf 125906229502117) (lf 5167947781) (lf 876643) (lf 3359079))) (node (node (node (lf 92919001391241) (lf 13087506460) (lf 92919001391241) (lf 92919001391241)) (lf 11879702671) (lf 16040714383) (lf 811091)) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163571364) (lf 6241869907) (lf 3449251)) (node (node (lf 122056529363094) (lf 16913358972) (lf 122056529363094) (lf 122056529363094)) (lf 139100906021021) (lf 1603340847750594628) (lf 3227973)) (node (lf 11342766215) (lf 56630687883271) (lf 110016382146554406048989228) (lf 3457393))) (node (node (node (lf 918828892453707908) (lf 1597475) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695639569) (lf 123709085573265) (lf 8389615675)) (node (node (lf 14429642899) (lf 15302418532) (lf 14429642899) (lf 14429642899)) (lf 16711622837) (lf 12839492372788972978204) (lf 3375385)) (node (lf 123705863938193) (lf 9298023808193998979228) (lf 1612349146651181094) (lf 3359055)) (node (lf 128104984289447) (lf 647235) (lf 69826572574823) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (lf 128105521225897) (lf 1794253) (lf 69826438291535)) (node (node (lf 96216999387271) (lf 15033172003) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 132506252353681) (lf 16980598971)) (node (node (lf 14429642887) (lf 16107044931) (lf 14429642887) (lf 14429642887)) (lf 16711622825) (lf 14832853149) (lf 3522841)) (node (lf 1335331) (lf 1581121) (lf 131407277777063) (lf 3408215))) (node (node (node (lf 13221568645) (lf 16644177936) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 1728709) (lf 139105000063164)) (node (node (lf 12550627475) (lf 139652339056726) (lf 12550627475) (lf 12550627475)) (lf 12685107355) (lf 17114603743) (lf 3522857)) (node (lf 29140078338053) (lf 1597507) (lf 132506789388457) (lf 3490145))) (node (node (node (lf 13355835527) (lf 15771828248) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 7449731087) (lf 132507057856689)) (node (node (lf 10182836931262867980292) (lf 117659824472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1387141674136125476) (lf 999917328870719638) (lf 3162371)) (node (node (lf 8117288054694580748428) (lf 15435915366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311917) (lf 15101321377) (lf 3277119)) (node (lf 8412490009117514285188) (lf 125907840311429) (lf 2056427) (lf 3539303))) (node (node (node (lf 86321394720901) (lf 15771861020) (lf 86321394720901) (lf 86321394720901)) (lf 1071953480082833550) (lf 62128917192783) (lf 2056403)) (node (node (lf 1237015) (lf 12885778496) (lf 1237015) (lf 1237015)) (lf 12416606375) (lf 16846119067) (lf 3293455)) (node (node (lf 10805813393) (lf 139654083887216) (lf 10805813393) (lf 10805813393)) (lf 139101174472877) (lf 130307766132901) (lf 3424585)) (node (lf 15503515783) (lf 1035945575865442498) (lf 139104396091597) (lf 3473779)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 1925327) (lf 110621361578709332567638062)) (node (node (lf 11745222791) (lf 15435874339) (lf 11745222791) (lf 11745222791)) (lf 132504104607919) (lf 1080987069898670224) (lf 9372081034554964132026)) (node (node (lf 153933305790484) (lf 16912449603) (lf 153933305790484) (lf 153933305790484)) (lf 136902151184565) (lf 15101304989) (lf 3490077)) (node (lf 811043) (lf 1441187619047702576) (lf 1071984270166999238) (lf 3539287))) (node (node (node (lf 11074183301) (lf 10200834072) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 14832738501) (lf 62129856946257)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 8855301943827363070096) (lf 1613973) (lf 2089087)) (node (node (lf 1286173) (lf 15772418144) (lf 1286173) (lf 1286173)) (lf 1126003273486450842) (lf 140202699579599) (lf 3260715)) (node (lf 88255274414894044026257412) (lf 811075) (lf 1080992019110461608) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 139648178307096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 10537312403) (lf 12080472116) (lf 10537312403) (lf 10537312403)) (lf 101716973740181) (lf 16711950551) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810909) (lf 6913040483) (lf 3408193)) (node (lf 56628003282983) (lf 5839118407) (lf 62129722662957) (lf 3211631))) (node (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 62128917192781) (lf 1728691)) (node (node (lf 1252047976952643590) (lf 138551351017536) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 12349489302) (lf 53332555816989) (lf 3178773)) (node (lf 12953329817) (lf 139100905971869) (lf 1062977070778040484) (lf 3162443)) (node (lf 1333091880732508196) (lf 5436399685) (lf 139104127590573) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 105562780467216) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433773) (lf 1679437) (lf 132507192058031)) (node (node (lf 1225005488064806924) (lf 16107044899) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 132503030833321) (lf 5839151123) (lf 1711436586065690716)) (node (node (lf 12416458905) (lf 123159664394326) (lf 12416458905) (lf 12416458905)) (lf 136902151184537) (lf 14832738461) (lf 3227943)) (node (lf 1859747) (lf 106115557171361) (lf 1071983720075411622) (lf 3277149))) (node (node (node (lf 2617368583) (lf 105563317338136) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 15906480269) (lf 13577312605488510795824)) (node (node (lf 15944596496403) (lf 15771959336) (lf 15944596496403) (lf 15944596496403)) (lf 11289668610479358230546) (lf 188022327492678) (lf 210015244730430)) (node (node (lf 10478164998020038557708) (lf 139653010145376) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 68723839311931) (lf 9371954918371161194702) (lf 3227955)) (node (lf 99517145063557) (lf 1859779) (lf 1925227) (lf 3457381))) (node (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 4228243471) (lf 13893165199) (lf 1007715)) (node (node (lf 99516071190661) (lf 138550545711156) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447573) (lf 16711950489) (lf 3326211)) (node (node (lf 10403111055) (lf 2031723) (lf 10403111055) (lf 10403111055)) (lf 139101174472891) (lf 1876069) (lf 3522881)) (node (lf 11745435815) (lf 6912794631) (lf 68726792429645) (lf 3375473))) (node (node (node (lf 112711552966797) (lf 12080930868) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 62128917192721) (lf 2056315)) (node (node (lf 10268893319) (lf 15033172035) (lf 10268893319) (lf 10268893319)) (lf 12953526453) (lf 68725987057693) (lf 3227927)) (node (lf 88521223381137) (lf 9298023808194401697948) (lf 1892455) (lf 3293515)) (node (lf 162730942472230) (lf 22012362822) (lf 9298240007368015970476) (lf 3441021)))) (node (node (node (node (lf 4630814725) (lf 125353990062096) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 6241755205) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 14698602707) (lf 139105067180253)) (node (node (lf 1270046982634954770) (lf 15772336214) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 4228358203) (lf 140202833862875) (lf 3408169)) (node (lf 55528357437477) (lf 106115490054304) (lf 136905372803303) (lf 3375457))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 7449747535) (lf 132507192107241)) (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 1532083) (lf 14967038151) (lf 17114808558)) (node (node (lf 103914386186381) (lf 131956697071716) (lf 103914386186381) (lf 103914386186381)) (lf 35738221977645) (lf 23623114844) (lf 3473717)) (node (lf 125905692565637) (lf 6778560517) (lf 1007723) (lf 3408231))) (node (node (node (lf 756688309476966532) (lf 117658213859356) (lf 756688309476966532) (lf 756688309476966532)) (lf 16040468655) (lf 8781650092566125265038) (lf 811059)) (node (node (lf 10537312389) (lf 117660629778496) (lf 10537312389) (lf 10537312389)) (lf 846777897163571348) (lf 12765696388745191374874) (lf 3514795)) (node (node (lf 122056529363086) (lf 17046683755) (lf 122056529363086) (lf 122056529363086)) (lf 106115557138605) (lf 1603340847750594596) (lf 3293509)) (node (lf 15503532199) (lf 127008023109831) (lf 110016824881924623630434348) (lf 3482023))) (node (node (node (lf 1171471) (lf 1335363) (lf 1171471) (lf 1171471)) (lf 62126769446929) (lf 132505178595473) (lf 8523833435)) (node (node (lf 14429642899) (lf 15435874371) (lf 14429642899) (lf 14429642899)) (lf 12953526441) (lf 15101305051) (lf 3408153)) (node (lf 123708011454621) (lf 69823350956091) (lf 1612345298024710182) (lf 3440975)) (node (lf 128105521160359) (lf 745551) (lf 62129856897103) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12da4b7c3d3096d 0x1464435497187b2 0xcc41a086ab12e7 0x25de3f587a292eb) (w 0x25ee29f89798e02 0x1ada4bec2b905dd 0x196435b497f8cf2 0x1ece3fa87b29303)) (q (w 0x1e1425e49838fb2 0x44437e89858dc6 0x2626219807a930f 0x1e124c5c30d05bd) (w 0x263e3b1898d9002 0x26461e983f5097a 0x1e844c9c7f50fe5 0x14fc4cbc697132b))) (q (q (w 0x266e2eb84f31333 0x1ad24cec66d0b21 0x263437e499f8bfa 0x148420a49a18972) (w 0x198425c49a38a4a 0x269e34186a4934b 0x1f624d4c8010ffd 0x18cc34b89ab9326)) (q (w 0x26be05f82c8935b 0x4b24d8c6610682 0x229a4d9c2c1057e 0x236218cc8ed0632) (w 0x15ea4dac8d7134e 0x1fd438649b78a9e 0x1aa24dcc7a10e1b 0x5d447649bb8d06)))) (q (q (q (w 0x1fd43a749bd9266 0xc5e18b8318937f 0x22ea4e0c7ef0ee1 0xc4e18c83170626) (w 0x1ffc18bc8010f3d 0x1cf24e1c5410633 0x1f7c3c5473d8fd6 0xc5c3c249c58f86)) (q (w 0x1e9a4e3c4b7062f 0x27263aa87a78f52 0x26fc39d49cb8a82 0x20dc18a884a939b) (w 0x1aca4e7c3131066 0x274e25b89d18cb2 0x1e824eac16f02b5 0x1a0c35349d78fea))) (q (q (w 0x276e400874c93b3 0x3b2384c7ef0e11 0x5940ad49dd8dea 0x27860d8822693bf) (w 0x1aaa4f1c293044d 0xe124f2c4eb0b92 0x279e32d82b30d66 0x1ef44f4c8010fad)) (q (w 0x27b62f086ac93d7 0x1a9a36ac6d50df5 0x1b7c38746fb8cd2 0x1c3e3cf85408dbf) (w 0x1004398879d0eed 0xaf416f49ef842a 0x34400b49f181a2 0x111422389d293e7))))) (q (q (q (q (w 0x274e1b186a8888f 0x1cca4fac16f0745 0xbba399c2150db2 0x197c2b049f78582) (w 0x27ee1b786a893f3 0x1bda4fec687044d 0x27241c846f78fd2 0x28063fa873a93ff)) (q (w 0x243644e890d002d 0x280e28d85e70d59 0xb7a502c7a90e81 0x75c1794a0786de) (w 0x38415c8a069413 0x282e4ed87fe940f 0x1ab2506c9cd0725 0x20043de4a0f8b92))) (q (q (w 0x1ada509c7b11423 0x17843254a158cfe 0x286633782f0942f 0x26ea398c7310429) (w 0x27a43ff4a1b8a1a 0xb7a50ec63b13d3 0x149c0b04a1f81c2 0x6541784a2182ea)) (q (w 0x1cf43fb4a238326 0x289e3f587f6944b 0x27ca514ca250d35 0x283416649f381c6) (w 0x1a6a515c1a304f6 0xbf441a4a2d89ee 0x1d341c64a2f8612 0x26fe4df87f29463)))) (q (q (q (w 0x28ce39d87f50e3d 0x28d639087eb0ea1 0x139429b4a378726 0x5840ad84531473) (w 0x28f634686709477 0x28a41634a3f8936 0x29061a784f71453 0x1f3a521c32d02c5)) (q (w 0x270630684011382 0x1fac3c44a458702 0x291e25b88050f13 0x59c41683410725) (w 0x290c3384a4982c2 0x1b8c3c284b70926 0x89c1538a490e9a 0x194c32582690472))) (q (q (w 0x1d9a521c387108e 0x292e3d18a498fd6 0x293e2a08a4d87ee 0x290c4248a5188e2) (w 0xba418381e505ce 0x1af2521c193145e 0xc0c41b4a538d06 0x1b32521ca4314ab)) (q (w 0x295e002872d0fd2 0x17da52cc4710e1d 0x296e2b68571047e 0xb2a52ec36d044d) (w 0x1e1439d84b70cc2 0x1c7438f86e30db6 0x1c8252fc1a303e2 0x298e3ed8a618fd6)))))) (q (q (q (q (q (w 0x2972532c4eb0965 0x1e8c2a04a5d86b6 0x299e1f887670dba 0x14ea534c5c90d31) (w 0x1e9c2a04a6b883e 0x29be196868e94db 0x13cc4cbc9970a75 0x29ce33486c494e3)) (q (w 0x29d636d87f30d35 0x150c53bc9950d35 0x29ee33482ee94f3 0x296a4f0c9e105c1) (w 0x195c2af4a7d8792 0x2a0615c82e094ff 0x112c2298a430ce9 0x132c41e83e908ae))) (q (q (w 0x162402683cd0766 0x83a521c58b0b1a 0x14242744a8380b2 0xcc416f4a85824a) (w 0xd741b88226950f 0x2a2e0d185609513 0x1b5a546c3190d6d 0xaf405946d78db2)) (q (w 0x2a3e15f86708db3 0x1e32548c98d0fe1 0x68c0f8478d8f52 0x2a5615f82269527) (w 0x1cea54bc6790d35 0x11c42a049d793ae 0x2a6e4ca85429533 0x2a7629f89c90719)))) (q (q (q (w 0xe324e3c9c70a7d 0x2a861648a9f939a 0x14fa551c4710a85 0x8e43254a7794ee) (w 0x114c3614aa58ca6 0x1341d984cb07d2 0x2a942fc4aa78b1a 0x1a2c1134aa98c96)) (q (w 0x2ab64df86989557 0x231c557c3430726 0x172418182fd11be 0x2ac6329864b04d2) (w 0x9ec1a18a3703ed 0xbf445688df118e 0x2ac449081df0606 0xfa42258679039a))) (q (q (w 0x163402683b3124e 0x115c0b14a378b12 0x124c338868f065a 0x1e7c3718785096e) (w 0x1504206840f08a6 0xf341d9847107d2 0x26343854ab18d22 0x13dc1a78135096e)) (q (w 0x19c442c8493017e 0x58c08d832d0246 0x112c2298aa5044e 0x230447583e908ae) (w 0x1c2e1e683b311d2 0x48c4128aa5044d 0x9a41c94ab382ce 0x215c43483430ca6))))) (q (q (q (q (w 0x14fc23984f71566 0x2ad63a6879f0a82 0x12dc2498a6f0ce1 0x58c55a86e30f0a) (w 0x1034207844b08a6 0x1a441e683b307d2 0xfa422b85391476 0xb9c17e8ab10e16)) (q (w 0x64c1d981e505d2 0x28dc181858b009a 0x1daa385c5890b1a 0x29be3928a378f52) (w 0x9ec23881f707ee 0x2ad631886989563 0x44c383c6e10e0d 0x290c265870a956f))) (q (q (w 0x5a41d1470b954e 0x2aee07381109573 0x19d255ec4770a81 0xe7a385c5890e16) (w 0x1b340024abf82d2 0x1bfc0894ac18d9e 0x2b1612d839c9587 0x44a563c48b0c95)) (q (w 0x139c0594ac992f6 0x194c21585f89597 0x2ac449f45f98c9a 0x194a566c8b111c6) (w 0x48c0ae4acf88c2 0x2b4e39987d495a3 0x1a5a56ac0e70219 0x2d45434ad78842)))) (q (q (q (w 0x2b66230864e950f 0x64c0f28a9505dd 0x2b7615c82dc95b7 0x1c8256fc4731029) (w 0xae4468472192ee 0x1c9e370872692ef 0xfda570c1db044d 0x48c0a54ae388e2)) (q (w 0x1d0e370874295cb 0x2a0252bca570429 0x292c2a14ae785fa 0x2bae23883f095d3) (w 0x1572576c72d0429 0x1dcc2004aef8cae 0x2bc61a982268ee7 0x2bce1b58359044d))) (q (q (w 0x278257ac9bf0d39 0x27862e386690652 0x1e943eec7df0fb9 0x2be62a1863d15ef) (w 0x2bee2388ae915c5 0x2bf62a18a4b07e1 0x96c1138687151d 0x2bfe0c98653154a)) (q (w 0x14b4580c12509d1 0x1fd437f4b038d12 0x1ecc3b24b058e76 0x1db439381f4960f) (w 0x2c2645388eb15c6 0x1d5c31e86e10fc5 0x2c2e01782de8dc3 0x1da2586c23b05bd))))))) (q (q (q (q (q (q (w 0x2c3e38187698fbe 0xbf456e4b118226 0x2c563a883909627 0x150a588cb1115c5) (w 0x25f258bc11312f2 0x17bc2b74b1985fa 0x2c7632d86b69637 0x1b1e36486c70009)) (q (w 0xe4a364c12102b9 0x2c43384b1f8e9e 0x1c8e3ef87228163 0x39c25e4b218e06) (w 0x2c960738b189647 0x238a555c5c71555 0x2c9e0cc81a30ae2 0x1c02594c1250829))) (q (q (w 0x2cb63a88b2b8fd6 0x1a0c35f4b2f821a 0x2cce18188de9663 0x132c59ac3b307d1) (w 0x2ce655888be966f 0xc9c59dc24306e5 0x129435486a51512 0xdfc5694b3d8ce2)) (q (w 0x1acc35b82590c1a 0x11cc559886895a7 0x1e7c0898541017e 0x2b4c3ff86e30dfa) (w 0x19dc34382270452 0x234c0b08163167a 0x194c4a9889712ce 0x10ec22b844b08a6)))) (q (q (q (w 0x15dc1d983e9081e 0xba417e84b50b16 0x64c0f28b3105ce 0x16342c48675009a) (w 0x2c141654ab39486 0x3040894b3f8226 0x1b7400287011683 0x150436787a30d9a)) (q (w 0x229410a84710e5a 0x89c1148ab110e2 0xe042e386870b76 0x3ac33886b306fe) (w 0x124c32c84971302 0x1ffc25b84bd075a 0xf3452c86e30f0a 0xb9c17e858b039a))) (q (q (w 0x290c2c486750326 0xf3455986cd9672 0x16340f28b31039a 0x194c52888ea8d9f) (w 0xecc36783e90896 0x162402684b5079a 0x68c58446cf8b1a 0x1b3445388c111c6)) (q (w 0x18b415482331636 0xbf42c581cd079a 0x162433a81e51662 0x21a2366c6cf0b1a) (w 0x1ab428c8a5f017e 0x8cc58d8239159a 0x9a415488d3046a 0x199c59e81628e03))))) (q (q (q (q (w 0x734380872d95fe 0x1c060c982e705d2 0xcc4371874d0725 0x129425b86a90f0a) (w 0x22e457f84930cce 0x115c22584530e02 0xf341d983e9081e 0x1c06134804d096a)) (q (w 0x276e1c989db0f09 0xbf4521858b0e01 0x16342c4867503ca 0x1cb2367c6cd0d9e) (w 0xfa422b844b08a6 0x1b3436788e911d6 0xecc17e82e905ce 0x162c2c6804d0326))) (q (q (w 0x12d40f285890cea 0x1cb449043e983be 0x115c22584531562 0x237c4568b35123e) (w 0xbf417482e70996 0xf340f283e903be 0x163402681cd0326 0xc0c2c486750b16)) (q (w 0x53a1f4c5890cea 0x11c4533458b82ce 0x1b3e1e485708d9b 0x442380c6fd0221) (w 0x28d40f7472d965a 0x299e17e867494bf 0xca41bc4ab38b12 0x68c0fa4acd8486)))) (q (q (q (w 0x2c26090814895ff 0x1a6a59cc06d0145 0x1fcc1648b3d8cb6 0xb223f9c6db0e76) (w 0x237a502c705140a 0xc5c2a04b438996 0x1c3437f4b45897a 0x2c3c0884b47826a)) (q (w 0x1b743b38ae2961f 0x11c427b8ae88dbb 0xa740514b4995c6 0x2d362398a4e9697) (w 0x1e1439d89b1096d 0x1bf437f86e30db6 0x1b8e05f81128db7 0x1cee16480b50965))) (q (q (w 0x1e1624e82c10ce1 0x13b45a7c495138d 0x33c09080b296a3 0x2d5652888d296a7) (w 0xc0c45e8ab111dd 0x1b6c0894b57860e 0x21b45acc0bf0db7 0x2a94153816102ce)) (q (w 0x2d5c47789650ca6 0xc1c0f2830305d2 0x1c2c33a88d7124a 0x114c225845707be) (w 0x16342c483cd039a 0xfa655983e91486 0x2d4385cab70f55 0x1341f48b369487)))))) (q (q (q (q (q (w 0x27242a143e989aa 0x2ace4c78ae2954b 0x29404e842d0911 0x2d6e400871c96af) (w 0xb1a5aec1250291 0x172c34b4a9f953e 0xcb4195867096bf 0x174c1a686988657)) (q (w 0x2d86234853a865b 0xdd25b1c3170a75 0x9840494b65864e 0x2da613c839296cf) (w 0xdf2578c35f15e1 0x18d21bbc3770436 0x9b41bec6b313d2 0x13444984b6b8c0a))) (q (q (w 0x2dbe268893496db 0x2a9c5b8c4d1126d 0x115c5944aa787d2 0xecc4d1816102ba) (w 0x2ca62e486349347 0xe4a5b9ca6303ed 0xd241c94b2f965e 0x2dde40087b096eb)) (q (w 0xb2c5bcc65f0abd 0x194c215864c96f7 0x7dc590811296fb 0x2e0632e857a96ff) (w 0xa345784b838976 0xb725c2c3a3073e 0x8e435386690466 0x2e2623a83f6970f)))) (q (q (q (w 0x2925c5c09102bd 0x17f43594b8d8116 0x1ffe5bb87fe971f 0x1aca50eca1d0d65) (w 0x2dde3e087eb100a 0x164a5c8c7eb1009 0x2e562cd8b938aa6 0xe7c12f82350555)) (q (w 0x289c3da4b978746 0x1c9c0f94a278d32 0xae45858b129733 0xd8c4ae8af09617) (w 0xd541b282269737 0x2e7e29386c0973b 0xbba5d0c3b90ae5 0x71c16e4ba381ce))) (q (q (w 0xbc25d2c21b0576 0x24325d3c04b009a 0xb7c56e80ad005e 0x11543144ba98572) (w 0x2eb658383f49757 0x27ba5d7c23d029d 0x15fa5d8c6070c12 0xecc4f94bb38cba)) (q (w 0x18d44f5857a93e7 0x2ede2a98590976b 0x18ea5dcc7eb0fb5 0x2e741cf4bbb8fae) (w 0x15ea5dec3a3051e 0x36c1704bbf8cae 0x1ed63f587b49783 0x1f025e1c7a90f71))))) (q (q (q (q (w 0x19e450e4b919722 0x1f0e3ef87c2943b 0x1a623decb5b0f79 0xf342cb4b5b8b96) (w 0xbb25e3c5fb178b 0xbc25e4c6bf0b0e 0x1eda5e5c1cd01ce 0x36c16f47b78fbe)) (q (w 0x1d9e5dc8766979b 0x11d45dcc3f90c7a 0x2f4612d83a2979f 0xbb25e9c08b04cd) (w 0x14343564bd583ca 0x2f661dc856097af 0x1a9a5edc1230291 0xf4c4904bdd8bc2))) (q (q (w 0x2f86021859297bf 0x1dae3d4876b07ed 0x2f8e34b89ab0c79 0x1afa5f2c0270ae1) (w 0x19b416e4be78cca 0x2fae1dc83f897d3 0xb825f6c47507f1 0x1b5c0024bef8cda)) (q (w 0x2f8e33c8be28daf 0x2bc25f8c2390ae5 0x2f441764bf3851e 0x2fd60f382f097a3) (w 0x5825fbc3d30b01 0x184c0f44bf98116 0x2fee35f82ed0c36 0xb825fec22106f1)))) (q (q (q (w 0x17ec35f4bff8382 0x300e13182ec9803 0x1ae2602c6830d7e 0x1d9c1fb4c079416) (w 0x11d42fe863b1813 0x2c3658682e09817 0x2092606c5fd0c69 0x1d5a607c27b04f2)) (q (w 0xe3e1c787578eb2 0x53a608c25b05e5 0x153c2bf4c138056 0x19dc3554c1587a6) (w 0x8cc1544c178b92 0x203413e88489833 0xae46028a5c9837 0x307e55586be983b))) (q (q (w 0x30864a5827d1041 0x2725e1cbc30e09 0x207a611c041008a 0xe8a612c93f04fa) (w 0x1241764c2782ea 0x1f063f587c09853 0x89a3f5c25f1555 0xdea615c36706ae)) (q (w 0x2cc2616c2170442 0x1afa617cc2b04be 0x154c2c74c318cd2 0x304660883a29867) (w 0x1b0c360861b1555 0xae407a82ee986b 0xe8c5f9839e986f 0x30e6332857297e7)))))))) (q (q (q (q (q (q (q (w 0x2aac3604c3b8d4a 0x30fe1b1839e987b 0x3106015823d038d 0x2d9a4c4c02d1311) (w 0x6446204b67808a 0x1a3e2e3868e9883 0x189a315c5c30c55 0xecc1f346278b86)) (q (w 0xfae1d983ea87cf 0xf2a2aac3b70aa9 0x64c0f443cb8762 0xfb61d983ec83d3) (w 0x17d2314c5c30c51 0x17042fb45f58b82 0x71e0c881c68bef 0x7220e1c1910385))) (q (q (w 0x6440e541c98322 0x7160c881c48397 0x25f2566c6a11599 0xbec61b4c4385ee) (w 0x2eae2e18baa988b 0x17722efc5b90bbd 0x62c0e945dd8b72 0x7560c581d483a7)) (q (w 0xf0215bc18d056d 0x16ec30743c18752 0x18462dd86108c1f 0x1542306c5bb0c19) (w 0x6240d645518b7a 0x6be0c481ae835b 0x2e1a585c2fd1615 0x5ac4d14b8786da)))) (q (q (q (w 0x2e961128ba49347 0x2f3a623c171073d 0x16ec5d84bcf84fa 0x1b4e36980049763) (w 0x12365c6cb0009 0x1ca410a40058da2 0x1ca639582148da3 0xada10ac72f0429)) (q (w 0x1dbc20042b78e6e 0x1cbe3b884008e57 0x100239bc7750801 0x1de4200476f8eee) (w 0x10963bd84248803 0x11223b8c77d0891 0x1e4426f44498efe 0x137e3c984de8eeb))) (q (q (w 0x15423bbc7af0aa1 0x1f9433145518f5a 0x198e3f386628ef3 0x1dd23b8c8010ee1) (w 0x1fd43bc47759002 0x1bae3ef86ea8ef3 0x1092382c7a90e09 0x1ea426f44258f52)) (q (w 0x1bb63ac86ec89bf 0x1caa368c7ed0da1 0x1fb42a8472b8fda 0x1b2e3f786ca8aa3) (w 0x1cba394c7ef0e51 0x1fa438b472f8fde 0x1d663f4875c8e2f 0x1215bc7e9056d))))) (q (q (q (q (w 0x1f4c10a40058fa6 0x1cde3e98736842b 0x1bca373c79d0dcd 0x1e743af46f38f3a) (w 0x1d7e3ce87828ebb 0x1b4a3bdc79d0f31 0x1e743b746d38f3a 0x1c6e3a5871a8edf)) (q (w 0x5a205c40b002d 0xec400b43b5876a 0x1d2e43e80168763 0x5a3bec905002d) (w 0xecc00b43a7874e 0xede1db80168767 0x5a202c405002d 0x22ac00b44118822))) (q (q (w 0x1e0e47e80168eff 0x5a3c8c8dd002d 0x245400b47939222 0x1e7648480168f33) (w 0x5a3d4c8f5002d 0x20ec00b47ad9202 0x1f4e47c80168f5f 0x5a3efc8c5002d)) (q (w 0x217400b47e59032 0x5600a8414802f 0x10523f3c8810829 0x4420a400b8016) (w 0x105644a87e68023 0x1d2a2aac1970aa9 0x224c3be474b830e 0xe9e43f83a68efb)))) (q (q (q (w 0x1dda1dbc197076d 0x63c2a84777831e 0x1dfe439877e8aa3 0x1e423c1c88d0f05) (w 0x22843c9479190f6 0x1e6645187988f27 0x1ea23cec8990f39 0x22443d647a9910a)) (q (w 0x1ebe41887ae8f5b 0x1f7a3e9c8890fa5 0x20443f247df90ee 0x5e42980168fcb) (w 0x2dea3f3cadb05e5 0x68c2b147e98346 0x68c4fc82c68fdb 0xad41598a568fdf))) (q (q (w 0xb3416481a10feb 0x28043d987ee9003 0x4400a890c8fdf 0xec2408c9590016) (w 0x243240cc0f701e2 0xb1a41dc0f701e2 0x1d0c3da885d96f2 0x172c34c87fd0fee)) (q (w 0x77c2c9487d8346 0x1a1c14b83729103 0x178435686a50caa 0x90c35448938b4e) (w 0xb7a455c5f5112b 0x19a43458b0d06f2 0x8bc21089ee918b 0x10862af85610b72)))))) (q (q (q (q (q (w 0x2b0246ec3d31199 0x12e425e849707aa 0x22ae45586a491eb 0x7e447cca630c79) (w 0x8d43f548fd88ee 0x23f613e88fc8fd7 0x240639f87b70abd 0x68c43e82c70cae)) (q (w 0x146435649058b96 0x244661783a29213 0xe8a48aca0d058d 0x28361cf8c2b051a) (w 0x12ca531c5190d51 0x24441cf4adb8772 0x21f432d89049223 0x2416198839290fb))) (q (q (w 0xaec5bdc02f05b9 0x31040a74ba5974a 0x157c32b8696985f 0xfe2624c7b31326) (w 0x2ba41fc4c4b88e2 0x313611f85f495d3 0x1ab4354823913f9 0x73c0e88a5693fb)) (q (w 0x313e34186c094af 0xb7c017823f038d 0x1ab4354866905ba 0xaec5d282de98a3) (w 0xa641468226974b 0x119c23784008533 0x314e33f86b288df 0x44a62ac6690d55)))) (q (q (q (w 0x279431e4c57817a 0x9ec1c949e58a86 0x62c0c481f098b3 0x14ac24f8a8483e3) (w 0x1c1c3f14a858d0a 0x128407e80b298b7 0x12860668121057a 0x22744ac8299104d)) (q (w 0x317e0b8881e98bb 0x1be2630c7ab0a81 0xe437cc0ef000a 0x31960838ba898c7) (w 0x283a633c10505dd 0x150c31e8c6989d6 0x31b617b8adc98d7 0x2042637c4350be9))) (q (q (w 0x313c22c8c718a52 0x6641714c739662 0x1a1c3544c75816a 0x31e6042816098ef) (w 0x14fa002c0050de1 0x10cc03e46f189de 0x2dc05e8c6298f7 0x1c1c089811103ee)) (q (w 0x59c42c4c638e4e 0xc41e54c7d902e 0x12cc334843105c6 0x146407086a90d5a) (w 0x29b43f04c7f8932 0x320e21a86a89903 0x31ce34189d918e6 0x1aa421a85051021))))) (q (q (q (q (w 0x2042642c68313b2 0x31aa643c5310a56 0x21ac63187ab0fc6 0x242c44d847118fe) (w 0x2dc3694c639246 0x153c2fe857a98d7 0x4400a879098ff 0x156c31e4c898016)) (q (w 0x11c41fc81f91917 0x298452487dd1282 0x23b41c987510ea6 0x318e631833106c6) (w 0x258400580110f31 0x323e17b839a991b 0x6240c7855f1115 0x299605a8a649923))) (q (q (w 0x38c486810705dd 0xae417b82df01a2 0x9ec476892306c6 0x172c2ae4c6398c6) (w 0xea41d788fb121e 0x325633c8b5a9927 0x12cc219802d0795 0x1a5a64bc0e1029e)) (q (w 0x19f434d4c998b7e 0xd8424c8c969937 0x4440738c42993b 0x23b455187ab0e0e) (w 0x5ec64e4c9f84f6 0x327c27584f710d6 0x9f413d882711da 0x327663189691246)))) (q (q (q (w 0x243264fc47115f1 0x327a650c0fd0206 0x318c4b489410b96 0x11c45dc4ca3993a) (w 0x126407084b30772 0x328c27584f710d6 0x248c4b485cb193a 0x1ad25dccc631282)) (q (w 0x44a631c24d049e 0xae41714c9d816a 0x329601c81f49947 0x329e39387070222) (w 0x16e439587c90bbd 0x6640fa4ca9845e 0xa1436887349957 0x1e063958780850b))) (q (q (w 0xb7a2efc22f0bbd 0x44a656c2b905ee 0xea41fa4caf803a 0x16f42af4cb18756) (w 0xc8415b8aec9967 0xe741af8c34856f 0x16e464c4cb585ee 0x32de2a787789933)) (q (w 0x32e60c5818903e9 0x326a65dc22d0d39 0x140634cbd866e 0x32fe0cc8ca2800b) (w 0x32b2660c03b0afd 0xe46604cc386c6 0x331600e85609983 0x1dca663c54f0ab9))))))) (q (q (q (q (q (q (w 0xd8c56e4cc988c6 0x2dc27e4ccb85ee 0x1dcc39b8ac10f2e 0x333e08282f4999b) (w 0x334617186690d51 0x1ccc3e64cd386c6 0x1aca2efc5b90bbe 0x1ada66ac5bf0b76)) (q (w 0x157266bc37f0d02 0x184c3614cd98846 0x33762a78cc099b7 0xee466fc4990965) (w 0x338e2e486a499c3 0x1b540774ce58d06 0x15842a781d50e32 0x150421f86b299cf))) (q (q (w 0x32ce2dc8cb299d3 0x33ae2ec822d0d31 0x1a62676c37f0719 0x118c1fb4aef95de) (w 0x33c6055800499df 0x7d2679c0310761 0xe0018caf19ce 0x33aa657c47307f1)) (q (w 0xbd2673c5d914fe 0x59c64b4cf583ca 0x44a64bc49906de 0x31d63838ca718ea) (w 0x325a67bc01b03e9 0x443c14c978a32 0x32ea67cc00b002a 0x6940fc4cbb845e)))) (q (q (q (w 0x44c01c8cf099f7 0x33f60f881f70222 0x44c67fcb2103f1 0xd8c4508b9a9a03) (w 0x340e32b8ce89737 0x44c0fc80b5197d 0x126407084b2997f 0x30be6178ca29a0b)) (q (w 0x33f2679c19119e5 0x1c9c65f4d0799f6 0x23a46444cbf8e0e 0x34263e8860c9913) (w 0x94457686f701dd 0x7c43ab8391197a 0x1c9c0fb80391932 0x1c1c08881130156))) (q (q (w 0x326634086b483e3 0x28a685c61914a5 0x117a686c08d08fe 0x23423f861507be) (w 0x73417a4d0f8a62 0xe82689c0e71a23 0x34560b48c350536 0x1f2e3b787cb0bb9)) (q (w 0x44268bc7d50c19 0x297268cc53f12f2 0xcdc6764d1b8c36 0x9ac138873099db) (w 0x185c0f285909a3b 0x32d414d8c349a3f 0x2c00887a8996b 0xe72690c91f002a))))) (q (q (q (q (w 0x6640014d2385ee 0x31d4651826b000a 0x1ecc39382c3197e 0x44408980ab0eca) (w 0x209a001c76d0e0e 0xc1fc847302ce 0x242c44d81eb185e 0xee415c88ed1282)) (q (w 0x13dc43580e11a0a 0xfe2001c92309d6 0x2fe2525c5411496 0x209c299810502ce) (w 0x29846834c2f84f2 0x341e1c987511656 0x21ac4768c2f12d5 0x33b2617c92309ee))) (q (q (w 0x26a435b4d258eae 0xdfc6768d278e9a 0x19e4525846313de 0x9246838271185e) (w 0xee4001833115e6 0x13cc276886b1a0a 0x227416184eb09ee 0x242c4ac89571136)) (q (w 0xe47689231282 0xe4c67d834919f9 0xe163a38384985f 0x193c2c18abb05e9) (w 0x1b142948811090a 0x126433885550c26 0x17242eb89ef0876 0x29dc34e86770cf6)))) (q (q (q (w 0x25ac15c890b12b2 0x209c13487ab0e0e 0x264c65e826b04f2 0x255c4a0853f0f42) (w 0x31a2c1c2711136 0x44c05580ef0002 0x1b542c183490222 0x226c1618d1d0de6)) (q (w 0x2ee44b1892312ae 0x264c65e87ab0e0e 0x1c9c617853f0f42 0x14fc3d587570e0e) (w 0x31e4a0890b0586 0x3be1c88a3503ed 0x26a40f8838912fd 0x1e843cf83471326))) (q (q (w 0x19e429f8a770f56 0xe4768003018e 0x31e3ab8905197d 0x150a0f8c499098d) (w 0xd143984583949a 0xe441c9837f0702 0x2cc468d8c728de7 0x24164b48959113a)) (q (w 0xcd4526cd270719 0xdfc34084fd185f 0x31ce39589ef0f2a 0xbd465fc1cd03e9) (w 0x325c4354cfd8e4e 0x31cc683c4ef192f 0x337a639c41b08c6 0x1eac1dc8707193a)))))) (q (q (q (q (q (w 0x31cc64ec5411496 0x25a448589571136 0x9c413c882709d6 0x258c482896b04d6) (w 0xe46664c7391da 0x4440898cfb03ee 0x1bcc3a88b2b14c2 0x1cac3b7879509fa)) (q (w 0x242c4ab889b1a0e 0x118c413894112d2 0x1eac2a0841b08e6 0x24144b58c73018e) (w 0x27ba379c8ed12c6 0x15fc4a6490599ae 0x29741fa81e50ab2 0x7346538c750076))) (q (q (w 0x226c44e82f50df2 0x39c15c890b12b2 0x1c1c08881130156 0x1c1c0898a11017a) (w 0x292413c8827192e 0x1eac3cf87a3018e 0x2ee449186f30a7e 0x2504001896911da)) (q (w 0x2cac3a8838c8007 0x15665968112818f 0x2042379cc070721 0x1aaa603c51b0a12) (w 0x16c45be4c738d0e 0x2ea4578839903ca 0x14bc5fd88110d76 0x2fcc17681070a52)))) (q (q (q (w 0xae417b8c43196a 0xfe21ccc959113a 0x307a35dc7030ed2 0x258a5bec29b051e) (w 0x248c4b581eb0732 0xfd21ccc0031772 0x3846564ba9877e 0x13dc4358bb986c2)) (q (w 0xbc40cc8cbe97f7 0x44405a80e705ca 0xcc438387270226 0x2fec29f8a770f56) (w 0xc33c82b905ee 0x1ef40fa43998732 0x31d628a881097f7 0x7d40e68c6505e1))) (q (q (w 0x66408987030e46 0xbdc6618ccb016a 0xe644b483630572 0xe82001c0031246) (w 0x1aca1ccc2a502e2 0x98c1134c658bf6 0x199434385930b1e 0x325e35686a90bd2)) (q (w 0x11fc28e8167013d 0x1a9a653c40d011a 0x132c0014cbf8d0e 0x2f0e5e18112999b) (w 0xbf456e8b0b038d 0x341e30b859499af 0xfd268dcb2103e9 0x32ac5734d298772))))) (q (q (q (q (w 0x19e453b4cab8e46 0x34b60088cf29a57 0xe32697c00b0795 0x546464aad955a) (w 0x346c0884c8d92c2 0x34ce4e4853e9a63 0x7dc69acb210221 0x25f40e680e71a6f)) (q (w 0x18f269cc2b905da 0x13ac29f4d3b8b96 0x34fe0b88b849a7b 0x89a6a0c4f70a7d) (w 0xb726a1c29b051e 0x15026a2c1950322 0x35260898d4792f2 0x352e07080e3002d))) (q (q (w 0x1e726a6c2910145 0x353e4aa80150022 0xe4a6a8c67b0d2d 0x26fc1c94af595ea) (w 0x352e0688d4a9aa7 0x155258acb2b1629 0x2dec16f45558b8a 0x320e64189d896f7)) (q (w 0x1aca6aac7070f8d 0x1aca18cc53f0632 0xa4460f4d578cf2 0x18645544c1f853a) (w 0x3566037814e9553 0x356e2f38515134d 0x32aa69cc27b1a71 0x4443d4870301c6)))) (q (q (q (w 0x39c08080fb039a 0xae417e82ef05da 0x28a001c003199a 0x1afa655c2910116) (w 0x307466b4ccd8c36 0x2bcc16f4cd785fa 0x73468d4d5d81c2 0x66468dc2ed0222)) (q (w 0x287e1988a1e9abf 0x2c4a6b0c0850139 0x307466b86a7047e 0x1d4266bc2fd0d06) (w 0x307c3294d638f82 0x12c625882e2983f 0x35961dd85d70ab9 0xfc26b3c4310795))) (q (q (w 0x15ea6b4c3ab0752 0x10f42bd4d6b8c1e 0x35be2a08d6d887e 0x28a6b8c7cf0c1d) (w 0xe4a6b9c0a50042 0x2a9c2c84d7584ea 0x1a62553c6af0b1e 0x131459a4d778686)) (q (w 0x2662229c04b08a6 0x11cc2a044c589ee 0x15ae2b584b29af3 0x28c052802100f9) (w 0x35ee07382f28043 0x19e44d64d7d839a 0x19e41be4d7f8bfa 0x1784352437d8bfa))))))))) (q (q (q (q (q (q (q (q (w 0xd5c6a183a29b03 0x1f743194d83873e 0x361e3ee863a9b0b 0x2df26c4c44b1669) (w 0xf4c6054d8b8c26 0x2f860208be09817 0x12e26c6c3d3149d 0xc5c25c4d8f8cb2)) (q (w 0x190c4ec43178a7e 0x2cc430d8c2b073a 0x364e32c8a769b23 0x36562ff83d10af5) (w 0x18ec57bcaf70a85 0x2a6e54d869c9b2f 0x36661708b0d038d 0x1aaa6cdc5ef0d55))) (q (q (w 0x126c2594d9d8472 0x2ece5d9896e9b3f 0x16426d0c59f0ce9 0x15ba1f4c58f07d2) (w 0x263425c4da38aa6 0x369e2d286749b4b 0x34e06980570231 0x36a62cd85530ad9)) (q (w 0x79c5ca4dab8b92 0xae46148b189b5b 0x1a0c60e86a89b5f 0x172423086509b63) (w 0x36d61e984bc9b67 0x1884618cc3105d9 0x1240f44db783ca 0x36ee0e682f29b73)))) (q (q (q (w 0x36f61aa82991571 0x36fe1b485191375 0xbb405680490efd 0x2a3429f4dc185de) (w 0x166c2a983e8951b 0x37162cd86749b87 0x1b5a323c6470739 0x100447a80e901d6)) (q (w 0x8e41ce4dc78ee6 0xf3c22387709b93 0x111e4d4898d0c06 0x12f43b8c9c50af5) (w 0x36162e48d849b97 0x18ca6e6c9c50afd 0x27a62fe8b8f13d2 0xe6a6decdbd188d))) (q (q (w 0x2e0a6e7c1710532 0xfda5c1c98d1422 0x60c5064dd18ec6 0x374e2a7855e941b) (w 0x37560a98159028d 0x174455189950d39 0x32ec1c94dd789e6 0x154c3384cbb868e)) (q (w 0x376e1a1887c9bb3 0x370a6eec4d111ed 0x186c3614ddf8bf6 0x1b0c13281609bc3) (w 0x3796243854a9bc7 0x1af26f3c09102c1 0x148c3614de98c26 0x70a6f6c6191bd7))))) (q (q (q (q (w 0xda43564def847e 0x37ce30f85969be3 0x12ca6fac3690d51 0x14946f34df78792) (w 0x37e629386c29bcf 0x18646fdc5350d85 0x37fe28c86aa9bfb 0x2dea700c6831999)) (q (w 0x1d0c3dd4e03861e 0x381e18782de9c0b 0x242a704c71f03f1 0x1edc2b04e0b89aa) (w 0x17ec2bd4e0d8e7e 0x384608184c69c1f 0x70a709c5e10add 0x2c1c6494e158be2))) (q (q (w 0x324e1d483ab07e2 0x25ba70bc2d50add 0x58270cc7c50f1a 0xf84263407f80fe) (w 0x386e2e48dfe87c3 0x152a70ec50f0a95 0x178465f4e1f8a4e 0x388612285f6997f)) (q (w 0x388e226844f0d85 0x18ea712c6670d49 0x17da713c27f08ea 0x29243a84e298486) (w 0x38b613d863a9c57 0x35a2717c343058d 0xeb4238896f131e 0x38c6508857e9ad3)))) (q (q (q (w 0x29a719c9c30d71 0x19d271ac48500de 0x7ac2d84e37861e 0x15c46f7856c9c73) (w 0x83271dc66b1bdf 0x1d5c1c94e3d83be 0x39063418d809c7f 0xbc2721c50d134d)) (q (w 0xac41644e4583be 0x37266e489d89c8f 0x752685c5231a15 0x8f40e14e498e2e) (w 0xbe40dc8a809c97 0x17ec53982f49c9b 0x29ce2bf857b039a 0x2aa2727c3430719))) (q (q (w 0x51a554c40308f6 0x394e2888e5180de 0x278a72ac25f0c51 0xa2c32649e3850e) (w 0x395e3568a890c2e 0x8ec72cc0310385 0x19942b78e5b8ada 0x39762f089ed0d4a)) (q (w 0x15ec2bf825503a5 0x39862a988809cbf 0xae417e80e105c1 0x89c5448c729cc7) (w 0x4400a87ae98e7 0x1b62732c8470016 0x21a2733c49d01a2 0x353a734c0bf0a32)))))) (q (q (q (q (q (w 0xb226a7c9550016 0xd3c51647f58fea 0xd3434d4a2d8cf2 0x39b62f885729cd7) (w 0x189a730c59d1cc1 0x2f42737c26508ba 0x172c2af4e718cd2 0x6240c68e2e9ce7)) (q (w 0x30544e284bc9c5f 0x39c4be4e7587a6 0xd2453b4e778222 0x77c1764e7989ee) (w 0x39f6071874a9cf7 0x36ba063c0c70219 0x2b473e8daf85fa 0x39c69a8cb89cfb))) (q (q (w 0xbf415c82ec9cff 0x27842aa80b09d03 0x1240eb81df0e96 0x21c472681b71d02) (w 0x2b9c16f81871cfe 0x2c6415c82fd1cfa 0x61e26588828163 0x15fa3a5c4d5105d)) (q (w 0x220e0c7818b07a6 0x2c644d80b10e95 0x8360db80230419 0x2eda3a5cbd90965) (w 0x17242af49e183ca 0x27464e884b8976f 0xb82726c50d0d49 0x184c5984e7d8cde)))) (q (q (q (w 0x3a0665c88709cff 0x2e3a741c5ab0ce9 0x11c431d4e858cf2 0x3a2627b85429d0f) (w 0x341a745c4730a85 0x115459a4d0783b6 0x135444d4e8d8b22 0x21441988abe9d1f)) (q (w 0x62416582c7017e 0x63405888751402 0x2c471788749d23 0x38bc74888789c5f) (w 0x3a344404e919402 0x3a3c748882e9d27 0x3a3c181889a9d1f 0x21e65008e2f10f2))) (q (q (w 0x32e2717c3030ce9 0xc1c43888790e3e 0x36844474e8f9136 0x3a3c43c87bf1106) (w 0x2a644434e8f9136 0x3a3c44b87a109a2 0x2a9a43cc8791136 0xafc1764e8f8c26)) (q (w 0x3a563a182c69d23 0x3244507c331141d 0x10dc12285f49d2f 0x3a6e28c88509d33) (w 0xb1a74ec4ab1b51 0x13ac44b8e5d1d2e 0x1e9c2a0853f08e2 0x1c7c3928a010f66))))) (q (q (q (q (w 0x63433a83071d02 0x227c05888750312 0x221e268888710f2 0x37fc44bc6670965) (w 0x17241dc88510a32 0x158405a80bf0662 0x1ecc16582c71922 0x30543e387bf0e86)) (q (w 0x16a42d1888b111e 0x63c0c4818d0316 0x21e444f80b110ea 0x3a6c356418b910e) (w 0xb1c2e480bf0662 0x166c445855f0596 0x1ecc5088883111e 0x32e438f871d1402))) (q (q (w 0x6240c6818b10e2 0x227c0588875031e 0x1354417888710f2 0x62630d8c2a8163) (w 0x12da0c5c41b09f9 0x636674843d0cb2 0x2742058c0b11135 0x3a3a0c7c4bd178e)) (q (w 0x2c40c3482f8b3e 0x61e0c083a48163 0x193432a844f0c55 0x21c62f486ac90a3) (w 0x21d62f384810ca9 0x226a43cc5fb15b1 0x382c41c40b18162 0x1dde1d787769073)))) (q (q (q (w 0x38821d7c3af0aa1 0x5f47294551886e 0x221e2d08d069107 0x320a445c6831189) (w 0x103c554488f8d06 0x227e17b8bf29137 0x339a462c2fd1b61 0x100c6534aa98456)) (q (w 0x2f1e2d08e5695b3 0x186030800700c5 0x18e1568217055d 0xab62488403091d) (w 0x111a157c5a51cb9 0x153c545444788ca 0x2c405e8c6a891f 0x3344333856a8923))) (q (q (w 0xdbc28c86a90d5a 0x54696456b81c2 0x12cc0188d6698d7 0x27ec66886ad0cce) (w 0x27ee28c80e106de 0x1ab4641ce99029d 0x329e0d582ca9923 0x19d265cc1d103e9)) (q (w 0xa7432a4cd1860e 0x10c43564ce78bd2 0x2c9659289869a0f 0x23945a18d2d87a6) (w 0x12b416f4d678b3e 0x359c41b4db198a2 0x17ec5674d6789aa 0x359e6b38a66959f))))))) (q (q (q (q (q (q (w 0xf4c24b80e90975 0x157c1348db29c17 0x1da43db81f907ee 0x16ac6684db38e46) (w 0x383670682ca9c43 0x394e23885cb1535 0x153c72bc3d30af5 0x33e649e8cf89cbb)) (q (w 0x1ab2740c6830ce1 0x12e2747c5e906da 0x31243d04e9781d2 0x12ea74dc5cb1546) (w 0x17342ae4e9f87a6 0x39d2750c65d0776 0x14b44084ea381ce 0x14742594ea58a6a))) (q (q (w 0x3aa626a89589d4f 0x2502753c3cb1d4d 0x18843624eab9ca6 0x3abe53f8b5a9d5b) (w 0x99a758c4d51265 0x543f24eb38bf6 0x3ad641180110016 0x3ade24085110a95)) (q (w 0x3ae612582550c75 0x2e3a75dc7b30fd1 0xe3c3fe4ebd9386 0x120c23e800a871f) (w 0x3b0633584b29d7f 0x3b0e2a0841b0a7d 0x2ec2569c0b115a5 0x2c44004bb18162)))) (q (q (q (w 0x295e0588a569003 0x1b1a210c0b10841 0x2c436546c78162 0x1b5e05886d68d97) (w 0x1b4a560c0b11581 0x2c439846d38162 0x1cce05887328e63 0x1b42576c0b115d9)) (q (w 0x2c439446d18162 0x85605882148e53 0x1be247ac0b111e9 0x2c448246f98162) (w 0x27be05889ee920b 0x347215bc0b1056d 0x2c41424d1d8162 0x160588004850b))) (q (q (w 0x177a678c0b119e1 0x2c46e345df8162 0x2c605887f49b8f 0x22b23fac46313dd) (w 0x13344914ec58996 0x135441e4ec79096 0x3b1e7638ec98996 0x1e5a765c4d51091)) (q (w 0x62e0c587978e6e 0x1cc2766c9cd058d 0xf5c2bf4ecf8da6 0x183456087d09da3) (w 0x25bc25b844307aa 0x77c2ce85908fa3 0x68c4564ed38aa6 0x18ac3274ed59232))))) (q (q (q (q (w 0x6b436987129daf 0x2bb438b81d2835b 0x2c00887d283a7 0x1002389c92f002a) (w 0x5440a74ed98dae 0x10bc6834151829a 0x341e0d182ca885f 0x1a920c4c1891661)) (q (w 0x90c0a74edb8cd2 0x64c5704245848a 0x2eb65d6855c95c3 0x1e56395879509f5) (w 0xb1c164801b0359 0x277636589dc835b 0x3b7610b822106e5 0x2b721c2c2150709))) (q (q (w 0x93c3064edf85f2 0xbbc0eb8a949dc3 0x2ffa54ac30705e6 0x12ca771c0d705f6) (w 0x19b41974ee581c6 0x7345e24ee78cca 0x17042e386a6978b 0xfdc5e281f69dd3)) (q (w 0x3bae2e285c3178b 0x7e2776c0431669 0x12a43384eef8346 0x1644026858e9de3) (w 0x3842779c5c50b86 0x3ba44ae4e1187ca 0x170c1528ac69deb 0x2b1e2e0840f0812)))) (q (q (q (w 0x34824cfc679133d 0x16a46684ef78996 0x16942688ac69df3 0x2e860cc8ba0958f) (w 0x2872563cac712b1 0x27ba77dc26908e2 0x17f477d4efd8ba6 0x3bee49e8ac712aa)) (q (w 0x3bec77fc4d1125d 0x197c72b4efb92b2 0x171c2e08e4c9e03 0x3a1c2388af69c9b) (w 0x103c204871315ef 0x17f472684eb0826 0x25742e385c10d4a 0x2b1c4aa82691df6))) (q (q (w 0x1afc4b04ac7927a 0x170c2e38ac71df7 0x3c0e0f482ec958f 0x3c162e385c30d7d) (w 0x36e61768db905dd 0x102420784131ded 0xbca783c9591def 0xae47814f09820a)) (q (w 0x2e6c7744f039b5e 0x211a5cdc22312ba 0x88c7814f0b89aa 0x432781c9590aee) (w 0x219c3a080bf0e0a 0x3ba41988369058e 0x1cfc39181f89e1b 0xe7c0b488669e1f)))))) (q (q (q (q (q (w 0x3c3c1638331069e 0x13547328f0d12ba 0x104c207840901ce 0x2e643e34f0d8346) (w 0x22dc5638269182a 0x3c3417981cd1e0e 0x9a44ac8db90562 0x23440d185770446)) (q (w 0x2b1e56388b71e06 0x2b1e563830312b1 0x247a5ccc50d125d 0x9a44ac84cb1816) (w 0x104c207829f1d6a 0x255478289610812 0x3baa563cac70542 0x1f8c3ed87271492))) (q (q (w 0x25dc1764eb58c7a 0x7dc0fc81cd0346 0xe7c0c1892e92ef 0x2d6c31e833108e2) (w 0x264c13486790b96 0x3bae39387e30e3e 0x68c43380bf0599 0x3ba4468833106d2)) (q (w 0x2804775895d1736 0x258413489770e3e 0x25542e385c30d7e 0x1024209859b19f2) (w 0x88c10e82ab081e 0x25242d188b70b3e 0xb1a5cdc673158e 0x133c4974eeb9466)))) (q (q (q (w 0x163c77983e9166a 0x171420785c31736 0x2c8a563cac71292 0x165c591c2f5079a) (w 0x399456389589737 0x3aa4209840f0812 0x15bc72c856c8813 0x17142e0821d0827)) (q (w 0x3aa60fd856e958f 0x15ca781c4970ef1 0x121c3254f078792 0x17042e183e9125e) (w 0x2b1c49e4f0d8b8a 0xa9c78689589e1f 0x88c204821d0552 0xae417d8bc09e1b))) (q (q (w 0xcc41a18ef49783 0x3c342cf89589deb 0x1024111821d0552 0x3c462d189589e1b) (w 0x170c78883e912b1 0x3c464978f0d0b8a 0x3bcc2c784cf1669 0x103c2e189590b46)) (q (w 0x103e7888f0d0b8a 0x12da267cad505e9 0x272454c4ef3892a 0x1cca788c3931e1b) (w 0x276a789c333067e 0x39c46884bd1dea 0x9a417682f30572 0x25ba4edc40911d2))))) (q (q (q (q (w 0x3c564c689a91302 0x247c1e9830713b5 0x256420789490996 0x52c01481489e2f) (w 0xacc15a8a569e33 0x29b653687249e37 0x24f40d18f1d83f2 0x9a417e88d1158e)) (q (w 0x1184243892f116e 0xa9c2e085c30c96 0x88c204821d0552 0x3bdc1e989da854f) (w 0x3c5c153840f1292 0xf4c5d942a792b2 0xeec3038dc693b7 0x158472e8495077e))) (q (q (w 0x1e2c3d98a11096e 0x7e46d9871f0e3a 0xbf442388d10346 0x240c2db85c30612) (w 0x22dc782896104d2 0xf4c2d2893d0a9e 0x88c204821d0552 0x8762078949054e)) (q (w 0x1c1c07a8111108d 0xbcc07384bd0f1e 0x874207894907a6 0x81c784421d9dee) (w 0x2572111c2a7043a 0x18d449785cb1c9a 0x395c50887d71d0e 0x16a449e854f04d2)))) (q (q (q (w 0x8742d589550bfa 0x25247828961054e 0x88c48f421d881e 0x276a10ec959043a) (w 0x3aa2111c98d1422 0x8742e285c103fa 0xa9e39987d483fb 0x2b9a154c60113dd)) (q (w 0x17142e382b91de2 0x7ee10e895903f6 0xe4a497cd631829 0x132c4ac49db858a) (w 0x3bd44978392958f 0x734207894904d2 0x234420488e9043a 0x247c0fe893d03f6))) (q (q (w 0x88c38e41fb958e 0x7341348ef703ee 0x2564207821d1292 0xe4a0fdc1fb116e) (w 0x9ec39187531dea 0x170c0fd864d12aa 0x255413d81f90b82 0x17042e181fb0c9a)) (q (w 0x234418188e90346 0x3c3c18388b714ce 0x7f633a8a67060e 0x195c10eca111cad) (w 0x11c42a08ebd0f3e 0x263474f44098bfa 0x11c41e98b44881f 0x2b1e1e98a50925f)))))))) (q (q (q (q (q (q (q (w 0x36325d9c6d30e31 0x13b45d84d6388c2 0x393605f8f0a9b67 0x3aa63a087050225) (w 0x129433882b10592 0x219c72685c50b8e 0x234419884d5108e 0x1a94774836906c6)) (q (w 0xb32252c5c70b82 0x171c77d48478332 0x2ee44334e4d8b86 0x393433c899709ee) (w 0x11c4252895d0b96 0x3ba60fe859f12aa 0x208c1d2817b10cd 0x21f447e8331069e))) (q (q (w 0x7ec77488d10346 0x25542e585a3116e 0x12944ae81fd0b3e 0x25546b186509047) (w 0x219e0fd85c10b86 0x219c2e5847113d1 0x257477b8e4d0cf2 0x208e4118949094a)) (q (w 0x1f046e981ed0af9 0x208c77f41ed8f66 0x1dae3b587c49047 0x17f46ab86dd1009) (w 0x166c4a483d31c9a 0x208c49e85a512aa 0x3bdc252895d03fa 0x197472b44a59dfe)))) (q (q (q (w 0x1e243e086dd92de 0x2e62411cd57100a 0x39743e287a71546 0x258477b85fd09d6) (w 0x17042e386a51e0a 0x16a449e85a31292 0x171e0fe85ab12aa 0x247c4b784951b8d)) (q (w 0x18cc1df85ff0996 0x26343ee8d650aba 0x1e843cf87a50f66 0x240c2db84710a82) (w 0x25742e589490a9e 0x25542d4893d0b8e 0x3bfc0fe85a30b56 0x2c1c1f845b79e16))) (q (q (w 0x16dc45b455d8aba 0x19442308a4e8b6f 0xf4c0fd85c10b86 0x25542cf8949123e) (w 0x7ee2658eff03fa 0x3ad22e3cd330725 0x7ac2ab85af0b96 0x6640fc48678c5a)) (q (w 0xee43d585730e4e 0x17142e08a4b0a82 0x2cc44ae8867127a 0x11c413d81fd0b86) (w 0x129447485b703f6 0x318439389768b87 0x3a1a433c47104f6 0xee42fe83f90ece))))) (q (q (q (q (w 0x24f42cd85731292 0x29b40fc819910ce 0x17142e085c312c2 0x23a42db827b03fa) (w 0x7ee0fd8471094a 0x12962e785cd13dd 0x3bfa2dbc5590725 0x291c5c741fb83f6)) (q (w 0x19743e08e568b83 0x17f45c785c1100a 0x19cc0fd45c187a6 0x68c16341fb83fa) (w 0x170e51a81f883fb 0x1e9c55145c58726 0x219e3858aa28b9f 0xfaa45bc9cb0725))) (q (q (w 0x68c73948d1808e 0xbc0e148e98a9e 0x247e05c8ed89207 0x1aca49ec2b3058d) (w 0x7467849498c0e 0x25765548ece92ab 0x1f224b0c3d31de5 0x295c2bf47c98da2)) (q (w 0x25de3698d1c8aff 0x67e0cf827103f1 0x2d4a3c0c78108f1 0x2aa624e82c101f6) (w 0x29ae2348a6b07f1 0x11a41dd8cd90a85 0x2e661bf8c9896a7 0x2b0264cc1cd05d9)))) (q (q (q (w 0x3ac36b4cd9892e 0xcec34c4d3381d2 0x35964f78d638cfa 0x1cc2726c60515d9) (w 0x2562739c38106fe 0x7342c041fb83f6 0x195c2be495985e6 0x1b1c37780c49d6b)) (q (w 0x94412c857c9d9f 0x3bc627585429dd3 0x313a779c0eb021d 0xf7425d4ef58a4e) (w 0x355a77bcd330dae 0x379277dc4b70886 0x184c6fc4de58a4e 0x3c162ec86989dff))) (q (q (w 0x7d40fc824b03a9 0x3c2e01e81f49e13 0x1a62787c36318a1 0x8440ea4f178cfa) (w 0x3c7e31989528423 0x56a790c2690741 0x9fc31e4f238246 0x34541b28c349e4b)) (q (w 0xcfc0d482cc9a2b 0x3ca60cf8e729e4f 0xbca782c3471e09 0x39245764f2b8602) (w 0x3cb618082ee9c93 0x7e2797c1e70b25 0x1440274f318036 0x1c547844f33810a)))))) (q (q (q (q (q (w 0x66c19f82cc9e6b 0x3ce633f84009e6f 0x1ae279dc22f03f1 0x2140274f3d8c0a) (w 0x1a0418f86b69e7f 0x7dc12a86369e83 0x9b4576463784da 0xcec49e4f4384e6)) (q (w 0x11e63af8478927b 0xf4c200871b03a9 0x1a8c2b9475f879e 0x3d1612b80828d47) (w 0x27b419888471875 0x117436248478bc2 0x329425d4f4782c2 0xac7254ca59e16))) (q (q (w 0x6540c982ec9c97 0x66c1a582cc9e17 0x3d2e30986be9e93 0x15b27a6c3d507e9) (w 0x18845294f4f8cca 0x3d4e2cc856c9ea3 0x3d4a7aac5ef0385 0x7ec1134f538aa6)) (q (w 0x29f60fd8a7c844f 0x17e23f3c1fb0fcd 0x7ec54445f983f6 0x2bce0fd8af29513) (w 0x2bc252dc1fb14b5 0x7ec5ce4af183f6 0x268e0fd89a2973b 0x30aa44fc1fb113d)))) (q (q (q (w 0x7ec52e4c2b83f6 0x30760fd8c1c94bb 0x2a5c2c1fb1709 0x7ec4fe400b83f6) (w 0xa660fd829893fb 0x52008c1fb0021 0x7ec64b401583f6 0x34be0fd8d2e992f)) (q (w 0x36426aec1fb1ab9 0x7ec69f4d9183f6 0x350e0fd8d429a7f 0x231266bc1fb19ad) (w 0x7ec5f948c583f6 0x360e0fd8d8297e7 0x2ef2488c1fb1221 0x7ec6e74bbd83f6))) (q (q (w 0x36f60fd8dbc9b9f 0x278a506c1fb1419 0x7ec5e349e383f6 0x31ce0fd8c72978f) (w 0x31aa75fc1fb1d7d 0x7ec54a4c6b83f6 0x2b860fd8ae0952b 0x27720c4c1fb0311)) (q (w 0x36e20fdc8390156 0x2c3ef4f5797a2 0x3d6e08082f29eb3 0x2f4a7aec27b0c79) (w 0x3d7e0f282910c2e 0x2c00a80110f59 0x23ac0b488689ec3 0x5c40b4880e9ec7))))) (q (q (q (q (w 0x5d44304c7d98fa 0x447ac4f6582d2 0x17942b74f59802a 0x1b027b3c5a7036a) (w 0x3da607a82ef0cd2 0x3dae00580150efd 0xd5c7b6c9e30745 0x330472f4f6f873e)) (q (w 0x3dc61a1869c9cbf 0x1cc27b9c65b058d 0x1a6a7bac333067e 0x186c52e4f779ee6) (w 0x1de615887789ef3 0x15827bdc3d50975 0x378c61e4f7d8a9e 0x5940b6880e987b))) (q (q (w 0x3dfe3ea86109bc7 0x3db22b1c5cb0ac5 0x2727b6c39f06aa 0xa5c1134f818116) (w 0x48c1134f838516 0x2a240a7814900da 0x3b7e0dc8ede9f0b 0x3e1e29685351911)) (q (w 0x2c00a8011002d 0x3e2e11d86ac9f13 0x1c4a7c6c669173d 0xb1a7c7c52d0a6a) (w 0x3daa7c8c33f0352 0x180431d4f6b8022 0x391615c8e449f27 0x3e565448bdb044d)))) (q (q (q (w 0x278e1ab89e3184d 0x1f4a7cbc5c91759 0x1ad27ccc0fb0202 0x2eac76946b58c0a) (w 0x19042ca4ed39cc2 0x3e7623d854a9f37 0xe2a7cfcad1044d 0x181431a438b98c6)) (q (w 0x3e8e33682f49f43 0x3d3a7d2c369073d 0x36042d38f4f8bc2 0xfc620d83f09f4f) (w 0x2e727d4cd430741 0x3ec4864fab850e 0x3a342c94fad8202 0x16427d7c5a31d1b))) (q (q (w 0x746254fb19756 0x3ed641d897c9f67 0x23327dbce6f02bd 0x377e5c786b31bbe) (w 0x16427dcc1b51635 0x120c4084fbb8c2e 0x14944084fbd88fa 0x3f062928f9c9f7f)) (q (w 0x37427e1c61d0ca1 0x2efa7e2c447079e 0x169c2b74fc78bfa 0x17bc1134fc98bc2) (w 0x15bc21885f69f97 0x3f3e3ab87e29f9b 0x3e824e2c9c51cb9 0x174477e4fd198c6))))))) (q (q (q (q (q (q (w 0x3f4e00381ca9dfb 0x3f563ed8a4917d9 0x18d27ebc1251021 0x4427ecc63d087e) (w 0x18943624b15962a 0x1aec08846258a6a 0x3f6e3b483f68d77 0x148e28f85231021)) (q (w 0x3e821c5c3810715 0x77c1794fa184de 0x31fe1e98c7e9fbb 0x1b127efcd330801) (w 0x3b627f0c1611cde 0x77c7d74fe387aa 0x150c4e483929fcb 0x3fa6582810c9fcf))) (q (q (w 0xeca4e2c9c512dd 0x2e0c6e84feb974e 0x17727f6c5fd07a6 0x2d8c4b747c98f92) (w 0xee46d54b6388e2 0x195c3b84dab8c66 0x17f42e083d312de 0x3fbe13f85b68ee3)) (q (w 0xbc22acc5590719 0x4940a34ff181e2 0x3db60bf8f6c9fe7 0x20427dcc6651f71) (w 0x89a7fac6ab0bda 0x3f5c0ae4ff78116 0x3fe613b83929faf 0x2cc27fdcb350b2d)))) (q (q (q (w 0x19947e44ffd8c42 0x3eec1134fff9b02 0x400617a866d057e 0x1a1423d848118d5) (w 0x36047ff88931f4e 0x3e9e23983f69127 0x325a7eec3071fb9 0x1aa2443c8871512)) (q (w 0x32043194c979512 0x6447e488989fff 0x400e63283e89f93 0x278e0ba89e3073d) (w 0x40164958dc51251 0x24e2803c0471669 0x26ea804c59f0b4a 0x19145be500b86d2))) (q (q (w 0x1afc22c8c4e8c8b 0x1f747434b7d8d06 0x40363858abc9d0f 0x3e964348f631f49) (w 0x223440f8dbd10c5 0xf340e68b94a01f 0x7e438b8f42a023 0xcc416650139e12)) (q (w 0xe8c1ab8298a02b 0x43a80bc171073e 0x2b146dc4cff99fe 0x98c179501985da) (w 0x3d267a48800a037 0x1fa280ecd910b5d 0x189a507c2cd141e 0xac4176501f84c6))))) (q (q (q (q (w 0x408e11d81c2a043 0x2042812c08f044d 0x99451d502789c2 0x40ae0b7839ea053) (w 0x3d562b68f550ae1 0x7ca816c6210b21 0xe6c1798269039a 0x5bc07a8c10a05f)) (q (w 0x40ce12f89e0a063 0x30aa7d8cfb10b25 0x40a42c950359ffa 0xafc173899d044e) (w 0x40de2f38f6aa053 0x40b281cccbf1a85 0x170a816c22715c2 0x1424354503b84f2))) (q (q (w 0x184c30a8c8ca07b 0x17a62f48226991b 0x19943438d1f0d5a 0xa445c6503f8d52) (w 0x40040808b34971b 0x5ac0f28fc10b2a 0x1dc40850419512 0x410e0a4814f024a)) (q (w 0x2c741655045980e 0x98c12d8652a08f 0x2a22824c22705ea 0x1edc6e9504b9c02) (w 0x2c765058b1ca09b 0x2cc430c90270d81 0x1a0c4ec86a90bce 0x413e7528c4ea04f)))) (q (q (q (w 0x195231fc63f1661 0x4146209856f0466 0x414e20982330add 0x15fe15a82b30afd) (w 0x89a82ac1cd15fd 0x415e33286871a3e 0x2a241b886172081 0x368e2cc8da2a083)) (q (w 0x400e33286772005 0xcc42e48901058d 0x41663138b309203 0x40a63f3866d2051) (w 0x1ffe66a87ff1965 0x416e38f87871949 0x313a7e5c6871f95 0x146c3524f8f9f1e))) (q (q (w 0x14b47b5505d8bda 0x41863b78e72a0bf 0x418e35286650825 0x232a832c03b03f5) (w 0x22aa833c5fb1b86 0x3f2c35650698856 0x41627e5ca890d52 0x41a4352505996fa)) (q (w 0x41ae2388d48a0d3 0x2cd2836c5c91eb9 0x41be2c8858f03ce 0x3e2c58d50718c52) (w 0x3afc6b94b1b8bde 0x41ce4c18f5c9f17 0x119422386031775 0x41d61dc8f549777)))))) (q (q (q (q (q (w 0x312a83bc26f1ee9 0x41ee798907994de 0x278283ec5131f95 0x17fc15449e18c42) (w 0x41fe07a8fe08553 0x31ca840c19b058d 0x2c74550508399ea 0x2c763ee8f5c9543)) (q (w 0x3fea842c0511219 0x421e048808f04ca 0x3b8a63dc02d18f5 0xbe47224ee38572) (w 0x2e2e29a8b8a9c8b 0x3f226f2c1731bc9 0x8bc2ef4fc9832e 0x177e41c89dc845f))) (q (q (w 0x3dba4eec17f1779 0x3bd47c74f6f85fe 0x3bf62dc8efc9f1f 0xaa2252c5b90949) (w 0x98484342a98b76 0x3f162328fc4a10f 0x2b4a3afc3d50ebd 0x16844434ad399aa)) (q (w 0x15ae2b589fa910f 0x36e23afc3ab0ebd 0x27ee15c82fd180a 0x163a602c1cd0445) (w 0x1a1c2f450898896 0x2a242f4c6a90d5a 0x23346d088d2a117 0x4136826873ea11b)))) (q (q (q (w 0x3efa847c66905e9 0x39cc1c84fbf8a42 0x2fe65fc8f9ea123 0x22748138f791661) (w 0xa9e15386109ef3 0x411a308c12502b9 0x6841654f9f9402 0x1d3c4d48f9ea08f)) (q (w 0xc046c14f9f8e9a 0x42563368bd0a127 0x1c7a550caa10719 0x34740f750978fde) (w 0x2e961ad8ba483df 0x3ed283cd07903f1 0x2a9a7dac2fb1dc6 0x42662a9859b0c3e))) (q (q (w 0x1bca84dc47d0a95 0x3efc2a546f38c0a 0x320c639509d82d6 0x22745448c07208a) (w 0x9dc137873298e7 0x411633682ee9907 0x396e2a98e5b1b45 0x164a84fc12b09d1)) (q (w 0x12e41e680e71f46 0x2f1a7d1c98d096e 0x18b47e485e10a26 0x2f1e08087988a27) (w 0x31de52e8c77044d 0x4400a800b076d 0x428633286a89f93 0x8ba851c519207d))))) (q (q (q (q (w 0xb343f48a6b0666 0x28043d987690f56 0x1bfc381870704d6 0x1fa60d181131a02) (w 0x429645f894511b2 0x7941668fa30e71 0x146481f908b0662 0x3e8c37e84cea14f)) (q (w 0x422c68f81e50cda 0x33a452250a98a32 0x3b0c66a89810d66 0x2b4a522c7ab1016) (w 0xb341c9865b0456 0x13ac81f83310592 0x1eac25b853f079e 0x28044c689a90eaa))) (q (q (w 0x1bfc37e87050e0e 0x42ae31685770226 0x7dc378826b1209 0x1c8c3d581cd033e) (w 0x1c0c38389a91f46 0x44c23184690dfa 0x232c46188571a92 0x42a485588a5119e)) (q (w 0xeb432c8a44a153 0x42a424a8ab7148b 0x18b473f90a50aee 0x196c56950a58d22) (w 0x9c450089a90596 0x118c68086ff0dfa 0x42a66a481a30226 0x3922855c4d112d5)))) (q (q (q (w 0xb2c57f8ca50566 0x9c4500898d0e46 0x1bfc37e870304d6 0x24b40d181131a02) (w 0x4052856c8af1252 0x1bfc81f81a31402 0x44c28688bb1282 0x15dc856901589a2)) (q (w 0x42be26888c8a15b 0x42b685690b191aa 0x2cfa859c29117a5 0x24a44648b3f8346) (w 0x405446a50b5915e 0x42b433090b509a2 0x1ecc5075015a14a 0x2b0c507c1a31402))) (q (q (w 0x1fa4499850d214b 0x167c46a88bb1282 0x40563168691202a 0x21dc26887e91111) (w 0x405444e8873111a 0x415280ac62d0d22 0x1ce439f8fa30e46 0x429c4168341059a)) (q (w 0x2912853c1a31062 0x198424a82cb0e86 0x68c3168577214e 0x134473f883f109e) (w 0x20d441988410b3e 0x43280ad0151096 0x429e07389a19342 0xb2a7cfcf9f0721)))))))))) (q (q (q (q (q (q (w 0x42b615a80e91fd2 0x340285bcce915a5 0x68c85490b984f6 0x39cc3798730a153) (w 0x125c07489a08de7 0xccc19f86f29343 0xb340d580b0a177 0x314c4f750bd9e4e)) (q (w 0x41de83b90baa17f 0x3aea85dc0eb0971 0x68c6804ebb9402 0x1fa449f50c184f6) (w 0x4316348906b2187 0x41dc863ce730719 0x432e83588b8a193 0x17ec6c350c5a18a))) (q (q (w 0x44c0e685950e06 0x2c442388b7f079a 0x431446988a504f6 0x3bd44994d87a02a) (w 0x433e5b68962a19b 0x2504868c4d11251 0x434c86090cea1a7 0x435626888aea183)) (q (w 0x430485850d79176 0x361e80a8d8721ae 0x4314860d06b11a5 0x68c85c8b6ca18b) (w 0x3e3c544888ea1b3 0x436e44488611ffa 0x43142da90d921a1 0x431485890c521ae)))) (q (q (q (w 0x279a6c3d0151b0e 0x26a463082cb0c5e 0x1c743938a011d76 0x1d1c0fc81a30e3e) (w 0xcfc7cf8381042a 0x9ec0d18a2b0666 0x8544dd884e842b 0xcc41a0882d0a32)) (q (w 0x20fa10ac8451456 0x2104424821509a2 0x361c42588351066 0x3a741574215a02a) (w 0x118c83049e78bc2 0x314c6a486b91d86 0x1c1c3d586fd1352 0x9ac4f746b98226))) (q (q (w 0x89c27785b7063a 0x1aa458d88690662 0x3b0c23184eb1f96 0x1a0c4f08d490a7e) (w 0x1eac79b86b912ce 0x44c37f87071402 0x154c48389531132 0x28ae6e185fb0b36)) (q (w 0x9ec588901116fd 0x28ae4f38a2b1b0f 0x15c4694c3cd1a51 0x7340cc8769172a) (w 0x44c5bf8d010e06 0x433c13d859b0aa6 0x28ae10a8a2b13ce 0x25ac35c88791a91))))) (q (q (q (q (w 0x16642f08e7f20a6 0x1ae648589570aa6 0x1ae443cd06b12c5 0x44c37f8a011e6e) (w 0x178472d89ec8d73 0x39c47a4e9d8b32 0xccc12882f315da 0x26343aa83930722)) (q (w 0x1c140e6819b0342 0x44c5bf8d010dfa 0x3e7e13d890b12ae 0x12cc7ca866f17a9) (w 0x1f9c7d683c901be 0x3e7c4b14f95913a 0x1ae4499850d1d3a 0x8541c38a2b0636))) (q (q (w 0x141428a8f6a8d73 0x435c4f390ca9457 0x1ae610a86b91176 0x279c4648d8711a5) (w 0x1ae446a88a509a2 0x320431d46b9842a 0x11c47cfc5fb1b0f 0x2124808cdc304f6)) (q (w 0x20cc26889e7107e 0x85610a86b91096 0x34f235cc6850f09 0x1bfc3838a0f0f56) (w 0x34f671788e30226 0x34f669e8e2f1181 0x29ac159824b045d 0x1da43d582cb15fe)))) (q (q (q (w 0x1c1c5008ebb0e46 0x44c68086ff0e06 0x41ac348893f0346 0x85469e859f2182) (w 0x134418188e09a7b 0x134447050158cea 0x1c8c6529012a0c3 0xacc37e8703131a)) (q (w 0x68c85a81130cc2 0x2db42688929125a 0x34f480a859f215e 0x432652c2150aee) (w 0x42c62a08d3d92f2 0x134445c906b115d 0x430645383031b42 0x166c80a906b11d5))) (q (q (w 0x32942cd89e71c5e 0x29ea652c2152182 0xcc44d286a701ce 0x263416682cb0b92) (w 0x1e843cf87431d76 0x40560d185410f56 0x75404186e70e31 0x7cc01b8253088a)) (q (w 0x203460d809915c6 0x21242388831202e 0x7ce28c8df0806f 0x26ea129c17b0745) (w 0x40544204445a06a 0x212441f84710b36 0xc0c6d084d10cea 0x329441a8833106e)))))) (q (q (q (q (q (w 0x12d426c4c1b842a 0x306c6f8c539194b 0x43068528940a02b 0x143445d88d51d3a) (w 0x431650789409d3b 0x27f61d0828d13f9 0x17ec4e880eb1001 0x9240f28bd30336)) (q (w 0xcc46158395059a 0x1bfc5008a0d13fa 0x432e37e89a9131a 0xee40cc85c91875) (w 0x11d45f68d010c7a 0x26f486550cf84fa 0x11144b5890b12ae 0x227447689330a1a))) (q (q (w 0x1f743b490cf104e 0x143437f90c50e06 0x3a744b181131266 0x405449988bb11aa) (w 0x85610a8c1b1096 0x22563418895134d 0x12da0c6c18d0a81 0xbd21d6c3ab075a)) (q (w 0x298c4164c1b8562 0x3a760f2822694c7 0x2df428285151cc9 0x19c06f814ea02b) (w 0x433e0468160a197 0x113405250d78a4a 0x15ca86cc08d02c2 0xb2286ec5ed0786)))) (q (q (q (w 0x23b443583411836 0x33462d18cd09837 0x146407381df1836 0x306c4bd810c9837) (w 0x39c8474c1b89d6 0x63a870c1df21bf 0x43437e898d1352 0x1a0c8708cd112d6)) (q (w 0x63e0ef90a10d52 0x168c7f2804b1101 0x438633682ec9fcb 0x438e1838fdd1fca) (w 0xe12872c1df096a 0x306c0c750e784de 0x141463a418f842a 0x198485382f49837))) (q (q (w 0x77c63ac2c90562 0x63e10a818f0662 0x1c1426c8ad51fb9 0x85425a818f0e82) (w 0x63c8718932831f 0x63e10a81df096a 0xbcc07384712161 0x2324710830711a6)) (q (w 0x8540ef818f11aa 0x26a42fd89d0831f 0xf343cf8595131a 0x2b560738b450a82) (w 0x3fe686490771ff1 0x11c452250778da6 0x1eac25c8541092a 0x429e37e8707131a))))) (q (q (q (w 0x16444408cf51755 0x77c35490a10cd2 0xcc47548c74a163 0x39c286908f0d52) (w 0x432666888d503be 0x3dee85e89b11ef5 0xe044a08a01131a 0x224c43586ff0dfa)) (q (w 0xcc4820810d018e 0x242c4ab84b5207e 0x2354476850d113a 0x334477a896b2192) (w 0x1bfc5008c749127 0x42c463ac331021a 0x410677a850d03be 0x4282749c1df1d25))) (q (q (w 0x41040808e9318ea 0x23540ef84b51126 0x224e8648cd10a1a 0x3242749d08f0d51) (w 0x4106286816b01be 0x410443583411ef5 0x1f747d08e931f5a 0x1bf43818a01131a)) (q (w 0x25ac48589570dfe 0x17244a089631dea 0x31d4086850d0d5a 0x432444985a10b3a) (w 0x334446a88ed03be 0x1127 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,515044718053547161499015979150),(27,29964084445842149269004437917381340069786850459672),(48,92369178460297),(49,1080969475564830864),(63,122056529330191),(88,51177427936563469212387987540404125700),(99,2398355985746165415956),(105,55616491367525793297211525),(119,292768063861104678),(168,8228238752157111845004),(195,7121289990348714746001),(196,9408979020801700765858),(197,2515281262251981717995589676318748),(198,115465403821325875768123471),(199,5132021625728952721820697871196180),(207,1333121019401314345),(214,51177306242105847302383458256748167174),(215,10773348927599370608644),(225,810742502202318980),(226,1026919682631073957),(227,1026915284316102788),(228,1026919682362613892),(229,1026919682631049348),(233,32038674249289998237229062),(234,1324114368627269638),(244,1035923583082487942),(246,8539926918379562255679575762018345),(247,1000345016164241254168213635108),(248,122060220711062),(249,139104060186781),(253,108099036849946628),(254,11363649245956354228265),(262,70124486754712069675851909),(264,1324114368560160774),(266,76473081297127651217694740),(270,1860047126156558423),(273,227056064061478),(275,102266259734690),(279,37480832969660160073408558),(290,8744747577974843482260),(297,869295894964707473),(322,277330607695589446404865884176),(332,869296994543485073),(339,311994441502579288907440308268),(340,279808000370424893023302664236),(342,131956429430928),(343,76473745654667421699965096),(347,32038858743756181790359570),(393,101715093749800),(395,436899747228958742),(396,572024230268117084),(405,124258908332187),(406,14020088513050473570349),(443,1135012671898681500),(446,4686036006805302992944),(450,4649056922773817245740),(453,115464222261428487545389103),(455,1715907196317302832),(460,132504104698001),(467,80273342496835),(470,22951944259),(471,213861857525859),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(480,1459221259950268420),(485,125358017388676),(496,8191322758109539254407),(499,126458200178887),(500,9187550532977523703905),(501,126457663250566),(502,126458200121478),(504,1477231810236170308),(512,15053020595190753755202),(514,923326993851793540),(516,572019281996030039),(517,932334193106534532),(519,1860043276791988246),(520,986377388634980484),(521,71335183677961894102401192),(522,119860593524899),(528,59152694578462176571797440854736879652),(530,129661279064764051601522700),(535,139101979844796),(546,9408979015305954599074),(547,1860056472676393039),(548,15495760461860801396750),(553,14966907031),(567,123314603042287727034376258),(572,122407871739043814562168848),(583,13134545706772720951337),(584,14942159953224739758086),(592,118209647976595),(594,279807395833728110513388732462),(600,8154348193072454975652),(610,563017030879158301),(615,1261105763338887188),(623,15827855904980976943130),(649,76473450461726246408888477),(657,1148554259522642124),(680,138554573168781),(682,15436906723),(684,292768064666279956),(686,3984951637365066612804),(689,13134644792563807584292),(693,16980025501),(703,487301963791058876397327453678848872620036),(705,53332488618054),(709,8117414155483744444556),(731,292766964349345812),(736,572024230469492823),(737,176474837819428),(738,292766964349476900),(739,436899745752383536),(743,235852828254300),(750,13429734148748914294828),(751,108099036648620036),(756,9335137989766126354594),(762,1080994217999302828),(763,1135039063399170220),(764,76171219038349435975631020),(774,13503521126143398363182),(775,13503584177088541343790),(776,999919524538196118),(786,140204511453359),(787,1080995317645164718),(788,1144046262788145326),(789,1144045712428351662),(795,111232096386003657017385001),(799,1148557009375568105),(802,9408924973208125710498),(803,8892398124745748873400),(817,1909593318791725106),(839,1144052860663316666),(849,76473007717346079250292900),(858,14093884496544566591535),(860,139103389311123),(861,43985028718614),(867,1751936540138848260),(868,999887088743792787),(869,1769950938648330244),(870,62128917102660),(871,1044961022799282309),(872,1751958533056086060),(873,1823994134176776196),(874,3318039),(875,1842008532686258180),(876,7748447747163028619411),(877,26296719413551618670665748),(878,1612476690469806167),(879,3514653),(880,1445717610041311280),(881,153935184896025),(883,3318031),(885,3481873),(886,3547409),(888,193520556793885),(889,1000293939306801604551669841964),(891,3252503),(892,3173137230899041058820),(893,139104060145843),(896,27649056790),(898,3514649),(899,3547417),(900,3219739),(901,23689633812),(902,3416349),(903,27649646672),(905,1008926177124515936),(907,3252519),(909,3350823),(912,2892073),(913,3481897),(915,3547433),(916,1769972931565568044),(917,14352044320389790793794),(918,21542150166),(919,14499618272979467206722),(920,1819512527466643500),(921,1842030525603495980),(923,14794766178158820032578),(925,93095405623582556569378866),(926,3449141),(929,3547445),(933,107602515458931721138618404),(939,3547457),(940,3252549),(942,3318085),(943,32039855025575894637199399),(947,3023177),(948,3481929),(949,24092737606),(951,14942340130748496445506),(952,572019281995948114),(953,14610298737421724516418),(954,15237560094622271291418),(955,222108194734179),(956,1878099459092267090),(957,3318109),(958,80273342496875),(959,756685010740740136),(960,2271892347914856037619194541916176),(961,1026900988382969956),(962,16779067539),(964,3449175),(966,3514711),(968,864771401797632064),(969,1134987379439861884),(970,262472305979671133941301526556),(971,12876304794493026664514),(972,1143994578694602878),(974,1080944183911415920),(979,3514721),(980,963850593599782998),(982,1035908187637710950),(983,684627416702812184),(985,3416421),(986,3449189),(987,3481957),(990,2941225),(992,3449191),(993,3481959),(996,277331515939669825596911108140),(997,2271899778577775274351287710793772),(1000,6936861416568572807277778818973700),(1001,1008886589873487968),(1006,3481969),(1007,810728206269186100),(1010,657604719426961424),(1011,127005942448278),(1012,2515296119950562964133838466523156),(1013,9408970012502665863330),(1014,13134568224770857803817),(1015,15385039458423552778281),(1017,15385147558008749203476),(1018,2150175605558518084890695901233196),(1023,69826169839652),(1024,51177427936563469212387987541813526534),(1032,136354073264332),(1036,887298197302730884),(1041,572025879535607895),(1047,1148554810352263394),(1052,548888),(1053,136349710737540),(1059,762647537650246963435265237012),(1064,76775681939149551442460846),(1070,107605761626495690752827428),(1075,508960090381033492),(1080,1139543211641372845),(1082,9335137996365679403184),(1084,1117024655492980756),(1086,4612194980714644938793),(1088,1044962122311188649),(1089,8301958157414907936913),(1091,626470506182420863341561135261),(1093,77078282130749907755303060),(1095,140204712763580),(1097,5132021626031184176733701013708820),(1098,140204712886445),(1099,138003474841748),(1101,77078319244940828349309135),(1103,1085473625216401568),(1109,9335178533160573698252),(1115,436893148682616880),(1122,9408979025201559150754),(1128,126457663250575),(1134,1035926876180766772),(1140,107599010140683813456879657),(1146,14648255073431129866244),(1148,1337631218984419376),(1150,4169450602747180384273),(1152,71635828136344082803212324),(1153,810742502202318997),(1154,63473212927219888730776961222961381420),(1156,139104060145821),(1158,136349240836228),(1160,9408978994412817498272),(1162,2398346974700297912356),(1167,17614096554156082120614521895129235460),(1175,508963389251969046),(1182,1387177408666705956),(1188,1720444884832018511),(1194,20856405592772658254225414),(1196,13208697501578230030406),(1198,4237626170582651432904893260144566382616428548),(1200,188023401308247),(1207,188023401275474),(1208,1540287703248683087),(1209,139104865722396),(1210,76473782579684604398510133),(1211,2150098845719447346883892655210500),(1212,2892057),(1213,18858385500),(1214,12349513878),(1215,210015244755006),(1216,210015244410942),(1217,3023205),(1218,227054990180374),(1219,47833453633558),(1220,108313439240333),(1221,7121289988699581522068),(1222,3383639),(1223,2810185),(1224,56630687858710),(1225,3416445),(1226,3121505),(1227,4612235516962065317968),(1228,563017030879158364),(1229,563017030409396301),(1230,1071984270166614182),(1231,14093884498193834369086),(1232,47830433693715),(1233,1013422079700344982),(1234,188022327238678),(1235,140204713017564),(1236,3383679),(1237,3121521),(1238,37783433377478385121067088),(1239,11363464594523139842073),(1240,11363568183911840456729),(1241,119858781192347),(1242,8707854093673433104436),(1243,1612349146651205702),(1244,2892061),(1245,140204712886460),(1246,136350247157824),(1247,3121473),(1248,2271904730338006202848682145497134),(1249,25703489616),(1250,495452590638293074),(1251,436899747228958790),(1252,2892097),(1253,21542740048),(1254,2629941),(1255,101709120864280),(1256,14094852773213029195798),(1257,1139548159443738805),(1258,869279400746729614),(1259,2892085),(1260,140204713017532),(1261,11806208970290171781141),(1262,8892344059559383679133),(1263,707149814161391758),(1264,1148545463832322223),(1265,9335065917328412975266),(1266,7464798320405253933127126395519024),(1267,76473745654668521815572648),(1268,4686022496006420881488),(1269,3023207),(1270,1139543212245614780),(1271,262470492037476332793191841836),(1272,103366442524819),(1273,896315842521899142),(1274,106115221553305),(1275,12349259923),(1276,1603336997244919844),(1277,9408979025202230239400),(1278,76472675527315820551340177),(1279,194068164886576),(1280,3416373),(1281,1139543210634739869),(1282,1265544484197122068),(1283,139100570427549),(1284,101166815191190),(1285,3137857),(1286,9335065917328412917905),(1287,126039851738173835412054036),(1288,3383655),(1289,2941285),(1290,210015244476478),(1291,9335137999664684245200),(1292,116010826121366),(1293,140204712927420),(1294,4686036006805437022256),(1295,828761849185148989),(1296,1148541612990840974),(1297,12349366422),(1298,3121461),(1299,1607853794636169276),(1300,37783433282875301464260644),(1301,1139532215585407016),(1302,14020097521897922011165),(1303,136901613223960),(1304,226503757905980),(1305,2531625),(1306,2629929),(1307,3514697),(1308,9371954918370892693659),(1309,76775054650753706875863182),(1310,1017933926403367090),(1311,124259512311986),(1312,37783433305389451108974621),(1313,23690649625),(1314,1069618581469871414994426028097),(1315,210562315862086),(1316,3449161),(1317,6510215236),(1318,572024227247931452),(1319,6510215238),(1320,7584096326),(1321,140204713033950),(1322,1121498022241894424),(1323,2150190453584585897409895756611588),(1324,27649777761),(1325,76171182117838041390874820),(1326,1139514621721690274),(1327,1445681871416770596),(1328,3449129),(1329,9335178504568169529368),(1330,115461875015701),(1331,16712007861),(1332,1711498158918287420),(1333,193536058990669),(1334,19932127312),(1335,2695465),(1336,4612235516962065219661),(1337,108208269694868490568876102),(1338,1878069772278267964),(1339,563017030140919868),(1340,4612235510914415722556),(1341,16845832342),(1342,76171182117838041390874757),(1343,1603349094557589540),(1344,101167217803412),(1345,70124486732194071404748933),(1346,139102919516317),(1347,828761849184362517),(1348,1139514621251829917),(1349,13134536697924198768681),(1350,572024229395660862),(1351,137454121795771),(1352,3121495),(1353,10920927384338698674214),(1354,1121490876557967510),(1355,1711437685778513980),(1356,23623245921),(1357,4612172460519632535612),(1358,436899745752399932),(1359,2398355985748044693540),(1360,4685765762786892619796),(1361,193521630584924),(1362,176478126571600),(1363,9408961004756541432034),(1364,1286291),(1365,1148555905367113890),(1366,4612235516959917588540),(1367,4612235516959917514800),(1368,4169401048309482987558),(1369,188573828259910),(1370,114852565098909483380736049),(1371,29058342932),(1372,106115221553309),(1373,18791718937),(1374,193521630584849),(1375,106115490054301),(1376,1787965337157812228),(1377,27917492244),(1378,869298094524981415),(1379,62129319977047),(1380,53332488167444),(1381,75868175800576053846638739),(1382,1130533811484336284),(1383,1085495065357181009),(1384,999901932352151702),(1385,945824577910313307722951958572),(1386,574473999819498338228835639376),(1387,14020088513049064480837),(1388,623994625845600194305648066696),(1389,120960373129285),(1390,103366442524836),(1391,810727104274112564),(1392,1040433780048076967),(1393,180327491051590),(1394,8117414171977224265868),(1395,136901345706132),(1396,53332488618052),(1397,1477242806694625348),(1398,1783483730447679532),(1399,114861087508179586625601596),(1400,869298644079460514),(1401,851279847053607069),(1402,4612172457769041362992),(1403,508967237542707248),(1404,4169450602750603296816),(1405,62128917282886),(1406,436899746759098436),(1407,1333121018595975206),(1408,9224371956933029675165),(1409,1148538865957093533),(1410,2531609),(1411,2924873),(1412,8117414157133615890579),(1413,136901815607429),(1414,828761849185280148),(1415,22079021078),(1416,508960088904638484),(1417,136901815607460),(1418,292768063860973590),(1419,436899746758729748),(1420,16711590038),(1421,9335097462319832858797),(1422,15680241428790008881193),(1423,228702781145136),(1424,2433305),(1425,1540340485914411095),(1426,1121495818856611865),(1427,574472489769213077312093102117),(1428,1657454962584436784),(1429,3449113),(1430,2629913),(1431,2398346971949840908308),(1432,17114833134),(1433,1121513967375269952),(1434,117661570228358),(1435,136903023714438),(1436,62870636653085369849487502),(1437,8744621485983115149468),(1438,1711436584052031539),(1439,3726481021160122425364),(1440,153935184863237),(1441,136902083264576),(1442,436896997980028950),(1443,10367484533577781297172),(1444,563012082338414621),(1445,72845455256526777146785932),(1446,6510133265),(1447,436899747497435206),(1448,563003285842878534),(1449,13135667103081949831245),(1450,1080962873125552180),(1451,594278926303732231058777817224),(1452,3210048756537062826009),(1453,14020088513050473963580),(1454,8117553784115428565140),(1455,14020088513050473963612),(1456,193520556802125),(1457,4169428084752466501714),(1458,9298023808193998979227),(1459,113260906021007),(1460,1441187618913329169),(1461,4686022496006420422697),(1462,136905304703072),(1463,138555176222816),(1464,139654687866976),(1465,202863116886054),(1466,1441220604597764125),(1467,197370861011054),(1468,1603340847750209572),(1469,846777897163571333),(1470,17114833103),(1471,216195324652494868),(1472,1612349146651058246),(1473,15237506057473788264470),(1474,7121271974299998355601),(1475,1139511872942645421),(1476,180327490830353),(1477,1148531716178313370),(1478,8892267488468502978696),(1479,1720444884832100455),(1480,3137895),(1481,1044962122512515238),(1482,1121523316177813670),(1483,72544367589840878075904144),(1484,1720444884026400827),(1485,103371939267685650867208279),(1486,869298643609600157),(1487,17114808545),(1488,1062975421307985957),(1489,12349489175),(1490,9335079424828760301736),(1491,109413756452999),(1492,180326685523973),(1493,1144046262788087982),(1494,486444291670458436),(1495,66497856833789775383339156),(1496,314470321470415540720478142508),(1497,1328598175166021636),(1498,34156213174254881468891184),(1499,1603411766250586148),(1500,12953493661),(1501,572019280922140720),(1502,8892199939422029086877),(1503,1612356293946564678),(1504,12148048025),(1505,23958069268),(1506,812178135063551577742605942825),(1507,1143997328278978686),(1508,9408965505607322239154),(1509,101167015452695),(1510,846777897163571353),(1511,508966136084504593),(1512,869295895099072672),(1513,1071953480082833553),(1514,127005942497455),(1515,139104060448956),(1516,1603389776018030628),(1517,8117414171977224265876),(1518,1139548160853319868),(1519,1080981565830127687),(1520,1044962122310688903),(1521,38388006967749041380261936),(1522,8560320698771720708229),(1523,17114710243),(1524,1022420481855627428),(1525,22013321296),(1526,180327490813969),(1527,1022418282630906004),(1528,8449626707038779580580),(1529,8892199939423304171680),(1530,1040432680938946695),(1531,1612349146651090982),(1532,67101729398244386383511697),(1533,197365088960548),(1534,9298023808193663434908),(1535,8449437547608159715461),(1536,17114808431),(1537,131403989008559),(1538,227060359159895),(1539,1139547059999326365),(1540,24763826246),(1541,4685981958110806671377),(1542,13577375657532561612848),(1543,1080943079768596521),(1544,869295894897623190),(1545,66497856797758229383905413),(1546,1612345298226176038),(1547,1139531664621265005),(1548,8855301943827497287845),(1549,139104865722574),(1550,9408978992213794398370),(1551,77077913403060406514368657),(1552,8855473062466562695209),(1553,6494006103054195196039),(1554,8855464055267173736489),(1555,123708011643056),(1556,101167016370311),(1557,1139516821281816738),(1558,1135011022027219100),(1559,4686022469615054446621),(1560,140203705958566),(1561,1071984270167023814),(1562,1148550411030200482),(1563,12349513881),(1564,1130533264211607716),(1565,9335115476717939490980),(1566,9408839371278020509846),(1567,1139516820946329760),(1568,125355601207437),(1569,12953493654),(1570,1482905),(1571,106115490054289),(1572,15385147566807594008612),(1573,180327491051588),(1574,1080994217999302821),(1575,17114833118),(1576,76472970796818191319736488),(1577,210015244632155),(1578,1139540462862303411),(1579,153933574250501),(1580,1441214007528095785),(1581,3023129),(1582,1116998822943662096),(1583,1026926828717899792),(1584,28991823952),(1585,1720444884831576111),(1586,210022760964218),(1587,14429913266),(1588,139100838273117),(1589,981897982156251301),(1590,106115490029732),(1591,1080994217999442092),(1592,9408956492909435797708),(1593,5132063720527319985887558067527828),(1595,9335043392732535292066),(1596,999887088273989767),(1597,108313439338637),(1598,88514981232656),(1599,13208440776058035019863),(1600,24763965520),(1601,15089945617330784911409),(1602,1148557009845076156),(1603,136354408882380),(1604,981897982156210240),(1605,111225344823614089892069413),(1606,8892407130847169839230),(1607,869298094323663008),(1608,626470203840285489743847989396),(1609,1135032458006888515),(1610,14020097521898996146236),(1611,9335178522161833066653),(1612,12349489191),(1613,1711436584052031547),(1614,990910122031710233),(1615,508966138031079472),(1616,136353871487108),(1617,103366241058964),(1618,136354475475031),(1619,11363649242107861958661),(1620,307042983687519092713074475057),(1621,8892267488468502978700),(1622,106115490029716),(1623,180326417072145),(1624,2687043),(1625,195720251220004),(1626,9408924967160811790498),(1627,15385134053259932745778),(1628,1333122117302255623),(1629,14020966716625669070893),(1630,1711436584052072507),(1631,1139543212245352635),(1632,1612345298024325127),(1633,139101174407316),(1634,13134536697922051022853),(1635,1603340847884836932),(1636,119687567288490562035482690),(1637,139101174407332),(1638,140204511731887),(1639,14429864102),(1640,16711999657),(1641,9335043399330074755220),(1642,25636626539),(1643,77078356174455570609537186),(1644,14647106653327127003140),(1645,140203907670238),(1646,1612345298225651719),(1647,120960709066900),(1648,120960708673605),(1649,139104999932013),(1650,140204712886381),(1651,9335137996364538290321),(1652,14094897809210108289103),(1653,14020088513049668231213),(1654,1441221708136063035),(1655,180326417162310),(1656,19949194611138482535448580),(1657,108312969494662),(1658,127005539819670),(1659,1333088032240345093),(1660,1026940575633997924),(1661,1333121018260430853),(1662,1950156505252962340),(1663,1771072098453726347284),(1664,216195324518277140),(1665,14094897809208564785231),(1666,990910128676315293),(1667,11363649242107862130708),(1668,14610325770565971460142),(1669,1148557009375469775),(1670,8892262985418631422092),(1671,1085494518219399313),(1672,11946606631),(1673,11945697303),(1674,9408924967160811634845),(1675,15053047628335000698926),(1676,53332488167446),(1677,6789203482401191436310),(1678,14905446628855839596585),(1679,1085495069049110703),(1680,981902380337037398),(1681,106115490029744),(1682,1950128466028929083),(1683,176480140083262),(1684,22013337797),(1685,572025878663102524),(1686,1121495819930492953),(1687,1026940575633998021),(1688,184668477859242006),(1689,15089828501747556081668),(1690,19931537430),(1691,216195324652494870),(1692,6789217032784438435865),(1693,13577366650332836921392),(1694,194065480204308),(1695,869295895300292753),(1696,193522435891229),(1697,1085473625552068770),(1698,103366442524835),(1699,18858385488),(1700,53331682861076),(1701,99515802632220),(1702,72845455265533976401526924),(1703,1080983771162443888),(1704,1711436585126035547),(1705,209461327659056),(1706,2941209),(1707,210015244755054),(1708,66498484090639526938181777),(1709,140204713058509),(1710,6789217068525882196125),(1711,6789203550571247902742),(1712,6493974569610130817159),(1713,1711436585125765173),(1714,517249969098023311461261407400700556984364),(1715,1121528811252785216),(1716,508963389251969091),(1717,7424248318089935559899494610419758),(1718,1612345298024800335),(1719,13209454080476299665487),(1720,14462814868921438027822),(1721,7674638256168252850309),(1722,1441187618913361937),(1723,14020088513050138124341),(1724,23623114769),(1725,12349390871),(1726,12348350487),(1727,38388006967749042118557776),(1728,1139548160853319900),(1729,9335137974922450845856),(1730,1914160141344555088),(1731,508967237542608944),(1732,117661771554950),(1733,9408924972108614082722),(1734,56631359103056),(1735,188024743452694),(1736,9408979020801700724898),(1737,563003285909954620),(1738,1612350795918622799),(1739,4169459609949858037808),(1740,68915560935102388437680260),(1741,9335178527112722612397),(1742,9335178522162772713645),(1743,120960977502356),(1744,136905372786872),(1745,1085497268072390820),(1746,227054990278678),(1747,136905372770488),(1748,1121526065091354820),(1749,911199133069738041490151178309),(1750,1121523316177813639),(1751,16711590023),(1752,76472970652700804019273896),(1753,21104030009139818081447655068085469228),(1754,188023401275414),(1755,140203236196527),(1756,1035929081311772840),(1757,12349259815),(1758,869295894025183377),(1759,140204712665245),(1760,6789203552227763978280),(1761,1121527164602982497),(1762,136904701681848),(1763,6936846554941240811728777253167108),(1764,9408978994413086113965),(1765,4058747620859629322262),(1766,1544791303614152742),(1767,7121289991448763318417),(1768,27649507398),(1769,1603340847884836900),(1770,8228238735114278961292),(1771,563012082338471996),(1772,1126026915805282482),(1773,4612194980714980483113),(1774,16710893635),(1775,7748497031952146794153035915075636),(1776,140203907596463),(1777,88520953921552),(1778,1148550411231920273),(1779,1013423727357198486),(1780,1148555360108077278),(1781,140203706294479),(1782,140203907621071),(1783,70126147164355531113824388),(1784,136349643186263),(1785,9408879933364501004454),(1786,1139548159443738781),(1787,1031445275040972933),(1788,17114710241),(1789,17114710223),(1790,17114734799),(1791,1139548160517439645),(1792,140204713058479),(1793,9187347846801680384133),(1794,2924853),(1795,9187347846801680384148),(1796,228701640138788),(1797,1540287703248216083),(1798,30528992813381748808515604),(1799,1612420065151172678),(1800,1040453574143393927),(1801,9335137996365948010660),(1802,71637304344289428509073540),(1803,71335183677961894706487477),(1804,197369250111570),(1805,1139548157295960173),(1806,1013431975908999325),(1807,1148541614803255456),(1808,16712081577),(1809,17114472655),(1810,139104060408019),(1811,1657386792661819409),(1812,1135039063399170237),(1813,2695489),(1814,13577312605486631624745),(1815,16712007873),(1816,1860043277530087462),(1817,572017632325795902),(1818,72845344589573134576918664),(1819,136904768495797),(1820,1117020816129425449),(1821,70126147096801536703266948),(1822,8560329682881567031432),(1823,238048629981232),(1824,1148557009375502556),(1825,140204713017569),(1826,127005741097110),(1827,1387207095547764756),(1828,32040297616812779986280454),(1829,98967322140813),(1830,119688342123810798424244268),(1831,1441220604597878837),(1832,66498483964537087903039633),(1833,4612194980717128286268),(1834,1144046262788145329),(1835,1612349146651181143),(1836,887308094182588581),(1837,596758434119240263244606505128),(1838,1612349146651205719),(1839,108209708004949294739423255),(1840,127008962560169),(1841,136901345706141),(1842,981897982155882520),(1843,99516138307731),(1844,76473413523137769741950997),(1845,14020088513049064284205),(1846,8449626711987856973988),(1847,131957436235919),(1848,1130509621691539616),(1849,14905541226988472623148),(1850,463926292795146262),(1851,153943977402393),(1852,563017030140698653),(1853,127005942497449),(1854,950360688592978068),(1855,140204713058535),(1856,1148557008368713906),(1857,136905372401833),(1858,1720444885033427047),(1859,1914091971422199856),(1860,1585335794821365789),(1861,193520556802065),(1862,8560329705974331129990),(1863,1139543211641315501),(1864,12550865062),(1865,1139531664621617302),(1866,1950091627557437476),(1867,1540278906819649555),(1868,131957302001805),(1869,4612194980717128286244),(1870,1040433780048060578),(1871,1540287703248683030),(1872,1603343596529541197),(1873,680100175360483366),(1874,140204377366732),(1875,5111731788486024704943514876805252),(1876,20736843796),(1877,74961813094416702725914684),(1878,1148555359436914863),(1879,940942028867029695485570416676),(1880,15033639008),(1881,792729752825872495),(1882,1612356293946564646),(1883,8892344075503711551645),(1884,1657386790648406055),(1885,15385071001762416369684),(1886,4686022496006085288016),(1887,1013429776952729733),(1888,124809335308436),(1889,23623114829),(1890,136900472651816),(1891,704536),(1892,16710811672),(1893,136905304703000),(1894,1445688469291941924),(1895,19948309149407446254534660),(1896,1612345298024448007),(1897,9372026980363983503529),(1898,8412679160296561352741),(1899,5152328797761643523430703074508974),(1900,262470492037476332790507159556),(1901,139104060407987),(1902,864795044384989340),(1903,125906699329705),(1904,13503521126143398363185),(1905,125906229338245),(1906,990907379897245829),(1907,124807187751066),(1908,1612345298024652847),(1909,1337602078235050020),(1910,117661570228361),(1911,1333121018596032553),(1912,193528878342224),(1913,1261055726097432583),(1914,17114833121),(1915,8296352310013454361379438493581316),(1916,16711983273),(1917,115465033918169381509677135),(1918,309519165997544756919495245870),(1919,140203907670241),(1920,1612349146651090995),(1921,15385134050510213890067),(1922,14020088513049668362285),(1923,1062975421308764293),(1924,10921796606004346257414),(1925,1507491),(1926,21542871137),(1927,76472970796820940098805928),(1928,508960088569380912),(1929,15089914069593136472110),(1930,1860056472005304382),(1931,1711436585125773371),(1932,8117414157133615939717),(1933,2150190453584401461496005454520324),(1934,436893147541610532),(1935,13577884562641187070032),(1936,106115489857585),(1937,842261101785825422),(1938,13577312604387119996945),(1939,11363649248705133256724),(1940,1000345016939189176489847808041),(1941,106114013405334),(1942,106114818711702),(1943,1044962122311188615),(1944,1333091880732368901),(1945,7305658334849832984711),(1946,14463580475355834908678),(1947,11363487112520941248532),(1948,123315119627687931564097602),(1949,1333125416105615396),(1950,1720444884227702831),(1951,7305658333200229924999),(1952,210015244230715),(1953,14610330271413866733609),(1954,1216014784571498502),(1955,9408965499558397477014),(1956,51177427936563469212387985891740778502),(1957,140204511731943),(1958,180325745983495),(1959,9335183037310225391812),(1960,1148557008704356527),(1961,1085497268072390852),(1962,626467786025566774630070681732),(1963,8486371569801492758688),(1964,981897982156111924),(1965,12349390983),(1966,13577312604387119996969),(1967,132506654728337),(1968,1035947774888738918),(1969,1080952428771672092),(1970,106113677393948),(1971,1085493419445690537),(1972,140202632216729),(1973,981897982156013608),(1974,8301904129063793213597),(1975,1139516819939541152),(1976,14020088505352482988085),(1977,1387176309222187044),(1978,14905446628856040955950),(1979,114859316620739711664037924),(1980,1148557009845362869),(1982,1603338098971279396),(1983,15053110678729783885870),(1984,6494042131851214160008),(1985,1085469776657326242),(1986,626464157218677832465591206033),(1987,1148540514217754688),(1988,981897982155915292),(1989,68010120926460533521105029),(1990,17114603699),(1991,140204712755296),(1992,11363649248705133297709),(1993,13577312601638340788271),(1994,5132063717807273848298682990198941),(1995,1067408643601252420),(1996,123155436830816),(1997,72846525433434467273851046),(1998,8892344075504718569632),(1999,1076422439858733104),(2001,15238055567002373382226),(2002,76473413397076566553919516),(2003,180326417088529),(2004,8892199941622662971552),(2005,7121294490099581730973),(2006,16644235396),(2007,75264155684703894810968198),(2008,76775645027646455489609894),(2009,1477242806694223877),(2010,136354811256985),(2011,8855513642150262997146),(2012,9335183032362221281449),(2013,8892375605650314879142),(2014,1117016417277452433),(2015,136354543165644),(2016,1085491220020060320),(2017,8892393607403165581487),(2018,69826572378191),(2019,13208440781556264263750),(2020,124809201172684),(2021,9335083946569658286237),(2022,623994323909329235073576566948),(2023,3023169),(2024,115465993148859566883962927),(2025,1026919682631049351),(2026,202867479183377),(2027,74961592098329420035760278),(2028,1657386792527716400),(2029,28521922630),(2030,136904701190294),(2031,2150158273491163044391430960373764),(2032,77078245453459833968918678),(2033,2150158273491163044394182490865668),(2034,9187519004480455909527),(2035,3579082725450198777904),(2036,169876224393236),(2037,7342632901535245418628),(2038,4685981958110806933526),(2039,4169256927621164466193),(2040,828760199112368275),(2041,8117553768722064375948),(2042,626473226892744839257891913916),(2043,837764099563724943),(2044,122113314269304002955452469),(2045,71939609680763667063554182),(2046,140204712976559),(2047,508967238280945744),(2048,72846340961457692071968918),(2049,115461677160245954446614625),(2050,9187487456185803374688),(2051,117661570228367),(2052,1121528814003601508),(2053,1148557007965921437),(2054,508960085884698641),(2055,8412584593501418913808),(2056,75264155698159163523211305),(2057,732894659322518378691472687110),(2058,1148557008032694296),(2059,1139516820946174097),(2060,8486371572000918749352),(2061,131403988983958),(2062,5172640917019469882278534117130402),(2063,1080995317645164711),(2064,12349390899),(2065,851279296895164548),(2066,837764099563708551),(2067,1148557009845362876),(2068,42207694957195132043991038613238579350),(2069,106115490054297),(2070,631419546256495266526410383522),(2071,732918840864546050615185580068),(2072,106115221545113),(2073,1044962122512343215),(2074,9408979015304142626978),(2075,76473450488741795584081960),(2076,76473450452699253461885090),(2077,1445691217265590289),(2078,1139548159376588957),(2079,76473450466230945212498082),(2081,614084758006532751171349880980),(2082,15235219606),(2083,11363433067675876753413),(2084,596757224307774243055454142614),(2085,9408979020801432109213),(2086,1391671665398423588),(2087,140204713115852),(2088,596758434119231254397359390888),(2089,71335183677961894102442152),(2090,1333157305701015593),(2091,76473819441645366543745186),(2092,1148557009308401838),(2093,15348082927576656674823),(2094,1139548160047816861),(2095,9408843893572164190248),(2096,136902083346496),(2097,626468995062080377694524375208),(2098,319768769226514436),(2099,75264155477481682472017972),(2100,9335178533160573698257),(2101,62128916733972),(2102,13577871053489693007913),(2103,8781695141208057888974),(2104,628946084066479763373568934062),(2105,13171484234765509861417),(2106,626467786025566765833172058181),(2107,53171695977222786526274834356164935684),(2108,4169401047208830509092),(2109,34155733378734739530358789),(2110,9335083949318437355677),(2111,77078245453459833968918681),(2112,11363464594523139973161),(2113,5132034007245998768620976548847766),(2114,9150274191577006022788),(2115,1040455773099253903),(2116,8781695141208057848015),(2117,9335137989765186732189),(2118,9187307310002356404276),(2119,16845684886),(2120,122113314269300151913152556),(2121,9335137974920974434457),(2122,1022423230634647712),(2123,10957820880733260390441),(2124,1148554809681158351),(2125,8302034753246746378385),(2126,9150598491436335333533),(2127,9224371956933029675195),(2128,139103456428220),(2129,76473450466230943064801437),(2130,76472675112910429677101076),(2131,84931724760342915893960726),(2132,2576118589960732267800182237896724),(2133,17047494782),(2134,3209972179398599802899),(2135,136901278040116),(2137,1085498363825406097),(2138,564568364401616348640534798356),(2139,7748752016770491292439080270831660),(2140,4169256917176542240788),(2141,1540278906819649543),(2142,51177428023221085793878941840464576518),(2143,63473212937128244748338461938383437868),(2144,626472621691924644777175490580),(2145,39881464569980092012655502988820029460),(2146,1032518466472709776785984004116),(2147,122113314269300151913250860),(2149,8117414157133615865989),(2150,140204713115744),(2151,999912927468372113),(2152,136904499298400),(2153,15301640288),(2154,136900472733736),(2155,1013423726350483601),(2156,7637744768021169315976),(2157,9408979015306222239772),(2158,1139536614974398628),(2159,16845684759),(2160,15235219622),(2162,136904701190231),(2163,311995045965322454789477769260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d463acfdb0e05 0xb444b4f7b8226 0x854449818e805b 0x278c6688ca4831f) (w 0x63c17f8cd1113a 0x14547c4418f842a 0x278e28c88938a0a 0x39ca7d0c52d1eb1)) (q (w 0x391c2674fdb84ee 0x6ec36744cf8682 0x26745914e478aa6 0x196435985fb0b2a) (w 0x2c8e4d4898d1f46 0x3e8e1db83b31101 0x56c218813d0965 0x3b6c44082651346))) (q (q (w 0x33d4336866f133a 0x14340ef816b1512 0xcd41a287309103 0xe347ed83929347) (w 0xeec23584249fb7 0xd2c39844258b9a 0xefc4fc43398672 0x1dca4fcc1ab194e)) (q (w 0x12e447a84951d42 0x41064c684471d43 0xb22858c4270795 0x43842cb50c98566) (w 0x12f44e883cd0bf6 0x212a870c98d1352 0x63e10a818f19a2 0x25aa10ac0cf1611)))) (q (q (q (w 0x8ac1c94b099dea 0x41d2115c33f059a 0x115459a83f5000e 0x166c5ca8591079a) (w 0x298a83ac9290aa6 0x418a531c3310682 0x146464b50639636 0x123475f83ca992f)) (q (w 0x165275fc4270896 0x1924320820b1dda 0x19062d0854b1f3a 0x34bc0078f8310e9) (w 0x164c2598615166a 0x199c34386850b22 0x19262d0850d0cca 0x2b84697844f0b2d))) (q (q (w 0x152c1b884271d7e 0x3f4c59a4ebf9922 0x152c7cd8f9d0c82 0x3afc25946418b42) (w 0xd7433286670d0a 0x14342a58c9120d2 0x4459a4ebf82d6 0x3b4e76e8ed29ddb)) (q (w 0x16747238fad1101 0x11547764881913a 0x2b841e185930b22 0x199c34386850966) (w 0x3622723c59d0aa6 0x185c80086530202 0x221c84583710516 0x14640ef85a1207e))))) (q (q (q (q (w 0x19dc6328b9a910f 0x26344d486650cd2 0x420c1e28fac9737 0x19a4286889d1f7e) (w 0x143433386a10966 0x19bc17a4c6586e2 0x10c421b84b31baa 0x2b8463286a51156)) (q (w 0x151c648837106ba 0xd7605a850d1d7e 0x10c605f855710d6 0xd7605f835d10c5) (w 0x2c6c7698e470d51 0x2b862ce850d0aa6 0x2c6c72388810d51 0x2b842ce850d0aa6))) (q (q (w 0x2d4357843106ba 0x221a1aec4b5031e 0x3f043208521082a 0x179c354837102d6) (w 0x12d428686490d4a 0xd740ef886b0a26 0x24cc0c780bf016a 0x10c605f886a86bb)) (q (w 0x2a24834866917a9 0x22740b58c910a96 0x68c42e45138a1a 0x192613c81f88c83) (w 0xcc40f29021058d 0x151c2928c9118e6 0x7e438f8a010a26 0x22ec4a0827b0346)))) (q (q (q (w 0x143405a88ed12c6 0x541d845138862 0xf241e184150022 0x14340b58f948a8f) (w 0x144c44e907d042e 0xed425944318862 0x440058d2f002a 0x7948454513882a)) (q (w 0x19b40808ffa90bb 0x5ac5ea87e71f82 0x422c30b81e5042e 0x21ac28684b5113a) (w 0x63c05f831b0862 0xd766f8835d1266 0x41da218c19310b9 0x217605c80c101d6))) (q (q (w 0xfe41fb83bb1fc5 0x23d42218d089103 0x3a82443c4bd13a2 0x1d343a7898d0f66) (w 0x2c6e1ea898695c3 0x3c22632c3c90761 0xe043e84c738346 0x371c24a8c53142a)) (q (w 0x11ac5f547d188c6 0x124c24a87730966 0x3cd247ac4b911ea 0x27f44c44beb8d96) (w 0x26261b4814f048a 0x12cc4c4817f09b1 0x14640f986a90cce 0x12d444e886b06d2)))))) (q (q (q (q (q (w 0xd740c780bf016a 0x26c37687aa86bb 0x342607581109313 0x260258dc0eb1635) (w 0x221c4e884b904b2 0xd761ae88d49a5f 0x1464342849b1601 0x2b841ea90769b13)) (q (w 0x391e786885c95c3 0x7e275fd0e506b9 0x276c0fc4ed39a6a 0x1c14391875513b7) (w 0x3bb613d81110e06 0x41d2786c4d11262 0x7dc0fc81cd0346 0x1d445248a61115e))) (q (q (w 0xd740c784b510ba 0x22bc13d892d11ee 0x24c447088af1e1a 0x3afc1ae818f09a2) (w 0xf341dc8f969e1b 0x16542a68ec10d4a 0x185c68f8f35a0ae 0x422c8698431042e)) (q (w 0x218444489e70a32 0x2d4786859f09a2 0x3afc0c780bf06ba 0x22e457088b09e1b) (w 0x2912570c3ab114e 0x125408887071dda 0x3a82776c98d0972 0x238c28c88f5160e)))) (q (q (q (w 0x2b84776885911d6 0x2e406080bf016a 0x274422183ab19aa 0x370c4c684bd1352) (w 0x26342bb89d10bf6 0x391c45c48f59352 0x2172570c8a9114e 0x15041d487ab0eae)) (q (w 0x26a466a84711496 0x29ac3e8854090bb 0x29ae66a8a370f4e 0x3c24162819b218d) (w 0x335453587550e4a 0x2e436587150da6 0x21744838b078182 0x3ac4d4898d0aee))) (q (q (w 0x2c9c2cd88e290bb 0x1c9c7608f090346 0x150452587ab0772 0x1b2c28c84710e2a) (w 0x217446d885911d6 0x2fc05a857715c2 0x26a466a80b90182 0x1c0442ec8f501d6)) (q (w 0x1f9c339902891eb 0x59c7c2821719ea 0x11c444c8869104a 0x14fc2a084eb08e6) (w 0x21743cf88f501ce 0x2fc35780b5096a 0x3afc1ae818f0a72 0x3ac583485d9e1a))))) (q (q (q (q (w 0x325c42c88551a5e 0xeb4801819303ca 0x15dc4c689a91646 0x400247ac0c1017e) (w 0x204c570c43119ce 0x207a583c87310aa 0x2b86446886315c2 0x2b846588bb318e5)) (q (w 0x3ac2bb8d79160e 0x444275846101ce 0x1d8c3cf853f0a82 0x279c47a86fd0e3a) (w 0x3c3442e862d0b3e 0x2e406080bf06ba 0x2f3a42ecebf031e 0x5ec259881d0772))) (q (q (w 0x1aa41cf85c90cce 0xc0c1b4851903e6 0x13445b68861115e 0x3184383811091eb) (w 0x23d4583c47115c3 0x27444c08259110e 0xeb44d485770972 0x19bc1774887931a)) (q (w 0x31cc4314b6d8966 0xee45b6851910aa 0xc0c33a859b1496 0x15043d587270aee) (w 0xc0c7d24b6d88e2 0x3ac365871516da 0x26341d6888701ce 0x23d41c380b90182)))) (q (q (q (w 0xe7a443c0b5017e 0x2094181836902f6 0x1e7c6bc8a5910d2 0x2fc05a88f5110e) (w 0x23d61818da0910f 0x63c1ae885d110e 0x2a24851485d9d7e 0xd742cf8b2303ca)) (q (w 0x29660b48c90910f 0x2db64c689a91a5d 0x3ecc00247018e02 0x2d1425c83d5092e) (w 0x29243cf898d1186 0x2ece23885410f46 0x3ac678801d07f1 0x15043d18a491766))) (q (q (w 0x134446488c308e2 0x410483389d09767 0x26a44c688c3119e 0xd1419a86f29923) (w 0x7da379cfdb04f6 0x20540e68cb184fa 0x2304181901705e6 0x3f7424888a50de6)) (q (w 0x1ecc64880e701d6 0x1e843cf87570e4e 0x233c23885410f56 0x2ecc05e88771186) (w 0x3b02379c4d11192 0x347c3b185951a52 0x422c44381e50c2e 0x167c05a88770a32))))))) (q (q (q (q (q (q (w 0xd740c786f311a6 0xdfc68e488790ba 0x1c940fb8bb3871a 0x2c8c53581cd0eaa) (w 0xe4a535c98d1352 0x29ac3a68bb39766 0x39cc68e89fe94d7 0x4c41a283350a7e)) (q (w 0x1c04075849114d6 0xc0c71088c1114a 0x42342cf88c3119e 0x2dc37988d30aee) (w 0x23244438857017a 0x21740c7835d09a2 0xd74584893286bb 0x217612c8b288de7))) (q (q (w 0x221e3418ffd192d 0x151a4ffd04b1405 0x37c43794a038c3e 0xc40138e3c8de7) (w 0x3f9408087991d82 0x168c1838fdd01f6 0x1d5c39389da94d7 0x11c413d8c6113b7)) (q (w 0x5a4181839e9613 0x23c4648c3691653 0x12d453588bf1612 0x21bc28c84d1126e) (w 0x2512697c0b5017e 0x85c30b8fbb1e6a 0x167c845843113ce 0x12d45358d2f12ce)))) (q (q (q (w 0x228c05f886f0a32 0xd740c780b50de6 0x223c81a885894d7 0x21a442a8f891612) (w 0x2262697c0bf10a6 0x221c439887b1612 0x2df42968d2f1b7e 0x2fc73f8c4f21b6)) (q (w 0x294a443ccd109a2 0x37c630f8d2f8a6a 0x1bcc0c7888714d5 0x29ae28a8f58910f) (w 0x172459885fb1ffd 0x236434889b51c7b 0x14145354e4788e2 0x39fc4698e4714d7))) (q (q (w 0x134446488d91be2 0xd761ae88870de6 0x12e2379ce250965 0x419425b4df1892a) (w 0x263441c849516da 0x391e41c8ece9c4b 0x18f431d85d51c99 0x17563b98f4308d6)) (q (w 0x3322726c1671f09 0x332676185410de2 0x2b52750c35d1095 0x11c42d18fdd03be) (w 0x2ac256ac4d1107e 0x2ac61ea84bd0072 0x391c0fd84970971 0x3b3e00e907a9d7f))))) (q (q (q (q (w 0x2ac475f8341116d 0x9ec7678471131a 0x2124238870f1ddb 0x1bb452480368e1f) (w 0x1eac3d181a30e4e 0x19d42cd85411082 0x20cc38788370606 0x20fc238857715aa)) (q (w 0x213c41a884909a2 0xde1ae818f1d42 0x153476087b117b1 0x422c2188d1f1646) (w 0x1c9c522470f8a32 0x177c1ea84b703ea 0x2c8c5b68e25039a 0x2b5641c8577131a))) (q (q (w 0xe041bf82710fe9 0xe4c37885411d86 0x2b543a6879f071a 0x20b406180bb0682) (w 0x20dc42081a30e1e 0x3884181883313ce 0x211441888351072 0x63c05a84d1107e)) (q (w 0xd742cf862d109e 0xde75080371b42 0x63e41890150889 0x1c3e238827b116d) (w 0x298c3878e7f1091 0x33440c78833106e 0x3a84268883f0d06 0xde1ae8835006e)))) (q (q (q (w 0x204a0c7c4d31265 0x2cea1aec27b04fe 0xbd435486a5057e 0x117402749e7a11e) (w 0x27a22ec3e30b2e 0xcc43f74ad5810a 0x2f665bc81fc9677 0x283c3f780b515b5)) (q (w 0x345e3998d1695b7 0x3ea2712c16f2125 0x368a750c6a90d0e 0x28cc1664da38bc2) (w 0x3cd619881fc9e1b 0xcc41a089730d51 0x3e0e82681fc92e7 0x227481a8b7d1909))) (q (q (w 0x41640a98a089f0b 0x3e567b78c4f05fe 0x62644e8189204d 0x1a0c6ad8f870d81) (w 0x2816502810c9f2f 0x28044c689a50591 0x12f27cdc6ff0dfa 0x3e6c0864fa59afa)) (q (w 0x1bfc5008f489f37 0x396a7d9c0bf0226 0x13bc4404e5b8b32 0xfdc29e83bf079e) (w 0x3a827ddc473195e 0x3e6a7e0c51902d2 0x19bc1764fd3817e 0x3fee32e84b69fc7)))))) (q (q (q (q (q (w 0x56a7fec3991055 0xbd417989b3072e 0x2cc42968e6f04c6 0x2fc7cd80e7189e) (w 0x30ac198886b1096 0x11cc4104397913a 0x124c32e874aa007 0x56c51c81608e97)) (q (w 0x389251cc08b21b2 0xc2c1ce5015913a 0x12c42b950218542 0x40861b190208963) (w 0x2dec5c39039038d 0xbdc66582b91a46 0x19c25c3c3632042 0x6540cb84150936))) (q (q (w 0xed419286709a47 0x540058011044e 0x37f42968555082a 0x38043418c4f1cfe) (w 0x1a0c72088950d52 0x87439c50279ab6 0x8762fd854f03fa 0x87467c85a51ea9)) (q (w 0xedc1a086710562 0x3d847b583b50762 0x5400580111126 0x37f45988f97082a) (w 0x14646ad86831cfe 0x34ba10ed0270a0a 0x388410e4d2f8c32 0x3c2c22285ae843b)))) (q (q (q (w 0x12ca73fc3030cea 0x2c00883b501ca 0x17b42a38415002a 0x416410f8f949ec3) (w 0x269c7b08e7f19a2 0x14b45be84d51b7e 0x2fc4334e7f989e 0x14544498d4f1cca)) (q (w 0x13546df8e7f09d6 0x224e627852d16fa 0x24446a7c15305e5 0x98c73fcc4f0606) (w 0x21dc7ac888f1856 0x1afc5be852d1126 0x1a9a449c683189e 0x198425b46478c8e))) (q (q (w 0x1d0c4c681fd1ed7 0x3a8a7cac7bb0f62 0x3a8e17682ef039a 0x28044c68f6b1a0d) (w 0xf4c08986ff0dfa 0x40a647a88429f2f 0x40d605f8fe91a0d 0xf4c63acc750225)) (q (w 0x204c459903f88e6 0x2fc18190171b42 0x410643988551066 0x1db432387431e69) (w 0x3a8c1fb82b10cd2 0x19d4406847307a6 0x20c44208303202e 0x3aa675482cc9e6b))))) (q (q (q (q (w 0x7f27cbc0bf1f2d 0xfdc198876d0e86 0xac433484730c8e 0xf4c7518675101e) (w 0x3e5c4298303202e 0x40fc40f4647a082 0x218c05f8303202e 0x410479a8647111a)) (q (w 0x1da43d58fba8c8f 0x251c08987030e0e 0x405c6d0882111fe 0x2fc85683031e16) (w 0x2192407c1a32052 0x4024717485391ea 0x41043238853101e 0x3a841818f0a8c8f))) (q (q (w 0x191c28c816906d2 0x1934227800a8c8f 0xd9c1ca81c30caa 0x15b42ba866517ba) (w 0x369c28285150956 0x203e15785e10b4a 0x191e40784d50c8d 0x2fc7d9826b1a01)) (q (w 0x261c07581a30682 0x2404354480f87a6 0xbd484782b11db6 0x30543de8afe90a7) (w 0x21bc28c88529203 0x68c4c3880f01ce 0xf4c489895f0a9e 0x27e2407c901039a)))) (q (q (q (w 0x1bfc3698a010f66 0x3ecc4d081130672 0x236c4738859017e 0xce648081cf03a2) (w 0x3a861a080bf1d51 0x15b26fac5191be9 0x2c3c1fb4f358956 0x151c3428d80961f)) (q (w 0x370c6d486150956 0x12ac2ba4f978bc2 0x313662686a69f67 0x35145d28d430739) (w 0xc3c6d38363061e 0x19a46264ba59ace 0x12b47038c4d85ca 0xd8c1878c510a2a))) (q (q (w 0x12cc1dc87ec9acf 0x1a927ddc6670b92 0x7f4333865f176e 0x68c3d9850d15b6) (w 0x2f5c7dd86a8976f 0x283c05a8bb70662 0xfda5dbc7b30a1a 0xb32567ce5d159e)) (q (w 0x11643284e059c0a 0x12ca7cec47b1f3a 0x3f0a481c5731206 0x3eee1ab8c2b1a86) (w 0x2eda7e1cd5b1f1d 0x2dec0e34bb79402 0xd8c15c8ccb05ee 0x262e06d898a9997)))))))) (q (q (q (q (q (q (q (w 0x342c6918e0118ed 0x356c341850d1d1e 0x6941df85609a17 0x17a661585e89c03) (w 0x30527e0c3691f81 0x263450884bd1796 0x17ec36e4bcb87a6 0x40fe24a8ed8a053)) (q (w 0x40b2820c0ad01c9 0x2fc852502d8b3a 0xe7441f836910c2 0x17a4147830309aa) (w 0x2f62826c8af1112 0x7e438f8a010f66 0x9ec46288c90346 0x24c44948889115e))) (q (q (w 0x223c19889a70b92 0x41960d18ea0918b 0x27b415786651c2d 0x16942f08d811b4e) (w 0x419e26a88369c2f 0x3a7a20ac4150769 0x3a3c63b50698cc2 0x41d62fd8dca98ef)) (q (w 0x8283bc04702c1 0x150a83dc2170522 0xe4283ec46909ea 0x17245ec508384d6) (w 0x68c35489a70662 0x17246e94bd98d06 0x1a9405a8896a11b 0x39c67a5093941e)))) (q (q (q (w 0x42962488112a147 0x82841c3812105 0x12ca010c0a30482 0x89a869cc3b05b6) (w 0xc0481850db8522 0x541db86a2a063 0x1414008800b0a8e 0xc041d146a38a2a)) (q (w 0x19643b850e38302 0xc0481545c18b82 0x35166a288768ee3 0x2b6c320866719c5) (w 0xacc85f4adb8f66 0x19040fe85cd0c62 0x61a2e6c27304da 0x31344c541878602))) (q (q (w 0x13f2320c0db061a 0x14408c47978f2e 0x338e1df8c4a9317 0x40ae2ff83d9136d) (w 0x6364d4898d0319 0x41ea85fcc4511a5 0x10f4523507b8116 0xe4a523c54119d2)) (q (w 0x1832872c34504e2 0x2604359c6b304b2 0x154c2d949818cb2 0x17240cc85730aea) (w 0xfe431e81f90772 0x1b1c3ad50e984fa 0x197472f84bca1d7 0x3a0232ec96f07a6))))) (q (q (q (q (w 0xa4451c50ed8572 0x43c600883b4a1df 0x11ba0dfc1bf0ae5 0x11be2a0853f09de) (w 0x1002879c0c313f1 0x25243b950f588d2 0x197432c84950e2e 0x3354508898d12de)) (q (w 0x33140fd465d9352 0x3e4479381a90cbe 0x12e425b8ad30076 0x42f2662c4950cfe) (w 0x39744a34f9199ba 0x16ec78f50f78b76 0x9546b84f1f8b72 0x43dc72e8c150e5e))) (q (q (w 0x30405c86d684ab 0x35c65a086d2982b 0x210a5e3c0fb178d 0x14147ac50f7806e) (w 0x10ac213856ca1f3 0x133a87ec48921f7 0xf4c1fa44cf817e 0x440624b85dea1ff)) (q (w 0x230463f8bd911e1 0x152a5ecc8eb11c6 0x34cc3b04c7f82e6 0x440e62b81110782) (w 0xbd2581c49b1605 0x356c69151058202 0xfd2691c8a30d06 0xf7425e5107803a)))) (q (q (q (w 0x125c74b510981d6 0x3ac1ee8b829d2f 0x2e465c88e5687bb 0x7e2885d0a50e31) (w 0x10bc259510d84fa 0x10be11f86670bea 0xd8c66989d30d5a 0x79c8824cd38a1a)) (q (w 0x8941108c76a20b 0x44468528730a21f 0x23aa783c1c11e0d 0x17044b151138b82) (w 0x239288bc94d222b 0x3e941115113a226 0x374c18087b1131a 0x235447681a307a6))) (q (q (w 0x17244a088bb129a 0x269c5be8c1aa233 0x40544b185c112d6 0x13544a688ed2232) (w 0x22e42e088bea233 0x356c827511b9166 0x413c3878962a09f 0x447645d868312e6)) (q (w 0x25cc25e81cd21bd 0x1ec47ca898d0446 0x3374880511f87a6 0x1e1c3df896f097a) (w 0x8ba880c3d32126 0x2a742e3837f0702 0x13ac28c886b0682 0xee41dd85c92202)))))) (q (q (q (q (q (w 0x447c2b08e011ba6 0x1a4488e896b0b82 0x25340d1854f0212 0x41cc6e9422f9176) (w 0x3c541c481f8a0e7 0x1eec3d88f950e4e 0x88a7cac3d30346 0x32a471f511d9b76)) (q (w 0x2714277878f0c0e 0x17041e989c7096e 0x250411788d4938b 0x8be88c84d51266) (w 0x10ec2e384951951 0xda452c49c5938a 0x191c2d74a598a32 0x229c654c3030cea))) (q (q (w 0x321271fc8af1176 0x6246df8b7d072e 0xc0c6c8418991da 0x1abc5be8d23072f) (w 0x14545ec4c85843a 0x3e1c3a187b31422 0x313c3b687650ec6 0x321444988eb15c6)) (q (w 0xf4c71f822f0312 0xc0c80e86748313 0x2f66444893311c2 0x224447283971125) (w 0x6265ec8189129a 0xee43d9908d2125 0x39c25e89910f0e 0xce40e6851910a6)))) (q (q (q (w 0x20dc2a781a31202 0xce61e9864711c6 0xc0c478840911d5 0x329419c85af0cea) (w 0x6260c48e3f045e 0x42d437e82b11795 0x146443080bf0dc6 0xc0c33a85af209a)) (q (w 0x24a449988e1107e 0x23920c4c22f0312 0x6244a6892b1952 0x405c5a688148313) (w 0x21dc46088dd0606 0x6260c488d51192 0x22ec10e8ac71171 0x8748274339870e))) (q (q (w 0x1c3c424421d870e 0x214a1cbc68314c6 0x68c4808e69039a 0x39c49f90c30a9e) (w 0x1a44527898708e2 0x2c42449c3d30c8f 0x224c1cb4a639612 0x2c2483543398672)) (q (w 0x252c4598843072f 0x8bc0c4821d0672 0x3f0c46288aa843b 0x20fc83288610a32) (w 0x87449488af1266 0x8760c4822f0d06 0xa0c19cc6d10e69 0xe4c0d4837f0702))))) (q (q (q (q (w 0x1724198855f071a 0x40da141c6a50d52 0xa4432986550c3a 0x1cd64398ce7044e) (w 0x1a1439a86731d45 0x13ac14186690d0e 0x1d343cf87b10a7e 0x11a4239865d1026)) (q (w 0x22fc2a78d8d08c2 0x22cc45a88b11152 0x2712141c62d1176 0x14544168e650682) (w 0x440427585190a0a 0x38042e483b90776 0x68c7ca8dd30ac2 0x20e4420884f0a9e))) (q (q (w 0x216c81f45618d22 0x214c2758519138e 0x11a4073880f0ffe 0xf4c527898708c6) (w 0x2e483281a30a9e 0x1a4431687e90182 0x197648081d1039a 0xfd239ac0e7161d)) (q (w 0x1d8478a83c10ec6 0x66c69986d31ce6 0x3a407583d30342 0x4fc0f18e928fff) (w 0x35cc655815b00be 0x422c0458291171a 0x218c407c51902ce 0x39c40f87ff1d42)))) (q (q (q (w 0x261c230846908e6 0x223449d8945149e 0xf4c2b0865d11f6 0x280456d45618c5a) (w 0x1c647ba8c730e3e 0x422c07582490da6 0x30443287010a32 0x68c3f48ea10172)) (q (w 0x224449c89511086 0xa0c2b088ff128e 0x2122141c6910c5a 0x191c42785618812) (w 0x2c24854464787a6 0x24e44a888431296 0xa0e141911b0c8e 0x1ecc4c6874b1d3d))) (q (q (w 0x37c08886ff0dfa 0x153c42980e71f32 0x146448081cd0346 0x22bc41f906510c2) (w 0x874141892b1252 0x43e210ec22f0312 0xa0e6ad90271a5e 0x100424a84ef138d)) (q (w 0x2ec2323c0bd1a66 0x39741bf819f0de2 0x284478a87230f56 0x44c37e87030e0e) (w 0x205440788570c8e 0x118c234847301ce 0x2364527898708c2 0x230c43b88cf0506))))))) (q (q (q (q (q (q (w 0x23745aa8835114a 0x87446688cb1192 0x38220c4c22f0312 0x209c0d18bb704f2) (w 0x1344425421d9282 0xa0e0c4822f89a6 0x2b3a32ec4d11175 0x17a43b287bf051e)) (q (w 0x25042d888ed176e 0x1d2e1e9850d113a 0x422c13485fb17a5 0x21ac0e681f91cba) (w 0x240410e871f0f7e 0x1d2c0d18bb720ca 0x1974268889d1282 0x87614181890a1a))) (q (q (w 0x3bd4141c5c112d5 0x874268874b92c6 0x13444a6421d8312 0x235210ec189043a) (w 0x62410e87e989a2 0x87626a88328313 0xae475147ff9176 0x250442582fb101f)) (q (w 0x28bc40748538312 0xb0c42984d51082 0x38043e8480f8312 0x1bf43d9898d1352) (w 0x3a432381130dfe 0x339c66588ed130e 0x118c2348473104e 0x3de44b58a4f08c2)))) (q (q (q (w 0x22ec2d8886b0a9e 0x24cc48589571282 0x18b40c4856b07a6 0x6244078b25101e) (w 0x145462847d187a6 0xc361b1830d0c82 0xf4c4998a5112c5 0x6243e885af14ce)) (q (w 0x1f462e089368c83 0x2f44be80e70e01 0x1bc42318904901f 0x1d543d5819f2106) (w 0x1c1c23489a90e46 0x352437e87030e0a 0x335c4a8880f0226 0x23fc3168ba505fa))) (q (q (w 0x24ac49c8891128e 0x1354421856b10ca 0x299a407c8b3129a 0x25340c4880f0b5e) (w 0x1c1c73b46418c82 0x27ba407c5410f56 0x134c425485386fe 0x3ca2449c641111b)) (q (w 0x1c1c3938f15214a 0x261c075876d0ec6 0x118482448ab87a6 0x261c07388ab07ee) (w 0x3a3c88789571216 0x15ac43582b9113a 0x23b41e98f7912d6 0x143474788931996))))) (q (q (q (q (w 0x25040c485b10c82 0x25343a5894d1176 0x62632084d10c82 0x3a922d8d015006d) (w 0x19063418de91ab6 0x1e843a5c74315b5 0x425c78448938f56 0xfbe0d183d507de)) (q (w 0x1d2e3c7874b0f0d 0x22ae3308e951489 0x1d2c45583ef096d 0x1bc42a08cc90e2e) (w 0xfbe1a081a31126 0x26a41dd8cc51209 0x1d0c3d987ef131a 0x9c43d587a10f3e))) (q (q (w 0x171c29f843b04d6 0xd041f784eb1836 0x25ca1f7c9571216 0x1d2e3cf88931736) (w 0x150423990b3104d 0x10c484586170e96 0x15dc1f7886b0a32 0x2354084862d113a)) (q (w 0x19044b58941006e 0x22ec0c485b111da 0x16c644e8b8687df 0x2a72320d0a70221) (w 0x42940cf89a31ce6 0x1d5c38387272106 0x31dc275853f0f56 0x190407380eb19ea)))) (q (q (q (w 0x25ac15c8c451096 0x15dc2d888ed1ef2 0x250444e89571216 0xfbc2b5886b1176) (w 0x13bc3ba43ef8312 0x1ac42528497023a 0x2ac46718f5d1582 0x29243ee8aed0722)) (q (w 0xd1419a8757131a 0x1e7c3d187a50c0a 0x15046c3870f0f56 0x47613d8bbb08e2) (w 0x1e843cf8eed2189 0x235428c84710a82 0x250408e886b0ad6 0x4244b1890b12ae))) (q (q (w 0x1a0c7cf86be894b 0x21ac2b580368b63 0x16c44b5811d094a 0x25044ab890b04f6) (w 0x318208ec96308e2 0x2c8c3cf44a588e2 0x1c9c5498a99039a 0x330a252c8d5094a)) (q (w 0xc344258d49016a 0x474476896308e2 0xcc40c3430d9176 0x1ecc4d484470b9a) (w 0x1eac3d0879f0e86 0x209c13489571216 0x23542528a9904fa 0x258c4a0830d006e)))))) (q (q (q (q (q (w 0x61e45d811d11da 0x23b40c38f8512d5 0x6241f785b5023a 0x393208ec8bb1266) (w 0x11cc78e41879ebe 0x2a7a1f7c279061b 0x9c468e8e730566 0x13545338036894b)) (q (w 0x16c60c4811d0b3e 0x312c7ae855b03f1 0x1da4391847104f6 0x135401b455b8fba) (w 0x19060c4811d0b9b 0x1ffc23882fd101d 0xcc438746b19172 0x1ffe15c8db10e97))) (q (q (w 0x36c428a84ad1899 0x2f5452e480f98a2 0x1ac43ff88991127 0xbf40c4880f0572) (w 0x190608e85b10c82 0xbf415c8893101d 0x190426a8889006e 0x16c62d88189023a)) (q (w 0x150407390e10f3d 0x23c452e897d03ca 0x21ec17e8cd7101e 0x359c47584711ace) (w 0x62408e85b1006e 0x1732320c11d09aa 0x359c2e646b1974a 0x16c4358864111c2)))) (q (q (q (w 0x134408ec189023a 0x33d422e90708b63 0x42845f081e71f5a 0xb5c167890d1376) (w 0x143425a80d101c6 0x10bc65142cf806e 0x10be2868bd70d52 0x7dc075910b03a9)) (q (w 0x1d445308b2b0222 0xcc452e83930492 0x334c476827b085e 0x242c08e8577059e) (w 0x212c2da8963113a 0xdc2b5886b1176 0x1f9a167c5b10312 0x1d44595811101ce))) (q (q (w 0xcc41b6827b0726 0xb3c7878c5111da 0x14340c480371096 0x16c44b188bb023a) (w 0x1c02167c11d09a6 0x33d40738fad0032 0x18b448585770572 0x212c286889d18ee)) (q (w 0x134c01b8f7912d6 0xb3c08e85b10312 0x2cac8518110859f 0x34440fb442f8ea2) (w 0x117613d87030e46 0x1634320c4550c4d 0x199c84784c704c6 0x3c7a358c6c10d86))))) (q (q (q (q (w 0x2472380c95308e2 0x38c5ff47ff8996 0x1ffe3ff8956901f 0x159c11f863f0be9) (w 0x307458989d9111e 0x276c08945f594ce 0x264c6bb463f8e0e 0x233c6bb88e69127)) (q (w 0x231630a8c329157 0x32ca4b9c30305dd 0x16ec0d189b71426 0x276613d8bb4938b) (w 0x284e27b834f14ed 0x394a522cffb1ad9 0x2e9c59a4a9389ee 0x164c17886150986))) (q (q (w 0xd4c6a14a9f8b22 0x18e2558c39f184e 0x65c3384acf9f9e 0x13417a4adb832a) (w 0x147e28f86c09627 0x1324592c4d11245 0x2d561348c0a969b 0x360c1d1882712c6)) (q (w 0x22744a6896b141a 0x360488a4a0d89a2 0xc0c4a6896b0312 0xdc0ba851f141a) (w 0x1a1428089d30212 0x22ea280c1eb169a 0x1404268889d1ede 0x30fa280c22f02ea)))) (q (q (q (w 0xdc0c449d385ee 0x28367b7818993a6 0x13444a6828312c5 0x36043528f6116fa) (w 0x274c01b850d1bea 0x16ca506c501141a 0xc0c1ca85471f3a 0x1a845e8890320c6)) (q (w 0x3dbc28083671856 0x14344e986690cca 0x2d5441343958cce 0x25ac4b189fd0742) (w 0xe5426889ed129a 0x274c01b86830a1a 0x6267b78189141a 0x26f21cac4d11139))) (q (q (w 0x6241c3853909a2 0x13244914189872a 0x2bfc12581f8872b 0x6245a645018346) (w 0x1a8622a86508313 0x240e2b7823d0825 0xbb24e9cb67211d 0x64c74e4a0d958a)) (q (w 0x22325a6c5530b2e 0x6260c484d70212 0xfb226bc5071605 0x3fc1d843ed8986) (w 0xd1c2e24b03820e 0x3eb417a45c584e2 0x60c0524b558572 0x200c0f68804970f))))))))) (q (q (q (q (q (q (q (q (w 0x153c74285fd06fa 0xd3484041ed8b96 0x7045f786ce86fb 0x49e09383789737) (w 0x43a25d2c4ed0801 0x166c2b84ba788ea 0x19a42c386be976b 0x2aac1928bc8976f)) (q (w 0xe8c1cf8235044e 0xafc6a143259b6e 0x2f466dc83a31793 0x261a5ecc2a90c65) (w 0x2e741cf4c3387a6 0x30ca626c17f187f 0x26c474f4c6181ce 0x1bfc37e8a01131a))) (q (q (w 0x37ba639c0bf021a 0x135444e4c858b4a 0x3c74648319062 0xfc2654c1970326) (w 0x17b42b943f1883e 0x332e3418bdc998b 0x65c0c885e10ae5 0x1dae23a876a99a7)) (q (w 0x2e0a671c44b07d5 0x2432688c5fd1af6 0x348e00780130012 0x351417080e106f1) (w 0x359e26587a89a8b 0x348a6b6c4cb1951 0x3ac0024db18996 0x4c45848ecf0156)))) (q (q (q (w 0xe4c08981111546 0x156c3a987030f4a 0x166c3bf878304f6 0x36c44428ca91f5e) (w 0x3c00480131122 0x20c443f81970326 0xbf46a241939a46 0x6440ca821910ee)) (q (w 0x3c2a0cac387044a 0x6545318873060e 0x10241e988a320b2 0x348c418821f0c5a) (w 0x246b381930aee 0x64e691800f0026 0x21ec78583031a45 0xd3c43e41938326))) (q (q (w 0x65e19c8280832b 0x1ea410cc4cb1219 0x8962768d50843f 0x28043d98b79194d) (w 0x134444442818356 0x9fc1c941938326 0x240c9890c8673 0x42ea0c9c00f0026)) (q (w 0x2e427d86d3092a 0x20c63bd80c1017e 0x2fe243fc1751c3d 0x168c7d14891820a) (w 0x329e6ca89ee96f3 0x164c2c782630c51 0xae45788e069a47 0xe8c3f5839e9a8b))))) (q (q (q (q (w 0x6a47b947eb8d86 0x12ca6a8c32d069a 0x37a627584f71a96 0x1c4a6f7c19316f1) (w 0x37a457d4e0789a2 0x10243cc8e810f26 0x37bc3d683d3076e 0x86469083b1076a)) (q (w 0x64c20884050816 0x10142058e070572 0x71a6f7c1930822 0x2c341108c03169a) (w 0x3e246a58e631aba 0x12ca6a5c2b905fa 0x37a428e8aa31486 0x348a521c12f0d22))) (q (q (w 0x381e16790ed0b36 0x352c7038a430f25 0x37bc1d983b70c5a 0xec41da84d50f5e) (w 0x134438982191a42 0x64c20884050816 0x1e4c6f48aa29487 0x1e643b489fb0f4a)) (q (w 0x1eb41e9840907ee 0x134438984711486 0x86469083b50762 0x64c20884050816) (w 0x36a467c49fb9bde 0x15ca521c5c90b96 0x2eba6a5c1c30bee 0x2ebe12285730476)))) (q (q (q (w 0x34825f8c23317e1 0x1c4c23882191b1a 0x1044202840b09a2 0x2de43d64def8326) (w 0x1eba5bcc1931bde 0x12cc26a80b520d6 0x19e4521899709d6 0x348c2cd82cf0f26)) (q (w 0x18b43cc84090f5a 0xed41d983b1076e 0x11c410c8d2116f2 0x101420584d10e26) (w 0x404a521c1930822 0x2bfc57186330af2 0x1c7c3b287d91de6 0x35475d87af0dfe))) (q (q (w 0x864690877d016a 0x102c268871308e2 0x68c0c98411080a 0x2de43bf89fb0fbe) (w 0xf3c1e98f7e9bdf 0x18dc57186330e66 0x312438f87650fb2 0x3e246f784b309d6)) (q (w 0x21f41a7834d0676 0x34841da83b10efa 0x134438984710432 0x64c20884050816) (w 0x1f7c0d18a430d5e 0x172c5bc877f13f6 0x32241818c309bdf 0xf4c26a87af14c6)))))) (q (q (q (q (q (w 0x85c3d6862703d2 0x33e452d8d4b0b36 0xedc31686911bde 0x348426887130762) (w 0x2de43bf8a430432 0x102c20289fb0fbe 0x1eba67cc1930822 0x39fc26a879114c6)) (q (w 0xf4c82c8b3104c6 0xb3c7aa859b0f5a 0x1c4c5218cf90f26 0x1f7c5bc877f09a2) (w 0xec41db862d13f6 0x101420582191a42 0x395a3bfc1930822 0x143c25949fb8bfa))) (q (q (w 0x2de65f883a09487 0x16d23bfc77f1219 0x16d62cb858f03be 0x44a25dc6590975) (w 0x38a24aac11112aa 0x3c1c65185710b32 0x328e2a983c90382 0x2b3616a8acd0ae5)) (q (w 0x12cc333849b1fe9 0xdc16c82d51836 0x399c24e832a85b3 0x188c2a382d899f3) (w 0x1a1c3428227169a 0x159c35342d9913a 0x1e1448681e70b26 0x6f40e0855305b2)))) (q (q (q (w 0x79c5aa42d985aa 0x6ba690c1c1121a 0x1b4c38887190422 0xe400d80e90d8e) (w 0x7dc0fc81130222 0x3cf439841af84f6 0x385c2d842119ce6 0xbdc6148c428e23)) (q (w 0x3dc3d44c298572 0x2e43654d4b81e2 0x1a744df8c589bdf 0x2cf40fe4e078692) (w 0x3dda59eca011326 0x42b2704ca011326 0x2a5270fc0b90346 0x6dc0d888a3178e))) (q (q (w 0x357a5e3c96b11b2 0x39c45f82d105aa 0x357e16a897d109e 0x2c2c4f88daf0f31) (w 0xf3c4c34e3f85fa 0x39a61ef88c49ccb 0x85c119823f10a1 0x2f1c6af8e3e90a3)) (q (w 0x2f1e4b588d909aa 0x15a601885690391 0x14644b683431c11 0x357e2758ea110de) (w 0x3aa271fcb092171 0xc0c1ce4e8d8686 0x21bc7e5896c9d1f 0x3a3c4788ea11d1a))))) (q (q (q (q (w 0x70c10b82330476 0x2d401784ad0392 0x213c16181991146 0x259c2d288509d1f) (w 0x24244b68e8d1612 0x8fc0cc8ea110de 0x213c6d48e938476 0x4946464e95847e)) (q (w 0xfa47468b0912ce 0x5344848e9312da 0x12ac2b485650786 0x8fc11d823d1d2a) (w 0x134449b82c30386 0x23c4750886f1d1e 0x53645f884f0332 0x27a2b4d03b16d1))) (q (q (w 0x20ac0b3808d08fe 0x15b42f1800b0ad2 0xf242598ec10936 0x2b644154e938b4a) (w 0x145c3a7800b16d2 0x259c7498d5f0a0e 0x1a4474683431612 0x213c750886f126e)) (q (w 0xabc71f89669613 0xac584896d0a32 0x24dc161814d004a 0x3a844378e8f09a2) (w 0x22fc427819911e2 0x145c56c800a829b 0x20ac2c58b098a0e 0x376c1a189670ad2)))) (q (q (q (w 0x7244b6823b004a 0x2514620811d038a 0x23c4750886f029a 0x249c26882c30332) (w 0x3a3c45f884f0996 0x29c228809c829b 0x2144646864c8393 0x2ae2228c23f0466)) (q (w 0x3a6c4b384510ce6 0x13ac0cc85070a2e 0xd3c75444518466 0x25b4228886f017e) (w 0x6644a2811d038a 0x249c26889370586 0x11460a6884f0996 0x2a8c2398ffd12cd))) (q (q (w 0x1eac16683310a86 0x44c37f87071402 0x369a2b4c84f017e 0x357e4b3858b8606) (w 0x1e82594c3311651 0x357c71fcaa31c12 0x296a594c96d1652 0x370c2cd8553191a)) (q (w 0x21bc28c8b28991b 0x66427584510ad2 0x11460a684d1126e 0x32340b483031ead) (w 0x2ca6259866f0936 0x8f4646c169029d 0x24dc5948e590476 0x16942f1856c9653))))))) (q (q (q (q (q (q (w 0x370e1468b9c9abf 0x20ac0bd90cb014e 0x9401585c911fa 0x228c71d856d21fa) (w 0x22fc4b389370332 0x166c0b48f569c77 0x19bc6af8e3b0ce6 0x100c1e184b31d82)) (q (w 0x13dc2b44b299652 0x71411d8c8c8ad3 0x15a44378b291882 0x24dc161819912da) (w 0x11440a68e8f09a2 0x1c9c886882a8ad3 0x2b8c181876d202e 0x385c4a8896707a6))) (q (q (w 0x11442b48037023a 0x24dc2658927029a 0x25ac0cc88a309a2 0x2da208ec8bf0586) (w 0x4720a6c473154a 0x249a08ec96b09aa 0x25444b38937158e 0x334471084d10996)) (q (w 0x15a62318b4488a3 0x228e55c8fab157d 0x2f1c4b584510239 0xbbc15f8226823b) (w 0x2a9601c811088a3 0x2a594cd3515fd 0x29a5e3c5170a0e 0xb32620c0a102aa)))) (q (q (q (w 0xe1269ac0bf069e 0x2d940a74e3b849a 0x10641e04b65828e 0x2ed62a98bb48833) (w 0x1b4a747c52b0a8d 0x73450c4e938172 0x100c206851c9d2b 0x2e5e5cb86be9d37)) (q (w 0x2a522e6c5cd1199 0x23742a78dcb01ce 0x13542d88037119a 0x2df42fd8a6b112a) (w 0x231c46b88771662 0x29aa74ec8cb0996 0x2df47d04e9f96fa 0x3a7c4da85ed189e))) (q (q (w 0x26d646b86af1d3a 0x3a7646984090b99 0x235c4da88d91b4e 0x16c47108e9c9d3f) (w 0x235c4da88d91d3e 0x11a4323870a9d3b 0x10ec52789870a7e 0x1464535883510ae)) (q (w 0x234c70b84d509d6 0x233c461840907a6 0x235c16789b511b2 0x3a7418388d70b9a) (w 0x1c2e26588c68b9b 0x121465545cd8b9a 0x26d62398b1691af 0x2552535c00701c9))))) (q (q (q (q (w 0x20d41fc81f7154a 0x229413d84711186 0x29243f187270e0e 0x17348574b178fb6) (w 0x192c147862a8b9b 0x2d7c6ef88ca9d3b 0x1e843cf89931352 0x3a7e2e686791546)) (q (w 0x371c46583bf07f1 0x26a42238a491bbe 0x230c3cf87a3131a 0x13cc2388679119e) (w 0x377e2e68e9f09da 0x135446388350a82 0xe8a74fc4710996 0x3c3e1528eed82e2))) (q (q (w 0xbbc75184c1118d 0x186c61a86bf0cd2 0x232c43b8b9d06ca 0x3c766d088cd1b4e) (w 0x231c1798c050f3d 0x1b0429981530a7a 0x30b427b8db90cd2 0xe8c1ce8f1d10ae)) (q (w 0x17343488da1119a 0x2e8c570453d9192 0x11dc33484d5106a 0x191414388d3172e) (w 0x5a46de8ab9102a 0x2afc5ce87e91192 0x301646a88770cea 0x351e08884771a8d)))) (q (q (q (w 0xe825f3cbe707d1 0xc0c6024f1d973a 0x14cc68a4c0591aa 0x3ca65e4839c9a2b) (w 0x160a79ec4cb11a9 0x371a7aac47111ba 0x2d7c1dd83cf0cf6 0x232c62b8ae307f2)) (q (w 0x233c4618f551b8a 0x1eac3838471118e 0x1e8c524879f131a 0x20d455187a11326) (w 0xc0c2e688c909ee 0x301442b84d11e7a 0x2352602c8d509aa 0x3c3c56f4f3d8606))) (q (q (w 0x19d474186450a7a 0x232460288d31e7a 0x14f646a887709a2 0x34aa322ce9d0ca9) (w 0x215c1ce84f70662 0x14f446c85cd1572 0x232c7518bc911aa 0x36844668e2f0b4a)) (q (w 0x235426588c710ee 0x2e7242bc8d50606 0x2ae40b4839f051e 0x9ce139863c95bf) (w 0x14f446c8e9f11a9 0xe7a29ec85711a6 0x42ba42bc3a31b86 0x40e229ec8d50a7a)))))) (q (q (q (q (q (w 0x3d4a5e4c28f1856 0x150a602c5470bc6 0x4142634d3d9a7a 0x4140b4815c9b87) (w 0x3a767db86c49d07 0x2556684895507f1 0x23524b8c97113dd 0xbac2634e9f8b9a)) (q (w 0x14bc52942eb8cde 0x16647344a538c32 0x1ace35986b69cd3 0x14ea448c1671121) (w 0x3fc1784f0f88c6 0x33643b94f3d8582 0xe0a66cc60712de 0x9647a089ef068e))) (q (q (w 0x1d2433c86b71aae 0x141c58046b78ede 0x29ae0068a6a8e93 0x337a580c5071fe5) (w 0x2140514f55878a 0xa645ce8ae48147 0x9c66f428d851a 0x3d5e1e48cde95cb)) (q (w 0x3d7e2a385e30871 0x284a1f0c10307c1 0x264c5774f618cf2 0x3046f74aef8f66) (w 0x3dbe33482ec9bdf 0x2b9a21ec43d1489 0x77c17c85a3041a 0x3c8c14c420d836e)))) (q (q (q (w 0x2d9c0ad45a382ce 0x291615f812305ea 0x3c8e41e80bf10bd 0x15dc12a4f73918e) (w 0xf14035843884ab 0x128e2518a3c80d7 0xae416f82e90db1 0x1b6607f8b3485d3)) (q (w 0x164c2c882f508aa 0x28f62a982b9001a 0xca451e80d105d1 0x154c24e86710656) (w 0x34417142e98572 0x89c0de856f0486 0x4c15c855303ca 0x2b417a4a3d85d2))) (q (q (w 0xb8a7bbca3d0572 0x3de60de856f0486 0x3de411386d919e9 0x164c2c884551eee) (w 0x3400982e9147a 0x2262174c2b90aa6 0x22840c881931b46 0x1b6602582f48323)) (q (w 0x185415c858d166a 0x79c0e0890c9143 0x15c436783b0947b 0x3ddc5338a3c9eef) (w 0xba4450859303ce 0x3dda450cca90aa6 0x163c0f383b30382 0x32a417485530b22))))) (q (q (q (q (w 0x1e763bf879c947b 0x164a7bccf770382 0x154c7bc81e70db2 0x3de665482e90572) (w 0x3de27bfca671219 0x3dfa450ca3d1142 0x154c1748f770382 0xba4533889c85d3)) (q (w 0x28f61f28f2e85d3 0xba62a988a105d2 0x33120c9c1931131 0x22660e0800b078e) (w 0x3162450ce290ae5 0xbdc176472d8e5a 0x3faa797c2b9198b 0xae477182fb1fe2))) (q (q (w 0xb541b788a09eef 0x228607d83b286df 0xae40e082f50096 0x16642cd89629ef3) (w 0x5cc26c4f7f85d2 0xf241b7812d02be 0x99c03180fb0766 0x2cd4201840d08ae)) (q (w 0xbb417a84530096 0x166c15c85530442 0x3ddc79785850b3a 0xba42cc81930b12) (w 0x100c65188a080c7 0xbd416b804b166a 0x29742c482b905da 0xba42cc819300c6)))) (q (q (q (w 0x64c2c48f7880c7 0x44a16bc2e90b32 0x2d40718fad08ba 0x212c45d82d705c6) (w 0x16742cd82b900c6 0x16640c985891eee 0x3cbc4768f7f05d2 0x18e17485890b36)) (q (w 0x3c1c27184350015 0x3fc17a42d79eae 0x27cc33882d70766 0x18c1f283df0932) (w 0x64c15c85530b12 0x1a3a031c2e90b32 0xf0c25985150a66 0x5216bc4e70932))) (q (q (w 0x131c27382d70a62 0x18c07f8e6719f2 0x154c15c84990ce2 0x1a7c21a8e2885af) (w 0x3d5c0e08f0705c6 0xece0f382f486df 0x38c1b74435820e 0x86406882d686df)) (q (w 0x1264338843506de 0xba42cc82b90aa6 0x6f41b682e285af 0xae467a822686df) (w 0x10d617485990326 0x15cc2a3861f1bf5 0xdbc171868f0486 0x33e42738435037a)))))))) (q (q (q (q (q (q (w 0x1e1406882b91cce 0x300c5a644538aa6 0x2c341a98af108bb 0x64c15c82f7195a) (w 0xd4e03182e90b32 0x1176194845d044d 0x18a2229c0fb08a5 0x280a271c68f081a)) (q (w 0x79c2cb84e30d12 0x90c5668f070762 0x86c0de82e306d6 0x64c15c8553042e) (w 0x114c03182e90b32 0x437431188108487 0xdbc16c8b4d044e 0xae42a986850d0e))) (q (q (w 0xbec03185990326 0xba42cd82d71246 0x101c6518b5489cf 0x89c2c386210d1e) (w 0x16640318193169a 0xb8a2c4c2e90b36 0x90c2c483291a42 0x114c174859b09ce)) (q (w 0x90e2a982b90ce2 0x90c586845d05bd 0x64c15c85530ce2 0x90e03182e90b32) (w 0x13646ea816b1c39 0x38a42a885170856 0x4374878445d86f2 0xb542b9845d1132)))) (q (q (q (w 0xb5624d85470326 0xed222ec5150d55 0xb5417181c10202 0x89c601862305f6) (w 0xae42a98b4d086a 0xba42cc81930b36 0x90c22982d700c6 0x298459581ae85ab)) (q (w 0xd644358b750ea2 0x15dc2ab8d2105c6 0x9ec48582b90586 0x166c4b1859d1176) (w 0x43720d7c2e90b32 0x23b40d7896905b2 0x166c2a989231096 0x114c16b806305d2))) (q (q (w 0x9dc1c2406385aa 0x6f473641af84de 0xb6615c910485af 0xed4771806317fd) (w 0xae41a9824305b2 0x114c17485990326 0x18e2a983c305ae 0x18c07182d90809)) (q (w 0x114c17485990326 0x17bc1ad82d480c7 0x3c1c651835305c6 0xb643ce80e30382) (w 0x166415c855300c6 0x1e72031c45305d2 0x282066c0cd01ba 0x4372121c08d08fa))))) (q (q (q (q (w 0x1a0c22e42d58aa6 0x408c11d902c85af 0x18c2a982d505ae 0x441d982bf0bda) (w 0x2e5472184d885ab 0xb5402580f7020e 0xb5600881e70bda 0xab216bcf8d05e9)) (q (w 0x337c21c8a6b02f6 0x24cc1a78e3e85b3 0x23544b1896910d6 0xe8416c84eb0a2e) (w 0xb5c26c82f30636 0x392c0cc81e7172a 0x398403185530ae6 0x79c08b82f285af))) (q (q (w 0xb66180839a822f 0x23b4499827b15ed 0x45c16c88bb12c6 0x79c2cb85fb09d6) (w 0x3ccc156411789a6 0xb5c26981170872 0x408c72581c317e2 0x4403185470ae6)) (q (w 0x79c2a98b951cc2 0x1e740c982d50202 0x89c15f9104822f 0x165c31081170be2) (w 0x1e7400881e70aa6 0x151c2b641178326 0x89c16bc5f105ab 0x1afc15f85850c42)))) (q (q (q (w 0x12c2a9908f05ea 0x45c0c981e70022 0xf8c6f941178f3a 0x38545da42d983ce) (w 0x166c2a9854705aa 0x10dc2198da885d3 0xece13c8b7486a7 0x14da21aca0103f9)) (q (w 0x2b02229c403080e 0x262a22ecc571a12 0x13b43fa40f381e6 0x139e761853f0a82) (w 0x12544f7843f07ed 0x26a44c68d57096e 0x25fc12c8d568a6f 0x13fc28588108b0b))) (q (q (w 0x1626669819289ff 0x352a1f6c04b07d9 0x5cc86b40f981f2 0x1fd60718b9a8d3f) (w 0x231228fc6890a3d 0x126c3a448998b32 0x22862dd8d168e93 0x2fe2462c1931879)) (q (w 0xf3c2b4498b82ce 0xa360bd828c8ad3 0x2c52501c2791a01 0x2e48564acd84f2) (w 0x2c5686986ac95ef 0x440a0c5c41b0315 0x335435b4b558752 0x2e6e0f58ba68d6f)))))) (q (q (q (q (q (w 0x392c5b2823b029d 0x15441228b648477 0x22ae2dc88aa848b 0x1e725d3c3471ae9) (w 0x4940908bf18016 0x3ce43ea86b297f3 0x2ff610b8bfc97ff 0x30f603b85eb0871)) (q (w 0x26ba5afc67916bd 0xc0c5de49af869e 0x328e2438d4c977b 0x6ec1e48ec10ae1) (w 0x334e7b38226995b 0x334a67cd0451412 0x37fa669c66d057e 0xafc67c4d179512))) (q (q (w 0x10641fa4cf985de 0x594308441987ee 0xf1401946118a5a 0x29ee53d8b9e9a43) (w 0x10626a5c10117e9 0x2cd46914d4da1d6 0x37ce07389729aeb 0x13a6092850309d1)) (q (w 0x632281c1df153d 0x2a7e37e87070f56 0x37ee34481251d39 0xaaa077c27901dd) (w 0xe7c11a8b971ce2 0x184c5f342358746 0x1a2429686c0972f 0x37fe204894e8a5b)))) (q (q (q (w 0x3ca70ac4d512d1 0xae417840f382da 0x341628c8d0485e3 0x2bd26e4c3671b91) (w 0x2bd613883470bb2 0xcdc1bf838f1e2d 0x18f426a8b16871f 0x172c0f584f708e2)) (q (w 0x2354857827b1d3e 0x1fa464f88c8962f 0x9ec74f85cb162e 0x1fa429e88c08fd3) (w 0x18040e7857c8fd3 0x18061e78cee8afb 0x2ed258bc7e91195 0x7340cc8b951a52))) (q (q (w 0x292453081f703f2 0x300e6018db8993f 0x33c2677c29d21b5 0x342408981110c8e) (w 0x134446488c3119e 0x228415b8cb68c8f 0xe0407487a10886 0xc5c29f89c7066e)) (q (w 0xc6457a8d2b151a 0x3bec48242b78cf2 0x26344d490831e0a 0x1e843cf87571326) (w 0x202a18bc6790f56 0x2bd648289ef1a4a 0xd1c1388d531e09 0x25fc5059082996f))))) (q (q (q (w 0x291c3b78e7315ea 0x233c15b84ed062e 0x19e465b899b1186 0x14f446084d11192) (w 0x282c2c242b78b9a 0x1e9c0c64d25a106 0x1712694c74d0eaa 0x27bc66c819d833a)) (q (w 0x12548848a4f08d2 0xd245494cd9896e 0xd2427b8fe69527 0x1e8432c8a749aa7) (w 0x38a67f28fdc94eb 0x38a44529011162d 0x2304464882f11a6 0x2a6258bc4d10a7a))) (q (q (w 0x2a6626888c91bbe 0x33b400d81d503dd 0x438d81131a4a 0x471488a48003) (w 0x118c200876f1b8e 0x1c9c3c487a70a82 0x13b427987570e0e 0xc6440588051012)) (q (w 0x167c1f485fb1aae 0x236433c8a9911a6 0x230c46788c7162e 0x134446488350b9a) (w 0x62bb853d1182 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,75264155684703895549050932),(1,8412530502476195242009),(2,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,515044718533180521813973803150),(22,1130524462682316933),(27,1139537711398584407),(48,92369178460297),(49,15504023733),(53,8707854109071897665669),(63,122056529330191),(81,7674638256168252833927),(88,51177427936563469212387987540404125700),(99,2398355985746165415956),(102,1080963426908545158),(105,55616491367525793297211525),(119,292768063391318033),(121,828746454008995975),(124,84122774044758),(139,631421964108148024178109464708),(142,17047003262),(147,76169411036720840517574803),(166,3579082717203525869585),(168,8228238752157111845004),(195,626470506182420843549546414225),(196,16980385985),(197,307041169708493862060008423452),(198,15238595941778422685775),(199,16644251744),(200,127008962273404),(201,1966243),(202,4612194980714175078429),(203,262462633281657466569179332624),(206,562985690569449477),(207,1333121019401314345),(214,51177306242105847302383458256748167174),(215,38085332759438776219418673),(223,8707894651363544899717),(225,810742502202318980),(226,1026919682631073957),(227,1026915284316102788),(228,7637744768020833730696),(229,1026919682631049348),(233,32038674249289998237229062),(244,1035923583082487942),(246,4686036006804967432233),(248,122060220711062),(249,139104060186781),(253,108099036849946628),(254,11363649245956354228265),(262,1121523312956350597),(264,1000371008844342418963274612780),(266,990895282853224595),(268,118207298977924),(270,136900472274968),(271,80273342496854),(273,227056064061478),(274,1711436585126076507),(275,102266259734690),(277,11807303351597028188180),(279,1843224),(282,77077876306883884900155536),(285,5111711971772587440219856609452180),(289,8301967175058919096456),(290,5111761502976050173715964948095124),(297,869295894964707473),(298,59485508672314747789346716269643661378),(313,13577312604387119833129),(320,15385071001762416197637),(321,1144050652378095703),(322,277330607695589446404865884176),(326,66498041319243261519470732),(332,869296994543485073),(339,311994441502579288907440308268),(340,279808000370424893023302664236),(342,131956429430928),(343,76473745654667421699965096),(347,41375872517004787472877265838103928857),(359,139103523110999),(362,8707908163813708087502),(363,70126147164367627486863533),(364,1148544913740783751),(372,5050891988826462662457761843183748),(373,999917328065257639),(376,101167217819798),(390,436875554885763089),(393,101715093749800),(395,3936254411754388440868883237300885336405581865),(396,572024230268117084),(402,77077618223608587682594976),(405,124258908332187),(406,14020088513050473570349),(412,1441214007528095761),(425,1121523316177870989),(430,756683909819277361),(439,9335083925129450070164),(443,1135012671898681500),(446,11363757328498919055401),(450,4649056922773817245740),(453,115464222261428487545389103),(455,4686036004053637881904),(458,16644841558),(459,4169401045559898611737),(460,132504104698001),(467,80273342496835),(470,22951944259),(471,213861857525859),(472,887298196832829572),(473,11806479192864413949969),(474,950348591616016516),(475,124804368744580),(480,1459221259950268420),(485,125358017388676),(494,15237506057473787895815),(496,999917328870793351),(499,126458200178887),(500,9187550532977523703905),(501,126457663250566),(502,15436669079),(503,436884900734599185),(504,180326148710470),(512,15053020595190753755202),(514,923326993851793540),(516,572019281996030039),(517,932334193106534532),(519,1860043276791988246),(520,986377388634980484),(521,71335183677961894102401192),(522,65894242622850078675615876),(524,1477358805372682244),(528,59152694578462176571797440854736879652),(530,15827815377532200001548),(535,1445782485925748761),(536,9335137995815587733661),(538,15385039454025036480553),(542,13209409044479287631951),(546,9408979015305954599074),(547,1860056472676393039),(548,15495760461860801396750),(552,828758000491839638),(553,1144037465621446861),(558,119996218165282676349804562),(567,123323420617485105863606301),(572,122407871739043814562168848),(583,13134545706772720951337),(584,14942159953224739758086),(592,118209647976595),(593,1017933924859789459),(594,8194407948684185904626887257563172),(600,584376917884796147473245946020),(605,1540298698364862486),(610,563017030879158301),(615,93097619034640999629692953),(619,17114554525),(623,15827855904980976943130),(625,76776087835077566113726638),(627,871547570499917299768749309996),(628,9224385468831423414429),(639,136354543149262),(640,1333121018596024361),(641,72846340961487380094009513),(649,8412706209390170570900),(655,17114603739),(657,1148554259522642124),(662,2089179),(667,4605550355066003946746770981235391547947991084),(670,12953485364),(675,125908712800453),(680,138554573168781),(682,15436906723),(684,292768064666279956),(685,15680241424942859034665),(686,3984951637365066612804),(688,72541157559089942221217816),(689,13134644792563807584292),(692,53332153065494),(693,16980025501),(702,13208377720165357707305),(703,487301963791058876397327453678848872620036),(705,53332488618054),(706,210015244754991),(708,139103590449315),(709,136905372770497),(721,58337201673477412225163406),(728,1139547610224590935),(730,74962256325246109626417350),(731,292766964349345812),(736,69826572509271),(737,176474837819428),(738,562985690569449508),(739,436899745752383536),(742,136901278269492),(743,235852828254300),(746,65804250032558405567460275649184743465),(750,13429734148748914294828),(751,108099036648620036),(756,9335137989766461898914),(762,9408979025199143231650),(763,1135039063399170220),(764,76171219038349435975631020),(768,180326417227855),(774,13503521126143398363182),(775,13503584177088541343790),(776,1148538312040063126),(786,140204511453359),(787,1080995317645164718),(788,1144046262788145326),(789,1144045712428351662),(795,111232096386003657017385001),(799,15975173130948530479129),(800,1080995317645107374),(802,628946386445513125418786996417),(803,46528030618148075974916714680383905796),(804,1333101226581327889),(814,15100870696),(817,1909593318791725106),(839,1144052860663316666),(847,123708950888593),(848,8892393607403165769904),(849,9335083947121561804964),(856,1148549861274738838),(857,115465919361883271978598478),(858,14093884496544566591535),(859,945824578020894679779133374525),(860,139103389311123),(861,43985028718614),(867,1751936540138848260),(868,999887088743792787),(869,1769950938648330244),(870,62128917102660),(871,1044961022799282309),(872,1751958533056086060),(873,1823994134176776196),(874,3318039),(875,1842008532686258180),(876,109413353701511),(877,26296719413551618670665748),(878,1612476690469806167),(879,3514653),(880,1445717610041311280),(881,153935184896025),(883,3318031),(885,3481873),(886,3547409),(888,193520556793885),(889,1139540462862368916),(891,3252503),(892,3173137230899041058820),(893,139104060145843),(896,202326246514785),(898,3514649),(899,3547417),(900,3219739),(901,136901277958196),(902,3416349),(903,508960088569380905),(904,9335174030110164844631),(905,1008926177124515936),(907,3252519),(912,2892073),(913,3481897),(915,3547433),(916,1769972931565568044),(917,14352044320389790793794),(918,4169256927622238248982),(919,14499618272979467206722),(920,1819512527466643500),(921,1842030525603495980),(922,83018497179673),(923,14794766178158820032578),(925,93095405623582556569378866),(926,3449141),(929,3547445),(932,137453853434013),(933,851242458490085417),(939,3547457),(940,3252549),(942,3318085),(943,32039855025575894637199399),(947,3023177),(948,3481929),(949,197369921060881),(951,14942340130748496445506),(952,12953551001),(953,14610298737421724516418),(954,15237560094622271291418),(955,222108194734179),(956,1878099459092267090),(957,3318109),(958,80273342496875),(959,80273342496881),(960,2271892347914856037619194541916176),(961,1026900988382969956),(962,16779067539),(964,3449175),(966,3514711),(968,864771401797632064),(969,1134987379439861884),(970,262472305979671133941301526556),(971,307041169708493860410606764060),(972,1143994578694602878),(974,131951194325124),(979,3514721),(980,963850593599782998),(982,1035908187637710950),(983,684627416702812184),(985,3416421),(986,3449189),(987,3481957),(990,2941225),(992,3449191),(993,3481959),(996,277331515939669825596911108140),(997,2271899778577775274351287710793772),(1000,9371954857890303180887),(1001,1008886589873487968),(1006,3481969),(1007,810728206269186100),(1010,657604719426961424),(1011,127005942448278),(1012,810710062112079913),(1013,77078282265862844580118688),(1014,13134568224770857803817),(1015,15385039458423552778281),(1017,15385147558008749203476),(1018,1044961019980849285),(1023,876630),(1024,51177427936563469212387987541813526534),(1031,1031425481885761669),(1032,136354073264332),(1036,887298197302730884),(1041,572025879535607895),(1047,1148554810352263394),(1048,67299104108408413215215053980158861333),(1052,548888),(1053,136349710737540),(1059,762647537650246963435265237012),(1064,9372031484513433788581),(1065,21103644591356310488466182758950354988),(1067,7121271963854503649425),(1070,13577871053488552017967),(1075,508960090381033492),(1080,1139543211641372845),(1082,9335137996365679403184),(1084,1117024655492980756),(1086,4612194980714644938793),(1087,1148541614803255489),(1088,54500498012690629842802972247218864132),(1089,8301958157414907936913),(1091,76473081297118850762317849),(1093,77078282130749907755303060),(1094,16644841496),(1095,140204712763580),(1096,8191322737215798485137),(1097,15385147574504644943925),(1098,140204712886445),(1099,138003474841748),(1100,1085494519158923462),(1101,77078319244940828349309135),(1103,1085473625216401568),(1104,33854018585804027250196524),(1105,869295894494986397),(1109,14020390286112150470763),(1115,436893148682616880),(1122,9408920463559774961814),(1128,126457663250575),(1131,8892253977669620867212),(1134,1035926876180766772),(1140,107599010140683813456879657),(1146,136905372786881),(1148,1337631218984419376),(1150,4169450602747180384273),(1152,3800484190578844966950),(1153,71335183677961894102368397),(1154,63473212927219888730776961222961381420),(1156,139104060145821),(1158,136349240836228),(1160,9408978994412817498272),(1162,2398346974700297912356),(1167,17614096554156082120614521895129235460),(1175,508963389251969046),(1182,1387177408666705956),(1188,1720444884832018511),(1194,812173293788676277459080151065),(1196,13208697501578230030406),(1198,4237626170582651432904893260144566382616428548),(1200,188023401308247),(1207,188023401275474),(1208,465523892308099012833568045482388725547052),(1209,136902151127190),(1210,76473782579684604398510133),(1211,2150098845719447346883892655210500),(1212,2892057),(1213,18858385500),(1214,12349513878),(1215,210015244755006),(1216,115465919361877773749215310),(1217,3023205),(1218,227054990180374),(1219,47833453633558),(1220,1589814652148260876),(1221,8191129076933927813265),(1222,3383639),(1223,2810185),(1224,56630687858710),(1225,3416445),(1226,3121505),(1227,4612235516962065317968),(1228,563017030879158364),(1229,563017030409396301),(1230,1071984270166614182),(1231,14093884498193834369086),(1232,47830433693715),(1233,14905446628856040898589),(1234,188022327238678),(1235,140204713017564),(1236,3383679),(1237,3121521),(1238,37783433377478385121067088),(1239,11363757328498918924313),(1240,11363568183911840456729),(1241,119858781192347),(1242,436899743067701265),(1243,1612349146651205702),(1244,2892061),(1245,140204712886460),(1246,136350247157824),(1247,3121473),(1248,2271904730338006202848682145497134),(1249,25703489616),(1250,3948067158065498464297),(1251,436899747228958790),(1252,2892097),(1253,21542740048),(1254,2629941),(1255,101709120864280),(1256,14094852773213029195798),(1257,1130516766235164815),(1258,869279400746729614),(1259,2892085),(1260,279807698323495988993156718633),(1261,15975173130948530479125),(1262,8892344059559383679133),(1263,707149814161391758),(1264,1148545463832322223),(1265,139103053660188),(1266,7464798320405253933127126395519024),(1267,76472675522807823145861270),(1268,4686022496006420881488),(1269,3023207),(1270,1139543212245614780),(1271,262470492037476332793191841836),(1272,103366442524819),(1273,896315842521899142),(1274,106115221553305),(1275,12349259923),(1276,13135468944695324999685),(1277,13208440776058034995287),(1278,76472675527315820551340177),(1279,9408979020802505851037),(1280,3416373),(1281,2398261396959851085841),(1282,2213848007114865426452),(1283,139100570427549),(1284,101166815191190),(1285,3137857),(1286,869298094525005999),(1287,126039851738173835412054036),(1288,3383655),(1289,563017030140600349),(1290,210015244476478),(1291,9335137999664684245200),(1292,116010826121366),(1293,140204712927420),(1294,4686036006805437022256),(1295,828761849185148989),(1296,1148541612990840974),(1297,12349366422),(1298,3121461),(1299,1607853794636169276),(1300,37783433282875301464260644),(1301,1139532215585407016),(1302,14020097521897922011165),(1303,136901613223960),(1304,226503757905980),(1305,2531625),(1306,2629929),(1307,3514697),(1308,5152286701149149529560269030826120),(1309,76775054650753706875863182),(1310,1044962122311327879),(1311,124259512311986),(1312,37783433305389451108974621),(1313,1013425378033901716),(1314,7600900819470121091216),(1315,106390158148574576292544591),(1316,3449161),(1317,6510215236),(1318,572024227247931452),(1319,6510215238),(1320,7584096326),(1321,1148557009375387855),(1322,1121498022241894424),(1323,2150190453584585897409895756611588),(1324,9335133490564880900244),(1325,76171182117838041390874820),(1326,1139514621721690274),(1327,1445681871416770596),(1328,3449129),(1329,34155733387751285439406105),(1330,115461875015701),(1331,16712007861),(1332,1711498158918287420),(1333,810733705035423879),(1334,19932127312),(1335,2695465),(1336,4612235516962065219661),(1337,108208269694868490568876102),(1338,1589839394113216572),(1339,563017030140919868),(1340,4612235510914415722556),(1341,140202833543318),(1342,76171182117838041390874757),(1343,1603349094557589540),(1344,101167217803412),(1345,70124486732194071404748933),(1346,139102919516317),(1347,828761849184362517),(1348,1139514621251829917),(1349,13134536697924198768681),(1350,572024229395660862),(1351,137454121795771),(1352,3121495),(1353,4612194980717128065053),(1354,1121490876557967510),(1355,1711437685778513980),(1356,75262273670896482485960729),(1357,4612172460519632535612),(1358,436899745752399932),(1359,1265581320789745743),(1360,4685765762786892619796),(1361,193521630584924),(1362,153934245339143),(1363,9408961004756541432034),(1364,1286291),(1365,1148555905367113890),(1366,4612235516959917588540),(1367,4612235516959917514800),(1368,72846082535910472374567072),(1369,188573828259910),(1370,114852565098909483380736049),(1371,29058342932),(1372,106115221553309),(1373,18791718937),(1374,193521630584849),(1375,106115490054301),(1376,1787965337157812228),(1377,27917492244),(1378,869298094524981415),(1379,62129319977047),(1380,53332488167444),(1381,75868175800576053846638739),(1382,2398355975300804952081),(1383,11843318662559812943920),(1384,999901932352151702),(1385,945824577910313307722951958572),(1386,7674566190327542120583),(1387,14020088513049064480837),(1388,623994625845600194305648066696),(1389,16778936483),(1390,103366442524836),(1391,1085473625417728157),(1392,53331682861078),(1393,180327491051590),(1394,990910125454729349),(1395,136901345706132),(1396,53332488618052),(1397,1477242806694625348),(1398,1783483730447679532),(1399,15385147566807593812028),(1400,869298644079460514),(1401,851279847053607069),(1402,21104029996756487978627263282022826028),(1403,391842307055493139),(1404,4169450602750603296816),(1405,62128917282886),(1406,436899746759098436),(1407,1333121018595975206),(1408,986376289861664908),(1409,968382232652865668),(1410,2531609),(1411,62128916733974),(1412,5111763974927156566571887593848965),(1413,136901815607429),(1414,828761849185280148),(1415,43985162936342),(1416,508960088904638484),(1417,109413353570439),(1418,76473265985273361249894581),(1420,16711590038),(1421,5838675975),(1422,15680241428790008881193),(1423,228702781145136),(1424,2433305),(1425,15238055567002373709911),(1426,15101247574),(1427,574472489769213077312093102117),(1428,3726481016212118773782),(1429,3449113),(1430,2629913),(1431,2398346971949840908308),(1432,17114833134),(1433,1121513967375269952),(1434,117661570228358),(1435,136903023714438),(1436,62870636653085369849487502),(1437,15385435793333240111145),(1438,126035128835757662777286697),(1439,3726481021160122425364),(1440,153935184863237),(1441,136902083264576),(1442,436896997980028950),(1443,10367484533577781297172),(1444,563012082338414621),(1445,72845455256526777146785932),(1446,8781690636507039613100),(1447,436899747497435206),(1448,563003285842878534),(1449,13135667103081949831245),(1450,84628497113693737793593369),(1451,594278926303732231058777817224),(1452,3210048756537062826009),(1453,14020088513050473963580),(1454,8117553784115428565140),(1455,14020097521898996146268),(1456,193520556802125),(1457,4169428084752466501714),(1458,5111711971772587458231506138464396),(1459,113260906021007),(1460,1441187618913329169),(1461,4686022496006420422697),(1462,1022576859977026959049090056196),(1463,138555176222816),(1464,139654687866976),(1465,202863116886054),(1466,1441220604597764125),(1467,197370861011054),(1468,69219341984070479423840416),(1469,846777897163571333),(1470,17114833103),(1471,216195324652494868),(1472,1612349146651058246),(1473,15237506057473788264470),(1474,7121271974299998355601),(1475,68009752068149049088393352),(1476,180327490830353),(1477,1148531716178313370),(1478,8892267488468502978696),(1479,1720444884832100455),(1480,1724939137335443543),(1481,1044962122512515238),(1482,1121523316177813670),(1483,9408961006405808873569),(1484,1720444884026400827),(1485,7464738912279247243005853398540305),(1486,869298643609600157),(1487,17114808545),(1488,1062975421307985957),(1489,12349489175),(1490,1010196854899879905402200621122),(1491,1441220604597739537),(1492,180326685523973),(1493,1144046262788087982),(1494,486444291670458436),(1495,567044850418962585529831628948),(1496,314470321470415540720478142508),(1497,122113314269300151913250857),(1498,1121523316177797284),(1499,1148546013587726503),(1500,12953493661),(1501,572019280922140720),(1502,9187564022331298021533),(1503,1612356293946564678),(1504,12148048025),(1505,23958069268),(1506,812178135063551577742605942825),(1507,121509860581509),(1508,9335137994714264248482),(1509,15237839365078973718615),(1510,846777897163571353),(1511,508966136084504593),(1512,596756619291453104131033809056),(1513,1071953480082833553),(1514,127005942497455),(1515,139104060448956),(1516,61146779985817524438604509915531132972),(1517,8117414171977224265876),(1518,1139548160853319868),(1519,1080981565830127687),(1520,1044962122310688903),(1521,38388006967749041380261936),(1522,8560320698771720708229),(1523,9408961004756541431905),(1524,1022420481855627428),(1525,732891333300500180891036860420),(1526,180327490813969),(1527,1022418282630906004),(1528,8855419053362740609158),(1529,8892199939423304171680),(1530,1040432680938946695),(1531,1612349146651090982),(1532,8855365009064546492550),(1533,197365088960548),(1534,1135012671898640540),(1535,8276168942867422884375129521487938),(1536,17114808431),(1537,1076486767128232104),(1538,8892371100950639263949),(1539,1139547059999326365),(1540,24763826246),(1541,4685981958110806671377),(1542,13577375657532561612848),(1543,1080943079768596521),(1544,869295894897623190),(1545,66497856797758229383905413),(1546,15089733919008555704326),(1547,1139531664621265005),(1548,8855301943827497287845),(1549,139104865722574),(1550,9408978992213794398370),(1551,77077913403060406514368657),(1552,8855473062466562695209),(1553,6494006103054195196039),(1554,8855464055267173736489),(1555,123708011643056),(1556,12953493639),(1557,1139516821281816738),(1558,1135011022027219100),(1559,4686022469615054446621),(1560,140203705958566),(1561,56630687506454),(1562,1148550411030200482),(1563,12349513881),(1564,1130533264211607716),(1565,9335115476717939490980),(1566,72845898136035275568423069),(1567,7121271970451707658397),(1568,8228184702363708260488),(1569,12953493654),(1570,1482905),(1571,106115490054289),(1572,15385147566807594008612),(1573,180327491051588),(1574,8301904129064128757917),(1575,17114833118),(1576,76472970796818191319736488),(1577,210015244632155),(1578,1139540462862303411),(1579,153933574250501),(1580,1441214007528095785),(1581,3023129),(1582,1116998822943662096),(1583,1026926828717899792),(1584,83020040822809),(1585,1720444884831576111),(1586,1031432627436011654),(1587,14429913266),(1588,139100838273117),(1589,981897982156251301),(1590,106115490029732),(1591,1080994217999442092),(1592,9408956492909435797708),(1593,31133049881308641494245398),(1594,43985162936340),(1595,9335137989765656592546),(1596,999887088273989767),(1597,108313439338637),(1598,88514981232656),(1599,1013431976714698897),(1600,24763965520),(1601,15089945617330784911409),(1602,616566985794377865346520776836),(1603,136354408882380),(1604,981897982156210240),(1605,111225344823614089892069413),(1606,8117436690524915531916),(1607,869298094323663008),(1608,139104932602013),(1609,1135032458006888515),(1610,14020097521898996146236),(1611,1139548156356477085),(1612,12349489191),(1613,1711436584052031547),(1614,990910122031710233),(1615,15533280033379619045417),(1616,136353871487108),(1617,72846082454832482526281868),(1618,136354475475031),(1619,487303126926414804873430394193598350737452),(1620,127558852722851),(1621,8892267488468502978700),(1622,8560320695473521459333),(1623,180326417072145),(1624,1333127614860410897),(1625,195720251220004),(1626,9408924967160811790498),(1627,4612235513111626752041),(1628,1333122117302255623),(1629,14020966716625669070893),(1630,1711436584052072507),(1631,1139543212245352635),(1632,1612345298024325127),(1633,139101174407316),(1634,106115020243110),(1635,1603340847884836932),(1636,14611406631727425667101),(1637,1148557009375502524),(1638,140204511731887),(1639,14429864102),(1640,16711999657),(1641,8892362066260640735394),(1642,25636626539),(1643,77078356174455570609537186),(1644,17174928949298963580261243782165499844657803986687767745994777),(1645,140203907670238),(1646,1612345298225651719),(1647,120960709066900),(1648,120960708673605),(1649,126457864577158),(1650,140204712886381),(1651,9335137996364538290321),(1652,14094897809210108289103),(1653,14020088513049668231213),(1654,1441221708136063035),(1655,1085469776657268881),(1656,19949194611138482535448580),(1657,108312969494662),(1658,127005539819670),(1659,1333088032240345093),(1660,8892362069009084203158),(1661,1333121018260430853),(1662,1950156505252962340),(1663,1771072098453726347284),(1664,216195324518277140),(1665,14094897809208564785231),(1666,1139528916379541661),(1667,11363649242107862130708),(1668,153937466564615),(1669,1148557009375469749),(1670,8892262985418631422092),(1671,1085494518219399313),(1672,1022594089162317431762280177734),(1673,11945697303),(1674,9408924963312520937629),(1675,9335178530957926088861),(1676,53332488167446),(1677,6789203482401191436310),(1678,14905446628855839596585),(1679,1085495069049110703),(1680,7563903741933061734533),(1681,76775645027646455489872070),(1682,572025876515250217),(1683,176480140083262),(1684,1445725305884565583),(1685,572025878663102524),(1686,1121495819930492953),(1687,140204713058511),(1688,184668477859242006),(1689,15089828501747556081668),(1690,11363757328497979400217),(1691,216195324652494870),(1692,6789217032784438435865),(1693,13577366650332836921392),(1694,3579082725447514112020),(1695,869295895300292753),(1696,193522435891229),(1697,1085473625552068770),(1698,9187347842952919793812),(1699,508960085884715025),(1700,53331682861076),(1701,127005942497415),(1702,99135606872502593243889668),(1703,122607895888033),(1704,114859316620751259287593005),(1705,4612122911576070422557),(1706,2941209),(1707,210015244755054),(1708,66498484090639526938181777),(1709,140204713058509),(1710,6789217068525882196125),(1711,9187564042126802657476),(1712,6493974569610130817159),(1713,1711436585125765173),(1714,517249969098023311461261407400700556984364),(1715,1121476580557750358),(1716,508963389251969091),(1717,7424248318089935559899494610419758),(1718,136904768807075),(1719,13209454080476299665487),(1720,122414069709929195430363142),(1721,7674638256168252850309),(1722,628946084066479763373568934022),(1723,14020088513050138124341),(1724,23623114769),(1725,12349390871),(1726,12348350487),(1727,38388006967749042118557776),(1728,1139548160853319900),(1729,9335137974922450845856),(1730,1914160141344555088),(1731,508967237542608944),(1732,139103120875677),(1733,9408924972108614082722),(1734,56631359103056),(1735,188024743452694),(1736,9408979020801700724898),(1737,563003285909954620),(1738,1612350795918622799),(1739,4169459609949858037808),(1740,68915560935102388437680260),(1741,9335178527112722612397),(1742,9335178522162772713645),(1743,120960977502356),(1744,136905372786872),(1745,1139543212379906212),(1746,227054990278678),(1747,136905372770488),(1748,1121526065091354820),(1749,911199133069738041490151178309),(1750,1121523316177813639),(1751,16711590023),(1752,1761443),(1753,21104030009139818081447655068085469228),(1754,188023401275414),(1755,140203236196527),(1756,1035929081311772840),(1757,12349259815),(1758,869295894025183377),(1759,140204712665245),(1760,6789203552227763978280),(1761,122060220809414),(1762,136904701681848),(1763,6936846554941240811728777253167108),(1764,1148557006153908397),(1765,4058747620859629322262),(1766,1544791303614152742),(1767,7121289991448763318417),(1768,27649507398),(1769,1603340847884836900),(1770,8228238735114278961292),(1771,563012082338471996),(1772,1126026915805282482),(1773,4612194980714980483113),(1774,16710893635),(1776,140203907596463),(1777,88520953921552),(1778,1148550411231920273),(1779,1013423727357198486),(1780,63475837468670134038831197),(1781,140203706294479),(1782,140203907621071),(1783,14499438108649850052614),(1784,188022595969046),(1785,136902151127063),(1786,139104999710877),(1787,1031445275040972933),(1788,17114710241),(1789,77077876473537965256343709),(1790,17114734799),(1791,76170812710020874381303895),(1792,1603336999258103813),(1793,9187347846801680384133),(1794,1607818055877165076),(1795,37783101313557161721536541),(1796,15385147558008749203492),(1797,1540287703248216083),(1798,30528992813381748808515604),(1799,1612420065151172678),(1800,1040453574143393927),(1801,9335137996365948010660),(1802,16912687228),(1803,9335174030110769250472),(1804,197369250111570),(1805,1139548157295960173),(1806,1013431975908999325),(1807,3726634145196720463891),(1808,16712081577),(1809,17114472655),(1810,1139543209829220505),(1811,1657386792661819409),(1812,1121523315976618153),(1813,2695489),(1814,13577312605486631624745),(1815,16712007873),(1816,1860043277530087462),(1817,572017632325795902),(1818,72845344589573134576918664),(1819,136904768495797),(1820,1117020816129425449),(1821,4649056922773817270316),(1822,9408979018597308047440),(1824,1148557009375502556),(1826,127005741097110),(1827,1033125766064871882756),(1828,32040297616812779986280454),(1829,98967322140813),(1830,76472675441733133644497041),(1831,1441220604597878837),(1832,66498483964537087903039633),(1833,4612194980717128286268),(1834,1144046262788145329),(1835,1612349146651181143),(1836,887308094182588581),(1837,72846488535441619373424808),(1838,1612349146651205719),(1839,108209708004949294739423255),(1840,127008962560169),(1841,136901345706141),(1842,47834057613334),(1843,99516138307731),(1844,1085494519158989007),(1845,14020088513049064284205),(1847,131957436235919),(1849,14905541226988472623148),(1850,463926292795146262),(1851,153943977402393),(1852,563017030140698653),(1853,127005942497449),(1854,950360688592978068),(1855,9408979025199747088546),(1856,1148557008368713906),(1857,999917327729533082),(1858,1720444885033427047),(1859,1914091971422199856),(1860,1585335794821365789),(1861,193520556802065),(1862,4611978781542641246228),(1863,1031446924644434117),(1864,12550865062),(1865,122406174444903459155132420),(1866,116010825990183),(1867,188022327025683),(1868,131957302001805),(1869,1135030266232430748),(1872,292763115253375001),(1873,828760194884083799),(1874,140204377366732),(1875,5111731788486024704943514876805252),(1876,270245117116489748),(1877,74961813094416702725914684),(1878,1148555359436914863),(1879,940942028867029695485570416676),(1880,15033639008),(1881,792729752825872495),(1882,1612356293946564646),(1883,8892344075503711551645),(1884,1657386790648406055),(1885,15385071001762416369684),(1886,4686022496006085288016),(1887,103366367436633605014601732),(1888,124809335308436),(1889,23623114829),(1890,136900472651816),(1891,704536),(1892,16710811672),(1893,136905304703000),(1894,1445688469291941924),(1895,4169401036213244305413),(1896,1612345298024448007),(1897,216195324518277142),(1898,8412679160296561352741),(1899,5152328797761643523430703074508974),(1900,262470492037476332790507159556),(1901,139104060407987),(1902,864795044384989340),(1903,125906699329705),(1904,13503521126143398363185),(1906,990907379897245829),(1907,124807187751066),(1908,1612345298024652847),(1909,1337602078235050020),(1910,106115221553297),(1911,1333121018596032553),(1912,193528878342224),(1913,1261055726097432583),(1914,17114833121),(1915,8296352310013454361379438493581316),(1916,16711983273),(1918,309519165997544756919495245870),(1919,140203907670241),(1920,1612349146651090995),(1921,15385134050510213890067),(1922,14020088513049668362285),(1923,1062975421308903557),(1924,10921796606004346257414),(1925,1507491),(1926,1337602078234935316),(1927,193520556802127),(1928,508960088569380912),(1929,15089914069593136472110),(1930,1860056472005304382),(1932,8117414157133615939717),(1933,2150190453584401461496005454520324),(1934,7121235941654688694429),(1935,202326246514768),(1936,106115489857585),(1937,7895909108658213396501),(1938,13577312604387119996945),(1939,11363649248705133256724),(1940,8892199941622528893090),(1941,106114013405334),(1942,106114818711702),(1944,1333091880732368901),(1946,1062977070778040541),(1947,11363487112520941248532),(1949,1333125416105615396),(1950,118209849376915),(1951,7305658333200229924999),(1952,210015244230715),(1953,14610330271413866733609),(1954,1216014784571498502),(1955,9408965499558397477014),(1956,51177427936563469212387985891740778502),(1957,140204511731943),(1958,180325745983495),(1959,9335183037310225391812),(1960,1148557008704356527),(1961,1085497268072390852),(1962,990910129280024709),(1963,1031445275376517253),(1964,981897982156111924),(1965,12349390983),(1966,13577312604387119996969),(1967,596756318056275521535634677900),(1968,572025878662783005),(1969,1080952428771672092),(1970,106113677393948),(1972,140202632216729),(1973,188022327394355),(1974,8301904129063793213597),(1975,16845832358),(1976,14020088505352482988085),(1977,7896017197252722999317),(1978,14905446628856040955950),(1981,508945242477723665),(1982,1603338098971279396),(1984,6494042131851214160008),(1985,267426182052009764086845087780),(1986,1148557009845280961),(1989,68010120926460533521105029),(1990,17114603699),(1991,140204712755296),(1992,3992252636027388420945029496366954374639050772),(1993,13577312601638340788271),(1995,9335174030110903541857),(1996,123155436830816),(1997,3210003713941840248852),(2002,1540332233469509671),(2003,180326417088529),(2004,8892199941622662971552),(2006,16644235396),(2008,76775645027646455489609894),(2009,1062977070777999524),(2010,136354811256985),(2012,9335183032362221281449),(2013,626470506366834265832541364386),(2014,1117016417277452433),(2015,136354543165644),(2016,1139543209829220509),(2018,69826572378191),(2019,13208440781556264263750),(2020,124809201172684),(2021,9335083946569658286237),(2022,623994323909329235073576566948),(2024,115465993148859566883962927),(2025,3210003713942108708886),(2026,202867479183377),(2027,74961592098329420035760278),(2028,1657386792527716400),(2029,122113314269304002955452476),(2030,136904701190294),(2031,2150158273491163044391430960373764),(2032,77078245453459833968918678),(2033,14161477798),(2036,169876224393236),(2038,4685981958110806933526),(2039,4169256927621164466193),(2043,837764099563724943),(2044,122113314269304002955452469),(2047,508967238280945744),(2048,72846340961457692071968918),(2049,1035907085978312785),(2050,9187487456185803374688),(2051,117661570228367),(2052,1121528814003601508),(2053,1148557007965921437),(2054,508960085884698641),(2055,8412584593501418913808),(2056,75264155698159163523211305),(2057,732894659322518378691472687110),(2059,1139516820946174097),(2060,8486371572000918749352),(2061,131403988983958),(2063,1080995317645164711),(2064,1139543209829376169),(2066,837764099563708551),(2068,1612476699126849623),(2069,13208377720165559361615),(2071,732918840864546050615185580068),(2072,12953444505),(2073,1044962122512343215),(2074,30527332525343723177058326),(2078,1139548159376588957),(2080,6641530511650326749316),(2081,614084758006532751171349880980),(2082,15235219606),(2083,11363433067675876753413),(2085,9408979020801432109213),(2087,140204713115889),(2088,596758434119231254397359390888),(2089,71335183677961894102442152),(2090,1333157305701015593),(2091,76473819441645366543745186),(2092,1148557009308401838),(2093,15348082927576656674823),(2094,1139548160047816861),(2095,9408843893572164190248),(2096,136902083346496),(2098,3726535066004918345753),(2099,136902083084312),(2100,1540287703248429078),(2101,62128916733972),(2102,13577871053489693007913),(2103,8781695141208057888974),(2105,279807093676109723846278717476),(2106,8818007591876693639190),(2107,999908529421860999),(2108,4169401047208830509092),(2109,72845455396146612939227281),(2110,193520556679197),(2111,77078245453459833968918681),(2113,1441221704109383721),(2114,9150274191577006022788),(2115,1040455773099253903),(2116,8781695141208057848015),(2117,9335137989765186732189),(2119,16845684886),(2120,122113314269300151913152556),(2122,1022423230634647712),(2124,1148554809681158351),(2125,8302034753246746378385),(2126,9150598491436335333533),(2127,9224371956933029675195),(2133,17047494782),(2136,125358352932996),(2139,7748752016770491292439080270831660),(2140,4169256917176542240788),(2142,51177428023221085793878941840464576518),(2143,131951663906868),(2144,626472621691924644777175490580),(2147,122113314269300151913250860),(2148,1387141674538803220),(2149,8117414157133615865989),(2150,140204713115744),(2151,999912927468372113),(2152,136904499298400),(2154,136900472733736),(2156,7637744768021169315976),(2159,16845684759),(2160,124830114099726115526074390),(2161,106114684493969),(2162,1441187617906696221),(2163,311995045965322454789477769260),(2167,5152328794134201734075790463737992),(2169,13135468944695325073413),(2170,123314344747334449559617602),(2171,9334863232799689334808),(2173,1044961022799651021),(2174,72544109497576526230200526),(2175,180326819881028),(2178,15503605895),(2179,180324604747781),(2181,10884840047670129270790),(2182,1333127614860394513),(2184,5679337152260212272467214726275078),(2185,8855473088856519794752),(2187,1117024664419295319),(2190,1860087811240943703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7567ee84c31cc1 0x39ea000c4cb0001 0x1fa445281ef860e 0x42a988cb0cda) (w 0xf3c527471b89aa 0x2bd657a87e988c6 0x349465b899b092a 0x230c4678679056e)) (q (w 0x230426888c90b9a 0x2e5c46c42b78a7a 0x20d40f788a5056e 0x167c46584d11192) (w 0x1c6c26588c711a6 0x1354000866d0aa6 0x234c71088a48003 0x20d43858a99056e))) (q (q (w 0x2bf20f7c8cb09aa 0x95215bc46307a2 0x1da450887a51546 0xadc46183f50ec6) (w 0x157215bc4d11192 0x153c15b84690bae 0x134446485cd169e 0x15762318582856f)) (q (w 0x15742008d331865 0x2d3c15b83bb077e 0x134446488c3119e 0x157658d86d6856f) (w 0x382c3c787070c8d 0x233c27984010aba 0x232415b84ed1186 0x95238dc5cd09a2)))) (q (q (q (w 0x2eb43b185cb1422 0x230c38d8ba9077e 0xadc27984ed0a9e 0x95626888c90b9a) (w 0x237412a84631b19 0x135441a84cb118e 0x233446584d11192 0x23220f7c1ef0002)) (q (w 0x20d212ac4d114a2 0x2fec72b42b7930e 0x1afc17a85fb039a 0x1994336854d0332) (w 0x22942f18d5f0aea 0x14b477c85471eb2 0x169415b80e71bfa 0x43fa12ac25511a6))) (q (q (w 0x1d8c3238113003a 0xdfc66c401d8dfa 0x118c00e898d1e2a 0x3494527882308d2) (w 0x173446188cf114a 0x232429e88c1106a 0x21dc67c401d89a2 0xa8c54142b7860e)) (q (w 0x1f7c23981bb102a 0x39c08080fb168a 0x169426888c9056e 0x2a64469801d060e) (w 0x20d446e825511b2 0x7bc00088cd09aa 0x1b45a540018e16 0x7be3108266803b))))) (q (q (q (q (w 0x9561138aab151d 0xade263858d0d89 0x1a5a29ec4630a81 0x1076279853b083a) (w 0x16367b688570469 0x1cba139c5d304e5 0x3ee435545cd89e6 0x1c2e27689c08c8f)) (q (w 0x446a471b883a 0x1f7e22b88d08003 0x290240ac9ed18a1 0x2bc400048358cf2) (w 0x22961b1800090ef 0x32aa460c41f15ad 0x22c0b3815f027e 0x2e741468f80827f))) (q (q (w 0x231e2838b5c9187 0x10e2464c4d51081 0x31c2465c4850bce 0x3014644452f8a5e) (w 0x233e7e38b8e919b 0xc92445c88b0001 0x234633a8f0b02a6 0xe7481a8b9d10c9)) (q (w 0x350c804861b0002 0x252c15882b9057e 0x39c4688c031166 0x3baa468c6751e16) (w 0xe740d18aff0662 0x189c459829b2012 0x161c15882bf044e 0xbbc00081cd04c6)))) (q (q (q (w 0x3c2c468897d05e6 0x31f2468c67508b2 0x44c1fb80bf08e6 0x189c5e886fd0ec6) (w 0xe1c0e682630446 0xae400083d31e16 0x261a469c5771806 0x236617988d581ce)) (q (w 0x116446883d311a6 0x884129837a91a3 0x36e412d8b31042e 0x94e1768c032032) (w 0xafc1bdc2991dd9 0x353a129cf0b04a6 0x1afc22c862704c6 0x189e2bb86690d82))) (q (q (w 0x22b44908cb11035 0x1c0c26082230e46 0x39c36181110dfa 0xbb41778c03039a) (w 0x15dc12982350c4e 0x189e0a986c284a7 0x161c33a48d3846a 0xbb417788d31806)) (q (w 0x8d42c38d4e91a7 0x30846c342358cea 0x8d4459894b2006 0x19a436086bf0bf6) (w 0x1e7211ac25311a6 0x1e72129c0e30202 0x123a469c0df019e 0x132c49048dd8772)))))) (q (q (q (q (q (w 0x294605c8a569483 0x1b8a321c64320a5 0x13a2541c9af160a 0x14c46e144e98a42) (w 0x57422d815a8a43 0x2a6617b800088b7 0x1e7256bc2b51e05 0x1e7257ec10701fe)) (q (w 0x3ca480c4b0581f6 0x10401f82f2962f 0x2d2e65a8000807f 0x25aecc450001) (w 0xd8c40a4b8f9772 0x99a17bc2f72042 0xe0a1b1c1e3010e 0x2e745ed48158e8a))) (q (q (w 0x2eb60b4828f1a86 0x1e5a5dcce151099 0x13cc6d94bd19d86 0x2056394881497b7) (w 0x166c2a98fcd1769 0x12c0b04bfb8386 0x2b3e56783929843 0xb1a48fc0c1123d)) (q (w 0x20143a187891ed6 0x8ea628cd571016 0x36ac625423b82ce 0x154c1f485fb08e2) (w 0x420c3994c718b36 0x1d545ff8f371732 0x2a7c2348a011352 0x352437f86fd0e0a)))) (q (q (q (w 0x3dd45d94cb18226 0x3b0c5ff4bb3a106 0x1d5469489a90f4e 0x1b4c36b8bb30e9a) (w 0x2c6c65880c10172 0x256c48784cb124a 0x18b42fd85771963 0x154c1f4882f12da)) (q (w 0x22f403180010b36 0xc1c6698502996b 0x64426a884d196a 0x6462a9859b1a3e) (w 0x12bc2538acb0f09 0x33cc21380fb18d6 0x190c30a856f0caa 0x154c1f480631df2))) (q (q (w 0x128c00a45038b36 0x17942f1822718ca 0xfa430a8d1f0a06 0x36b2251c59b0aa6) (w 0x128e25181e70db2 0x17940058a3f044d 0x128c6d48c851abe 0xfa477c86151a3e)) (q (w 0x128e031859b0aa6 0x20d404e816710bd 0x28f45f0804718a2 0x66408e84270916) (w 0x15bc32a890319e6 0x2e542f283cd0ada 0xb0415f82e7044e 0x14e46e284a30562))))) (q (q (q (q (w 0x185468f882f0bf6 0xfa477c86430686 0x18c000859b0aa6 0x6460c8859b1ada) (w 0x6b2251d0111159 0x21320d6c2c90172 0xba400a450389aa 0x1e1427186892132)) (q (w 0x2fec10d82170aa6 0x14b408b42e980c6 0x36b41f18bab0c87 0x2fec10b82e90f3a) (w 0x154c1f480631c52 0x104a36cc1910b36 0x132c36c45f78bee 0x240e80888bc8db3))) (q (q (w 0x2abc1c9865b1d99 0x17241ae89030686 0x45da81bb0332 0x1b641e38da900c6) (w 0x303c52f8b6886bb 0x259445c88250686 0x2ed40dd819906ba 0xf1c0e680630002)) (q (w 0x1c2018b350b26 0x132c0c885530b36 0x554360435d8db2 0x30641ae80a70142) (w 0x164c69181e51556 0x6ec01284cb166a 0x43f46d48bb50be2 0x154c2018353078e)))) (q (q (q (w 0x64c1c385390b36 0x29f436c80070322 0x1b640c8859b0aa6 0x154c0ea8e2882ab) (w 0xcc477886a88323 0x18e43f087a7159e 0x24840c884a283ab 0x132c0318155006e)) (q (w 0x5560aa8f9709aa 0x524036832b044d 0x432c64284af029e 0xcc45348e5a86bb) (w 0x141c40b8c7d06ba 0x264c3d388591af2 0x355c40188091426 0x233424d887b0bf6))) (q (q (w 0x42cd83e90c2a 0x23c47cb88ef0cf2 0x18c68f8553105e 0x5542cd85531df2) (w 0x23f440b435d8b16 0xd4c60c85c91882 0x1b3c01282d5164e 0x1e4424d84a714fa)) (q (w 0x27843c28dd90d82 0x2cd42c982e721fa 0x18c0008dc52132 0x23ac29c8191114e) (w 0x32221a9c59b0aa6 0xb5e555868905ae 0x1e141a980070c85 0x64c84c89e105ae))))))) (q (q (q (q (q (q (w 0x18c0848037096a 0x31c216bc59b0aa6 0x20144038a490fba 0x355c16b88f086a7) (w 0x154c1f485fb06a6 0xdc47788eb0b36 0x2d0c83380630212 0x37120aac35d02aa)) (q (w 0x1c6ba42d78606 0x296c11f81c30806 0x166c2a98da9176a 0x55616b815486a7) (w 0x1a3a1aec65b1aed 0x129c2fb8dd90436 0x2cdc1a98403081a 0x4014173859b0aa6))) (q (q (w 0x18c2ab857709a2 0x166c2c881e70b1e 0x172455743538aa6 0x154c5d582170826) (w 0x22bc13d80010b36 0x24dc33c88e11262 0x129c33843c796de 0x296c2fb821b09c6)) (q (w 0x348c0f282e70806 0x134480283c70b26 0x154c2ab857706a6 0xd4e03182d70b36) (w 0xf0c53e82e90f39 0x18d2174c59b0aa6 0x36a42e48c9f0fb6 0x9ec2fd8dad05d2)))) (q (q (q (w 0xb5c4708931115e 0x70c0038b3485d3 0x18c6d48bb5047e 0x14b42a343c7a132) (w 0x2a9c84c82e9078e 0x13442cd855306a6 0x245a174c1550996 0x27dc3ce435389a2)) (q (w 0xd4a1e3c1931032 0x132c17484d5006e 0x385a174c15500c6 0x166c2a985e11e6a) (w 0x3a8411d88608827 0x414430a81990916 0x154c829864d0ade 0xec211dc8e10002))) (q (q (w 0xafc19581e70166 0x122e68f82272002 0x3e6424585e50475 0x12bc25584a70792) (w 0x20fc2a988890786 0xb5c2cd84d50826 0x2d9211dc4d100c6 0x2da440e81671612)) (q (w 0x3a843fe88610eae 0x392c01780251aee 0x32142e485e50332 0x19e411d8da9176a) (w 0x238441f89370686 0x426a84d1115e 0x154c41782d700c6 0x554174841316de))))) (q (q (q (q (w 0x8543bf40258322 0xd0c7294155a196 0x30405c855c8323 0xa043b28c4a8477) (w 0x2552140c3bf0182 0x3d7438187db1492 0xc2388a930ab6 0x443216bc2c30b96)) (q (w 0x2b8a174c27d11f2 0x1d9457f9013007a 0x27ba209c1a30e3e 0x128e7e2848b96d6) (w 0x2662255ce9708b9 0x9b44f744e38cf6 0xeec1e78351067a 0x2bec54d84e315f2))) (q (q (w 0x172c23884f715d2 0x1e7c4c68dc68abb 0x11c45278541079e 0x166e1848a548b1f) (w 0x32407c8bf50efd 0x1cca064c2b901ae 0x66457340d7868e 0xd1e1ae82c881f3)) (q (w 0x352a1aec17f0b19 0x16da2c6c2b905fa 0x30dc42445f784f6 0x161c313461585fa) (w 0x310c71b82ed064a 0x21a22c3c2b905fa 0x13dc68c46279aba 0xb7a31cc93112ca)))) (q (q (q (w 0x18e443480cd15e6 0x2e8c0c98bd51b5e 0x64c66b82fd0572 0xc49840cd8c2a) (w 0x2fd230ac6151172 0x344071879d04a6 0xbf40c98bd51a8a 0x39e431342538572)) (q (w 0xbf449881930cf2 0x2f5447589670572 0x185412985b112ca 0x33617e82b9019a) (w 0x34944cd84ed15e9 0x2ca2129c6791a56 0x449f8ba31932 0x334445c84d1019a))) (q (q (w 0x44a30acecb004a 0x189e200823b8476 0x150476184ed08c6 0x1e9c26a88490a7e) (w 0xd0c16387410e0a 0x25944a9890711d6 0x1b0446886be8c73 0x180438d869a8c87)) (q (w 0x1e9c3fe8d570b0a 0x1d043a189a90ed2 0x19e416387390e7e 0x2094134830c8db3) (w 0x1b641988dcf0736 0x190c4b388351ec6 0xe1c4a989070326 0x3b2c45c81a31172)))))) (q (q (q (q (q (w 0x24fc0d185770c72 0xac42d889651172 0x24c430a82bf0cd2 0x334426880cd0002) (w 0x2f9a186ca41004a 0x197c21046158c3e 0x13b4300850103f2 0x2924530893d03fa)) (q (w 0x1d4450087b3167a 0xe12210c1a30e9e 0x18e64a9873d127a 0x1da438286010c4d) (w 0x1cfc3a084ed09e6 0x1fdc1c2893d197a 0xe4c727826b0c72 0xd0c2e282530842))) (q (q (w 0x132c490888712ca 0xc24181884911d6 0x33400081a3061a 0x24c448389531172) (w 0x13446688025127e 0xc361a1870e819b 0x11c42ad87a50a81 0x386a186c30d1286)) (q (w 0x12cc31e83310cce 0xee43f1851918b2 0x276c05a8f730ea6 0x11c485c855b20f2) (w 0xc3401b8ed51232 0x53a186c00104f6 0x1854644806f18fa 0x128c25988f10936)))) (q (q (q (w 0x13ac27986930772 0x158c1128673016a 0x1ecc4c98ebb1892 0xba442c8413102e) (w 0x1574198833b069a 0x221c477887d0b96 0x236c59981a308e2 0x15dc18688e311ce)) (q (w 0xc0c18480cd19a2 0x104e01282fd0002 0x20f46ed80371099 0x9420988410b36) (w 0xbf40008309019a 0x128e30088808827 0x24f464a8d5121cd 0x1d0c4c983931c9e))) (q (q (w 0x128c3b687650eae 0xa041a1847115ee 0x18560c884ed0b96 0x393c64a8d6321cd) (w 0x1d943ab89930726 0x189e2e583430eda 0x3a415a80b91409 0x18540d486270946)) (q (w 0x172c140834308e2 0x22f40c8c19109da 0x20cc45388ad110e 0x104c45a88a91162) (w 0xc240668cd1004a 0x132c17e80010606 0x185629884c68827 0x16da313c4b51d8d))))) (q (q (q (q (w 0x2a4c42a46398682 0xbcc5db86748c87 0xc000469385de 0x2c2c5ea8af08db3) (w 0xf4724471b8572 0x2c3c5948ed30496 0x33239ec1a308e2 0x1c840fb4819960e)) (q (w 0x373c40f8c25157a 0x19e4509886306ca 0xbcc10d8945039a 0x206407387e70d26) (w 0x238c48c88871286 0x42418684130326 0x334406682c30996 0x8942514693804a))) (q (q (w 0x1ecc4c98a371966 0x1c64784871f0e4a 0x89607480eb0da6 0x237c40d8dbd10bd) (w 0x104c0c98577044a 0x943488c930996 0x172c47e828108e2 0x33443e834f0346)) (q (w 0xcec1a6873c844b 0x260c65944a390fa 0x15dc11284a31e3e 0x89606684710346) (w 0x5a46a388571051 0x128e47780bf10da 0xb2c57f82b11931 0x1bfc3818a010e46)))) (q (q (q (w 0xb0c44384a3021e 0x404a251c1a30212 0x2bfc57182b3007a 0x280439187690596) (w 0x68c08786ff0e06 0x1c8652c8f72807b 0x237c492803d016a 0x64c2bb84a30ffe)) (q (w 0xc3434982250826 0x33416184cb0212 0x249201ec02519a2 0x128e05a88df0e42) (w 0x5a41b28a6d205d 0x221c477886d0fce 0x42416180bf0946 0x1c8c57f44a381ce))) (q (q (w 0x341c0e6873f0e43 0x23bc6f982b105e6 0x39c08482c3110e 0x19a413489e48e7b) (w 0x1eac3f18973073a 0x24943f38367156e 0x39c251873d11be 0x11c40d18413007a)) (q (w 0x4241868693044a 0x334406682c30996 0xb3c764403d804a 0x237c6ed8924844b) (w 0x419c6ed8502861b 0x3340128cd1044a 0x9401e88c9007a 0x135455f882c844b)))))))) (q (q (q (q (q (q (q (w 0x140c43e8331069e 0xaaa251cec9059e 0xe6c865814f046e 0xaae06f8193173a) (w 0x128a192c3250ce9 0x946688413007a 0xf44648225019a 0xb3c456403d804a)) (q (w 0x15044ca8c94844b 0x8d2251c471117e 0x128c11ac32502f6 0x64c54d84f710aa) (w 0xc9641984710b96 0x13b44c684471b8d 0x19e43cf89971336 0x22a445a88bf0a82))) (q (q (w 0x8d445684710b96 0x229c192834f10aa 0x135441982810322 0x22b445488b50326) (w 0xb0c11288bd0b96 0x22c406684130996 0xf66688025007a 0x2a4c2518a1f10a9)) (q (w 0x22b445882cf117a 0x22f46ae86428323 0xae40c88cd717aa 0x37046cc41919162) (w 0x64c0c888a70e36 0x36bc3bf41918572 0xae438d8d9901a2 0xefc276858e844b)))) (q (q (q (w 0x19e452589991336 0x23c447784710b96 0x8d646d88e311ce 0x11c46a48a870e1d) (w 0xae40c98225046a 0x2c7441b4235859e 0x172c2a082250f4a 0x8d44208bb908e2)) (q (w 0x1dfa112c2cf0326 0xae46cc80d10b1a 0x64426a8224846b 0xa060018ec6844b) (w 0x1dfc192c1e71eb5 0x89414044a381a2 0x354a112c0010322 0x238c431827b08e2))) (q (q (w 0x163627b8e068503 0x172c2c6885b05ad 0x1636549882c85af 0x157442c42d785ae) (w 0xa0416b88db11ce 0xae45ea8d5d188a 0xa060c881930b0e 0xa045dc8d3911dd)) (q (w 0x64c66b85870322 0x13dc62487d88503 0x2bcc238885f1eba 0x32457382df0332) (w 0x249400185cb107a 0x161c14088df1232 0x6441128cd717aa 0x132c01e80010572))))) (q (q (q (q (w 0x33440c980250826 0x264c7574003819a 0x218201ec5cb0f66 0x1c7c01e83491aba) (w 0x3e413d82b903f2 0x24a411a8bd501c6 0x20fa064c8af0572 0x64c06440f989aa)) (q (w 0x351438d84a28193 0x23840c982b917aa 0x16c449a40c98192 0x32626589170192) (w 0x1bfc38f8d092025 0xaac7cc41918346 0x19bc5ea8f6512e6 0x21846ed88e10966))) (q (q (w 0x158c1dc887d069e 0x13ac05a88af0346 0x6443d98c491d76 0x21f419d84cb122e) (w 0x20fc0d1892d0aee 0x32400088af09aa 0x24a406685cb19a2 0x64626880250006)) (q (w 0x24d401b84cb122d 0x32426a8191044b 0x13440018025019a 0x376c11240c999a2) (w 0xbf418188e10002 0x24a445780c90612 0x334426880cd0006 0xd0c5b44003804a)))) (q (q (q (w 0x1d4c0f582cf16de 0x68c13c81f90e46 0x37bc70640c99252 0x164c38a82b30a9a) (w 0x3d341e68f091c92 0x734280857707ea 0x2faa066c1a303ea 0x6460878ef301d2)) (q (w 0x2cd45e38ec10b25 0xd43e980671a1a 0x64405a80b917d6 0x2aa406683b9077e) (w 0x67c13481cd02ce 0x1c7c3b281f903ea 0x24b447b85770dfe 0x2ce2066c9170346))) (q (q (w 0x2d94389829d011a 0x6460b3806700d6 0x2b5480082370149 0x3e640f3808517c2) (w 0x17240b381910fa6 0x12cc6bb849d0936 0xee432d80b51d82 0x1fbc0fe82cd09d6)) (q (w 0x33450089931c12 0xe1c0d182c31112 0x135441f80c9103a 0xb3c5b783430b3e) (w 0x132c48b80031252 0x367a0c8c1eb004a 0x13ac1dc8713016a 0x1fbc23f8485059a)))))) (q (q (q (q (q (w 0x3340c88a011c12 0x2dbc1a18ea110c2 0x207426a82cf107e 0x167c26589170192) (w 0x24a40d181eb0006 0x23d447040c9804a 0x22ba064c0030192 0x3912064c0c919a2)) (q (w 0x34c2066c20d1f32 0xbb40e680f901ce 0xae417e80cd115e 0x3e640718ae70332) (w 0x458c80c90002 0x1cc6ea40c98192 0x5ac0058eb70a22 0x134406440cd89d2))) (q (q (w 0x64618b8a468193 0x8363f480c11db1 0xdfc85e89d709cd 0x8961a18aa10702) (w 0x10047398d291c9d 0x30405c86d70da6 0x2c6c33c899b044a 0x8961a18d2b09da)) (q (w 0x63429f899b0e15 0x26a433c8d570b0a 0x3c143fd87a70fe2 0x420c273418d844a) (w 0x1c1c55d42258b8a 0x17242af87bb2002 0x347c82b854d0d4a 0x1464218908b042e)))) (q (q (q (w 0x2ccc41e906510be 0xdc45689191daa 0x167c5338001004a 0xc6d0830919a2) (w 0x1b5c5a98bfe846b 0x3043d989a90f4e 0x340438f871d0e4a 0x2c6c0d18af703f2)) (q (w 0x37bc6a442818fd2 0x3b8432987cf08c2 0xfa42a6828104d2 0x32c458d87e90bf6) (w 0x243c000862d0aee 0x944a1892512b6 0x23bc2818cd1117a 0x167c6548a67046a))) (q (q (w 0xc6d083030996 0x2e5c4b642818192 0x132c65482350502 0x8d6001859f0192) (w 0x140472782250709 0x1c8c3aa87ab127a 0x1c0c38287071402 0x2faa140c5c50dfe)) (q (w 0x38ea155caff154a 0x24f47278393044a 0x1c8c50087a70ea6 0xa04155871f0e4a) (w 0x171475480b90182 0x23cc76a8b330686 0x942bb88ad1232 0x8d46d08cd10192))))) (q (q (q (q (w 0xc2cf8a670002 0x89676484cb0ffe 0x1fdc3da8e0117d5 0x382434d871f20b6) (w 0x197c32d81a31072 0xd0c0fe82b50cc2 0x17ec524844885af 0xfa423186010102)) (q (w 0x1bbc760872b0da2 0x3141dc85d907aa 0x3804545855f1c8e 0xb3405a893d1072) (w 0x7f415a865f0346 0x13dc27984eb0686 0x21142cd82d709da 0xc2441980251082))) (q (q (w 0x46d0822519a2 0x15dc001859f14ce 0x1d7a040c0c9046a 0x3cc467b8ba904d6) (w 0x1c9c51b905b1c8e 0x2043dd87b90f66 0xb5c27984f709da 0xb340fe8661056a)) (q (w 0xd0c0d188450aee 0x167c53380010b36 0x20cc0128841046a 0xc2411280c919a2) (w 0x2e5a040c0031b42 0x31606480030b3e 0x3c1456983cf0a6d 0x25fc20e837f0716)))) (q (q (q (w 0x1ff4062884f0cf2 0x26a43b487a70e9e 0x1cfc3a08a010e86 0x18b42bb80810e72) (w 0x944208839044a 0xd0c0648309108a 0x299c0008da10b36 0x20611a80030b3e)) (q (w 0xb5e3d08803216d 0x27bc06083db0da5 0x24f416688ab0e62 0x13b416b8a011326) (w 0x29dc65b8d251336 0x68c33c83431c3e 0x642184c3ab0002 0x7f4450866107fa))) (q (q (w 0x16ec16b8a01127a 0xc246288cb71336 0x29dc2768d250346 0x64600086790686) (w 0x27045d98a0b1aad 0x2eca16bcd250ede 0x352405583099ae2 0x118c7328d29153e)) (q (w 0x24ec27984ed05ae 0x64453b8b1b11f6 0x2ae33c80010686 0x1d8c39390551645) (w 0x34cc5b641918eda 0x79c3ea87910032 0x15dc4d48b230d66 0x33ac14242d791b6))))))) (q (q (q (q (q (q (w 0x14040fc893d1af2 0x1fc438e87390f3e 0x2aa40c8860105ae 0x238c47388590346) (w 0x18b401285770156 0x89404086791426 0x46d08303046a 0xc2cf80c914ce)) (q (w 0x22c40c688a68157 0x942bb88b51152 0x20433c8cd10c5a 0x36841818235044a) (w 0x167c0648a670002 0x23c2055c0ab0006 0x324001859f172e 0x646500893c831b))) (q (q (w 0xaac12683850e3e 0x10845a08e4f0726 0x68c70f82810b8a 0x22fc4a2891312be) (w 0x89466880250aee 0x167c53380010686 0xc0c055818d046a 0x32404080031b42)) (q (w 0x1d0c4d74003818a 0x2061a4872c804b 0x29e2055c27f116d 0x3592062c4ed0cf6) (w 0x134407c40c9865a 0x63630f8dea81f3 0x139a112c7eb0d81 0x399c00042358f4e)))) (q (q (q (w 0x36e06d80008557 0x1aaa16bca7f1aed 0x141424d8dd905a2 0x146442f42d18d0a) (w 0xeae0058414862f 0x1f21edc27b16e9 0x27e052809f046e 0xfa600a801117e1)) (q (w 0x2fe40a380670919 0x11d417443f5800e 0xff6239882485d3 0x1e82070c0e10001) (w 0x441d54413807a 0x10563018efc8757 0x223c35484e107d1 0x146c1f444318d06))) (q (q (w 0x182c71944498a12 0x13a61dd87728947 0x1446282851507d1 0x1d0c3db87fd05ad) (w 0xb5e1a182c70e7e 0x26ba28dc4d11259 0x3b0229bc0bf1fd2 0xc440004563816a)) (q (w 0x161e33c8aae8623 0x204a2c7ccef1ae5 0x14ac84f459f9f4e 0x19a4751460b893e) (w 0x2152321c3030d7e 0x2e743e38001004a 0x186c72b82b10572 0x153c32185fb1806))))) (q (q (q (q (w 0x22f40018b171166 0x9643983031b22 0x3b121b0c3610001 0xc3c5f94643896a) (w 0x162c01288b08d27 0x96321821d115a 0x1a3a10ec30f0001 0x13dc53c430f8652)) (q (w 0x176419e8bb08653 0x266453b899b169e 0x22a445683d31046 0x13dc01288bf0cf2) (w 0x22c2012c0031166 0x22bc26580250b16 0xb3c762402590aa 0x28aa321c557117a))) (q (q (w 0x2f2432a864d089e 0x22c42d28e170bc2 0x190e43988bd0c86 0x94439830315bd) (w 0x3b12012c4d10c86 0x22bc00188b30812 0x190e01288b909a2 0x17ec2888ce51ffd)) (q (w 0x22fc34186bf16fa 0x134445784710c86 0x2d22321c0251172 0xc0c6de468f87a6) (w 0x21cc524859f0ddf 0x22f4347885507a6 0x22bc26588ad0c86 0x22cc01288b909a2)))) (q (q (q (w 0x1bbc409459f8006 0x1a3c42a88731af2 0x1e8c45984cb115a 0x13444578643117a) (w 0x9445c80030b3e 0x6f41af82dc804b 0x6ae0d58e0c86bf 0x14cc07ec0fd0d91)) (q (w 0x37c7aa459f82d2 0x1b266f480008c87 0x2377c53520bd 0x14d47a3470b96f6) (w 0x1c6e29a90ce8e27 0x231c580836500f5 0x338a03dc40702d2 0x1b459c809d0086))) (q (q (w 0x2c04289473d8fbe 0x19c66f8f57078a 0x337a289c167178e 0x19f456b477f816a) (w 0xacc12689708f73 0x13b472783930cc2 0x26343aa82c90456 0x1bf43828a010fe6)) (q (w 0x3a2a3f1c3430dfe 0x2c6400047eb8f4e 0x58c09c81608fdf 0x1f8c27987f28273) (w 0xaf400047ff8dfe 0x200e6c989c6857b 0x20ca17ec2fd0001 0x22cc00084d51a5a)))))) (q (q (q (q (q (w 0x1f8c08948198006 0x261c0748b1b041a 0xf4c5a8880309e6 0x22a426a88330686) (w 0x229c00188b3116a 0x13b453b420d804a 0x83440c47e38cf6 0x83626588ad117a)) (q (w 0x240ccf151461 0x179c5eb481f9616 0xdae1b58000905f 0x20d8c1b10001) (w 0xb8400042dd85ba 0x20d64be800085c3 0x216fc2df0001 0xb9400042e385c6))) (q (q (w 0x39616180e485cb 0x206ec0dd0001 0x38c00040d181a2 0xc2e185800081c7) (w 0x20dbc1b70001 0xbec00042f985f2 0xae615c800085f7 0x21b9c2c306e5)) (q (w 0xaec00042d385a6 0xd661ac80008577 0x21adc35b0001 0x6f400041b98372) (w 0x7060e08000837b 0x70a18dc2c30635 0xb0c0e541c38586 0x71616181c48397)))) (q (q (q (w 0xdd21bbc2c306ed 0xb6c00043758586 0xdb61b6800085b7 0x242bcadd0001) (w 0x2b9c000485b95e6 0x2206533800090e7 0x2454cc430001 0x297400048b1961a)) (q (w 0x22de60e8000916b 0x245ecb850001 0x2fbc00048cd97d2 0x23d61618c2c91a3) (w 0x2250c4a10001 0x31b400048f99986 0x243e64780009207 0x2489cd5d0001))) (q (q (w 0x36bc00049359a7e 0x25c65f9800092ab 0xaba4bece030001 0x2a0400042af8586) (w 0x265673180009307 0x39622b5c56b0001 0x27cc00049978586 0x275e77280009333)) (q (w 0x24edc2c31db9 0x227c00049e19dbe 0x27965038000913f 0x24f9cfb50001) (w 0xb0c4434a079a16 0x12c62588000910f 0x43da4f3c2c313cd 0x2c540004a0b8586))))) (q (q (q (q (w 0x28c67838000943f 0x251fcc770001 0x1fd40004a419cee 0x291e55880008feb) (w 0x32122fac5f50001 0xb0c01b4a558586 0x29661619040806f 0x2d9252ecbcd0001)) (q (w 0x35140004a5f8586 0x27c64f8800094cf 0x2534cc290001 0xb0c455406380c6) (w 0xdbe1b780009157 0x2535c2c314d5 0xb0c122480f901e 0xb0e6628000848b))) (q (q (w 0x2178c2f10001 0x39f40004a6d9a0a 0x29fe5e0800094fb 0x217bc2f70001) (w 0x1a4c00042d185a2 0x61af80008d27 0xb321afcc11187d 0x3ec3d44a818336)) (q (w 0x145c1f44a878202 0x3d3c5ee4a8b8a0e 0xe1c5994a938b4a 0x2a9e06090469543) (w 0x101201ec3310079 0x57440880850242 0x3eb46fd871b02c2 0xd641714aab8326)))) (q (q (q (w 0xcdc06b42bb8576 0x1fe03f809881af 0x26627084291021 0x1d444c68b2b0955) (w 0x439473943598e9a 0x1dbc3b98359071a 0x2682214c4f509de 0x2bb46848ac10922)) (q (w 0x420c62b837f1ce6 0x34a454f838d21ca 0x3b0c48244298852 0x2a7c4d487ab0de2) (w 0x420c87286fd0e0e 0x268605b89a08957 0x7ac4b18e41059d 0x1aac42e8732953f))) (q (q (w 0x11bc1c88331066a 0x13ac54f827b18b2 0x25a434190e50a7e 0x1f743d5896b1a82) (w 0x117438187070956 0x2684485895706b2 0xd6632c8e78866b 0xd1e5008993068d)) (q (w 0x1af2237c16b1d6d 0x1f2a255c6890a52 0x1a644a484f309da 0x3cea35ec6790d36) (w 0xc5c492485d8336 0x106218bc3430682 0x1b4c1eb8cb914de 0x12942e1475d8eba))))))))) (q (q (q (q (q (q (q (q (w 0x30405c875d1766 0x264c35e44a59d52 0x170e3a6874f1352 0x1a6c6bb84230bb9) (w 0x8d43fd45dd8686 0x33b439987cd0bba 0x12940cd85c32106 0x32e211ac3430cf2)) (q (w 0x2e437c8cdd0f7a 0xa0475481111682 0xc341a182350346 0x1a441c388f3123a) (w 0x129667489ee861b 0x3b222e1c28f0739 0x2a222eec9230212 0x1a9435384490c4a))) (q (q (w 0x3b2449144498d06 0x420c87288528d7b 0xf244eb475d871a 0x5d60ba8a468f9b) (w 0x2c2429c31711bd 0x66c0d0865f0afa 0x3e4a058c2cd0592 0x13dc3f9457d84da)) (q (w 0x178416a4a47869e 0x141428ec51d1f92 0x126c1d54a6f8a32 0x12c58943ab893a) (w 0x26344d489d08937 0x18f462d811293a3 0x22a254fc27d08ee 0xcc462c4ab195fa)))) (q (q (q (w 0x1a6c3178bbe956f 0x1c8c65c4abb8d3a 0x2b2e11d86d70e06 0x26345088b81096d) (w 0x4d21ecc5ff07b2 0x17d209ac53f1372 0x6f417149b985fa 0x2b5e28b8d58959f)) (q (w 0x83256ec4cb1175 0x22ec32e88af189e 0x204c046816295cf 0x4d44da80e70236) (w 0xd047cd84eb1456 0x16944408e17017e 0x20cc16784091172 0x22b400188b309aa))) (q (q (w 0x22ec01288a7041a 0x22bc56e8ae7117e 0x102445940258cba 0x83462788bf0006) (w 0x22bc56e88ad1176 0x1c4445c41358cba 0x146456e88ad026a 0x22bc106802510aa)) (q (w 0x1bba012c8bb0cba 0x435209ac0250a2a 0x2b7445688bf0812 0x197645d80031166) (w 0x4d44d385ed0ddd 0x22b416780250cba 0x1164325413595ba 0x178470b8a2b089a))))) (q (q (q (q (w 0x4d445c80250b4a 0x2b7445685b11176 0x83486a40259176 0x18d2012c8bb004a) (w 0xcfc13b82c70462 0x8362438c7e826b 0x3ad2118c4650c65 0x92c75a464b9d72)) (q (w 0x3ba4653465d98c6 0x1c46292909a8ddf 0x2532409cdb51245 0x113c84448338b82) (w 0x21562f683e8889f 0x1aa2453c4d112c5 0x1a0c82c88ad93b6 0x22ce02e82ce915f))) (q (q (w 0x22e63538c6f0d51 0x9402c80531219 0x144e06f85129177 0xbd23c0c78107ed) (w 0x9245fc10703c6 0x295c76849db93c2 0xacc15a81a10162 0x2c616482cd0cbe)) (q (w 0x59422d8b6713bd 0xc452901893c3 0x1a9a515c2fd0572 0x17842d2856f0cca) (w 0x32e43de8cc095bb 0x246c2a788f30df2 0x2e406089190006 0x1b640f58ed51d52)))) (q (q (q (w 0x245c2ee883d0b4a 0xec37c47bd89a2 0x1bfc78d843495cf 0x2ca4769811104e2) (w 0x247475480c10f7a 0x2464001891b11e6 0x7ac2d286d91daa 0x177441e84d1122e)) (q (w 0x1ef65288afe886b 0x1c1c39381131682 0x1ab42e4855f0f76 0x10d41988333067e) (w 0x3b54832885f0a32 0x169448c86d90a9e 0xc48d88f3123a 0x20f40f584d1122e))) (q (q (w 0x1ef408944358bba 0x157c3dd87070e4e 0x23cc48e89090b92 0x246c2a785dd107a) (w 0xccc19881a30006 0xcce1a0885f067e 0x2b745498851132d 0x283a3dec0031996)) (q (w 0x3045a086ff10a6 0xcc43de89190666 0xe1c0f58435107a 0x30475443338bba) (w 0x1774754883c90a3 0x1ef476a88538666 0x3c8a4cbc1eb086a 0x265e2ee89970a32)))))) (q (q (q (q (q (w 0x2ecc65c8e930599 0x1eec3ab87270e86 0x1ab449385c90abe 0x153c42889971376) (w 0x24743de89191daa 0x20f4001891b11e6 0xccc2ee81eb086a 0x1c9c65c83088667)) (q (w 0x1bca3dec7570e0e 0x123c6e983b90b92 0x412c49387bd0f76 0x146415789191daa) (w 0x247405a80b91e46 0xc48d888511e6 0xccc2ee81eb107a 0x3ecc70b42af90a6))) (q (q (w 0xabc0cc8ed50bc2 0x10d4440843503d6 0xcce7108024855f 0x2a841ce42af855e) (w 0x237c44285e9051e 0x3b54754428f855e 0xda47918e21086b 0x369c1478331114a)) (q (w 0x20f415788df1542 0x3c6c57f428f8bba 0x1c8c59f834b21e6 0x246421a8a010f66) (w 0x44c2c586ff0e06 0x20f4479891d1e46 0xc48d80250bba 0x12b447c434b90be)))) (q (q (q (w 0xa3c15788df0696 0xa3e14785191c42 0xabe5508369157d 0x206a1a5c4771d79) (w 0x249c33b834b188e 0xc48d89bb0d52 0xd2e550828f1242 0x11dc0898c5b0c75)) (q (w 0x17f41bd881b04fa 0x20f44428683124e 0x246c14789210bba 0x206a21acaa10006) (w 0x24844428a9f06f6 0x177441e8aa1051e 0x3c8c21a86a50b92 0x245c1a588a506ae))) (q (q (w 0xd2e15780250bba 0x24845158f2310cd 0x20f41578917051e 0x2c941a584eb0bba) (w 0x9ec2388d86855f 0x246c012834b8bfa 0x248415788df0006 0x13ac4d34357851e)) (q (w 0x17ec0ea8d970b92 0x9413d84711662 0xabc46f828f1242 0x7561ab89270d06) (w 0x44c2bc8e870e05 0xabe13d8b1116fe 0xdca0eac1d506a5 0x88421883e920ba))))) (q (q (q (q (w 0x2df4627852d042e 0xd5e341800320b2 0xdcc7ff85c90891 0x39fc46f4435870e) (w 0x2e7c48b8471086a 0x88410b8921110a 0x1a0c35f82630bf6 0x313c218800320b2)) (q (w 0x17d2218cb7d051e 0x75421888850622 0x255458287ee8863 0x1126147881f086b) (w 0x6dc1888a871069 0xb4c0eb82ec8af3 0x112445a857910e6 0xb4e0ea88850622))) (q (q (w 0x20f4224c0bf20d5 0x1aea2bcc9210bba 0x146406f84b30772 0x3f8c0738a8708e2) (w 0x2a2418381d71412 0x20f4442857910be 0x75414789210bba 0x2a8a2bcc35305a6)) (q (w 0x1f743d5863318d2 0x1b8c23887030e0e 0x20f444288a310be 0x249c2fe81d50bba) (w 0x246c14789210862 0x2a842bc82d30006 0x191a2facb25122e 0x36142ba463b8bde)))) (q (q (q (w 0x4341e481bb0e06 0x221454a80e7150e 0x191e2d485dd107a 0x2d479185191959) (w 0x221454a8647150e 0x249c2fe82d308e2 0x248421880031236 0x7542d485dd051e)) (q (w 0x6d47d9863a8c8f 0x15e42d486470bde 0x3e4408641d583aa 0x9bc38387431422) (w 0x2a8c6cb87ab0f3e 0x305c75e463b88e2 0x191e23885fd1ffe 0xc5c28c8f230c75))) (q (q (w 0x75448c864709d6 0x249c2fe88f3123a 0x246c14789210862 0x17d446f85790006) (w 0xd4c2ee883d05a6 0xa3e23a8f2483ab 0x92107c20f0049 0x11c41fe41b98372)) (q (w 0xc5e23f881085a7 0x24a202ac0550049 0x3c3477743fd8b16 0x291c3d044318346) (w 0xdfc13887328af3 0x420c789838d0726 0xcb4377899e8beb 0x264c50889a91ac6))))))) (q (q (q (q (q (q (w 0x13cc27687d90fae 0x172c2a78d7f0c66 0x18ee2fe84710cf2 0x191e29a8bc71ba9) (w 0x2b52377c3df07d1 0x1bc7df46f38082 0x4fe09f808b1946 0x2e82399c0e1029d)) (q (w 0x134448647d98a9a 0x1ea46d883b090a7 0x228e26a890c910b 0x1ecc24782fd1e15) (w 0xc3d690ff0eca 0x22143c183b10772 0x38843ce4885921a 0x22744428025132f))) (q (q (w 0x1e946bc48858762 0x19dc4498764933f 0x129c3d48adb21fe 0xee42c5887b0996) (w 0x384c3c980030f5a 0x1e742d2856f0b92 0x22141d88cf3076e 0x129e2d288808763)) (q (w 0x24341d888850f3a 0x162416787a88763 0x15be3c982190762 0x1e742b78e211139) (w 0x385c2d2851c8adf 0x15ac2688997059e 0x101420584111022 0xb3e3c9879d0ade)))) (q (q (q (w 0xb3c7108a550b61 0xec41db879d1022 0x15bc20284110816 0x12ca10fc21f0f26) (w 0xb3e05a80bf13c6 0x182a205c109110d 0x41454344118d1a 0x26622680988a3b)) (q (w 0x22aa2b7c00320b1 0x5dc06945898b7e 0x5de2018c0481a7 0xb0a2d8c1730e21) (w 0x288c22842c38572 0xa9e2dd82a688a3 0x1f222c7c0090b1d 0xc2da45bf8b72))) (q (q (w 0x182e2dd89c08b6b 0x5522dcc5b90f95 0x1434537415582ce 0x93e127865c8e23) (w 0xd1a20ac6050829 0x37c32343478686 0x138e27684e28c8f 0x230a1c5c6790715)) (q (w 0x11dc055417182e2 0x11de2d580248157 0x92149c2930049 0xa5c0124295852a) (w 0x6ce0d98024852f 0x920d8c1b10049 0xa7c0124287850e 0xa861508024853f))))) (q (q (q (q (w 0x922d4c5a90049 0x167401245a78b4e 0x16862d080248b3b 0x92183c3070049) (w 0xbfc0124315862a 0xc2e185802485ff 0x92151c2a30049 0xa24012428b8516)) (q (w 0x81e10380248513 0x92101c2030049 0x16c012405d80ba 0x16602c802480b7) (w 0x92029c0530049 0xc1401241b7836e 0xbe617c8024860b 0x92102c2050049))) (q (q (w 0x75c01241ff83fe 0x7660ec802483af 0x920edc1db0049 0x77c01241e183c2) (w 0x6d60da802483bf 0x920ddc1bb0049 0x77401242018402 0xc46188802483bb)) (q (w 0x92104c2090049 0x7ac0f440258416 0x71e0f581c683d3 0x7120e1c1eb0385) (w 0x7ac03041c583d6 0x82e0f585b280c3 0x17a2d5c1eb0b5d 0x7ac18d405f83d6)))) (q (q (q (w 0xc6e1a187fe83d7 0x7c22d7c62d1735 0x6e42b845b38a66 0x15c411f81c28cbb) (w 0x77c2c947938ada 0x382453282cc8b27 0x13ac32d873a8f93 0x15cc2e4869d0d32)) (q (w 0x1cee4c987c90332 0x1f2e15c82fb14b9 0x25723c9c5a50f25 0x1404777893d0072) (w 0xbca280c1a315fe 0x21ee0ef87ff85fe 0xbcc1cd81d71739 0x221617f81051446))) (q (q (w 0x221e15082ff0745 0x288a449cba7218d 0x39c0b48bbd0606 0x1eb41e9879d097a) (w 0xc0c1d148ab8006 0x35e43f282a502f6 0x5c455898d0f3e 0x1e7410f86791426)) (q (w 0x19d200bc2190f52 0x3a9a3f2c477062a 0x3f8c2028adf14b2 0x14b40e68f0b05e6) (w 0x1e4c3c189010606 0x1eb400b87990fca 0x1e743c8890d0006 0x87c34883b70762)))))) (q (q (q (q (q (w 0x1f4c10c87a91146 0x175c16b401790a6 0x24043f484011e36 0x2b2c1e98b510b8a) (w 0xd0c0d1885115ee 0xe9c202c7930f06 0xedc1d8879d0efa 0x214c3e982190f52)) (q (w 0x87c00b88a30f5e 0x19d22e2c0030f5a 0x1e742e2847788ee 0xc3d68405060e) (w 0xec43ce877d074e 0x1ebc10c87a9076e 0x214c3e980171146 0x1bf200bc90d043e))) (q (q (w 0x1e0c15c8a411796 0xbf400187ad1b4e 0x228c3d7879d002e 0x24346b3890d0433) (w 0xe9e24e8a42843f 0xec60ef85a10049 0x120c3ce80df07e9 0x27412180a7010a)) (q (w 0x6d4012409d8a1e 0x442c72f4243852e 0xa5402c80a6876f 0x77410f43f580d2) (w 0x17162d3864e880b 0x193e34283692079 0x210a3bec607136d 0x1e46001878389aa)))) (q (q (q (w 0x1e4e14b828b044d 0x41b23ccc1d705e5 0x24cc4b186ad08e2 0x20243e288ce8f5b) (w 0x100c60386428f5f 0x77c17f82ec8fa7 0x44005821e90a7 0xf0c2ba400b802a)) (q (w 0x12c3f340118bc6 0x562c982ff166a 0x2d44258e8d11d9 0xa842d386549157) (w 0x395c600896a9187 0xbfc1d248cf93f6 0xb3443583310282 0x1f1c3a180b51a6a))) (q (q (w 0x248c3528969119e 0x5062a686651096 0x28dc1d2cb89104d 0x233c0a087c5053e) (w 0xb54332854d1d82 0xf4c26984070806 0xf0c2648923129a 0x10b446189630a16)) (q (w 0x209a49ec4d1086e 0xf4c14f88cf0ed6 0x3b040a0854d0cca 0xf0c264892309a6) (w 0x10b446189630a16 0x309a0a0c4d1086e 0x5042b982050406 0x134421b83c3129a))))) (q (q (q (q (w 0x21fc4b54141927a 0x1f0c4b488071d0a 0x30e42a688cf1876 0x258c0a081990ae6) (w 0x253421b842d1186 0x142c1e184c91246 0x21fc141414189a2 0x10e42f189630407)) (q (w 0xf0c26489230906 0x322102c4d10a16 0x302c7e28961049e 0x25a443f896b0cf2) (w 0x105c2e4842b0bda 0x1ffa064c90b12ae 0x3fb42c080e7039a 0xa7e4a683d30bfa))) (q (q (w 0x23142fd80e71705 0x151414f896b1bf2 0x14e44de80c90872 0x18b41c3894d07a6) (w 0x26a4508898d08ea 0x1b044fd896a8193 0x15cc61c85450a9a 0x3242f881b50872)) (q (w 0x1d943b189931422 0x209c4a683d3074a 0x12042f188c28193 0x21c0298b86836b) (w 0x3441438079043e 0x4407887706c2 0x15cc33688cd11a2 0x10e40a081b90616)))) (q (q (q (w 0x134444e83c30a16 0x30e42a688ce8003 0x1d8c0dc8a110ae6 0x3ef421683a50192) (w 0x25341e984070002 0x142c1e184c91246 0x626881b512c6 0x284443f829f12d5)) (q (w 0x209c1d284750ec6 0x1544102894d07a6 0x258c000842b0bda 0x142c2648923036a) (w 0x22f2000c4d1129a 0x60c268889d1532 0x50614680a28193 0x253426482031245))) (q (q (w 0x178c215896309a2 0x44320dac4d10a16 0x1db42ba87270332 0x209c31683a50416) (w 0x70c5c780788407 0x3b9c7d442058056 0x1e40bf81450276 0x8142b98ec10052)) (q (w 0x1b8c6aa857a80f3 0x15cc48185fb0a9a 0x8f4120865110d6 0x10e403c829b00ee) (w 0x227410189630902 0x134c425800107a6 0xf0c2648923129a 0x1de0da84d10a16)))))))) (q (q (q (q (q (q (w 0x29ac17a88f503d1 0xa9444f8a590742 0x15cc105866d1d82 0x62426884d30aea) (w 0x70c06440798306 0x10e4037807100f2 0x6d403b848300d6 0x142c1e1889d0002)) (q (w 0x158c680400189a2 0x258c105827b05aa 0x1de1e184070806 0xfdc278843d0f01) (w 0x28443b48349026e 0x1c0c4b4870d131a 0x44c41786ff0dfa 0x14e420b80b505b6))) (q (q (w 0x18b41e9890b12ae 0x3264c6896e80f3 0x7d209bc1130dfa 0x1c1c39381111a26) (w 0x1b5c3b084190eda 0xd409b80bd016e 0x12cc249849d076a 0x70c15c807700f2)) (q (w 0x242c44e85570332 0x212c00088ed07a6 0x1324491894d09a6 0x1de268850b0786) (w 0x395c1fb843f0f01 0x4dc5088769092a 0x2d408986fd0e06 0x82c2a68ec10c5a)))) (q (q (q (w 0x21ac03b85750ae6 0x10e4032806f00e2 0x255c29c841700d6 0x248c4a683d31216) (w 0x212c28583c30992 0x120c04a84d109a6 0x2cac5aa90fe80ef 0x1e65ba87511492)) (q (w 0x7e40e8801f1a99 0x1e245308e0b03ee 0x225a09bd0ff07a6 0x149c3628aab01be) (w 0x18d460685fb12d6 0x4ee0be8963129a 0x4ea09bca49026d 0x1e443581370fb6))) (q (q (w 0x17b44b1896904f6 0x105c03b85c90bc6 0x4476890b0aae 0x248c4a684d31096) (w 0x134428583c30992 0x80c2e4828e80ef 0x23b4491894d07a6 0xd40414079904e)) (q (w 0x1cc37383a7043e 0xd0c435873101c2 0x20bc4b483b3174e 0xe44198831f04ae) (w 0x110413c895716d2 0x10e403280970136 0x1e44b184810bc6 0x4dc3a886e90fb6))))) (q (q (q (q (w 0x155c03b882704f2 0x2534269884b1216 0x142c1e184c91246 0x1de268800111da) (w 0x6e435288ab12d1 0x15d43328ec10332 0x100c2f185a705aa 0x142c1e184d3080e)) (q (w 0x1e603b800109a2 0x9dc13783232221 0x4cc1c9838d01d6 0x1b7c3a7886b021a) (w 0x1d04500806f0e0a 0x255c7bd82cd104e 0x1941e9884b1216 0xe9471583388107))) (q (q (w 0x21ac0378133904e 0x6e41a18083017e 0x20e1e9884b0332 0x284459583b70219) (w 0x4ee1e9874d0ea2 0x19b407382f905dd 0x2e0c25d8ab4828b 0x1bfc37e8993131a)) (q (w 0x4ec1c98145021a 0x242c068821f006a 0xd2405a854d07a6 0x56c1978ff6821b) (w 0x29641bb80af02e6 0x1c4435810d01ca 0xa47bd882700de 0x30e43368ec1016a)))) (q (q (q (w 0x212c44e80830ae6 0x248c4a683d309a6 0x1e44b1807711da 0x428583c30992) (w 0x1fa014c4d112d2 0x2c3c3b680e70dda 0x3ef441383a504fe 0x1c623085490a8a)) (q (w 0x10e401489a70505 0x23b403c896300e2 0x212c4a683d30002 0xf0c264892309a6) (w 0xa620384d10a16 0xc841bc89af13b5 0x9bc2e08385063a 0x1d0c5ba838d04ee))) (q (q (w 0xd244ab87fd0eae 0x1c64b488ed10d6 0xc746b1837913b5 0x3024319407f92d2) (w 0x1fc4f782a908ca 0x255c5ba827704de 0x25a4476886b1216 0x20e2ff823080ff)) (q (w 0x1d6408980bd0831 0x2cac3ee80830ee6 0x1fc3a887531492 0xf4c48589570aae) (w 0x1c434e84f110d6 0x25a4476886b0692 0x12cc17c8a7c80e3 0x19ec6bb81b901c2)))))) (q (q (q (q (w 0x1fc06487f080ff 0x13442648923092a 0x44c883841880ff 0x1f7404187730eb2) (w 0x1fdc3fc87071492 0x1cca057c3d30ffa 0x32634e8f710662 0x5f41fb84650f2a)) (q (w 0x242c4ab8539074a 0x5f406440e5825e 0xa3c04188270f2a 0x4bc48589570a72) (w 0x1f6c52480e48193 0x1c403f80af0192 0x212c48589570aae 0x132449183d309a6))) (q (q (w 0x17c4268896911da 0xa42e485ed0aa2 0x258c03b894d082e 0x142c1e184d100f2) (w 0x3eb417940018002 0x161a038c1dd0053 0x45c413896b04fe 0x10c023800d0142)) (q (w 0x101c2018593166a 0x11e2ce89630aa6 0x80472a8a1904a9 0x41bc59a804b2066) (w 0x25a40ef8593008e 0x17b42a885f10376 0x43ec32e85710b92 0x2274201859d05aa)))) (q (q (w 0x101c0bb84c90aa6 0x11e1e184d10002 0x298439d8e9503ed 0x1d3c3a880e71402) (w 0x25a41a18c590e5a 0xe1c2a981eb0816 0x11c031827b1096 0x134c1e184c91246)) (w 0x101c000817712c6 0x4789a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126459206967501),(1,2040039),(2,19949194611137382822494212),(5,14631420108),(8,1085495068914720932),(10,574474002033391397287658618920),(11,80273342496821),(14,72845455256526777952116878),(16,515044718533180521813973803150),(18,8560081975006121230376),(20,136351791235204),(22,1130524462682316933),(27,1139537709519003701),(30,15385435806530399936548),(31,12349153415),(35,125909182554177),(41,79723788034088),(42,84121834545192),(44,79723788017704),(45,84121834528808),(46,84122371432488),(47,684622468900487209),(48,83572548509737),(49,15504023604),(53,8707854109071897665669),(56,1116993871718416424),(61,8080543185334462185604),(64,37783101119874337782046742),(65,1657386792527913039),(76,136354408931537),(78,4868335431092719051163731236061320),(79,515044717463179285298995593348),(81,7674638256168252833927),(85,508960088569380881),(88,487335527000796358573901588477979444715540),(98,563003285842821180),(99,2398355985746165415956),(102,5071199156021679072941008324034693),(104,10000425012),(105,6789108968389319204997),(107,15089999660526313381934),(109,10268876852),(110,86321663090740),(112,10537312308),(113,10000310324),(119,292768063391318033),(121,828746454008995975),(124,16710893592),(126,999917325514940563),(142,17047003262),(147,76169411036720840517574803),(153,9150233641033384075324),(154,911216960371609801127262306349),(155,1042376646607885932362908114969),(156,999885439006580878),(159,5030634336814301868565521526661265),(160,4462645154196358473610754666889351),(166,3579082717203525869585),(168,8228238752157111845004),(170,8117414155483543027825),(184,544751954929962656136533475464),(186,8892344059559383679028),(187,1085494519159013581),(195,626470506182420843549546414225),(196,16980385985),(197,307041169708493862060008423452),(198,140203236532431),(199,16644251744),(200,1878069768050090020),(201,1966243),(202,4612194980714175078429),(203,262462633281657466569179332624),(206,562985690569449477),(207,1333121019401314345),(213,30528992813381748808384517),(214,51177306242105847302383458256748224518),(215,38085332759438776219418673),(216,95118829191208),(217,95118829854760),(219,90718635196456),(220,125905154768936),(221,125905155432488),(222,125905692565556),(223,8707894651363544899717),(224,125905155432500),(225,774709854475821097),(226,1026915284113858601),(227,1026915284114505769),(228,7637744768020833730696),(229,1026915284114505781),(233,32038674249289998237229062),(234,139104932773974),(235,11745419304),(236,96218475716648),(237,127005338427432),(238,11208286248),(239,15503515688),(240,127004801294376),(244,1035923583015108649),(245,9150449853403419287593),(246,4686036006804967432233),(247,9408879905874562564238),(248,122060220711062),(249,139104060186781),(253,108099036849946628),(254,11363649245956354228265),(255,128105521143848),(259,128105521225768),(260,8560118009300832780328),(262,1085491220154384529),(263,8560118009300698333224),(264,1000371008844342418963274612780),(266,990895282853224595),(268,1121476580557750359),(270,136902151184436),(271,9798992004),(273,227056064061478),(274,9408839382824369012896),(275,102266259734690),(277,11807303351597028188180),(279,1843224),(282,1416267479901497170171933912579450063628345369),(285,15090697708023262388249),(289,72846340952451042572828712),(290,5111761502976050173704969630416949),(295,14094924830806597050415),(297,172884213733456389944582290711489901068329),(298,9408857406568056324258),(313,13577366650331427348521),(320,46691668915619443778960727676777996324),(322,277330607695589446404865884176),(323,106114751782952),(324,97318524297256),(325,132503030849576),(327,1657386792527601681),(329,106114751766568),(330,97318390079528),(331,132503030833192),(332,869296994543485073),(336,132504104607784),(337,132503030603816),(339,38085258954455229361668140),(340,279808000370424893023302664236),(341,84672462872628),(342,131956429430928),(343,34155954870277359087591444),(347,631424986422665533904655802518),(348,1466420),(349,842263300809064500),(350,12013690932),(353,12953370676),(359,76472306650985532246663189),(360,76473265994285508910686260),(361,131951059804241),(362,8707908163813708087502),(363,37782916814576383022219300),(364,1148544913740783751),(366,846777896962129972),(367,846777896961998900),(368,828760198978109492),(369,846774597487591476),(370,846777896022474804),(372,508966134272524305),(373,999917328065257639),(376,101166211055668),(379,1139543211641413684),(380,12415565864),(381,12416393268),(382,16711622708),(383,12953526312),(386,12416393256),(387,16711622696),(388,435607955214782188190436114303638191620102),(390,291302810114312656897638604193703123034137),(391,1144052860663316669),(392,136901613223976),(393,101715093749800),(394,136902151184424),(395,9150670547930928742545),(396,572024230268117084),(397,46691668915620048241965111134101348372),(402,15503655047),(404,4612235510913610252317),(405,124258908332187),(406,14020088513050473570349),(409,16712081448),(410,982999348172468244482850267161),(412,1441214007528095761),(419,15385147566805177770004),(421,4685981958111477899305),(425,136903559741526),(427,77078356174462170900725813),(428,563003285305827357),(429,139100906020916),(430,77077876451004021852094621),(431,7121271963854503649430),(433,1071953480082661511),(437,103915459944500),(438,139100905906228),(439,9335083923479846879284),(441,7084401006900166230069),(442,9298023808194401632309),(445,869296995013247121),(446,11363757328498919055401),(450,4649056922773817245740),(453,115464222261430136812830767),(455,4686036004053637881904),(458,16644841558),(459,4169401045559898611737),(460,132504104698001),(466,1477317026883969094),(469,14161658060),(470,22951944259),(471,213861857525859),(472,8892371071809956675624),(473,11806479192864413949969),(480,1459221259950268420),(483,8855324465672515272836),(485,125358017388676),(492,1860048775423909967),(493,11806479219254303727645),(494,15237506057473787895815),(496,999917328870793351),(499,126458200178887),(500,131956026753228),(501,126457663250566),(502,15436669079),(503,436884900734599185),(504,180326148710470),(506,7674624745369370665000),(510,9187564039375808135264),(512,15053020595190753755202),(514,91819019894824),(516,572019281996030039),(517,1139537705156648985),(519,1860043276791988246),(520,120960977658043),(521,13023964328121550209060),(522,314474553079813667132507963450),(524,1477358805372682244),(526,14021110831815758454861),(528,6510962998310963556624934250127401),(530,15827815377532200001548),(532,172881056634404904272801227475779668123673),(535,1445782485925748761),(536,3726512548007251353620),(538,136905304866868),(542,13209409044479287631951),(546,9408979015305954599074),(547,1860056472676393039),(548,508960087763820569),(551,1044962122311278799),(552,101166748106902),(553,1144037465621446861),(557,113810192154774),(558,119996218165282676349804562),(567,1085491220154261661),(571,136905372401704),(572,122407871739043814562168848),(581,1416263396679288190627311359769991481307529257),(583,13134545706772720951337),(584,14942159953224739758086),(589,13356122247),(592,118208037281844),(593,4685909887871848267823),(594,4259921471595942850919671708045275787168170028),(595,136905372770356),(597,140203706245335),(600,584376917884796147473044504628),(610,563017030879158301),(615,93097619034640999629692953),(619,17114554525),(623,15827855904980976943130),(625,68726725288027),(627,871547570499917299768749309996),(628,119687567306504960343580738),(639,136354543149262),(640,34714633838531342776260611281638668154468401561604),(641,138555176222744),(648,139104328851662),(649,968387180119597189),(653,16710983776),(654,10134519894),(655,17114603739),(656,118211594543302),(657,1148554259522642124),(662,2089179),(663,1148554259388358860),(667,4611924736697375596566),(670,23623114831),(675,125908712800453),(682,15436906723),(684,292768064666279956),(685,15680241424942859034665),(686,2535581006945598197923093112234013),(688,72541157559089942221217816),(692,53332153065494),(693,16979828788),(695,1148557009912463534),(700,13023964319322235707412),(702,13577312601638340780073),(703,487301963791058876397327453678848872620036),(705,53332488618054),(706,210015244754991),(707,4686036004053637832752),(708,1711473419906539573),(709,136905372770497),(710,386283236050378982394293657624),(711,72845455315073572302602373),(717,136901613322264),(718,128108608659496),(719,1148536115432759443),(720,132506789404712),(721,58337201673477412225163406),(723,132506789388328),(724,136904835899432),(725,1080992019110461481),(727,911223011752837792163388792849),(728,123709823770769),(729,140202162569366),(730,8855509139100794634438),(731,292766964349345812),(732,277331515718263861816842534956),(735,33853944789819433645621292),(736,69826572509271),(737,1085473625686343855),(738,72846562344935913623519272),(739,436899745752383536),(742,973058653721318497156032217154),(743,235852828254300),(746,65804250032558405567460275649184743465),(750,14362550358),(751,108099036648620036),(756,9335137989766461898914),(762,123624471543818438381576233),(763,4169256927622238248980),(764,76171219038349435975631020),(768,180326417227855),(773,277332120254960645426268094510),(774,13503521126143398363182),(775,13503584177088541343790),(776,1148538312040063126),(778,968389382498730134),(786,140204511453359),(787,1761304),(788,1144046262788145326),(789,1144045712428351662),(795,111232096386003657017385001),(796,2398315446752717774868),(797,2576175538829649066693219771236405),(799,15975173130948530479129),(800,1080995317645107374),(801,990910129280098437),(802,628946386445513125418786996417),(803,9408843866630572310661),(804,1333101226581327889),(805,911232072313303401007386591279),(807,139102919336093),(817,1909593318791725106),(839,4612194981816639873053),(841,9187564022331298021428),(847,123708950888593),(848,8892393607403165769904),(849,9335083947121561804964),(856,1148549861274738838),(857,115465919361883271978598478),(858,14093884496544566591535),(859,945824578020894679779133374525),(860,139103389311123),(861,43985028718614),(862,14362001432),(867,1751936540138848260),(868,63475837256996001871011892),(869,1769950938648330244),(870,62128917102660),(871,1044961022799282309),(872,1751958533056086060),(873,1823994134176776196),(874,3318039),(875,1842008532686258180),(876,8412152194057900466201),(877,26296719413551618670665748),(878,1612476690469806167),(880,1445717610041311280),(881,153935184896025),(885,3481873),(887,8855477606755704864967),(888,193520556793885),(889,7674597723771606499463),(891,3252503),(892,3173137230899041058820),(893,139104060145843),(896,202326246514785),(898,3514649),(899,3547417),(900,3219739),(901,846777896961876020),(903,508960088569380905),(904,76473450466229845768126668),(905,1148555357825794198),(907,3252519),(909,1148531715171598481),(912,1914085370526769190),(913,3481897),(915,3547433),(916,1769972931565568044),(917,14352044320389790793794),(919,14499618272979467206722),(920,1819512527466643500),(922,83018497179673),(923,14794766178158820032578),(925,8458527445006288408157860892475445),(926,69520577224711166858862737),(929,3547445),(932,137453853434013),(933,851242458490085417),(939,3547457),(940,3252549),(942,435582533303392589543607963695422059651101),(943,32039855025575894637199399),(947,3023177),(948,3481929),(951,14942340130748496445506),(952,12953551001),(953,14610298737421724516418),(954,15237560094622271291418),(955,222108194734179),(956,1878099459092267090),(957,3318109),(958,13208440770560342483014),(959,120960709066773),(960,54500619719529465645080196767239651344),(961,136904633532440),(962,16779067539),(966,3514711),(968,16710942744),(969,1085469776657268776),(970,262472305979671133941301526556),(971,307041169708493860410606764060),(972,101166815035432),(974,131951194325124),(979,3514721),(980,963850593599782998),(982,7464553206765949380621352273715241),(983,1927610467087081542),(985,3416421),(986,3449189),(987,3481957),(988,126035128822244115048996883),(990,589390163151688957842891360368228628111378),(992,3449191),(993,3481959),(996,1032535087800632760920801976356),(997,12617719860),(998,1031445275040849972),(1000,9371954857890303180887),(1001,9335169512215879590021),(1004,1062975412785160229),(1006,3481969),(1007,15436669071),(1009,68725987041340),(1010,136905372475432),(1011,127005942448278),(1012,6510272591),(1013,235851754471441),(1014,13134568224770857803817),(1015,16711335988),(1017,15385147558008749203476),(1018,1044961019980455988),(1024,51177427936563469212387987541813526534),(1025,4612122918174616764476),(1031,1031425481684066356),(1032,136354073264332),(1033,1540367426364694550),(1034,3910998008641085620268),(1036,4685936913316963663932),(1039,136901815214132),(1041,572025879535607895),(1048,67299104108408413215215053980158861333),(1049,1117019159948828759),(1050,12349259828),(1052,548888),(1053,136349710737540),(1059,762647537650246963435265237012),(1064,270245117116489733),(1065,127006546477096),(1066,9335133495515099644110),(1067,103366442385460),(1069,851275997957562420),(1070,1333125416642519081),(1075,508960090381033492),(1080,1139543211641372845),(1081,136900204724276),(1082,9335137996365679403184),(1083,869298643609600052),(1084,1117024655492980756),(1085,127006546247720),(1086,4612194980714644938793),(1087,1148541614803255489),(1088,16712007732),(1089,8301958157414907936913),(1090,7932969243190951649320),(1091,132504104468520),(1093,77078282130749906077515828),(1094,16644841496),(1095,140204712763580),(1096,8191322737215798485137),(1097,1000352270494192435406595129361),(1098,140204712886445),(1099,138003474841748),(1100,1085494519158923462),(1101,77078319244940828349309135),(1104,33854018585804027250196524),(1105,84122438516868),(1106,139101174472756),(1107,16107970672),(1108,12953239604),(1110,76473782453559632959078453),(1111,631425893449107669747898744885),(1112,828760199582089268),(1113,9335079406134445023319),(1114,1139514621251829812),(1115,9408978992213794242612),(1116,9335178533160573436076),(1117,1116972981668618280),(1118,7121271963854503551028),(1119,118209446797447),(1120,1711436586065436741),(1123,986391683225854100),(1124,136904499298328),(1125,76473450412173454421926028),(1129,131951932645510),(1130,83018966941721),(1131,8892253977669620867212),(1132,828753596740321305),(1134,13134969046239419998249),(1140,107599010140683813456879657),(1148,139101174136884),(1150,4169450602747180384273),(1152,3800484190578844966950),(1154,63473212927219888730776961222961381420),(1156,139104060145821),(1158,136349240836228),(1159,869298093987987508),(1160,9408978994412817498272),(1161,6789203555527171481652),(1162,2398346974700297912356),(1167,2150158270771006118239077379776518),(1175,508963389251969046),(1178,869295894025084980),(1188,1720444884832018511),(1194,16711213108),(1196,13208697501578230030406),(1200,188023401308247),(1207,188023401275474),(1208,8892199939422029086772),(1209,136902151127190),(1210,76473782579684604398510133),(1211,2150098845719447346883892655210500),(1212,2892057),(1213,18858385500),(1214,9187347846801478688820),(1215,210015244755006),(1216,115465919361877773749215310),(1217,101166076821556),(1218,227054990180374),(1219,47833453633558),(1220,1589814652148260876),(1221,8191129076933927813265),(1222,3383639),(1223,2810185),(1224,56630687858710),(1225,3416445),(1226,136900204798004),(1228,896305396288897076),(1229,563017030409396301),(1230,1071984270166614182),(1231,28454952977),(1232,47830702170131),(1233,14905446628856040898589),(1234,188022327238678),(1235,140204713017564),(1236,3383679),(1237,3121521),(1238,37783433377478385121067088),(1239,11363757328498918924313),(1240,11363568183911840456729),(1241,119858781192347),(1242,436899743067701265),(1244,1148557009911824436),(1245,140204712886460),(1246,136350247157824),(1247,3121473),(1249,25703489616),(1250,3948067158065498464297),(1251,436899747228958790),(1252,2892097),(1253,21542740048),(1254,2629941),(1255,101709120864280),(1256,1860056472475066390),(1257,1130516766235164815),(1258,869279400746729614),(1259,990907379896852532),(1260,279807698323495988993156718633),(1261,125906698272808),(1262,8892344059559383679133),(1263,707149814161391758),(1264,6161919670433151631504),(1265,139103053660188),(1266,139100570230836),(1267,76472675522800125893328949),(1268,4686022496006420881488),(1269,3023207),(1270,1139543212245614780),(1271,262470492037476332793191841836),(1272,103366442246196),(1273,136354811027508),(1274,106115221553305),(1275,12349259923),(1276,13135468944695324999685),(1277,13208440776058034995287),(1278,76472675527315820551340177),(1279,9408979020802505851037),(1280,3416373),(1281,2398261396959851085841),(1282,2213848007114865426452),(1283,1148557009375469620),(1285,9334737104521325355032),(1286,869298094525005999),(1288,3383655),(1289,563017030140600349),(1290,210015244476478),(1291,9335137999664684245200),(1293,140204712927420),(1294,4686036006805437022256),(1295,76473265985273361249894452),(1296,1148541612990840974),(1298,3121461),(1299,1607853794636169276),(1300,37783433282875301464260644),(1302,14020097521897922011165),(1303,136901613223960),(1304,1062975421308510260),(1305,2531625),(1306,2629929),(1307,3514697),(1308,5152286701149149529560269030826120),(1309,76775054650753706875863182),(1310,1044962122311327879),(1311,9335137989765186732084),(1312,153943976345625),(1314,7600900819470121091216),(1316,3449161),(1317,6510215236),(1318,572024227247931452),(1319,6510215238),(1321,1148557009375387855),(1323,2150190453584585897409895756611588),(1325,76171182117838041390874820),(1327,5111711971772292256281481385705525),(1328,3449129),(1329,34155733387751285439406105),(1331,9187347839103823675444),(1332,12953116724),(1333,702645114753835061),(1334,1139528916379344948),(1336,4612235516962065219661),(1337,108208269694868490568876102),(1338,1589839394113216572),(1339,563017030140919868),(1340,4612235510914415722556),(1341,140202833543318),(1343,11007107124),(1344,11363464594522804396052),(1345,562979093835128857),(1346,139102919516317),(1348,1139514621251829917),(1349,131956228079773),(1350,572024229395660862),(1351,137454121795771),(1352,3121495),(1353,9335174030110769053884),(1355,1711437685778513980),(1356,12953526324),(1357,4612172460519632535612),(1358,436899745752399932),(1360,1121513967912951894),(1361,193521630584924),(1362,153934245339143),(1363,11363433067675876794373),(1364,1286291),(1365,5172628539734697185761644663414916),(1366,4612235516959917588540),(1367,4612235516959917514800),(1368,1080982121021997108),(1369,188573828259910),(1371,1441255792191217705),(1372,106115221553309),(1373,7708202052238864384415947920293948),(1374,193521630584849),(1375,106115490054301),(1376,1787965337157812228),(1377,27917492244),(1378,869298094524981415),(1379,62129319977047),(1380,53332488167444),(1382,2398355975300804952081),(1383,8449455560357066211380),(1384,999901932352151702),(1385,945824577910313307722951958572),(1387,7564011834922329342097),(1388,623994625845600194305648066696),(1390,9335174030110768988324),(1391,1085473625417728157),(1392,53331682861078),(1393,180327491051590),(1394,990910125454729349),(1395,3173159772537013551108),(1397,1477242806694625348),(1398,1783483730447679532),(1399,15385147566807593812028),(1403,391842307055493139),(1405,62128917282886),(1406,131955824976004),(1407,1333121018595975206),(1408,986376289861664908),(1409,968382232652865668),(1421,5838675975),(1423,228702781145136),(1424,2433305),(1426,15101247574),(1428,3726481016212118773782),(1429,3449113),(1430,2629913),(1431,2398346971949840908308),(1432,17114833134),(1434,117661570228358),(1437,15385435793333240111145),(1438,126035128835757662777286697),(1439,3726481021160122425364),(1440,153935184863237),(1442,436896997980028950),(1443,10367484533577781297172),(1445,9408924967160811634740),(1446,8781690636507039613100),(1448,563003285842878534),(1451,594278926303732231058777817224),(1452,3210048756537062826009),(1453,14020088513050473963580),(1454,1253428),(1455,14020097521898996146268),(1456,193520556802125),(1457,4169428084752466501714),(1459,113260906021007),(1460,1441187618913329169),(1461,4686022496006420422697),(1462,1022576859977026959049090056196),(1463,138555176222816),(1464,139654687866976),(1465,202863116886054),(1467,197370861011054),(1468,69219341984070479423840416),(1470,17114833103),(1471,216195324652494868),(1473,15237506057473788264470),(1477,1148531716178313370),(1478,8892267488468502978696),(1479,12953296948),(1480,1724939137335443543),(1481,1044962122512515238),(1484,1720444884026400827),(1486,869298643609600157),(1487,17114808545),(1489,12349489175),(1490,1010196854899879905402200621122),(1491,1441220604597739537),(1492,180326685523973),(1494,72845898068465885713244308),(1495,567044850418962585529831628948),(1496,314470321470415540720478142508),(1497,122113314269300151913193513),(1500,16912449560),(1501,572019280922140720),(1502,9187564022331298021533),(1505,23958069268),(1506,812178135063551577742605942825),(1507,121509860581509),(1508,9335137994714264248482),(1511,508966136084504593),(1512,7139715221655244070559828821950492),(1513,1071953480082833553),(1514,127005942497455),(1516,61146779985817524438604509915531132972),(1517,2576175538225075449395465035399212),(1519,1080981565830127687),(1521,38388006967749041380261936),(1522,8560320698771720708229),(1525,732891333300500180891036860420),(1526,180327490813969),(1531,1612349146651090982),(1534,1135012671898640540),(1536,17114808431),(1540,24763826246),(1545,66497856797758229383905413),(1546,15089733919008555704326),(1549,139104865722574),(1551,77077913403060406514368657),(1552,999908529421795463),(1553,6494006103054195196039),(1557,1139516821281816738),(1559,4686022469615054446621),(1560,140203705958566),(1561,56630687506454),(1562,1148550411030200482),(1564,1130533264211607716),(1566,72845898136035275568423069),(1574,8301904129064128757917),(1575,17114833118),(1577,210015244632155),(1578,1139540462862303411),(1579,153933574250501),(1580,1441214007528095785),(1582,1116998822943662096),(1583,1026926828717899792),(1584,83020040822809),(1587,14429913266),(1593,31133049881308641494245398),(1594,43985162936340),(1596,999887088273989767),(1597,108313439338637),(1598,88514981232656),(1600,24763965520),(1601,15089945617330784911409),(1603,136354408882380),(1605,111225344823614089892069413),(1606,8117436690524915531916),(1608,139104932602013),(1610,14020097521898996146236),(1611,1139548156356477085),(1613,1711436584052031547),(1614,990910122031710233),(1616,136353871487108),(1618,136354475475031),(1621,8892267488468502978700),(1623,180326417072145),(1627,4612235513111626752041),(1628,1333122117302255623),(1629,14020966716625669070893),(1631,1139543212245352635),(1635,1603340847884836932),(1636,14611406631727425667101),(1637,1148557009375502524),(1638,140204511731887),(1639,14429864102),(1642,25636626539),(1645,140203907670238),(1646,1612345298225651719),(1647,120960709066900),(1648,120960708673605),(1649,126457864577158),(1651,9335137996364538290321),(1654,1441221708136063035),(1655,1085469776657268881),(1656,19949194611138482535448580),(1658,127005539819670),(1661,1333121018260430853),(1662,1950156505252962340),(1663,1771072098453726347284),(1664,216195324518277140),(1665,14094897809208564785231),(1668,153937466564615),(1670,8892262985418631422092),(1671,1085494518219399313),(1672,1022594089162317431762280177734),(1673,11945697303),(1674,9408924963312520937629),(1675,9335178530957926088861),(1677,6789203482401191436310),(1678,14905446628855839596585),(1680,7563903741933061734533),(1681,76775645027646455489872070),(1682,572025876515250217),(1683,176480140083262),(1684,1445725305884565583),(1685,572025878663102524),(1687,140204713058511),(1689,15089828501747556081668),(1690,11363757328497979400217),(1691,216195324652494870),(1693,13577366650332836921392),(1694,3579082725447514112020),(1696,193522435891229),(1697,1085473625552068770),(1700,53331682861076),(1707,210015244755054),(1709,140204713058509),(1711,9187564042126802657476),(1712,6493974569610130817159),(1713,1711436585125765173),(1716,508963389251969091),(1717,7424248318089935559899494610419758),(1719,13209454080476299665487),(1720,122414069709929195430363142),(1721,7674638256168252850309),(1723,14020088513050138124341),(1724,23623114769),(1725,12349390871),(1726,12348350487),(1728,1139548160853319900),(1729,9335137974922450845856),(1732,139103120875677),(1733,9408924972108614082722),(1734,56631359103056),(1735,188024743452694),(1736,9408979020801700724898),(1738,1612350795918622799),(1739,4169459609949858037808),(1741,9335178527112722612397),(1742,9335178522162772713645),(1745,1139543212379906212),(1746,227054990278678),(1747,136905372770488),(1755,140203236196527),(1757,12349259815),(1758,869295894025183377),(1759,140204712665245),(1761,122060220809414),(1763,6936846554941240811728777253167108),(1764,1148557006153908397),(1765,4058747620859629322262),(1766,1544791303614152742),(1768,27649507398),(1771,563012082338471996),(1773,4612194980714980483113),(1774,16710893635),(1776,140203907596463),(1777,88520953921552),(1778,1148550411231920273),(1779,1013423727357198486),(1782,140203907621071),(1783,14499438108649850052614),(1784,188022595969046),(1786,139104999710877),(1787,1031445275040972933),(1790,17114734799),(1791,76170812710020874381303895),(1794,1607818055877165076),(1795,37783101313557161721536541),(1796,15385147558008749203492),(1797,1540287703248216083),(1799,1612420065151172678),(1800,1040453574143393927),(1801,9335137996365948010660),(1804,197369250111570),(1806,1013431975908999325),(1809,17114472655),(1810,1139543209829220505),(1811,1657386792661819409),(1814,13577312605486631624745),(1815,16712007873),(1816,1860043277530087462),(1817,572017632325795902),(1818,72845344589573134576918664),(1820,1117020816129425449),(1821,4649056922773817270316),(1822,9408979018597308047440),(1824,1148557009375502556),(1828,32040297616812779986280454),(1830,76472675441733133644497041),(1831,1441220604597878837),(1832,66498483964537087903039633),(1834,1144046262788145329),(1835,1612349146651181143),(1838,1612349146651205719),(1844,1085494519158989007),(1845,14020088513049064284205),(1847,131957436235919),(1849,14905541226988472623148),(1850,463926292795146262),(1852,563017030140698653),(1856,1148557008368713906),(1857,999917327729533082),(1858,1720444885033427047),(1860,1585335794821365789),(1861,193520556802065),(1862,4611978781542641246228),(1863,1031446924644434117),(1864,12550865062),(1867,188022327025683),(1868,131957302001805),(1869,1135030266232430748),(1872,292763115253375001),(1873,828760194884083799),(1874,140204377366732),(1876,270245117116489748),(1877,74961813094416702725914684),(1878,1148555359436914863),(1880,15033639008),(1881,792729752825872495),(1883,8892344075503711551645),(1884,1657386790648406055),(1886,4686022496006085288016),(1887,103366367436633605014601732),(1888,124809335308436),(1889,23623114829),(1891,704536),(1893,136905304703000),(1895,4169401036213244305413),(1897,216195324518277142),(1899,5152328797761643523430703074508974),(1901,139104060407987),(1911,1333121018596032553),(1914,17114833121),(1915,8296352310013454361379438493581316),(1918,309519165997544756919495245870),(1919,140203907670241),(1920,1612349146651090995),(1924,10921796606004346257414),(1927,193520556802127),(1928,508960088569380912),(1929,15089914069593136472110),(1932,8117414157133615939717),(1933,2150190453584401461496005454520324),(1934,7121235941654688694429),(1936,106115489857585),(1939,11363649248705133256724),(1941,106114013405334),(1942,106114818711702),(1950,118209849376915),(1951,7305658333200229924999),(1952,210015244230715),(1953,14610330271413866733609),(1954,1216014784571498502),(1956,51177427936563469212387985891740778502),(1957,140204511731943),(1958,180325745983495),(1960,1148557008704356527),(1961,1085497268072390852),(1963,1031445275376517253),(1965,12349390983),(1966,13577312604387119996969),(1967,596756318056275521535634677900),(1968,572025878662783005),(1972,140202632216729),(1975,16845832358),(1976,14020088505352482988085),(1978,14905446628856040955950),(1982,1603338098971279396),(1984,6494042131851214160008),(1985,267426182052009764086845087780),(1986,1148557009845280961),(1989,68010120926460533521105029),(1990,17114603699),(1991,140204712755296),(1996,123155436830816),(1997,3210003713941840248852),(2002,1540332233469509671),(2003,180326417088529),(2006,16644235396),(2008,76775645027646455489609894),(2013,626470506366834265832541364386),(2014,1117016417277452433),(2015,136354543165644),(2016,1139543209829220509),(2018,69826572378191),(2021,9335083946569658286237),(2024,115465993148859566883962927),(2025,3210003713942108708886),(2026,202867479183377),(2027,74961592098329420035760278),(2028,1657386792527716400),(2029,122113314269304002955452476),(2031,2150158273491163044391430960373764),(2032,77078245453459833968918678),(2033,14161477798),(2036,169876224393236),(2039,4169256927621164466193),(2044,122113314269304002955452469),(2047,508967238280945744),(2048,72846340961457692071968918),(2051,117661570228367),(2052,1121528814003601508),(2053,1148557007965921437),(2054,508960085884698641),(2055,8412584593501418913808),(2059,1139516820946174097),(2061,131403988983958),(2063,1080995317645164711),(2066,837764099563708551),(2068,1612476699126849623),(2069,13208377720165559361615),(2072,12953444505),(2073,1044962122512343215),(2081,614084758006532751171349880980),(2082,15235219606),(2085,9408979020801432109213),(2087,140204713115889),(2096,136902083346496),(2098,3726535066004918345753),(2100,1540287703248429078),(2101,62128916733972),(2103,8781695141208057888974),(2105,279807093676109723846278717476),(2106,8818007591876693639190),(2107,999908529421860999),(2109,72845455396146612939227281),(2110,193520556679197),(2111,77078245453459833968918681),(2113,1441221704109383721),(2114,9150274191577006022788),(2115,1040455773099253903),(2117,9335137989765186732189),(2119,16845684886),(2120,122113314269300151913152556),(2122,1022423230634647712),(2126,9150598491436335333533),(2133,17047494782),(2136,125358352932996),(2142,51177428023221085793878941840464576518),(2143,131951663906868),(2144,626472621691924644777175490580),(2148,1387141674538803220),(2149,8117414157133615865989),(2150,140204713115744),(2152,136904499298400),(2156,7637744768021169315976),(2159,16845684759),(2160,124830114099726115526074390),(2161,106114684493969),(2162,1441187617906696221),(2167,5152328794134201734075790463737992),(2170,123314344747334449559617602),(2175,180326819881028),(2178,15503605895),(2185,8855473088856519794752),(2187,1117024664419295319),(2190,1860087811240943703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e6a025c0630001 0x89a03bc0bf069e 0x1a2c3108b9d16f2 0x149c2a986c10d86) (w 0x227403b886b02fe 0x248c425840b12d2 0x1324269804b0002 0x134402388ed0786)) (q (w 0x28847de89d280ef 0x1dc073887f173e 0x11c47684070806 0x2dfa03bc4d10a16) (w 0x423c05a81cd1e42 0x291203cc30f112e 0x2fc43581231ca2 0x2a3c7a184a916fe))) (q (q (w 0x1fe4ab8403063a 0x1fc11385f1037d 0x79410f80191582 0x22741e181cd03ce) (w 0x101c0bb89631216 0x55203fc5530f0a 0x209c03784830282 0x26bc2d7833110d6)) (q (w 0x1c8c3b487dd0e76 0x44c37f87031402 0xac433784b3016a 0x26f403c807f05ea) (w 0x14e407380eb01d2 0x11c4768553113a 0x212c025840b12d2 0xf0c264892309a6)))) (q (q (q (w 0x40bb89630a16 0x371a03cc4d1080e 0x2634500807f954e 0x9341288d36815f) (w 0x2bc15987310d6a 0x26a41968df10ede 0x1bfc37e8993131a 0x19e47e280790222)) (q (w 0x255c20b807712d6 0x101c0bb89631216 0x134c425840b12d2 0x134400084c91246) (w 0x17c400a404b8096 0x23b4025859d05aa 0x13442648403008e 0x11e0008553080e))) (q (q (w 0x87a025c0df1f59 0x15ca03bcaa90282 0x438203cc4370056 0xbca057c1df1af6) (w 0xf2064c1dd020e 0x6dc53f403d8332 0x154c0dd86ce81cb 0x75c113410d8b3a)) (q (w 0x45e17782bf05e6 0xbbc17982c10809 0x48c812821e8277 0x5160ae81610242) (w 0x3de07b80f1043d 0x6d62fe8a1112b1 0x3cb20dfc1b91305 0xcec86442018582))))) (q (q (q (q (w 0x9cc15386328407 0x3c60788200840b 0x2e4a100c4230b7d 0x20d2105c1df0b3a) (w 0x9460db82319f32 0x21ca12bc0d1043d 0x8c6128823101c6 0x6d60da874d1ff1)) (q (w 0x24dc08b84ad1129 0x3ac07486d3036a 0x37c4308c7301ce 0x20fc496888911ee) (w 0xf4c23b89311d62 0x6411880031256 0x75c7f184b2836b 0x3e3c2b78515078a))) (q (q (w 0x24ac3e881b508ee 0x6d623b89310006 0x6d60da8f990275 0x1b4118c0531ac1) (w 0x2aa44c5821f052a 0xc1c0da425182ce 0x9be7f482cc836b 0x289c2ec81a90abd)) (q (w 0xb520d4c34d0bb2 0x154c2cc8e6905a2 0x1a82141c5e11b46 0x1240f4428d8896) (w 0x350c14d8e9108a2 0x1261ce85c30542 0xa6e43b81d70585 0x1a0c4478ccd1169)))) (q (q (q (w 0x32617f80c8853f 0x10411381b1041d 0x145c66f404183b2 0x113426341d98a8e) (w 0xb360738a04854f 0x269a168c8a50d4d 0x313c288852910aa 0x130408b42db96fa)) (q (w 0xc2e17f8c4f1b92 0x70a187c8711869 0x60c45e40318062 0x63428f83e8863f) (w 0xcbe7c688528643 0x3c721b0c17f1d6d 0x104104437782fe 0x2400780168083))) (q (q (w 0x125403f42098026 0x33203fc96f0cc2 0x19ac00b82f501be 0x24404786650cda) (w 0x185c0f28267210e 0x2461048aa906ee 0x15602a805b002d 0x33611c823f041d)) (q (w 0xbc20d8c1b110ad 0x41e17c81dd020e 0x6c617c836d0361 0x22dc0d889db1171) (w 0x14cc08286b08363 0x64c34181b08413 0x320c200419385f2 0x83e2c4895a8363)))))) (q (q (q (q (q (w 0x294037808907d1 0x11f41f440898146 0x2fda044c0890906 0x14b400540a3839a) (w 0x23400542399bda 0x24007821e847f 0xbfc1ae40098026 0x13cc34a8bd8801f)) (q (w 0x1424187401389da 0x27fc825800b0a52 0x16fc1a342f194a6 0x1c6c005430f8406) (w 0x31321aec16d0c22 0xdb60bf83a3050e 0x724123842b0911 0x20fa123c06d014e))) (q (q (w 0x372412a43779d62 0x214c6db8fe30cda 0x2a12ac2ff03be 0xa7e529829f0956) (w 0x78402981031e7d 0x1194200410387ca 0x22c144826683c3 0x1b12133c62103b6)) (q (w 0x19041754379a036 0xde417982ef0d8a 0x2cc480f8f2a85d7 0x60c14c8f8a8747) (w 0xe9e13081e88533 0x19a4179866f056d 0x269a15bcc67020a 0x304c17143b58bda)))) (q (q (q (w 0xdac56740dd81ba 0xede0f3879c86d7 0x39243af833b0189 0xf541e984711d72) (w 0xebc3dc86c6880f 0x6841e0875b0da2 0x2bfc0fb81f504da 0xf4c2388273080e)) (q (w 0x18dc10241f587aa 0xf4c0fa85d11ac6 0x11c457183f90c02 0x1141d342059326) (w 0x58483f908f008b 0xcec64d43a781ea 0xa7c30d88b4875f 0xd0c514429f9996))) (q (q (w 0xd7607a835c880f 0x552205c60100fd 0x12643128a8907c2 0x1e72215c5190d06) (w 0x29aa216c05300b2 0x141400544378272 0x51c09080168883 0x145c037805300b2)) (q (w 0x8c2225c2a31c6a 0x144c005821f00de 0x19c0e4447782ce 0x1f7c61083ea8953) (w 0x12a621684a88957 0x360b1800d0259 0xfb63ef83ed07d6 0x358a25dc0df1ead))))) (q (q (q (q (w 0x333a109c2130b72 0x370a284c1df133a 0x34541f6450b8e7a 0x1a2461a821b1b86) (w 0x1b0c30c8cdb0d82 0xadc0f443ed8012 0xbcc334804d06f2 0x1360828dc318ce)) (q (w 0xc2a15bc0d91145 0x151c66f430b8012 0x2bf44fb801686f3 0x9cc00980b0802f) (w 0x292009c20308e2 0x2960b38e35047e 0x38d4052847f0015 0x75c61540a58546))) (q (q (w 0xe6c3348d9c847f 0x234298816088ff 0x2052294c167020a 0x7f42df425984b2) (w 0x17cc297437d86fa 0x77c2b786ad05d6 0x45c10b868305e6 0x2408b83710012)) (q (w 0x2960b380a485d7 0x151623186071c65 0x1f1c4058d031add 0x356c29745498f56) (w 0xf441fb4551989e 0x41411490008ac7 0x244ab838d1ce6 0x3c4c73984a28adf)))) (q (q (q (w 0x16840ef856f067e 0x1d5c5248563129a 0x1dec2a087ab0f46 0x1e5c27e84630f36) (w 0x11da19fc90b12ae 0x11de55482a30a52 0x128e41384731939 0x212c26d856388ee)) (q (w 0x1da44cf456f899a 0x11dc4138caf0aeb 0x15bc19f841f150a 0x15444b5812f0d22) (w 0x1d9c713433f89d6 0xf341288827074a 0x1b140828dc30bf6 0x1f4c29986830932))) (q (q (w 0x10ec4b184d707d2 0x4bc34887970012 0x94619f890b12ae 0x10ac4138fd5051d) (w 0x14bc4b184d707d2 0x105c20f84230012 0x94619f896b04a2 0x3a04173842d0049)) (q (w 0x155408b81cb0f0a 0x9a42f685f30b5a 0x1a0c1c6839112ea 0x97401241cb8012) (w 0x17240cc804f1a2e 0x2bac6638f7d079a 0xe24645428f8012 0xee416782c90596))))))) (q (q (q (q (q (q (w 0x87c15882e7051e 0x15543c28e81085a 0x11c434189410b5a 0x2d5a147c94d12c6) (w 0x50c144808700a6 0xde43568d1711a6 0x72c175828f0bda 0x14e420187d315fa)) (q (w 0x1a0c266884b0932 0x10ac1f440878012 0x1d0c3ab80870a5e 0x29243d087b30f56) (w 0x15043d287dd0f46 0x212c251896308e2 0x3932043c009099a 0x14cc1338e1111a6))) (q (q (w 0x128c04380090932 0x136c4b584cd1096 0x21e19f84eb04a2 0x15243bd87571ff1) (w 0xfc20a1c79709fa 0x370c3ed83cd1492 0x105c2118c870c66 0x4bc4a685fd0286)) (q (w 0x11c424c890b12ae 0x9463778dc28397 0x87c133c1030945 0x133442584eb0fa6) (w 0xa3c6438250851f 0x1a440e58a851552 0x21c19f89630932 0x337c08188d28397)))) (q (q (q (w 0x253452483f90772 0x15042518ebd0f46 0x13ac23881cb0cfe 0xcfc4b184cd1096) (w 0x3af2043c4cb010e 0x50e23881430cfe 0xbbc0eb81ff1dad 0xb042aa8785211e)) (q (w 0x1994456862a8397 0x7fe2d382d50b8a 0x14e02981dd1e7d 0x72e1c381ff0395) (w 0xb040e581df199d 0xa8c0358053043e 0x130425185e7090a 0x321c2958531097e))) (q (q (w 0x14e2a884b51d8e 0xcac11381d705e9 0x39cc0b182291366 0x2fc1a085550ab2) (w 0x1dbc206886b020a 0x244ab890b0876 0xa8c0c281608397 0x72c2f085c483ff)) (q (w 0x1f7c1f58ce308aa 0x61425541cb9b86 0x42c41e584330142 0x9463ef8539070e) (w 0x1a1420883730d55 0x169c2f083790486 0x7740218cdf04a2 0x72c0038a6b07c2))))) (q (q (q (q (w 0x41429c87df03fe 0x25ac24c83871b86 0x77c4f340078aa2 0x13340298105000e) (w 0x1e1c384b51d8e 0x10e3838743099d 0x14e15981b10b6d 0x258c25a84491d8d)) (q (w 0x13d4277886b000e 0x132c04384eb10d6 0xee42ba83f2800f 0x59c413847319be) (w 0xf343ef81610272 0x126429981051b86 0x25a427b886b12d6 0x1422043c4eb000e))) (q (q (w 0x25ac04385a10c26 0x189c2958562810f 0xa3401a83ea8363 0x2e43b985c91582) (w 0x15642a28aad0182 0x12920e5c6790686 0x1d5c4d487a5174e 0xfcc3b687630ed2)) (q (w 0xdfc1c08cdf0772 0x1e4c41384730396 0x58409c812302ce 0x131c1e687df02c6) (w 0x253431381050362 0x19e424c890b12ae 0x1dfc6a441398012 0x17ac32a8461084e)))) (q (q (q (w 0x2b941d841b1990e 0x384410f80df0366 0x41480082970362 0x168431381df1552) (w 0x21c00484990272 0x21ac27684f309d6 0x21e003896909ee 0x87a09cc6431021)) (q (w 0x2ac32188270206 0x4e410f4103990e 0x370c708874907be 0x2aa424c908f0206) (w 0x2532081c1df020a 0x25ac33c81031d7a 0x258c1a184710412 0x25a427b886b010e))) (q (q (w 0x19d2003c00709d6 0x40e18380878b52 0x132003c4cb000d 0x5dc408404d8a66) (w 0x126402641779cd2 0x6c61c3810903d6 0x87c57f8f571281 0x2e437c8035154a)) (q (w 0x2d040888113016a 0x242c25a8a611656 0x420c13884e68397 0x1d443d18ced0726) (w 0x6c44b58aa90396 0x189c48589570686 0x381424741b190d6 0x132c0d841ff8346)))))) (q (q (q (q (q (w 0x6c6275800709ee 0x258a121c5311d1d 0x3932128c551072e 0x1bc24280b51956) (w 0x68c2518ea902ce 0x1c3c4b181771282 0x258a0bbc009150a 0x2d4257906b1196)) (q (w 0xa3e0b3806f15ae 0x321c0bb83310946 0x6c44b4894d10d6 0x1db214bc4eb000e) (w 0x337c1dc83f90c7e 0x258c469827b08e2 0x5dc198828e8547 0xa8c2518d0f0016))) (q (q (w 0xa5c24c8e11150a 0x25a400384eb129a 0xc220bbc86b0362 0x1ab2147c7570e0e) (w 0x179c2428cab1512 0x105c037814312c6 0x25ac2518c8702ce 0x242c4ab84eb04a2)) (q (w 0x1c43581b112d2 0x10da0a1c00902ee 0x33c650821f010a 0x22420bbc10901be) (w 0x5dc0048e4d042e 0x21ac4b484eb0946 0x258a0a1c1b10286 0x1c146d1875518b2)))) (q (q (q (w 0x419408981991282 0x5de05f83411d52 0x1d544b585490eb9 0x258c38287070aa2) (w 0x242c4ab82af0226 0xd0405f8177129a 0x1c0a184f509de 0x1e31381b112d2)) (q (w 0xcc43d287dd0f59 0x11c429c870f0a82 0x132c003414392c6 0x384c018856c800f) (w 0x16942f08d810cca 0x87c01782468063 0x52c1188121085a 0xdc410b81671c9a))) (q (q (w 0xbe004806d052a 0x52e0898b2d16d1 0x127c295850b1121 0x2a0bbc00902ce) (w 0x24ca0d8c47d0906 0x132c00382318992 0x6ec5f28024800f 0x28f47d8821f2066)) (q (w 0x960ef859d0aa6 0x7240448067043d 0x2a044c42d02fa 0x3ef404480a700de) (w 0xbd2044c42d02fa 0x264c280417d83be 0x2e439387430f66 0x2b843d587a10182))))) (q (q (q (q (w 0x91e2398d791a92 0x9463d78a3715c5 0x117a144c2891f01 0xab429881610986) (w 0x27f4005825d04be 0x5a435685ed0742 0x241b4864f1f96 0x1aa45628f6e84bb)) (q (w 0x97e1b48fcb0606 0x97a14bc3031419 0xa5c113425f8012 0x1ab433486870bde) (w 0xd7a14bc0090d52 0xa8e004810502d2 0x123a156c34d1501 0x407c35f42cb9786))) (q (q (w 0xb3e17782f30cd2 0xb561e883d7123d 0xda44f684eb04b9 0x3f0212ec4eb11da) (w 0x308c66742e78012 0x209c62e88d302f6 0x258c74c88fd191a 0x9744a081a305ce)) (q (w 0x37d42e486690d0e 0x24cc275836903e6 0x3eea0bdc00711da 0x151c581828d054e) (w 0x360442386850792 0x13ac4f685e11792 0x280443c80090932 0x1c47681130dfe)))) (q (q (q (w 0x5ec43580bf2182 0x132c425893309d6 0xa1c17f839c82f7 0xa9e0b483a084bb) (w 0x23b41b48fcb050e 0x99c4a642eb8012 0x323446984eb1d7a 0x1c47684eb08e2)) (q (w 0xda474c89630cee 0xbac1738df503e6 0x7ce00388ed09d6 0x9601281df1e79) (w 0x99e4698f57043d 0xf020f9c1f31265 0x30ac6cd401f803e 0x19a415f81d7044e))) (q (q (w 0xbfc0828c6705e6 0x1c47682e78012 0x8c57242eb89d6 0x30ac2288c55019a) (w 0x5c0ef81d70b5a 0x41463380c905e6 0x13ac00482ff0047 0x5ec175800711da)) (q (w 0x2401140cd8996 0xbcc15882cc8047 0x9740eb833105da 0x7cc43580bf05fe) (w 0x3342f4884b02f6 0x1c26588ed09d6 0x2cfc18540cd8012 0x19c44a080bf0562)))))))) (q (q (q (q (q (q (q (w 0x154416d855510d6 0x25ac222900b0d06 0x23b42758499019a 0x24265884b000e) (w 0x5ee17f82a2819b 0x13dc435800711da 0x5a407e41f392d2 0x1d0c3e080b081fb)) (q (w 0x201416a86950ba6 0x3a1412889e91016 0x11c433c84ed09e6 0x23c09e815a8163) (w 0x337c3148e55054e 0xf9429882430b2e 0x2534708855303ce 0x255c27582670162))) (q (q (w 0x258c35784991216 0x13dc4358aa902d2 0x2c6082800711da 0xe840aa80850b45) (w 0x21f447e8331104e 0x2c44a085cb0346 0x23b42758169020a 0x258c27b886b000e)) (q (w 0x3340f989690012 0x2c626589331096 0x4f623189c31291 0x432c033805902e1) (w 0x221202cc00902d2 0x1c47682a102d2 0x24cc4b484f710d6 0x7ce83b8dc282e3)))) (q (q (q (w 0x5a4242806f0281 0x321c25181418012 0x32840b4849903e6 0x90c66f42518976) (w 0x94410f80cf01fa 0x115c09c40fd8976 0x370c7418161024a 0x4e60b48499020a)) (q (w 0x4e465081f3043d 0x13dc43581690932 0x4e6275800711da 0x71401988d700c1) (w 0xf140a88b9d06ca 0x240b480df00e6 0x504123882682a3 0x4e46438151043e))) (q (q (w 0x3f44a0890b12ae 0x13dc43580b102e2 0x23b442580cd12d2 0x132c2758933000e) (w 0x25a427b886b1552 0x2c62658933019a 0x17ec1dc88970d89 0x25ac2998fff1496)) (q (w 0x2c44b1847101be 0x12ec4b189410b96 0x3344b484f710d6 0x3f627584cb1266) (w 0x328410f907703e1 0x4e6299859f02d2 0x5e17f80c9002d 0x2c44b580fd0271))))) (q (q (q (q (w 0x3344b484f710d6 0x132c00388ed1266 0x13dc68a886a8193 0x32449980cd12d2) (w 0x1c47680b112d6 0x1e26480090996 0x2f12007c009001d 0x2772058c7230ed2)) (q (w 0x189a064c00905fe 0x1e00380cd8212 0x8a07ec7a11545 0x2417f8255004a) (w 0x28b42e787fa804b 0x1c0868eaa8273 0x944b4834f002e 0x5e435893312c6))) (q (q (w 0x8e17f82e70045 0x3654154864b13dd 0x19f42e98a110fba 0x1e7c3d286570cf6) (w 0x2a8c6eb8a791536 0x1c485895708e2 0x25a44b1834f129a 0x21ac49980170046)) (q (w 0x26cc3ef8162802f 0x4146338531098e 0x1264282851105fe 0x39c30a4023802e) (w 0x2fc00384711a7a 0x258c28883df0932 0x212c43589330046 0x1fcc07e4017802e)))) (q (q (q (w 0x5c4b4834f017e 0x24cc425800710d6 0xe7200bc17b12c6 0xbfc08282f3047e) (w 0xfb2011c2a10012 0x19bc7b0896b0a66 0x8c4b482ff18ce 0x5e00b886b1266)) (q (w 0x8e28b85070015 0x2bb2012c9b5104d 0x204207ec33b069a 0x5ec00b41519a1a) (w 0x24cc4338962802f 0xec57d4163800e 0x1be4088403b8222 0x2e401d890b096a))) (q (q (w 0x1eac38381630182 0x1c49989631546 0x2fc564403b9096 0x24cc425886b000e) (w 0x5c6003853e82c7 0x34aa0bdca8508ed 0x7c64b481c58686 0x96003802502f6)) (q (w 0x29240888ae707e5 0x11cc3d587a30e0e 0x12d40bd88271d16 0x7c428c8ce11216) (w 0x9405a80c10172 0x9649988ed000e 0xe4c1d78cbb1c75 0x1e843ab89931c9e)))))) (q (q (q (q (q (w 0x255c00381710f56 0x25ac17889690686 0x24cc47680250012 0x212c00b803b02c6) (w 0x321c28b8140802f 0x414289821f03e6 0x5a424c8aa90a52 0x212c5648932804b)) (q (w 0x115c2634141800e 0x145c643800b02c2 0x1e8c19881cb118e 0x1264003854314f2) (w 0x209a0b8c1051552 0x2d40b88473004a 0x3f044b4867902d2 0x244768d1512d6))) (q (q (w 0x1e8c29f40259266 0x1c28c8aa90396 0x5ee0ec800a82e3 0x25a40e2804d12d5) (w 0x7ac24c800702e2 0x58c0a08025070e 0xec00b89331096 0x11417a40078992)) (q (w 0x5e3ef8dc30cde 0x216a012c009044d 0x2443b403b8012 0x1360048b9c808b) (w 0x22d20a0c0091855 0x245a541638012 0x72e004891282e3 0x307a0ecc0091a85)))) (q (q (q (w 0x244b841f18012 0x89e0048d8a83e7 0x244211fc0091b05 0x244cc42478012) (w 0x956004901684a3 0x422a12ec0092001 0x244c542678012 0xa9e004904a8547)) (q (w 0x3932166c009192d 0x2471242db8012 0xbae0048d9085cf 0x26e2178c009147d) (w 0x240c343098012 0xc2e0048dbc830f 0x2f22195c00914cd 0x2461a433f8012))) (q (q (w 0xde60048bbc86e7 0x2b7a1c4c00919dd 0x245d6438d8012 0xe760048692872f) (w 0x5d21d2c0091269 0x241af41758012 0x896004822486bf 0x5121bdc00906f5)) (q (w 0x2402441458012 0xdb6004836c8093 0x1da020c0090081 0x2418f40778012) (w 0xa6e004829a863f 0xa6208bc009022d 0x2414f42998012 0x1e06680068013))))) (q (q (q (q (w 0x243214fc01702c1 0xca2069c0f301a6 0x73c5b940f3869e 0xa7a136c57d04da) (w 0x93c0fb429f820a 0xc54043424f839e 0x1e2658006810f 0x2cfa0d5c3bf0355)) (q (w 0x1c82194c865017e 0xefc11687031e36 0x3aa46808113167e 0x2fc165c1a30596) (w 0xec647388db10b2 0x7164a881c5129d 0x14ac0bb829d0545 0xf2e29c84d882ef))) (q (q (w 0x20cc49143d1800e 0x2cd21f2c00707bf 0x348c31482651842 0x220a132c44f20de) (w 0x22440880cf0242 0x28440518d1087d3 0x25aa051c3d30bfa 0x77c01443ed87ca)) (q (w 0xa617f83ed021a 0x164410b86230029 0x154c2ce81df1f62 0xa60148962802b) (w 0xd3c4d78a251929 0xfb41b6886a87db 0x25a44b182ed0562 0x25ac42582ff0312)))) (q (q (q (w 0x25341b6c1df1282 0xf4449980290b82 0x23b4491896b12c6 0x10244994029800e) (w 0x248c01b8189129a 0x1da47a643ed800e 0x1c0c0d0801f1582 0x14dc087826f056a)) (q (w 0x7e3ac834f017e 0x68469a8a331e11 0x1c5c00f80eb1a66 0x13c427c87730802) (w 0x5547d68c78803f 0xcc415ad0cb1f7e 0x1d9441389930d32 0x107c20d83f9179e))) (q (q (w 0x19e427584170846 0x20c43bb43f192d6 0x205415982030cc6 0x201c39f832d12fe) (w 0x181405887f90f16 0x9f423a8a1d0bf6 0x3eb2058c5770cf2 0x23434f83550532)) (q (w 0x209c0238811056a 0x137426d84eb0162 0x26f443583f10f2a 0x7c47689330aa6) (w 0x25ac7e285570aee 0x255c003892312c6 0x25a41f283d11216 0x258c4b588ed07da))))))) (q (q (q (q (q (q (w 0x122a00fc84b0052 0x2c633c84ed09e6 0x432c15a806f00ed 0x209c03bcfbd02fe) (w 0xfc43ca84db05d2 0x21ac058893302fe 0x654198833b069a 0x25040d185cb10fa)) (q (w 0xfb44b48fc5003e 0x258c4ab890b0052 0x13ac003892312d6 0x1de43c3401f91da) (w 0x2c62e089228053 0x248c4b4803707bd 0x26ba0cac96b000e 0x14e1a180bf00a6))) (q (q (w 0x1e5402989cd1ff1 0x272c7fc40538ede 0x14e3b7805308e2 0x35dc3fb8a4907f1) (w 0x19e4211841f0836 0xad602388108533 0x16745c9890d07c6 0x1652086c1df021a)) (q (w 0x17ec2d883e9040e 0x12dc6ab8827079a 0x26344d480af0672 0x32543fe87f10eae) (w 0x258c0ef810d1282 0x297a086c96b1552 0xf242b98baf0056 0x81e469879d048a)))) (q (q (q (w 0x376c4a08553064a 0x5ac554810d03d6 0x13c426e893310d6 0xa6402984db09da) (w 0xd0c27589571216 0xf9442580071246 0x7c0ca83870d22 0xfda00fc96312d6)) (q (w 0x1c49183cf08ca 0x180c6ab88051492 0x25ac4b18195003e 0x38b409b87da803f) (w 0xdc419405384f6 0x248c4b1896b12d2 0x80c1c1410d800e 0x16144bf8dc70182))) (q (q (w 0x1ff43a187370e8e 0x255c48589a9131a 0x7c34d87f1088e 0x248c425896b0cf2) (w 0x6560868963000e 0x2fb42ce83b914b5 0x29243fe87270b5e 0x154c3fc87dd0fee)) (q (w 0x2ebc18e8b4c848b 0x1b4c43587310a1e 0xee41de80b5017e 0xfe41e683d51002) (w 0x60c00a83f704e6 0x17ec74b8245104e 0x255c4858fd10c66 0x1ff43a188ed0d22))))) (q (q (q (q (w 0x29243f889a9131a 0x24cc3fc87dd0fee 0x1a6c3fd87a71546 0x1c491896b0cf2) (w 0x258c23585d1082e 0xdb20c1c9410aa6 0x60c2ab83bb0fda 0x253447681950ba2)) (q (w 0x24cc3fb87b51096 0x1a6c3fd87a71546 0x7c4b5810d0cf2 0x1c1c11d418392c6) (w 0x27bc20085851016 0x248c4ab890b1f8a 0xcec003896312d6 0x60c086884b069a))) (q (q (w 0x25340038014832b 0x165c05483b6848b 0x209c2fd8ac12196 0x26b41e683d5077a) (w 0x17541fb83f90b5e 0xcc44ab890b048a 0x1c9c23583fb0676 0x1f743fb8a490ffa)) (q (w 0x24cc287817f0ff2 0x1a5c3fd87a71546 0x258c4b586790ba2 0xd3c43580071246) (w 0x43400f894d0aa6 0x2fb43f681968153 0x25041dd8be31fa2 0x29243da87dd0152)))) (q (q (q (w 0x1fc43fb87f91352 0x6542e8846b0d2e 0x19e44b1801f12ae 0xd3419d88ed12d6) (w 0x34d2054c10d0306 0x1c24365811f034e 0x3ac1c188150e8a 0x3a5c4bf85850646)) (q (w 0x26344d487751be2 0x242c3fe87f10e86 0x248c24a867912ae 0x161440a411f800e) (w 0x1da0c1c9a912fe 0x136c2d788270a1e 0x1e7c3eb8aa31266 0x540c1871d0ec6))) (q (q (w 0x2504198834f10d6 0x2d7c1d7869b1cd6 0x7c4258957023e 0x23b4086867912c6) (w 0x1c054896b129a 0x5400380b0802b 0x3f6a00ac96312d6 0x111c4ab890b0ede)) (q (w 0x2a5c3fe87570fe2 0x1c491834312c6 0x19404e407792d6 0x2f8c4a08269084a) (w 0x1d2433282650b3a 0x2aa470e842d0362 0x5cc0ef804310d6 0x1fec3d38aa31266)))))) (q (q (q (q (q (w 0x1ff43ab8339104e 0x25ac0038343152e 0x3d744b1846b0ba2 0x258c03b85d108d6) (w 0x25ac54b87f90fba 0x3c9c4a040438686 0x1dbc10880470182 0x25fc20b837f1b8e)) (q (w 0x255c48580431f7e 0x111c4d4898d0e86 0x1e9c55189330fe2 0x258c54b87fd0ff6) (w 0x25ac00389230686 0x376c336817c8087 0x3efc02389410b6a 0x46c07383cd02ba))) (q (q (w 0x1dd46f884b70bf6 0x5cc021849518a6 0x263433c8aa31266 0x1fec3d387f11352) (w 0x258c3ab8339104e 0x25ac1a18a970ffa 0x74a021c0071246 0x2fdc32f81eb026a)) (q (w 0x27ec0518b9907ba 0x255c021894d0bfa 0x28443a1838712c6 0x26a41c587f90fba) (w 0x2a5c3fe87570fe2 0x212c0868343003e 0x1c491801512d6 0x7e71e89a6802b)))) (q (q (q (w 0x624499847109d6 0x24cc1e984710b06 0x25a401b8189129a 0x23b400a89631246) (w 0x11c4a04043800e 0x24cc190832f10fa 0x54021896307a2 0x1194604407791da)) (q (w 0x9a43ca8fd9079e 0xc840bf83a1082e 0x1a5443583d11266 0x242c03b8331069e) (w 0x23b44b1892312ae 0x544a68043000e 0x4414469889680ef 0x2e7c43f8669084e))) (q (q (w 0x28e435809d8642 0x1dc27684f11266 0x544a6804311da 0x9f4218407789d6) (w 0x11c7de8941104e 0x2a605f896310fe 0x2c6c0888b2117d5 0x43600384d88163)) (q (w 0x12e4073820510f5 0x29243ee869b0cb2 0x1e943938993131a 0x1eac3d0879f0f46) (w 0x255c48584710a76 0x1abc4b180071246 0x2a4051411f802a 0x634190832f09fe))))) (q (q (q (q (w 0x212c08f89330a3e 0x143c04e40a3802a 0x28c1a7886b021a 0x10c4768015129a) (w 0x3ec096404380ee 0x14e44de8a2102be 0x23b4360868b0a3e 0x1c9c777894080ef)) (q (w 0x12343b6827d0002 0x3ef471183f7104e 0x3c0bf8e1d08c2 0x15dc3618e6f00ee) (w 0x258c003892307a6 0x54021810d0a3e 0x54086852711da 0x100460a8f9a8003))) (q (q (w 0x31d2007cb1b0ad2 0x10e1e98471017e 0x433203bc3411fa5 0x6ba04ec01507a2) (w 0x28140638b2f0566 0x81c16c88108147 0x2a62878553008e 0x9a413f8089104d)) (q (w 0x36943a6408992c6 0x22455783930cb2 0x2a44a08ddb0b96 0x21ac554816b09ae) (w 0x248c4ab80a3017e 0x212c00a86af12c6 0xf444998007070e 0x404e89690686)))) (q (q (q (w 0x36ec5bf40a3929a 0x2cd4105827b03d6 0x5cc34f8161010a 0x212c4b18fef104e) (w 0x25a41a18007070e 0x542938001013a 0x2a2063c3d11266 0x21ac554816b09ae)) (q (w 0x5442580c7017e 0xf444998001070e 0xd1c56140a9813a 0x22458f40c78b96) (w 0x21ac1dc84d715de 0x31c05a80bf0966 0xb04362861f09fe 0x77c17a908f0cde))) (q (q (w 0x2a44a08ddb0b96 0x258c05180e70a4e 0xf44499884b002a 0x404e89690686) (w 0x263440940a3929a 0x2241c940a98e9a 0xd0c49980a918b2 0x248c639886b12c6)) (q (w 0x21ac55484d7000e 0x25a4003892318e6 0x3f8434482b48113 0x39c29381730d3e) (w 0xf4c09980150112 0xd0c05185771246 0x4003809d12d2 0xf44499884b12c6))))))))) (q (q (q (q (q (q (q (q (w 0x19c1fa8a5e8113 0x135c55581b101be 0x2a60b985270a1e 0xd1c07387bf14e5) (w 0x2a443580bf18e6 0x25042a78ddb0b96 0x212c1e981330112 0x2744b48343070e)) (q (w 0x15dc00389230002 0x5429389630146 0x103a000c3d11266 0xe4a00ac6fd0cc2) (w 0x62426c40898dc2 0x28e4768007013b 0x2a6201847b2139 0x1ec580802d0e91))) (q (q (w 0xb62408fbf1022 0x248c08580150a6d 0x5642580bf000e 0x25841fb846d1761) (w 0x2e0c3b48203055a 0x1bf43818a01131a 0x1ee1e9810f0dfe 0x38e42fc854f20e9)) (q (w 0xf4c84e80471282 0x31e4a6886b0a1e 0xe5c1d08365005a 0x242c413807b016a) (w 0x253442580071246 0x21ac28780a912d2 0xd94063402d8002 0xb415284870732)))) (q (q (q (w 0x26f400a886b0192 0x23b400083d11266 0x248c4a680a312d2 0x21fa00ac96b000e) (w 0x13646fe84ff0902 0x546fe852d1022 0x5600388ed0002 0x25a442589a5135d)) (q (w 0x28040038923006e 0xb637e898d0dfe 0xe5c054804b1489 0x24428782a503b2) (w 0xb4087404b800e 0x26f4025886b017e 0x400a83d11266 0xe6a00ac84b11da))) (q (q (w 0x31d2016c169009a 0x1074205407b88e6 0x264c4c687690f56 0x1bf438187071402) (w 0x19b484340918dfe 0x66c508857e8147 0x3aa437e865f0342 0xd3c05f86e31506)) (q (w 0x255c485886b018f 0xf4c0c489691096 0x3260038923129a 0x1fa085c3611fad) (w 0x1d0c4c68a110efa 0x17242af87bb0f62 0x38e42a781a30c8a 0x105c24080471282))))) (q (q (q (q (w 0x42c2938fbf12d6 0xf4c064850f0152 0x248c4ab890b129a 0x326000884b000e) (w 0x46c2758b470dc5 0x11ec292845b0a96 0x42e42580bf0002 0x16640b080111f7d)) (q (w 0x441467a89410126 0x3aa415881990346 0x212c05f80011506 0xf3c23c4093869e) (w 0xefc5d4871907f2 0x1c8c3b48beb1e12 0x25040d18d350e7e 0x8347df8417008e))) (q (q (w 0x42c27f8093012a 0x15dc025886b069e 0x6244b488870192 0x242c1e88933137a) (w 0x3ac07380010c5a 0x248c425801501d2 0x3b4a00ac8ed000e 0x26c44b7404b81ce)) (q (w 0x1bfc37e8a01131a 0x2d02049c0bf0226 0x3c6998c150636 0x4f458d84f30802) (w 0x2561a186791a56 0x2b22052c8bb0149 0x11a40c58401182a 0x2584147878e8193)))) (q (q (q (w 0x261c52780e90192 0x42e3f483d31636 0x2b2208dc2a71375 0x21aa08fc0bf09ee) (w 0x212c00a812d96b2 0x25a401b894d07a6 0x2042099c0071246 0x25aa09acfbf1b12)) (q (w 0x25046ad8e5d16ee 0x19442d386770bf6 0x179c43a84810d4a 0x99c054828b026a) (w 0x4086850d0266 0x248c4b48037129a 0x4b44914133800e 0x4b64258015000e))) (q (q (w 0x3b6c0238ea31281 0x143405481350bce 0xf4c09981eb025a 0x248c4b48037129a) (w 0x1c00a83870002 0x9041ba4037821a 0x1d2458088c70d1a 0x4ce23782388153)) (q (w 0x28044c690690591 0x43e08786ff0dfa 0x2d455480a90149 0x29600a83870002) (w 0x9744b5822915a5 0x16840ef8eff079e 0x25bc32d894d025a 0x26344d489b1135e)))))) (q (q (q (q (q (w 0x39c37f86fd1402 0x21ac05f8f9b0226 0x1c000862d1246 0xdc1a1810d1096) (w 0x42f410040a9802a 0x1fcc1a387550456 0x44c37f87051402 0x10fc7a2412d8686)) (q (w 0x1bac6ab80970136 0x9d43a687531352 0xdfc1c087311126 0x3efa04bc679149a) (w 0x25c41380a50896 0x1cc41148a5f00ca 0x37bc36986e50a1e 0x4b405a80c10172))) (q (q (w 0x2c6c526838106fe 0x431689571216 0x5ac1a18691070e 0xdc33c810d0152) (w 0x1c49180151096 0x26e2938132812f 0x434000809712d6 0xdfc4bb40978152)) (q (w 0x293431c81a1014b 0x2fc75089a11636 0x212c4ab890b10d6 0x1c49180970686) (w 0x2a601b80150cf2 0x355c87f83ff0c19 0x29241e08e0909f6 0x32dc0cd85db1352)))) (q (q (q (w 0x161c3a6874f0ea2 0x1e6c68e8bb31ce6 0x305436987cf0ec2 0x4b406080b91bde) (w 0x2c6c526838106fe 0x4bc096c6790686 0x248c4ab890b0152 0x212c00380010c5a)) (q (w 0x25c01b810d0a72 0x39c53d40a9802a 0x248c43580bf1f36 0xdc1a1884b000e) (w 0x541c3809703d6 0x5608680a912d6 0x25ac086809b0001 0x37c2000c0150152))) (q (q (w 0x26940fe4015931a 0x1bfc37e8a01131a 0xa1c0a0839e806f 0x418989f502de) (w 0xe6a04bc96911da 0x7940c08c5d0282 0xc048708827063a 0x66c56085af15da)) (q (w 0xb1c24b89410036 0x12e430281fd0592 0x274452487dd134a 0x1e943938743131a) (w 0xf543d5879f0f46 0x10244a68b450a82 0x44ab890b12d6 0x11c4003892312d2))))) (q (q (q (q (w 0x24bc7c2894c8037 0x25a447680970036 0x6e4b180071246 0x25e51d8457200d) (w 0x25a400d82e70001 0x13dc09c401b91da 0x2afc143804c8153 0x2a4435810d9572)) (q (w 0x76c0f7413392c6 0xa4c0124135850e 0x55c0918135005a 0x3ab43329086826b) (w 0x258c497894c8273 0x1a6a0a0c0071246 0x1e7c4c9898d1b1e 0x20420abcaa30f42))) (q (q (w 0x51c02680731716 0x5bc09a883b1e32 0x275405180b280e7 0x127410a8121009a) (w 0x135c039811900aa 0x406a800702de 0x55c27584f710d6 0x1c49189630282)) (q (w 0x6c476813312d6 0x182a02ac0010626 0x37c42c2844316c2 0x27443d38813097a) (w 0x1fc43fd898d1352 0x25ac48584f7145a 0x462039c0071246 0x27d2051c0d501ea)))) (q (q (q (w 0xc4c02a80010542 0x9ca02ac8ed0002 0x2090c32d1356 0x40c402641338602) (w 0x25ac054886b0ee2 0x209ac9630002 0x4cc0514141874e 0x53a0afc00102de)) (q (w 0x1340168025046e 0x4540b08ad10272 0x3cb209cc0d502de 0x187c3628669022a) (w 0x1c0a081391516 0x4d4000816f0266 0xf4c5598812822b 0xd9482141399246))) (q (q (w 0x4e44a680f50fce 0x3540af81150a6a 0x55c27584f710d6 0x1c491800102de) (w 0x15409a813312c6 0xdf202ac8ed0036 0x1ce43cf8699083a 0xa9487141158fe2)) (q (w 0x4e47d388268273 0xf4c409878b0ed2 0x50600389230002 0x55e1e982231ba1) (w 0x76401681e5129a 0x2784413812308e6 0x2aa417980d3039a 0x1cc43580d501ea))))))) (q (q (q (q (q (q (w 0x248c099862d0002 0x89c4a64073800e 0x403989f50282 0x23b400d80550266) (w 0x14ec53a8b628037 0x1ce4a6805588e2 0x4ce000830111d9 0xd9c0b7847f05dd)) (q (w 0x10244a680010fce 0x258c003892312d6 0x26cc22d414181ce 0x141428c816f05de) (w 0x407381411836 0x2df43f383a28283 0x44b481411b92 0x4cc00d80e711da))) (q (q (w 0x1ce03989628283 0x12cc01f8027078d 0x21ac0bc80d50232 0x3cb433784eb09ee) (w 0x13845e389b2807f 0x2d9c25989d502c2 0x36408c8057004e 0x1c4c03981e70f3a)) (q (w 0x19a479580f102de 0x4d401f8f2d0cde 0x400389230282 0x4cc00d80e711da) (w 0x23b41738968804f 0x25342398156807f 0x7340f28073904e 0xe5c179802d01a6)))) (q (q (q (w 0x13dc43580d51552 0x9c476803f09d6 0x400d80e70266 0x1ca2016c0071246) (w 0x137c3e782290646 0x182c30687e7092a 0xbcc0e68223129a 0x161429d8f0f08d2)) (q (w 0x26a43d3897f1aae 0xb434d87f10ff6 0x242c4b5803f0cf2 0x248c073800112ae) (w 0x4cc013862d000e 0x3d2c039402d8036 0x3cac09c8669039a 0x248c013802d1e5a))) (q (q (w 0x39c4768001000e 0x228418c401b8036 0x23b43b88000804f 0x2ba00dc01b0662) (w 0x1e7c387802d860a 0xfe23883410a82 0x209c6f1805d0145 0xc14016879f157a)) (q (w 0x21ac4918409129a 0x1ce28c8142805b 0x19e413d8d270721 0x27bc20a8a708147) (w 0x31430280a306fe 0xd0c33c8121143a 0x25a2051c27b08e2 0x9ec5dd80a300e6))))) (q (q (q (q (w 0x253401f886b005a 0x255c48589630812 0x248c4b5801b0002 0x77c179402d800e) (w 0x32c15b403f860a 0x3d4182911c8147 0x1740518118815f 0x1e7c6bc882702da)) (q (w 0x253417981dd015e 0x1c49180f5007e 0x363201fc001060a 0xc5c04f405d88e6) (w 0x5840ad845309ca 0x32c06c890d010a 0x347448a409f82da 0x3b42ef86d50342))) (q (q (w 0x25bc0e88661092e 0x255c4c682231026 0x20641bf80010212 0x1c491803f0682) (w 0x1002051c96b0036 0x17d483e86f10a7a 0x2da2057c74d0f3e 0x3b2062cd791392)) (q (w 0x196c1ea82c90176 0x1acc50084b70972 0x1d743e7874f1302 0x1bc429e872f0dee) (w 0x26341a0907d1992 0x3d2205dc0af1352 0x37dc4a040cb83f6 0xe425b8aff0926)))) (q (q (q (w 0x645b680cb07aa 0x263484187430e4e 0x436460d812f013e 0x1d5c1c9826901ea) (w 0x2bc05180bb0f56 0x255c084802d0c5a 0x314413816d1216 0x25a4000803f0682)) (q (w 0x25ac29c801b1ec2 0x3cfa01cc0071246 0x2bfc4a040cb83ce 0xbd409481cd0a8e) (w 0x127416080b30966 0x306c01c80cb043e 0x25a4097809f21b2 0x9a4393894d1ec2))) (q (q (w 0x1eac3ab80970726 0x18b405780a30176 0x242c4ab8109005a 0x314413816d01ea) (w 0x6c491803f0682 0x1c29c800112d6 0x151c35c821e8073 0x17847a985531132)) (q (w 0xe4459805700a2 0x314413816d012e 0x3d405780a3129a 0x242c1a08f6112d2) (w 0x248c4b5800112ae 0xfc0168539000e 0x15c84240398036 0x15e56c802280a3)))))) (q (q (q (q (q (w 0x297c14e8e3502a1 0x25e00080d51602 0x25a04fc51905b5 0x6c1c3853900ae) (w 0x21409189de80af 0x19c036890d004a 0x144877809f00ae 0x378c07a80d51552)) (q (w 0x1c00080c5104e 0x6c01f802d0a72 0x2622036c03910d6 0x1942398d7904f2) (w 0x5940c3814f104e 0x1464198803f005a 0x1b41a1896901aa 0x401c886b0036))) (q (q (w 0x1441c48a3880cb 0x8540a48123013e 0x35428c80f502ca 0x1944a6805d104e) (w 0x1b4198834312d2 0x4016803910d6 0x1c491801b0a72 0xcc1e28488805b)) (q (w 0xfd403481b30392 0xc147b44033852a 0x1d406c8d208073 0x16c0d980391d4a) (w 0x3d4182813b022e 0x93413883848073 0x39e454e85c70cfa 0x258c827896909ee)))) (q (q (q (w 0x44ab80390e1e 0x6c1a0802d0d5e 0x13dc1ac89c68073 0x19c144802480b7) (w 0x1cc43540658066 0x1a600d803f0072 0xd0c4b1870f007d 0x1a600d806912d2)) (q (w 0x15a036c5190235 0x209c1ae805100de 0x40b28aa9018a 0x1a403689690686) (w 0xfc016803910d6 0x63c000401b8036 0x62447640018036 0x10244b6401b92d2))) (q (q (w 0xc4928965129e 0x2194204886e805b 0x102440e403990d2 0x206c41288211056) (w 0x249c054885e807f 0x170449540519242 0x1a62b0884280af 0x24c00184491295)) (q (w 0x10c4b3406980d2 0x6d2039c84f12a2 0x1d647083410bee 0x3d844a8805512cd) (w 0x14401c834f09ee 0x25e0008003000e 0x2492034c00300d1 0x37fc4b2405180a2))))) (q (q (q (q (w 0x1440008003012e 0x403401f4097800e 0x1a4472830304aa 0xc2048a0b017e) (w 0x1a6000800703aa 0xc0c12a805d007d 0x252c424809311d6 0x1c0ea800300d2)) (q (w 0x1c0ea80390002 0xe403980010006 0x400381d50006 0x95423a803e80d3) (w 0xc003830318ea 0xf4c05f80750002 0xc49583771262 0x2184000800703aa))) (q (q (w 0x1a3c4b3403f80d2 0xe404b802d12a2 0xc003803f00a2 0xc02b403f8002) (w 0xfc4988937122e 0x201fc001000e 0x444c478405189aa 0xfe028803e80d3)) (q (w 0x1464578b7d0a21 0x2df41238153059d 0x1a0c00186c10606 0x401f800300a2) (w 0x11c42bc8e8880a3 0xd3c27b805480e7 0xaa43254075909a 0x28443ee8d951dfa)))) (q (q (q (w 0x195c33d867d0ba6 0x2a6c6eb879f0f4a 0xd3c27b854301e6 0x23cc48d892508e2) (w 0x400180071242 0x253c05f80728127 0xb3a039c0031086 0x17ec22c8dcb01ce)) (q (w 0x3a8c33486c10d7e 0x1cc0218074812f 0x259408f88488087 0x14404980010086) (w 0x2192021c00109aa 0x1c42f8003158e 0x10e02188690002 0xf4c001854f012d))) (q (q (w 0x31c04340738606 0x23dc47080731252 0xc49583d3125a 0x24ac1e980bf0db6) (w 0x21840288b6f0006 0xfc0038377122e 0x214201fc0430002 0x135442740438342)) (q (w 0x1d6268800080a3 0x754492403f807e 0x25e18a810c8127 0x1a204fc00311ca) (w 0x28e0498003012e 0x26143eb8c010c65 0x2a634183d308e2 0x2a40738307022d)))))))) (q (q (q (q (q (w 0x14644d388950b92 0x28c04b88e111de 0x4049803f013e 0x32444a740a3800e) (w 0x2a6000803f0006 0xa5c059c5ab0ce9 0xc1b485190606 0x5a439a835e8177)) (q (w 0x2dbc23883d30606 0x1c049803f0176 0x28e05480010146 0x140c2048dbf00a1) (w 0xfc05480a306ee 0x28e00380010126 0x2cc44c68a112051 0xf4c1fb87630153))) (q (q (w 0x2394477806908e2 0x24c00180a311c2 0x2ca051c0070002 0x146404b830304be) (w 0xc05188eb12ca 0x35c2051c001007e 0x1c1c4c68ff91d2e 0x15043d5879f0eae)) (q (w 0x2542059c4711636 0x23fc23880b3003e 0x14643c18003128e 0x7e001892b129e) (w 0x1c0008d8d0125 0x24c051801f08e2 0x6d4000803f000e 0x1c00080930146)))) (q (q (q (w 0x19c0198a5e8177 0x24bc00f406781be 0xfc00380930146 0x31600080bb16de) (w 0x19bc25983b90d99 0x39c09d82ef01be 0x7c1e98307018a 0xfc00380930146)) (q (w 0x31605d800116de 0xf4c06284eb15f5 0xfc00f80bb16de 0x28c00380010126) (w 0x25443a589ba803f 0xc4a388ff0166 0xf4c53140b38a32 0x24c01f80b30177))) (q (q (w 0x28c00f8001000e 0x2cc05d894e8167 0x1c00080930006 0x2762059c0a3003e) (w 0xd5c2fd89290a9e 0x24dc4d385c91662 0x24ac1c383d300ae 0x2cc5b785190006)) (q (w 0x40038093007e 0x202bc0a3003e 0x14400040b38f22 0x18f405487d68177) (w 0x11c405d89a70b92 0xfc28c80b30812 0x7c13d80010126 0x28c003805706ee))))) (q (q (q (w 0x7e00080570a06 0x45a02bcbd10a7d 0x39c6c682d3005e 0x252c1838bdf130e) (w 0x259401f85190006 0x7c00380931262 0x4bc085402f8002 0xc4a58953120e)) (q (w 0x252c5ef89868153 0x1c00080930006 0xac47c140b3803e 0x98c49f82f50346) (w 0xb3419885c906ae 0x1a0c4dd89a71662 0x2cc07380a912ce 0x252c0518387005e))) (w 0x259428c89310006 0x1c0008093003e 0x400f8ecb007e 0xfc00109a2)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,2040039),(2,19949194611137382822494212),(3,1761333),(4,9408979020804116897844),(5,14631420108),(6,67103426606783359226069127),(7,17614238560737193540154003866645635094),(8,1085495068914720932),(9,33618529911249951626432171977823152672423033511956),(10,227055258755094),(11,8486502191231237480489),(13,136354542354496),(14,72845455256526777952116878),(15,16107143221),(16,515044718533180521813973803150),(17,14832746653),(18,12483674284),(19,21103969164386584973547737618183471148),(20,1544833086666850386),(22,76776087826070365180756065),(24,626472924403035518565576253481),(25,4868332954305946075159262550597672),(27,84930765462076745339707414),(28,76775645018598015891071004),(29,103915527053364),(30,15385435828521437896805),(31,16107405365),(32,574460400068223070638363279400),(33,270245117452034053),(34,106115557081140),(35,15369773261),(36,1085493966987034808),(37,680069934763769881),(38,106115557081245),(40,139654687866904),(41,18777576760564212836885404366586322969),(42,37783101291041914176069692),(43,871547268268462409306937507868),(44,8117436673481679872040),(45,4612122915424696803357),(46,56631359102993),(47,684622468900487209),(48,83572548509737),(49,15504023604),(50,39881383593860751601179475035531812904),(51,2810220603309949104266211062078040725105582120),(52,9372026979811743948864),(53,8707854109071897665669),(54,140204713058461),(56,1116993871718416424),(57,77078208559951337598263383),(58,1843253),(59,3210026231940245561366),(60,8449626711987856711813),(61,436887648439795729),(63,465557455375871997211187723817059923337241),(64,37783101119874337782046742),(65,1657386792527913039),(67,136904567169064),(68,4169450593402942357552),(72,382498152081285418310598388354923545042969),(73,136903559970902),(74,172884213733461341704850207273174021087257),(75,136902150955048),(76,136354408931537),(77,140203907621021),(78,1139547059529457816),(79,1121482625723662376),(82,21103644531931259114162261711701196804),(85,508960088569380881),(87,8356667225514579886667377781579805),(88,2069021201088094858209209601900548),(100,168797668231346213258059016840524786245638),(102,1761433),(104,10000425012),(107,15089999660526313381934),(109,10268876852),(110,66497856856305024539598900),(112,10537312308),(113,10000310324),(114,84121565429800),(119,292768063391318033),(123,10268893316),(124,16710893592),(126,14610384314609596538926),(129,16711983144),(131,118206560108584),(133,1416266117775047627491371575350939588489347097),(134,106115221397544),(135,31133049858790643088932884),(138,560806112347872026631124188117534387847209),(139,101166613708840),(142,17047003262),(143,563003283292266521),(147,76169411036720840517574803),(150,1416267479901497152836843209967735902728060953),(155,1042376646607885932362908114969),(157,101165137166376),(158,572024229798355023),(159,5030634336814301868565521526661265),(162,8191129075834416185476),(165,2398346968101550194705),(166,3579082717203525869585),(170,8117414155483543027825),(177,139100905914420),(184,1148550411030372404),(186,1085491218207932468),(187,72846267120461840601235601),(189,8449590688689067106452),(193,124826276911213416347549740),(200,1878069768050090020),(201,1148557009306943528),(206,562985690569449477),(207,1333121019401314345),(212,4612235513113841410093),(213,3726683684793225478149),(214,51177306242105847302383458256748224518),(219,90718635196456),(220,125905154768936),(221,125905155432488),(222,125905692565556),(223,1031425479670136872),(224,125905155432500),(225,774709854475821097),(226,628949710769570595687635623989),(227,1026915284114505769),(229,828760199649271860),(234,139104932773974),(235,11745419304),(238,11208286248),(239,15503515688),(240,123314603042283878139658306),(244,1035923583015108649),(246,4686036006804967432233),(248,9408924975959522279569),(249,1085473625417711668),(250,312070063415036156758766521521016099990243060146937897),(254,11363649245956354228265),(255,31133566403657354145243156),(260,17114726615),(263,1711506409751666741),(265,63140865378312755687914631901024313397),(268,1121476580557750359),(270,136902151184436),(271,9798992004),(273,227056064061478),(274,1148539963723677856),(279,1843224),(280,16644759648),(282,1416267479901497170171933912579450063628345369),(284,140203907621068),(285,15090697708023262388249),(287,1139543209829400736),(289,125909048418501),(295,115465624975089177826025513),(296,109411407282228),(297,172884213733456389944582290711489901068329),(299,81922609938484),(300,4095654601112622153772),(307,1139543211641258141),(310,508963388110790697),(311,2213847999418284032020),(320,46691668915619443778960727676777996324),(321,9335137995816192106548),(322,277330607695589446404865884176),(325,132503030849576),(326,1085497266461532336),(333,106115556081704),(335,1035949974515613737),(337,999893685813559441),(341,84672462872628),(343,34155954870277359087591444),(348,1466420),(349,842263300809064500),(350,12013690932),(353,12953370676),(357,262474421894895264584408702996),(360,1139548160517480500),(361,131951059804241),(362,2150190460838805019495259122638869),(363,37782916814576383022219300),(366,846777896962129972),(367,846777896961998900),(368,828760198978109492),(369,846774597487591476),(370,846777896022474804),(373,1148557009375207608),(376,1139543211641258036),(379,1139543211641413684),(380,12415565864),(381,12416393268),(382,16711622708),(383,12953526312),(386,12416393256),(387,16711622696),(388,140204713123892),(389,106115221397649),(390,291302810114312656897638604193703123034137),(391,567642165837541605569224058171043128639508),(392,136901613223976),(394,136902151184424),(396,572024230268117084),(399,1013416031379660852),(404,569499569941830580730937548825),(405,1121502421765488692),(406,14020088513050473570349),(409,16712081448),(410,982999348172468244482850267161),(415,1139543212245393585),(421,4685981958111477899305),(425,136903559741526),(429,139100906020916),(431,869295893890965654),(433,1071953480082661511),(437,8449410521610939695156),(439,9335083923479846879284),(441,140203907596460),(443,15033171992),(444,1121528811319722141),(445,106115355836561),(450,4649056922773817245740),(452,132503634845841),(453,115464222261430136812830767),(454,132504104665245),(455,4686036004053637881904),(458,16644841558),(462,1121528811319722036),(466,106115221299252),(469,14161658060),(470,22951944259),(472,475416126993035174033538490393),(473,11806479192864413949969),(474,1148557008570122445),(480,1459221259950268420),(485,136353804386401),(492,1860048775423909967),(493,11806479219254303727645),(496,999917328870793351),(499,126458200178887),(501,126457663250566),(503,436884900734599185),(510,9187564039375808135264),(512,15053020595190753755202),(514,91819019894824),(515,37783433282878050243330084),(516,572019281996030039),(517,3813873930591564856648887709959100598134841369),(519,1860043276791988246),(521,13023964328121550209060),(524,1477358805372682244),(526,14021110831815758454861),(528,6510962998310963556624934250127401),(532,172881056634404904272801227475779668123673),(534,1080944184649654312),(535,1445782485925748761),(538,136905304866868),(542,13209409044479287631951),(544,139103053660364),(553,1144037465621446861),(558,119996218165282676349804562),(584,14942159953224739758086),(589,13356122247),(592,118208037281844),(595,136905372770356),(596,4868290865251304777473834867531816),(600,584376917884796147473044504628),(610,563017030879158301),(619,17114554525),(625,68726725288027),(628,119687567306504960343580738),(639,136354543149262),(653,16710983776),(654,10134519894),(656,118211594543302),(657,1148554259522642124),(660,118211392807057),(662,2089179),(670,23623114831),(675,125908712800453),(676,1945624864925425743),(682,15436906723),(684,292768064666279956),(685,15680241424942859034665),(686,2535581006945598197923093112234013),(688,72541157559089942221217816),(692,53332153065494),(693,16979828788),(705,53332488618054),(709,136905372770497),(710,386283236050378982394293657624),(711,72845455315073572302602373),(717,136901613322264),(723,132506789388328),(724,136904835899432),(725,1080992019110461481),(729,140202162569366),(731,292766964349345812),(735,33853944789819433645621292),(736,69826572509271),(739,436899745752383536),(742,973058653721318497156032217154),(743,235852828254300),(750,14362550358),(751,108099036648620036),(763,4169256927622238248980),(768,180326417227855),(775,13503584177088541343790),(787,1761304),(797,2576175538829649066693219771236405),(803,9408843866630572310661),(804,1333101226581327889),(847,123708950888593),(849,9335083947121561804964),(859,945824578020894679779133374525),(861,43985028718614),(862,14362001432),(868,63475837256996001871011892),(873,1823994134176776196),(875,1842008532686258180),(876,8412152194057900466201),(878,1612476690469806167),(888,193520556793885),(889,7674597723771606499463),(892,3173137230899041058820),(893,139104060145843),(896,202326246514785),(898,3514649),(899,3547417),(901,846777896961876020),(904,76473450466229845768126668),(907,3252519),(913,3481897),(915,3547433),(917,14352044320389790793794),(922,83018497179673),(929,3547445),(933,851242458490085417),(939,3547457),(942,435582533303392589543607963695422059651101),(948,3481929),(951,14942340130748496445506),(953,14610298737421724516418),(958,13208440770560342483014),(960,54500619719529465645080196767239651344),(962,16779067539),(966,3514711),(968,16710942744),(970,262472305979671133941301526556),(972,101166815035432),(979,3514721),(980,963850593599782998),(985,3416421),(987,3481957),(990,589390163151688957842891360368228628111378),(993,3481959),(996,1032535087800632760920801976356),(997,12617719860),(998,1031445275040849972),(1004,1062975412785160229),(1006,3481969),(1009,68725987041340),(1010,136905372475432),(1012,6510272591),(1013,235851754471441),(1015,16711335988),(1018,1044961019980455988),(1025,4612122918174616764476),(1031,1031425481684066356),(1032,136354073264332),(1039,136901815214132),(1041,572025879535607895),(1049,1117019159948828759),(1050,12349259828),(1052,548888),(1070,1333125416642519081),(1081,136900204724276),(1082,9335137996365679403184),(1088,16712007732),(1093,77078282130749906077515828),(1094,16644841496),(1099,138003474841748),(1101,77078319244940828349309135),(1106,139101174472756),(1107,16107970672),(1108,12953239604),(1112,828760199582089268),(1119,118209446797447),(1120,1711436586065436741),(1123,986391683225854100),(1124,136904499298328),(1129,131951932645510),(1130,83018966941721),(1132,828753596740321305),(1134,13134969046239419998249),(1140,107599010140683813456879657),(1148,139101174136884),(1152,3800484190578844966950),(1154,63473212927219888730776961222961381420),(1156,139104060145821),(1158,136349240836228),(1159,869298093987987508),(1194,16711213108),(1200,188023401308247),(1207,188023401275474),(1209,136902151127190),(1212,2892057),(1213,18858385500),(1214,9187347846801478688820),(1215,210015244755006),(1219,47833453633558),(1222,3383639),(1223,2810185),(1224,56630687858710),(1225,3416445),(1226,136900204798004),(1229,563017030409396301),(1232,47830702170131),(1233,14905446628856040898589),(1236,3383679),(1246,136350247157824),(1247,3121473),(1250,3948067158065498464297),(1255,101709120864280),(1259,990907379896852532),(1261,125906698272808),(1265,139103053660188),(1266,139100570230836),(1269,3023207),(1270,1139543212245614780),(1271,262470492037476332793191841836),(1272,103366442246196),(1273,136354811027508),(1275,12349259923),(1276,13135468944695324999685),(1280,3416373),(1281,2398261396959851085841),(1283,1148557009375469620),(1288,3383655),(1289,563017030140600349),(1290,210015244476478),(1291,9335137999664684245200),(1293,140204712927420),(1294,4686036006805437022256),(1295,76473265985273361249894452),(1303,136901613223960),(1304,1062975421308510260),(1306,2629929),(1307,3514697),(1312,153943976345625),(1317,6510215236),(1318,572024227247931452),(1319,6510215238),(1323,2150190453584585897409895756611588),(1327,5111711971772292256281481385705525),(1328,3449129),(1332,12953116724),(1334,1139528916379344948),(1339,563017030140919868),(1343,11007107124),(1349,131956228079773),(1350,572024229395660862),(1352,3121495),(1353,9335174030110769053884),(1356,12953526324),(1360,1121513967912951894),(1361,193521630584924),(1364,1286291),(1368,1080982121021997108),(1371,1441255792191217705),(1373,7708202052238864384415947920293948),(1376,1787965337157812228),(1379,62129319977047),(1380,53332488167444),(1382,2398355975300804952081),(1387,7564011834922329342097),(1390,9335174030110768988324),(1392,53331682861078),(1393,180327491051590),(1398,1783483730447679532),(1403,391842307055493139),(1421,5838675975),(1426,15101247574),(1428,3726481016212118773782),(1429,3449113),(1437,15385435793333240111145),(1438,126035128835757662777286697),(1442,436896997980028950),(1448,563003285842878534),(1453,14020088513050473963580),(1454,1253428),(1459,113260906021007),(1460,1441187618913329169),(1461,4686022496006420422697),(1463,138555176222816),(1464,139654687866976),(1473,15237506057473788264470),(1478,8892267488468502978696),(1479,12953296948),(1480,1724939137335443543),(1487,17114808545),(1489,12349489175),(1490,1010196854899879905402200621122),(1497,122113314269300151913193513),(1500,16912449560),(1511,508966136084504593),(1513,1071953480082833553),(1514,127005942497455),(1517,2576175538225075449395465035399212),(1519,1080981565830127687),(1525,732891333300500180891036860420),(1534,1135012671898640540),(1546,15089733919008555704326),(1559,4686022469615054446621),(1560,140203705958566),(1561,56630687506454),(1564,1130533264211607716),(1566,72845898136035275568423069),(1579,153933574250501),(1580,1441214007528095785),(1583,1026926828717899792),(1584,83020040822809),(1594,43985162936340),(1597,108313439338637),(1598,88514981232656),(1600,24763965520),(1603,136354408882380),(1610,14020097521898996146236),(1616,136353871487108),(1618,136354475475031),(1621,8892267488468502978700),(1627,4612235513111626752041),(1628,1333122117302255623),(1631,1139543212245352635),(1639,14429864102),(1642,25636626539),(1646,1612345298225651719),(1647,120960709066900),(1649,126457864577158),(1651,9335137996364538290321),(1656,19949194611138482535448580),(1658,127005539819670),(1661,1333121018260430853),(1662,1950156505252962340),(1663,1771072098453726347284),(1664,216195324518277140),(1668,153937466564615),(1673,11945697303),(1677,6789203482401191436310),(1678,14905446628855839596585),(1682,572025876515250217),(1684,1445725305884565583),(1685,572025878663102524),(1687,140204713058511),(1689,15089828501747556081668),(1691,216195324652494870),(1693,13577366650332836921392),(1696,193522435891229),(1709,140204713058509),(1711,9187564042126802657476),(1716,508963389251969091),(1717,7424248318089935559899494610419758),(1721,7674638256168252850309),(1723,14020088513050138124341),(1726,12348350487),(1728,1139548160853319900),(1734,56631359103056),(1739,4169459609949858037808),(1747,136905372770488),(1757,12349259815),(1761,122060220809414),(1763,6936846554941240811728777253167108),(1765,4058747620859629322262),(1766,1544791303614152742),(1771,563012082338471996),(1773,4612194980714980483113),(1774,16710893635),(1776,140203907596463),(1778,1148550411231920273),(1779,1013423727357198486),(1783,14499438108649850052614),(1787,1031445275040972933),(1790,17114734799),(1795,37783101313557161721536541),(1797,1540287703248216083),(1799,1612420065151172678),(1801,9335137996365948010660),(1804,197369250111570),(1815,16712007873),(1816,1860043277530087462),(1820,1117020816129425449),(1824,1148557009375502556),(1828,32040297616812779986280454),(1831,1441220604597878837),(1835,1612349146651181143),(1838,1612349146651205719),(1849,14905541226988472623148),(1850,463926292795146262),(1852,563017030140698653),(1856,1148557008368713906),(1862,4611978781542641246228),(1869,1135030266232430748),(1872,292763115253375001),(1873,828760194884083799),(1881,792729752825872495),(1887,103366367436633605014601732),(1888,124809335308436),(1889,23623114829),(1891,704536),(1893,136905304703000),(1895,4169401036213244305413),(1897,216195324518277142),(1911,1333121018596032553),(1914,17114833121),(1915,8296352310013454361379438493581316),(1919,140203907670241),(1920,1612349146651090995),(1924,10921796606004346257414),(1928,508960088569380912),(1933,2150190453584401461496005454520324),(1952,210015244230715),(1960,1148557008704356527),(1965,12349390983),(1966,13577312604387119996969),(1967,596756318056275521535634677900),(1976,14020088505352482988085),(1978,14905446628856040955950),(1982,1603338098971279396),(1996,123155436830816),(2002,1540332233469509671),(2006,16644235396),(2015,136354543165644),(2031,2150158273491163044391430960373764),(2052,1121528814003601508),(2055,8412584593501418913808),(2069,13208377720165559361615),(2082,15235219606),(2096,136902083346496),(2098,3726535066004918345753),(2101,62128916733972),(2105,279807093676109723846278717476),(2109,72845455396146612939227281),(2110,193520556679197),(2113,1441221704109383721),(2119,16845684886),(2120,122113314269300151913152556),(2122,1022423230634647712),(2133,17047494782),(2143,131951663906868),(2152,136904499298400),(2159,16845684759),(2162,1441187617906696221),(2170,123314344747334449559617602),(2175,180326819881028),(2178,15503605895),(2187,1117024664419295319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743026 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237c550810d007d 0x3d6a017c0070002 0x2a610f80a383ba 0x16602c80b39552) (w 0xfc0178ac7013d 0x37c019402f8002 0xbc04b88e08067 0x2462017c001007e)) (q (w 0x23cc00f863b0206 0x4001891b123a 0x147409d4097800e 0xc7406f8064813f) (w 0x2aa41c2809f085a 0xe4c1268277060e 0x1eac3ab81671c9e 0x25c05585411036))) (q (q (w 0xfc000891d08e2 0x1c017801f0686 0x59c216803280cb 0xc1c55481170276) (w 0x251c410800f01ce 0xfc000800311fe 0x1f8c0558dd700ca 0xce00f802f0686)) (q (w 0x2aa4054842d00cd 0x7c348803f02ce 0xca033c001060e 0x20a019c065158e) (w 0x2a2032d02b13d6 0x2aa40b3800b0952 0x9a413f881d09ae 0x105c23585d10112)))) (q (q (q (w 0x15c446a90448107 0xc1c2d481bb0792 0x371c5488f70812f 0x24a42e580650f2a) (w 0x2aa40548019012e 0x24b447b803f025e 0xc49583d3060e 0xbc00f8007122e)) (q (w 0x6b2032c0010066 0x2d6c19686311e02 0x264c3e183931aee 0x1e1c3c587570e86) (w 0x19ec24a896f0f1e 0x19204bcb1b0686 0xfc18380970106 0x170449b88f70686))) (q (q (w 0xbc00080031256 0xcc0038917003e 0x2d1402c82d2805f 0x64059403389d6) (w 0x4f420080331a66 0x241c4a98b510cf2 0x1cc49f401989e6 0xce001894b010e)) (q (w 0xc6419d834d04b1 0x19e400c8a77151a 0x252c4a9803312ce 0x6647583150006) (w 0x13ac03382d3149d 0x641c383431006 0x252c00f803f17be 0x1c49080010006))))) (q (q (q (q (w 0xf0200cc02f1262 0x1d8407e88e91bae 0x1e8460a8ac10f66 0x150406080b907ae) (w 0x23cc8358a4b149e 0x246c238826d123a 0x7c00380010006 0x7d41628dd6805f)) (q (w 0x1c5439387dd1e12 0x37bc3d587a10f4a 0x2c6c52785411496 0xc4a388ff20d6) (w 0xce000801f08e2 0x16618181690449 0x35a455184f300fd 0xf643f087a50e02))) (q (q (w 0x28dc3b48743131a 0xf4c571876d0ec6 0x64017801f0066 0x26347d281f6805f) (w 0xfdc3b687630e4e 0xc2c40e847504fa 0xc49583d30606 0x1d0c4c6807e8067)) (q (w 0x1db43b185ff0ba2 0xf4c1fb80531eba 0x376c13d81370fb6 0x43fc3ec8e5680a7) (w 0x1c9c3b487c303f2 0x1724317878f0f16 0x19ec24a8d7712de 0x196470c406584f6)))) (q (q (q (w 0x1943ca869b1576 0x1fdc029846508d6 0x9ec6ed81371252 0xf4c01988e10686) (w 0x24ac49688f7025e 0x1c01789170006 0x64000801f007e 0x13cc2348582805f)) (q (w 0x2d4411d90f48067 0xb4c39a40539b1a 0xc0c0b4830b06be 0x261c2798fde80cb) (w 0x1f8c02188030fd2 0x2f7c03288eb0686 0x254c483801f007e 0x248400080031296))) (q (q (w 0x640178931000e 0x273c08688368033 0x13ac1c38066805f 0x2ac406884300aa) (w 0x1af4001802f0686 0xfc00f800706ee 0xbe00c800109aa 0x8640a3909500f1)) (q (w 0x2a2c005854711a6 0x14d40808159009a 0x2aa402c835f073e 0x20dc26b81690b36) (w 0xc4218409109e 0x1340398840809b 0x210c204884f106e 0xf4c571404d8006)))))) (q (q (q (q (q (w 0x7447678ebe80b3 0x284411187e10026 0x1d8c51b8743131a 0x20e402a80590eda) (w 0x134422827b0686 0x400184d51086 0x7c35e803f025e 0xbc003801906ee)) (q (w 0x4e00080191d96 0x4a00cc1370ea1 0x217a009c00109a2 0xccc009401f871a) (w 0x47c00f402f8002 0x1c46f8aa10126 0x1c1a980010026 0x18b411a401f8002))) (q (q (w 0x246c48e88f30026 0x4049802f0006 0x246c186801f000e 0x4049802f0006) (w 0xe4a01fc01f000e 0x1d54279830f04d6 0x1bfc382897b1402 0xb2c74681130336)) (q (w 0x3b046af404d8686 0x14b46fe800b0a8e 0x32e4718871c80ab 0xa0408886f903a2) (w 0x15448c81a30a9e 0x13ac27984ed05aa 0x2e405a83430086 0x18b4479891d009a)))) (q (q (q (w 0x246c009803f124e 0x24c017801f0006 0x297a02cc0070002 0x1bc3d4806b0bd6) (w 0x2c0118035090a 0x2aa46fe81670df2 0x4c0ea88f30a5a 0x44440d80070002)) (q (w 0x2e402c897b029a 0x47c42f804d016a 0x18b401f89270086 0x246c48e88f30026) (w 0xd0c1c3802f0006 0x1c0008093003e 0x7e003800106a6 0xfe6c086651c25))) (q (q (w 0x1361e98b510129 0x102a02cc4d11255 0x1f143a18a370f1a 0x151c6af40658f8e) (w 0xc02c40678016 0x3922039c00100d7 0xdc11689a91e82 0x444769824b0dfa)) (q (w 0xde58d81a31652 0xe344b982b10651 0x24e4181802f01ce 0x400180130b16) (w 0xbc01b801e80f3 0x4c2c58939128e 0x239403c80010006 0x32201bc0010006))))) (q (q (q (q (w 0x44457086fd002a 0x5658d80770ad2 0x2fc1a084291591 0x163c1b1821e80ef) (w 0x494005844d0c3a 0x22c151815b08a6 0xfbc41081670522 0xc455489390346)) (q (w 0x99c07382170442 0x1c3488519002a 0x219429c86af0026 0x23fc4a3803700ee) (w 0x4001801f005e 0x1b4c6948bb2802b 0x3c69980e90802 0xd0c27984ed0086))) (q (q (w 0x2c6c00a894f038a 0x251c47f86af005e 0xdc00f80010006 0x3e000800300b2) (w 0x39c62f8dbb1201 0x162c11f898700ba 0x7c01783d30606 0xc200ac0130002)) (q (w 0x428c890906e2 0xc201bc0130bc2 0x118440b84eb19ce 0x2fc527805d1592) (w 0xbc2d2803710b2 0x54009801f07a6 0x19fc01440318002 0x32417a849512c2)))) (q (q (q (w 0x1fa44c38d8d01ce 0x4bc0e681d107a6 0x238c1d8854f1202 0x5446d88e70062) (w 0x3c00f802f0d22 0x19e45098862802b 0x2362014c943071a 0x24040e6803187a6)) (q (w 0x4181858b0052 0xa600f802f0026 0xbd425b81cd1b99 0x166158865f0cc2) (w 0x208c048860700a5 0x236c47388ef0cf2 0xf4c01780150052 0xde200ac00f003e))) (q (q (w 0xb2c05f886102d2 0x24a447b892d005e 0x134400980010b16 0x41840008015001e) (w 0x42a00ac001002a 0x263c87f402980ee 0x3352029c3a9075a 0x1de2dd85bd1722)) (q (w 0x14c03b804d0051 0x10c05285588053 0x13605f83410b6e 0xbc01b84d110c1) (w 0x3a402690d10002 0xa41e98b1b130e 0x7c017800f002a 0x1df4274407f8002))))))) (q (q (q (q (q (q (w 0x1f1c56090ff12c2 0x744060876d0f1e 0x24041658af70f7a 0xf4c017807f0346) (w 0x1fe00a800f003e 0x261c09680e90099 0x13601483d31636 0x25fc42e837f0b7d)) (q (w 0x20246bb88c10716 0x1e343ab87271326 0x264425e878f0f0e 0x20e33c834307a6) (w 0x403f804d16dd 0x5401480130c5a 0x13600f802f001e 0x13203fcddd0001))) (q (q (w 0x54014807f0a36 0x3c00f8001005e 0x239c2c5893a801f 0x30405c80b0802b) (w 0x24e419881a304de 0xc0c2c580790092 0x7c009800311ca 0x3bda014c02f0002)) (q (w 0x1d6c3b0872b092a 0x26343b48e0b0832 0x1bf4381846908c6 0xb2c021811318ea) (w 0x403a026c3d3017e 0x216203cc3030b16 0x21e47888ef00da 0x1e44808d7d021d)))) (q (q (q (w 0xc0c1e9801300f6 0x1e600f802f0002 0x2464a282eb1285 0x7f43078b830e71) (w 0x39c15887cf0ad2 0x74417982ed1bde 0x24448081cd039e 0x21c181858b00f2)) (q (w 0xf4c007862d009a 0x4c00f802f0052 0x2a4c47740958002 0xc0c04840978b16) (w 0x43fc1dc809711c6 0xb2c08987030ed2 0x3c00f80130002 0xc0c0244091805e))) (q (q (w 0xcc404880bf010e 0x4c0078003012a 0x2a043c0290002 0xafc01240919ebe) (w 0x7341dc82f5187a 0x244471890103fe 0x8c242806f1956 0x14b46fe8c7d0016)) (q (w 0x1e4478881710b2 0x4c03d810f01ce 0x7c01783d3001e 0x162c1c6886280f3) (w 0x8c02a40918606 0x23c442c88e31bfa 0xc0c01840958122 0x1afc86f85688063))))) (q (q (q (q (w 0x19472e85fb0c1e 0x14b46fe800b082e 0x37bc3e7803111e2 0x24040e681cf03a2) (w 0x13403c80b5012a 0x4009800f0c5a 0x19600f802f0052 0x44242801d0385)) (q (w 0x169410f800b010a 0x33c2968dfd18fa 0x2164471881701be 0x4048809511e2) (w 0x76007802f0026 0x28043d989f914ad 0x3bbc67f871f01d2 0x68c48081cf050a))) (q (q (w 0x4c316807b003a 0x7c017802907a6 0x25452b8900803b 0x7405a80c10172) (w 0x1941a7833b069a 0x4009800f010e 0x7600f802f0052 0xf4c00e89c50029)) (q (w 0x7c00980010052 0x2cec47d4015805e 0xc0c2c587650092 0xea447f88db21fe) (w 0xbc00f80130006 0x13441fe401d8002 0xc40004029a0c2 0x7c0178901039a)))) (q (q (q (w 0xc403a88e08063 0x7400a806b0052 0x3b0200ac0010026 0x3a3443280b50046) (w 0x444a78199023e 0x2c03385471ab6 0x254400a8dfd0a5a 0x24e40099009001e)) (q (w 0x347200ec0010006 0xe4c369871f0322 0x10c2108d0917d6 0x1b44a783430502) (w 0x68c8328af710ca 0x23fc4a38951003a 0x7c00980010006 0x7600a802f001e))) (q (q (w 0x1002014c3410099 0x10c4c38d330066 0xdc4b6834316a2 0x25143f4802910de) (w 0xbc00a800f12be 0xc600f801d07a6 0x2b747208d2f0d45 0xa44ad81991276)) (q (w 0x54009811f1d42 0x400f802f003a 0x34bc4f140298062 0x30f2024c86d1c82) (w 0x37c63a81c308c2 0x2c02a8011016a 0x14b46fe85470046 0x4c01785a50092)))))) (q (q (q (q (q (w 0x1b443140498002 0x12600980491286 0xcc4c9820f0801 0x34cc3b084190eca) (w 0x2d444c380430fd2 0x1361c386910686 0xf4c02680290091 0x7c0178015003a)) (q (w 0x3c6c0fe40298062 0xc63938743033e 0x1db43e386011ad5 0x1b4c3ea8f750062) (w 0x73c0e880c10dae 0x24044e282cb15ee 0x18b401481a30a9e 0xbc00a800f0026))) (q (q (w 0x14c00f801d07a6 0x1cc00ec01f003a 0x39c67e87c68053 0x6642fd8dcb0af6) (w 0x19b42a680110d7e 0x37f4033800b0cca 0x2dc486885a50a5a 0xbc01483d3001e)) (q (w 0x400e8013003e 0x1f1c70786be8093 0x10c0738031211e 0xf4c4e2854f1866) (w 0x2dbc1a18901039a 0x14b46fe800b1ab6 0x74014804916e2 0x7c017800f002a)))) (q (q (q (w 0x7403f80010026 0x560008791001f 0xafc1bd805d1019 0x1af43c8859b1d46) (w 0x40078837000e 0x742c588c8803b 0x3c0008013106e 0xe2200ec00109aa)) (q (w 0x17ec17a864d057e 0x12f436e81cd01ce 0x2bc4c68a110446 0x169401b85e1105a) (w 0x20341e988451072 0x1af4001884300ba 0x4c000800f000e 0x177c06181aa803f))) (q (q (w 0x12f466e8661092e 0x2bc4c68a11096e 0x1af41e988451072 0xc421854f000e) (w 0x3aca014c00f0002 0xf4c73a8dcb039a 0x7345e940318a9e 0x49400589010c3a)) (q (w 0x39c151815b08a6 0x85c148808b0062 0x20b428c816704ce 0x4c00f88410052) (w 0x210c02e880d0a72 0x1c35e80010006 0x26a4482401f801e 0x101c2eb873909da))))) (q (q (q (q (w 0x3c41c82d703fa 0xa60d186790686 0x12dc5ed8b3d0f0d 0x6a401486610566) (w 0x3c35e88390a9e 0x182433c8343000e 0x18b404140298c0e 0xf4c41180290026)) (q (w 0xc6003800f0d7a 0x68437a85cd080d 0xde41c85df01da 0x1e7c08a841d0425) (w 0xdc0e882230fe2 0x18b44b084b7092e 0x19e41a188390026 0x208c01486070c12))) (q (q (w 0x1c00786bd07a6 0xdfc4bf40298062 0x26343c681151012 0xd0c009862d0052) (w 0x1af441186090cf2 0x39c02c8007001e 0xf4c00f884d0062 0x40018843108a)) (q (w 0x3c35e801d005e 0x14400084d5000e 0x160a00fc00f0002 0x34bc388402988e6) (w 0x1f22018cd5b1c82 0x395c3e387bf0e86 0x15340cc86bf0bf6 0x19c00886650cd6)))) (q (q (q (w 0x14b46fe85470016 0x1694003800f0d7a 0x21341a180130002 0x4c00085a50062) (w 0x34bc0054011801e 0x4c018cd5b0a5a 0x7c43398c30806f 0x39d46e581cd0bf6)) (q (w 0x1c00786bd07a6 0x37f400584850a9e 0x10e00080130a5a 0x17243db88dd0871) (w 0x68c0fe82d70e7e 0x1bcc0f440498686 0x39c02482b105ea 0x8c0378cab0086))) (q (q (w 0x2034416848502ce 0x37f4005805d00b6 0x400980030a5a 0x210400386bd07a6) (w 0x3c01b884d0022 0x74000801f09aa 0x3c07c8015005e 0x75c17640018002)) (q (w 0x1bc429e876e800f 0x3fc4fb400fa0fa 0x4e14685208023 0x2e9200ac5150881) (w 0x2b5c005401d89e6 0x268c3ae400b918e 0x44f9400f801e 0x5ea011c4d5003f)))))))) (q (q (q (q (q (q (q (w 0x414031852902ee 0x203c12b402f8002 0xae417c8107037e 0x414140378002) (w 0x31ec05081848087 0x17c0f484a104b6 0x5c24d8ce3043e 0xf241218dc3053e)) (q (w 0xae466781050932 0x38c55840498002 0x132c4b4404d91f2 0x29b41b5804880a3) (w 0x10c29c802301c2 0x415c803700a2 0x61414880a080ab 0x5c671805f03d2))) (q (q (w 0x1f429083e1053e 0x12cc28a8015190e 0x7046508049199e 0x126401182e306de) (w 0x1440218539006e 0x5e00080550572 0x93c378907d001d 0x1c8c3aa87ab0a92)) (q (w 0x1c143838a111352 0x52007c6fd0e06 0x333c259825b0026 0xdbc00b81630092) (w 0x21ac0078113016a 0x25ac4a682b900aa 0x8c2f080090086 0x242c4ab80510932)))) (q (q (q (w 0x189c4768539006e 0x18c4a640098002 0x258c476834b0027 0x13ac2e740178002) (w 0x15940fc84b30e4a 0xb8a021c27b0332 0xae474080430e96 0x12644a682af016a)) (q (w 0x5c4b580630002 0x23b4028800912c6 0x8c40008627006e 0x328426340098996) (w 0x9430e86510132 0xa3451884b1037a 0xb4437d80150cca 0x178419f89ed197e))) (q (q (w 0x5600088a50932 0x2400a80010099 0x2432004c4cb00a2 0xd6c068828b0082) (w 0x6fc2d3880f02c6 0x258c15c82f913b6 0x4c00081b90812 0x169c01f40138002)) (q (w 0x143488b80010372 0x248c009893300c6 0x4e00089690012 0x5600480230795) (w 0x24cc2868e410325 0x25a4009896b002a 0x641c940138002 0x19442cc8269129a))))) (q (q (q (q (w 0x151c23d861d142e 0xcc43338685143e 0x17844f68d8105e2 0x8c425890b0aae) (w 0x4c47680091246 0x25a400a89330a1a 0x18c41940178002 0x258c00489230002)) (q (w 0x4dc4a64037802e 0x148c62c8f510ea2 0x286c1da833102c6 0x258c13d803712d6) (w 0x54499850d002e 0x242c2ab88ed0026 0x2449180231096 0x25a404e800112d2))) (q (q (w 0x20d2009c0090046 0xbf41e9898701ce 0xc4a780090126 0x40098023109a) (w 0x41888da6802b 0x45178da6802f 0xfe2048842806f 0xc42180370ac1)) (q (w 0x13441bb80230126 0x213a01bc0090026 0x4c01180370612 0x10d2011c001002a) (w 0x16a400b87f50002 0x5e00080130622 0x23aa01bc001094d 0x2904073800f12e6)))) (q (q (q (w 0xbf44f28039130e 0xf4c02980770572 0x400186af0b82 0x15044bc8a408083) (w 0x1044a5847105fa 0x1fba020c0010006 0xae417e880f1f32 0x8c00b80370082)) (q (w 0x4c26880090126 0x290200bc001002a 0x2b8c17e876d0e0e 0xdc184800112ce) (w 0x54011801707a6 0x400980090126 0x2418489368013 0x4c00a801709a2))) (q (q (w 0xc244a840098002 0xc00a80170012 0x5d2004c0010026 0x35c00e40138002) (w 0xaf406882e0802b 0x8e0848ca4802f 0xf2a00bc001002d 0xc7a01bc4b50212)) (q (w 0x2a640ba40438002 0x2c030804e809b 0x379c0f1808f07ce 0x3840a48123004a) (w 0x4080816b0a1e 0x136000804c8017 0x243200fc01f1095 0xbe400b880f00e2)))))) (q (q (q (q (q (w 0x5e00082b90372 0x22fc41386c90299 0x94198802f0092 0x5c08482bb05c6) (w 0x24cc1c3801f0932 0xdac03180090992 0x13e00080e10572 0x192427587eb0e49)) (q (w 0xbc024882719be 0x3841b5804f0332 0x5c08482b910d6 0x13244998063070e) (w 0x333a027c001003e 0x415c806303d2 0x194c2b3865080a3 0xa4466782e304c6))) (q (q (w 0x160c230805117fa 0x2dc37c803507ae 0x315c0888827016a 0x13dc007814d0226) (w 0x1a44027812f0692 0x5c15c890b12ae 0xe1c00f8063129a 0x2449184c91266)) (q (w 0x1b24014400f8002 0x12441383cd0936 0xdac082802f0b66 0x5c08482b901c2) (w 0xe1c00f849900c6 0x400484c91266 0x85c0248cde8053 0xfac12881e91d36)))) (q (q (q (w 0x41466785b30936 0xae403180090d22 0x4264801f0212 0x258c007896b0052) (w 0x3e1c38923002e 0x3c4409e80151b2d 0x5623886790bfa 0x9b400a820912d5)) (q (w 0x3c316827b08e2 0x5c48589570012 0x13244998063129a 0x3282007c0011246) (w 0x23b454c82ef101e 0x415c8923001e 0x3c01b801e801f 0x2c06e890c802b))) (q (q (w 0x5ac554850f0572 0xeac3e6400b8002 0x5ac2878de7028a 0x103a014c001008e) (w 0xf244eb86fd0926 0xa40738fad0222 0x11c7df800b0076 0xae4070836b0a1e)) (q (w 0x5c0848063129a 0x24cc00f800f096a 0x2042005c001002a 0x641d940298256) (w 0x1a7c014401984f2 0x947df817302ba 0xeac6fb805e8053 0x21404680a709fe))))) (q (q (q (q (w 0xa7417180210482 0x11c83d8029037a 0x121c00f81090572 0x43fa010c00102e6) (w 0x258421e8781077a 0x263450887690da6 0x1bf4381837f1a3a 0x44c2ac85b718ea)) (q (w 0x3a40758021016a 0x64413898701ce 0x155c005886b0692 0x5c48589570012) (w 0x253400783d3003e 0x18b400a893300c6 0xf0c11c40198002 0x6f42f28b9f1872))) (q (q (w 0x644b5852706e6 0x5600080151266 0x1d441ed800b10d5 0x544b1827b026e) (w 0x5c48580090aae 0x7c0078063129a 0x3eb445440098002 0x244768a99101e)) (q (w 0x1ada004c0010572 0x35043cf8a771352 0x19e409e8b510066 0x39ca005c4f707a6) (w 0x34cc06b8a4d033a 0x261c304876f0802 0x208c09e8b510066 0x20d2007c67907a6)))) (q (q (q (w 0x87a00ac0010a3a 0x664025401792aa 0x3ec00b4019906a 0x417e82b905de) (w 0xbf415c880f002f 0x2652004c0010012 0x6600082fd0032 0x7e00083a51051)) (q (w 0xb82010c00105b9 0x416f40298002 0xce000821c805f 0xb8a01ac0011531) (w 0x417240378002 0x12600080e0808f 0x38a025c00101a1 0x415c404f8002))) (q (q (w 0x14e00088a480a3 0x20d202ac0010fdd 0x451740598002 0xee000803a80c3) (w 0x207a031c00110e5 0x402240658002 0x19e0008880808b 0x2d72035c0011151)) (q (w 0x4458406d8002 0x1c6000816280df 0x23e2039c0011115 0x40b840758002) (w 0x1e6000890e80ef 0x33c2002c0010009 0x436c407b8002 0x1fe00081ca80fb))))))) (q (q (q (q (q (q (w 0x7ca041c00112a9 0x438540858002 0x236000897c810f 0x2652047c0010555) (w 0x42b540918002 0x25600090be8127 0xbc204bc001140d 0x452040998002)) (q (w 0x27e0008308813b 0x27c2050c0010655 0x453440a58002 0x2a600082c2814f) (w 0xbda055c00114fd 0x45c740af8002 0x2ce00080da8163 0xbf205ac00105f5))) (q (q (w 0x41ce40b78002 0x2ee00081b68173 0x1f2a05fc00105f1 0x408340c18002) (w 0x316000829a8187 0x372063c00101c9 0xbfc00940018002 0x3265b789688027)) (q (w 0x87a065cbfd03d1 0x87a067c0a5010e 0xa2025c04b009e 0x33a068c04f0176) (w 0xbcc0eb81dd00e2 0x87a069c0bf00a2 0x2fc06180d10022 0x33d4038401180a2)))) (q (q (q (w 0x24cc03e884a8187 0x248c0048011019a 0x13c05d80468023 0x42023c0a5043e) (w 0x34400a404f8996 0x46008830700a2 0x20f200ac233038d 0x245c00885dd00fa)) (q (w 0x2502008c009009e 0xc143cc404f8012 0xbcc0478404814b 0x3dc0528025064e) (w 0x2cc06380c100de 0x964258051060a 0x11a051c0bf0145 0x2fc0eb81dd00e2))) (q (q (w 0x3447d680d2814b 0x2ee05f80b380a2 0x31e0848ca50021 0x1447514025804a) (w 0x34e05282ec819b 0xccc4b280d580a2 0x1fa06cc025060e 0x37602880db800e)) (q (w 0xf4c02d40df860e 0x16e004893910c6 0x16c73c8ea310c9 0xc1c00180df00a2) (w 0x334472405b8cf2 0xc008805b11c6 0x3640128009060e 0x250405a80cc804b))))) (q (q (q (q (w 0x2f544a6405b8012 0x304038805b01b3 0x2ee44258051016a 0x11743b9405b8022) (w 0x171a02bcec300ae 0x37e13883450852 0x3861c0837f15d9 0x15a071c681185d)) (q (w 0x26a459587a7142a 0x1d343a887551a52 0x26840718aed2106 0xcd406f80e101be) (w 0x16a02bc9571216 0x1b4425405b818e 0x35c00e8026818f 0x3c12987e9066e))) (q (q (w 0x255c4a08cb71a4a 0x2400886791216 0x16c01280c711da 0x7603781c6801f) (w 0x210442180610199 0x3c001801109aa 0x39c68d40278012 0x14403180590332)) (q (w 0x20c025405b816e 0x94013805b00c3 0x1b4652400f801e 0x29405440258022) (w 0x16e3f28965004f 0x1d605784ad00e9 0x1d44a7805d003d 0x38ba00fc0330006)))) (q (q (q (w 0x16c00f805d8b56 0x3c01280090006 0x2c431401f8022 0x2447d89390162) (w 0x1440198ea28017 0xd4419e81828067 0x13dc6a08d2b0f3e 0x2c4019894710ca)) (q (w 0x7c001800b070e 0x2e008800f004a 0x14405f80d312d1 0x1c420480d8801f) (w 0x212c5dc80c1016a 0x15c435401f80a2 0x3c00f89690126 0x3e008800b11da))) (q (q (w 0x14405f80db10d5 0x3c33c88ed1cf2 0x180c2338a1c803f 0x138c65b838f13de) (w 0x255c476827b1336 0x13c2e58b6b1216 0x3c33c800b003e 0xc2048938801f)) (q (w 0x135401f401f8012 0xc1c06a40338006 0x18b435784b5005a 0x104008800b001e) (w 0x12d43578033005a 0x3c005862d0022 0x15041988412805b 0x244238802f0332)))))) (q (q (q (q (q (w 0x39e401c804900a2 0x1abc183801f00d2 0xbe33c80030c5a 0xbc019c5ab00cd) (w 0x2c3168011005a 0x3e004800f0006 0x14c02380a51eb5 0xb600782ff12d2)) (q (w 0xc2048027129d 0x3c0058011005a 0x94001805c804f 0x3c005862d004e) (w 0x2c401c40278012 0x1abc00f85cb098a 0x9400186790c5a 0x3c0058011004e))) (q (q (w 0x12f407380548017 0x24ac00883d3131a 0x272007c00b0006 0x24cc05b800f0dfa) (w 0x1324005c00b06ee 0x2c268804e801f 0x7e269800a8023 0x2a013c4d10015)) (q (w 0x3c59240138026 0x7c425400f8016 0x14e405980c8805b 0x49c047402f8016) (w 0x11c025821f00de 0x3747d680a301a2 0xe1c348805101a2 0x23b2017c0bf005e)))) (q (q (q (w 0x71a009c02f0026 0x53c0008037047a 0xa2000c0090092 0x293200ec009003a) (w 0x2b32014c3490cf2 0xbe02880ef1a26 0x21d402f91051c71 0x22c83d8b8d1ae6)) (q (w 0x14424381730522 0x280a01cc0090126 0x39cc5608491034a 0x439201fc37f15da) (w 0xfa020c19f146a 0x4400789a11636 0xe4413802f0082 0x264049824910d6))) (q (q (w 0x42448589570a1a 0x44005804d11da 0x1ea017c013005a 0x2cac67d81111a12) (w 0x2da40a5875114c2 0x121c09f403984f2 0xcc401d8039104e 0x21ac0b5850f0002)) (q (w 0x13447680511216 0x1c8c7be8f088073 0x1c0c0d283bf0f66 0x2c6c22e8ac10dfe) (w 0xdfc57687171342 0x32dc01c80290702 0x4401789690cf2 0x242c4ab8013001e))))) (q (q (q (q (w 0x2c02688ed005a 0x13444b1800b09a2 0x32c06740118016 0x144001808305da) (w 0x5403c4013816e 0xd402880870042 0x2ec06440158012 0x42010c00b0a72)) (q (w 0x4412014c00f0b82 0x30c356402d80a2 0x2f3c35d85c901ce 0xbe008847500a2) (w 0x1a9419885c90111 0xbc1dc88970d52 0xb4025882708ea 0x4413d8029129a))) (q (q (w 0x143400f884b0042 0x2c29c80c90036 0xe62178c58805f 0x144008833100e2) (w 0x12443a99090807f 0x7e468080eb0e46 0x21ac0cc80411da6 0xbc01f8155006e)) (q (w 0xa44a6802d0096 0x7c425802104f6 0x14e4064801b0a1a 0x14400780110016) (w 0x244a0890b12ae 0x3447d68058801f 0x3a00dc0bf00a2 0x4400d894103da)))) (q (q (q (w 0x26fc64a40218012 0x3c4a0834907b6 0x3e004801b0022 0xd45ea80450029) (w 0x2c29c88ed137a 0x844a6801b00a2 0xcc401c803a802b 0x21ac287816b0002)) (q (w 0x844a68015001e 0x144008801f1096 0x2e013800b0036 0x3e10f80730f09) (w 0x1e05f8051000d 0xbb2007c04b001d 0x34403f800f03ba 0x3e00380bf00a2))) (q (q (w 0xe1c2bb855512d6 0xbb2008c0090016 0x14405f894d03be 0x18403140118022) (w 0x2c008811d002b 0xc2aa8387001e 0x3a008c0090022 0x6c47880030aaa)) (q (w 0x3e004800b0022 0x23405080ad043d 0x1c03580a7018a 0x1e00d800f00a2) (w 0x3e003800900f9 0x1ac03b81530109 0x191a008c8ed006a 0x7402c8de10056))))))))) (q (q (q (q (q (w 0x144048804900fe 0x4c00dc007016e 0x25aa00fc09f003b 0x2c08e800b002a) (w 0x1b400f884a802b 0x7e0038387002a 0x24003802300f9 0x1c0188387003a)) (q (w 0x8400e89328043 0x541c3801f0062 0x54c05c401d800e 0x144177801300ee) (w 0x4400d8007016e 0x4600a801d0062 0xbba00ac0951091 0xc05b894b18c2))) (q (q (w 0x54028807d12c6 0x2400380111262 0x213a00ac22f0023 0x6e005811d0156) (w 0x7600590ab0021 0xbd45b3800d03d1 0x85c10d809b0a5a 0x39c27f83731bca)) (q (w 0x38e4619889b0a4e 0x134404b8051129a 0x248c77f8009000e 0x7400a84d10992) (w 0x3600888a70022 0x6643aa8ab7006d 0x9ec0888ed30e0a 0x27c0634011800e)))) (q (q (q (w 0x24ca00acbb90036 0x6e003800900fa 0x3b3c098890b0009 0x4440898aa301d2) (w 0x1c0c3d28c591a12 0x3413d855b0ea6 0x6c0278933000e 0x140018032800b)) (q (w 0x24006862d002a 0x320469d4005800e 0x11c4002827b1282 0x24003800d1266) (w 0x664048858c802b 0x210c2e5847120e6 0xc26a8841107e 0x1c0068005002a))) (q (q (w 0x64009401b8012 0x14348801b002a 0x1c006827b070e 0x12009c88d000b) (w 0x3bd44b44015872a 0xea00cc00b12d6 0xbd40b0800104c2 0x44073852702d6)) (q (w 0x25ac02880490a1e 0x782000c00b000e 0x224278841b1a66 0x381c04085f7017a) (w 0x172c000886b0692 0x644ab89411216 0x3413d8013002a 0x60048007000a))))) (q (q (q (w 0x600084d10009 0x209c0e6827d1a6d 0xd402182ed1746 0x31c01288ed00a2) (w 0x160038001001a 0x14000800f20c1 0x18b402e400f9d8e 0x14008c003001a)) (q (w 0x3e0038009001e 0x1943b2803d0121 0x157400b8ae310b2 0x238404f88ef07a6) (w 0x236c478800f001a 0xc47288e711c6 0x240038001000a 0x134400240018016))) (q (w 0x2400280110002 0xe 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h4 h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h91 h95 h106 h108 h122 h123 h128 h188
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1026,(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨Z319,Z3992,Z319,Z319⟩,Z1203,Z2051,(R u57 Z3118 57)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4090,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,(R u91 Z1426 91),Z2358,Z3434⟩,⟨Z820,Z1562,(R (R Z2619 u52 52) u59 59),Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3911,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z2850⟩,⟨⟨Z402,Z4014,Z402,Z402⟩,Z1226,(R u121 Z2106 121),Z3193⟩,⟨⟨(R u79 Z645 79),Z4129,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u21 Z1458 21),(R u79 Z2412 79),Z3510⟩,⟨Z897,(R (R Z1656 u95 95) u128 128),Z2680,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3932,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u37 Z1962 37),Z2888⟩,⟨⟨Z473,Z4035,Z473,Z473⟩,(R u121 (R u91 Z1277 91) 121),(R u108 Z2203 108),(R (R (R Z3260 u95 95) u123 123) u128 128)⟩,⟨⟨Z708,(R Z4145 u60 60),Z708,Z708⟩,Z1512,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3569⟩,⟨Z929,(R Z1737 u42 42),(R u101 (R u85 Z2736 85) 101),Z3787⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3952,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1167 85),Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u106 Z504 106),Z4070,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1338 u122 122),(R u101 Z2304 101),Z3339⟩,⟨⟨(R (R u79 Z775 79) u95 95),Z4161,(R (R u79 Z775 79) u95 95),(R (R u79 Z775 79) u95 95)⟩,Z1538,(R (R Z2565 u52 52) u58 58),Z3641⟩,⟨Z972,Z1809,Z2790,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,(R u101 Z1892 101),Z2824⟩,⟨⟨Z333,Z4000,Z333,Z333⟩,Z1214,(R Z2058 u100 100),(R u121 Z3143 121)⟩,⟨⟨Z565,Z4096,Z565,Z565⟩,(R u91 Z1430 91),Z2365,Z3443⟩,⟨(R u21 (R u1 Z836 1) 21),Z1608,Z2630,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R u101 Z1933 101),Z2856⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,Z1230,(R u108 (R u106 Z2147 106) 108),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u79 Z657 79),Z4133,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u85 Z1482 85),Z2420,Z3517⟩,⟨Z901,(R u37 (R u1 Z1666 1) 37),Z2688,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3936,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R Z1983 u47 47),Z2901⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,(R (R Z1311 u28 28) u58 58),(R u108 (R u106 Z2250 106) 108),Z3318⟩,⟨⟨Z720,Z4149,Z720,Z720⟩,Z1516,(R u108 Z2479 108),Z3611⟩,⟨Z933,(R u106 Z1758 106),Z2753,Z3810⟩⟩,⟨⟨⟨Z285,Z3957,Z285,Z285⟩,Z1182,(R u36 Z2022 36),(R u121 Z2941 121)⟩,⟨⟨Z516,Z4074,Z516,Z516⟩,(R u91 Z1375 91),Z2325,Z3394⟩,⟨⟨(R u79 Z806 79),(R Z4165 u60 60),(R u79 Z806 79),(R u79 Z806 79)⟩,Z1542,Z2583,Z3656⟩,⟨Z985,(R Z1813 u100 100),Z2794,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3899,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z2832⟩,⟨⟨(R u79 Z346 79),Z4004,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1218,(R Z2063 u100 100),Z3158⟩,⟨⟨(R (R (R (R Z590 u4 4) u16 16) u28 28) u44 44),Z4100,(R (R (R (R Z590 u4 4) u16 16) u28 28) u44 44),(R (R (R (R Z590 u4 4) u16 16) u28 28) u44 44)⟩,Z1435,Z2370,Z3488⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2642 u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3921,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),(R u101 Z1937 101),Z2863⟩,⟨⟨(R u65 Z447 65),Z4026,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,(R u106 Z2161 106),Z3226⟩,⟨⟨Z690,Z4137,Z690,Z690⟩,Z1500,(R u79 Z2426 79),Z3524⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100),Z3775⟩⟩,⟨⟨⟨Z172,Z3941,Z172,Z172⟩,(R u21 Z1140 21),(R u101 Z1988 101),(R Z2909 u128 128)⟩,⟨⟨(R u106 Z495 106),Z4045,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1319,(R u108 (R u106 Z2261 106) 108),Z3323⟩,⟨⟨(R u79 Z754 79),Z4153,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1520,Z2511,Z3616⟩,⟨Z946,(R u36 Z1771 36),Z2767,Z3821⟩⟩,⟨⟨⟨Z289,Z3981,Z289,Z289⟩,Z1193,(R u36 Z2028 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u91 Z541 91),Z4078,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R u91 Z1391 91) u123 123),Z2339,Z3417⟩,⟨(R u79 Z811 79),Z1546,(R Z2591 u122 122),Z3663⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2798,Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,(R u85 Z1061 85),(R u37 Z1906 37),Z2840⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z4010,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,Z1222,(R u121 (R u106 Z2093 106) 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z612,Z4125,Z612,Z612⟩,Z1440,(R u106 Z2374 106),Z3505⟩,⟨Z883,Z1646,Z2674,Z3747⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3926,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),Z1957,(R Z2883 u64 64)⟩,⟨⟨Z462,Z4030,Z462,Z462⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z698,Z4141,Z698,Z698⟩,Z1506,Z2435,Z3563⟩,⟨Z924,Z1712,(R u37 (R u21 Z2710 21) 37),Z3782⟩⟩,⟨⟨⟨Z179,Z3946,Z179,Z179⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨⟨(R u106 Z500 106),Z4049,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1328,(R u108 (R Z2274 u100 100) 108),Z3328⟩,⟨⟨(R u79 Z763 79),(R Z4157 u60 60),(R u79 Z763 79),(R u79 Z763 79)⟩,Z1532,Z2551,Z3620⟩,⟨Z968,Z1782,Z2771,Z3827⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3987,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1199,Z2035,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z548 91),Z4086,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1422 91),Z2349,Z3427⟩,⟨Z815,Z1550,Z2613,Z3670⟩,⟨(R (R (R Z1015 u4 4) u28 28) u52 52),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),Z2804,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1028,(R u101 Z1889 101),Z2814⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3997,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1205,Z2052,(R u121 Z3132 121)⟩,⟨⟨(R u79 Z556 79),Z4092,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u91 Z1427 91),Z2359,Z3436⟩,⟨Z823,(R (R Z1574 u15 15) u27 27),Z2624,Z3694⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u37 Z1913 37),Z2851⟩,⟨⟨Z403,Z4016,Z403,Z403⟩,Z1227,(R u121 Z2109 121),Z3204⟩,⟨⟨(R u79 Z647 79),(R Z4130 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u21 Z1461 21),Z2416,Z3512⟩,⟨Z898,(R (R Z1657 u95 95) u128 128),Z2682,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3933,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z2889⟩,⟨⟨Z476,Z4036,Z476,Z476⟩,Z1288,(R u108 Z2205 108),(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨⟨Z709,Z4146,Z709,Z709⟩,Z1513,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3570⟩,⟨Z930,(R u106 Z1755 106),(R u101 (R u85 Z2742 85) 101),Z3789⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3953,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1168 85),(R u36 Z2016 36),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u106 Z505 106),Z4071,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1339 u122 122),(R u101 Z2310 101),Z3341⟩,⟨⟨(R (R u79 Z776 79) u95 95),(R Z4162 u60 60),(R (R u79 Z776 79) u95 95),(R (R u79 Z776 79) u95 95)⟩,Z1539,(R (R Z2567 u52 52) u58 58),Z3652⟩,⟨(R u91 Z979 91),Z1810,Z2791,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u101 Z1894 101),Z2826⟩,⟨⟨(R u79 Z334 79),Z4001,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1215,(R Z2059 u100 100),(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),(R Z4097 u60 60),(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,Z1431,(R u106 Z2366 106),Z3451⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1628 u28 28) u64 64),Z2636,Z3721⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u101 Z1934 101),Z2858⟩,⟨⟨(R u1 Z408 1),Z4021,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1231,(R u108 (R u106 Z2154 106) 108),(R Z3209 u122 122)⟩,⟨⟨(R u79 Z660 79),Z4134,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1490 85),(R u79 Z2421 79),Z3519⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),Z2691,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3937 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R Z2906 u128 128)⟩,⟨⟨(R u106 Z489 106),Z4042,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1312 u28 28) u58 58),(R u108 (R u106 Z2252 106) 108),Z3319⟩,⟨⟨Z721,Z4150,Z721,Z721⟩,Z1517,(R Z2485 u128 128),Z3613⟩,⟨Z934,(R Z1761 u100 100),Z2764,Z3816⟩⟩,⟨⟨⟨Z286,(R Z3958 u60 60),Z286,Z286⟩,Z1187,(R u36 Z2023 36),(R u121 Z2942 121)⟩,⟨⟨Z521,Z4075,Z521,Z521⟩,(R u91 Z1381 91),Z2329,Z3395⟩,⟨⟨(R u79 Z807 79),(R Z4166 u60 60),(R u79 Z807 79),(R u79 Z807 79)⟩,Z1543,Z2586,Z3658⟩,⟨Z989,(R Z1814 u100 100),Z2795,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1046 21),(R u101 Z1901 101),Z2837⟩,⟨⟨(R Z349 u69 69),Z4007,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1219,Z2064,Z3168⟩,⟨⟨(R (R (R (R Z591 u4 4) u16 16) u28 28) u44 44),Z4101,(R (R (R (R Z591 u4 4) u16 16) u28 28) u44 44),(R (R (R (R Z591 u4 4) u16 16) u28 28) u44 44)⟩,Z1437,Z2371,Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2644 u123 123),Z3739⟩⟩,⟨⟨⟨Z87,Z3922,Z87,Z87⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z455,Z4027,Z455,Z455⟩,(R u57 Z1242 57),(R (R u106 Z2168 106) u122 122),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z692 u16 16),(R Z4138 u60 60),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1501,(R u79 Z2427 79),Z3525⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),(R Z2698 u100 100),Z3776⟩⟩,⟨⟨⟨Z173,Z3942,Z173,Z173⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R Z2910 u128 128)⟩,⟨⟨Z496,Z4046,Z496,Z496⟩,Z1320,(R u108 (R u106 Z2262 106) 108),Z3325⟩,⟨⟨(R u79 Z757 79),Z4154,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1527,(R u121 Z2516 121),Z3617⟩,⟨(R Z957 u27 27),(R u36 Z1773 36),Z2768,Z3823⟩⟩,⟨⟨⟨Z291,Z3982,Z291,Z291⟩,Z1195,(R u36 Z2029 36),(R u108 Z3098 108)⟩,⟨⟨(R u79 Z543 79),Z4083,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2343,Z3418⟩,⟨(R u79 Z812 79),Z1547,(R Z2592 u122 122),Z3665⟩,⟨(R (R Z1012 u4 4) u52 52),(R (R u36 (R Z1840 u4 4) 36) u44 44),Z2799,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2841⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4011 u60 60),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,Z1223,(R u121 (R u106 Z2096 106) 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1446,Z2375,Z3506⟩,⟨Z894,(R Z1653 u95 95),Z2675,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3927,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),Z1958,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z465,(R Z4031 u60 60),Z465,Z465⟩,(R u121 Z1268 121),(R (R Z2194 u44 44) u59 59),Z3251⟩,⟨⟨Z702,Z4142,Z702,Z702⟩,Z1507,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3564⟩,⟨Z925,(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),Z3783⟩⟩,⟨⟨⟨Z181,Z3947,Z181,Z181⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z501 106),Z4065,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1331,Z2276,Z3331⟩,⟨⟨(R (R u79 Z771 79) u95 95),Z4158,(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,Z1533,Z2560,Z3632⟩,⟨Z969,Z1783,Z2773,Z3828⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3988,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1200,Z2045,(R u57 Z3111 57)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4087,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R u91 Z1423 91),(R Z2351 u42 42),Z3428⟩,⟨Z817,Z1551,(R (R Z2615 u52 52) u59 59),Z3677⟩,⟨Z1016,(R u37 Z1873 37),Z2806,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1030,(R u101 Z1890 101),Z2815⟩,⟨⟨(R u79 Z331 79),Z3998,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1206,Z2053,(R u121 Z3137 121)⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4093,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,(R u91 Z1428 91),(R u106 Z2361 106),Z3437⟩,⟨Z829,(R (R Z1579 u15 15) u27 27),Z2626,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3914,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1069 85),Z1931,Z2852⟩,⟨⟨Z404,Z4017,Z404,Z404⟩,Z1228,(R u108 (R u106 Z2144 106) 108),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4131,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u85 Z1478 85),(R u79 Z2417 79),Z3514⟩,⟨Z899,(R Z1658 u128 128),Z2684,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3934,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z2892⟩,⟨⟨(R Z481 u42 42),Z4037,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1305,Z2214,(R (R Z3263 u95 95) u123 123)⟩,⟨⟨Z714,Z4147,Z714,Z714⟩,Z1514,(R u108 Z2466 108),Z3608⟩,⟨Z931,(R u106 Z1756 106),(R u101 (R u85 Z2745 85) 101),Z3791⟩⟩,⟨⟨⟨Z247,Z3954,Z247,Z247⟩,(R u85 Z1171 85),(R u36 Z2017 36),(R u121 Z2939 121)⟩,⟨⟨Z506,Z4072,Z506,Z506⟩,(R Z1340 u122 122),(R u101 Z2317 101),Z3384⟩,⟨⟨(R u79 Z804 79),Z4163,(R u79 Z804 79),(R u79 Z804 79)⟩,Z1540,Z2577,Z3653⟩,⟨(R u91 Z980 91),Z1811,Z2792,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u101 Z1895 101),Z2829⟩,⟨⟨(R u79 Z335 79),Z4002,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1216,(R Z2060 u100 100),(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4098 u60 60),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1432,(R u106 Z2367 106),Z3452⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2639,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3918,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R u101 Z1935 101),Z2859⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1233,(R u108 (R u106 Z2156 106) 108),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4135,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1493 85),(R u79 Z2424 79),Z3521⟩,⟨Z906,(R u37 (R u1 Z1677 1) 37),(R Z2694 u100 100),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3938,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R Z2907 u128 128)⟩,⟨⟨Z491,Z4043,Z491,Z491⟩,(R (R Z1314 u28 28) u58 58),(R u108 (R u106 Z2253 106) 108),Z3321⟩,⟨⟨Z722,(R Z4151 u60 60),Z722,Z722⟩,Z1518,Z2488,Z3614⟩,⟨Z936,Z1765,Z2765,Z3817⟩⟩,⟨⟨⟨Z287,Z3959,Z287,Z287⟩,Z1189,(R u36 Z2024 36),(R u121 Z2943 121)⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R Z4076 u60 60),(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2332,Z3399⟩,⟨⟨(R u79 Z808 79),Z4167,(R u79 Z808 79),(R u79 Z808 79)⟩,Z1544,(R Z2588 u122 122),Z3660⟩,⟨Z990,(R Z1815 u100 100),Z2796,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2838⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,Z1220,(R u57 Z2076 57),Z3178⟩,⟨⟨(R u108 Z600 108),Z4102,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1438,(R u106 Z2372 106),Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),Z1643,(R Z2645 u123 123),Z3742⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,(R u57 Z1245 57),Z2170,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z694 u16 16),Z4139,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1503,(R u79 Z2428 79),Z3545⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),(R Z2699 u100 100),Z3778⟩⟩,⟨⟨⟨Z175,Z3943,Z175,Z175⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R Z2911 u128 128)⟩,⟨⟨(R u106 Z498 106),(R Z4047 u60 60),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1325,(R u108 (R u106 Z2265 106) 108),Z3326⟩,⟨⟨(R u79 Z759 79),Z4155,(R u79 Z759 79),(R u79 Z759 79)⟩,Z1529,Z2537,Z3618⟩,⟨(R Z962 u27 27),(R u36 Z1774 36),Z2769,Z3825⟩⟩,⟨⟨⟨Z292,Z3983,Z292,Z292⟩,Z1196,(R u36 Z2030 36),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4084,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2344,Z3424⟩,⟨(R u79 Z813 79),Z1548,(R Z2593 u122 122),Z3666⟩,⟨(R (R (R Z1013 u4 4) u28 28) u52 52),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),Z2802,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z2842⟩,⟨⟨Z400,(R Z4012 u60 60),Z400,Z400⟩,Z1224,(R u121 (R u106 Z2100 106) 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z625,Z4127,Z625,Z625⟩,Z1447,Z2379,Z3508⟩,⟨Z895,(R (R Z1654 u95 95) u128 128),Z2677,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z470,Z4032,Z470,Z470⟩,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z703,Z4143,Z703,Z703⟩,Z1510,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3566⟩,⟨Z927,(R u36 Z1725 36),(R u37 (R u21 Z2719 21) 37),Z3784⟩⟩,⟨⟨⟨Z184,Z3948,Z184,Z184⟩,(R u85 Z1158 85),(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨⟨Z502,Z4066,Z502,Z502⟩,(R Z1336 u122 122),(R u37 Z2281 37),Z3333⟩,⟨⟨(R (R u79 Z773 79) u95 95),Z4159,(R (R u79 Z773 79) u95 95),(R (R u79 Z773 79) u95 95)⟩,Z1536,(R (R Z2562 u52 52) u58 58),Z3635⟩,⟨(R u91 Z970 91),Z1785,Z2776,Z3829⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3990,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1201,Z2046,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z551 79),Z4088,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u91 Z1424 91),(R Z2354 u42 42),Z3432⟩,⟨Z818,Z1552,(R (R Z2616 u52 52) u59 59),Z3680⟩,⟨Z1022,(R u37 Z1878 37),Z2811,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1033,(R u101 Z1891 101),Z2823⟩,⟨⟨Z332,Z3999,Z332,Z332⟩,Z1213,Z2057,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z558 91),Z4095,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1429 91),(R u106 Z2362 106),Z3439⟩,⟨Z830,Z1606,Z2627,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3915 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z2855⟩,⟨⟨Z405,Z4019,Z405,Z405⟩,Z1229,(R u108 (R u106 Z2145 106) 108),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u79 Z656 79),Z4132,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1481 85),(R u79 Z2418 79),Z3515⟩,⟨Z900,Z1659,Z2686,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3935,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,(R u37 Z1974 37),Z2898⟩,⟨⟨(R Z484 u42 42),Z4040,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1310 u28 28) u58 58),(R Z2222 u123 123),Z3317⟩,⟨⟨Z719,Z4148,Z719,Z719⟩,Z1515,(R u108 Z2468 108),Z3610⟩,⟨Z932,Z1757,(R u101 (R u85 Z2746 85) 101),Z3792⟩⟩,⟨⟨⟨Z284,Z3956,Z284,Z284⟩,(R Z1180 u95 95),Z2019,(R u121 Z2940 121)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,(R u91 Z1369 91),(R u101 Z2322 101),Z3388⟩,⟨⟨(R u79 Z805 79),Z4164,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1541,Z2580,Z3654⟩,⟨(R u91 Z982 91),(R Z1812 u100 100),Z2793,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u101 Z1896 101),Z2830⟩,⟨⟨(R u79 Z343 79),Z4003,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1217,(R Z2062 u100 100),Z3155⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),Z4099,(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,Z1433,(R u106 Z2368 106),Z3456⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1630 u16 16) u64 64),(R Z2641 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u101 Z1936 101),Z2862⟩,⟨⟨(R u65 Z437 65),Z4025,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1234,(R u108 (R u106 Z2158 106) 108),Z3211⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,(R Z1496 u95 95),Z2425,Z3522⟩,⟨Z908,(R u37 (R u1 Z1678 1) 37),(R Z2696 u100 100),Z3773⟩⟩,⟨⟨⟨Z139,Z3939,Z139,Z139⟩,(R u21 Z1133 21),(R u101 Z1987 101),Z2908⟩,⟨⟨(R u106 Z492 106),Z4044,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1317,(R u108 Z2255 108),Z3322⟩,⟨⟨Z723,Z4152,Z723,Z723⟩,Z1519,(R u57 Z2490 57),Z3615⟩,⟨Z943,(R u36 Z1770 36),Z2766,Z3820⟩⟩,⟨⟨⟨Z288,Z3960,Z288,Z288⟩,Z1191,Z2025,(R u121 Z2944 121)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4077,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2333,Z3412⟩,⟨(R u79 Z809 79),Z1545,(R Z2589 u122 122),Z3661⟩,⟨(R (R Z1010 u4 4) u28 28),(R u36 Z1819 36),Z2797,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1060 85),Z1905,Z2839⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4009,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,Z1221,(R u57 Z2080 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u108 Z610 108),Z4124,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1439,(R u106 Z2373 106),Z3501⟩,⟨(R u85 (R u65 Z875 65) 85),Z1644,(R Z2646 u123 123),Z3746⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3925,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1105 85),(R u101 Z1941 101),(R Z2882 u52 52)⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,(R Z1256 u27 27),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z697 u16 16),Z4140,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1504,Z2429,Z3557⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),Z2700,Z3780⟩⟩,⟨⟨⟨Z178,Z3944,Z178,Z178⟩,(R u21 Z1143 21),(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨⟨Z499,Z4048,Z499,Z499⟩,Z1326,(R u108 Z2268 108),Z3327⟩,⟨⟨(R u79 Z761 79),(R Z4156 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,Z1530,Z2541,Z3619⟩,⟨(R u91 Z967 91),(R u36 Z1775 36),Z2770,Z3826⟩⟩,⟨⟨⟨Z293,Z3984,Z293,Z293⟩,Z1197,Z2031,Z3105⟩,⟨⟨(R u91 Z546 91),Z4085,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1421 91),Z2345,Z3425⟩,⟨Z814,Z1549,Z2594,Z3668⟩,⟨(R (R (R Z1014 u4 4) u28 28) u52 52),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),Z2803,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),(R u37 Z1910 37),Z2849⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,Z1225,(R u121 Z2102 121),Z3192⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4128,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u21 Z1449 21),Z2411,Z3509⟩,⟨Z896,(R (R Z1655 u95 95) u128 128),Z2678,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z2886⟩,⟨⟨Z471,Z4033,Z471,Z471⟩,(R u121 (R u91 Z1274 91) 121),(R u108 Z2201 108),(R (R (R Z3259 u95 95) u123 123) u128 128)⟩,⟨⟨Z705,Z4144,Z705,Z705⟩,Z1511,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3568⟩,⟨Z928,(R u36 Z1728 36),(R u37 (R u21 Z2720 21) 37),Z3786⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3951,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1159 85),Z2009,(R u57 Z2927 57)⟩,⟨⟨(R u106 Z503 106),Z4069,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1337 u122 122),(R Z2299 u47 47),Z3337⟩,⟨⟨(R (R u79 Z774 79) u95 95),Z4160,(R (R u79 Z774 79) u95 95),(R (R u79 Z774 79) u95 95)⟩,Z1537,(R (R Z2563 u52 52) u58 58),Z3639⟩,⟨(R u91 Z971 91),Z1808,Z2777,Z3830⟩⟩,⟨⟨⟨Z300,Z3991,Z300,Z300⟩,Z1202,Z2047,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z554 91),Z4089,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1425 91),(R u106 Z2356 106),Z3433⟩,⟨Z819,Z1557,(R (R Z2618 u52 52) u59 59),Z3683⟩,⟨Z1024,(R u37 Z1879 37),Z2812,Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
