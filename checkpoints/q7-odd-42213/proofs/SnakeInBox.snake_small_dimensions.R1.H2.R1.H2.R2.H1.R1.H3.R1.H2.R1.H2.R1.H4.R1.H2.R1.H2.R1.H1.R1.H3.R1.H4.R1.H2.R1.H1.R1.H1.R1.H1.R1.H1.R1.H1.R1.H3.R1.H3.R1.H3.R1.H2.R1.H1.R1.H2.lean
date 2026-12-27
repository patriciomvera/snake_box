import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2693847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10200834072) (lf 57349) (lf 57349)) (lf 783718705347707014) (lf 1695823) (lf 1657386792661942320)) (node (node (lf 9731907717) (lf 123156577386536) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 990909030104334484) (lf 2072825)) (node (node (lf 14295441557) (lf 15772450916) (lf 14295441557) (lf 14295441557)) (lf 16711622837) (lf 123710025162959) (lf 3375413)) (node (lf 103364428988556) (lf 14295867589) (lf 136905372803303) (lf 3375461))) (node (node (node (lf 2483101701) (lf 1294371) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 2023635)) (node (node (lf 87420906365063) (lf 15772057652) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849681) (lf 1794139) (lf 3350935)) (node (node (lf 5838659591) (lf 138554572243056) (lf 5838659591) (lf 5838659591)) (lf 12819341499) (lf 1585320401457348640) (lf 3326269)) (node (lf 53328528744465) (lf 15503909063) (lf 909419) (lf 3211631))) (node (node (node (lf 1105927) (lf 11275624488) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 14027432081) (lf 2056315)) (node (node (lf 936845489248256136) (lf 16107044931) (lf 936845489248256136) (lf 936845489248256136)) (lf 417811) (lf 68725718605909) (lf 3424537)) (node (lf 13745439023113) (lf 16980091061) (lf 1603340847750594628) (lf 3342667)) (node (lf 55528894308389) (lf 127556637982856) (lf 110016824881924623630434348) (lf 3187075))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 14698602707) (lf 14020088513050138345532)) (node (node (lf 29138736029715) (lf 125358687682646) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571364) (lf 139103053717709) (lf 3326247)) (node (lf 155037179535378) (lf 1515697) (lf 1612345298024710182) (lf 3490139)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 7449927727) (lf 10604380176)))) (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 6375989319) (lf 16175177905)) (node (node (lf 92919001391241) (lf 15771959336) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715618958) (lf 52232641372183) (lf 2040049)) (node (node (lf 12147925125) (lf 15435915366) (lf 12147925125) (lf 12147925125)) (lf 12416524441) (lf 122609976598687) (lf 3506485)) (node (lf 120958896734348) (lf 15369543813) (lf 136904835915945) (lf 3539301))) (node (node (node (lf 4630814725) (lf 1294403) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 62127843434513) (lf 2056371)) (node (node (lf 113810124972175) (lf 14227767363) (lf 113810124972175) (lf 113810124972175)) (lf 11879686289) (lf 6376087635) (lf 3547567)) (node (lf 87421443301511) (lf 1548349) (lf 15101321437) (lf 3227973)) (node (lf 303139) (lf 127008023044231) (lf 1958123) (lf 3408241))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 16174948497) (lf 1007707)) (node (node (lf 1812111379) (lf 16912449603) (lf 1812111379) (lf 1812111379)) (lf 837768498751226002) (lf 68725718556749) (lf 3277083)) (node (lf 1261025489527685140) (lf 16980091061) (lf 1603340847750348836) (lf 3391829)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 139104127590605) (lf 3416479))) (node (node (node (lf 22541666164743) (lf 1925283) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 51132995625029) (lf 16980484285)) (node (node (lf 46730922074117) (lf 131955757547606) (lf 46730922074117) (lf 46730922074117)) (lf 846777897163456660) (lf 9298167940976811344076) (lf 3457321)) (node (lf 102815008776339) (lf 581699) (lf 127008828350631) (lf 3211615)) (node (lf 1368103) (lf 7315497029) (lf 132507191861423) (lf 98965710602256)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 1333088032240467976) (lf 16040730831) (lf 1007699)) (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (lf 26941055115281) (lf 1540282755446259734) (lf 3162371)) (node (node (lf 7822230218758660702340) (lf 138553901154406) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1116994424494424216) (lf 1008928926440472734) (lf 3424567)) (node (lf 122606218076303) (lf 1630279) (lf 16712016101) (lf 3457383))) (node (node (node (lf 13221568645) (lf 15033679968) (lf 13221568645) (lf 13221568645)) (lf 1417379) (lf 62128917192721) (lf 1126035161941164210)) (node (node (lf 927837190414786694) (lf 15033172035) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030800529) (lf 14832853147) (lf 3440913)) (node (lf 118208171532423) (lf 1423205656064114732) (lf 6913040483) (lf 3227975)) (node (lf 1351843) (lf 15638077639) (lf 68727060930661) (lf 3506545))) (node (node (node (lf 10134560903) (lf 14228414548) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 6107603027) (lf 16980598971)) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125476) (lf 15101305051) (lf 3244321)) (node (lf 101715094462613) (lf 516143) (lf 1062977070778040484) (lf 3539285)) (node (lf 125905692598437) (lf 1925325) (lf 9298226494919463764140) (lf 3539325))) (node (node (node (lf 84122371432583) (lf 2031779) (lf 84122371432583) (lf 84122371432583)) (lf 4228243471) (lf 1531274456545771540) (lf 8255168575)) (node (node (lf 10268876947) (lf 126458870415456) (lf 10268876947) (lf 10268876947)) (lf 4228177943) (lf 53332690001999) (lf 3195179)) (node (lf 12684845205) (lf 1630403) (lf 8781695141208057757862) (lf 3440993)) (node (lf 56627600613383) (lf 15906513101) (lf 1076488969238724782) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 15771828248) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 13893165199) (lf 679987)) (node (node (lf 13758472325) (lf 123157382692916) (lf 13758472325) (lf 13758472325)) (lf 11216124826914795126800) (lf 1108007568553951382) (lf 3252619)) (node (node (lf 1677910023) (lf 2031851) (lf 1677910023) (lf 1677910023)) (lf 8254890043) (lf 53332690051105) (lf 3391803)) (node (lf 999886538786652302) (lf 12027736546106338197510) (lf 136905372803241) (lf 3244397))) (node (node (node (lf 11074183301) (lf 16107421808) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 14027448465) (lf 16712130793)) (node (node (lf 97316511015049) (lf 15435874371) (lf 97316511015049) (lf 97316511015049)) (lf 434227) (lf 9224371956933029675162) (lf 3178773)) (node (lf 963857191877664902) (lf 16980091067) (lf 59930162520133) (lf 3195211)) (node (lf 1351717) (lf 15638077577) (lf 68727060930605) (lf 3506547))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 6107586579) (lf 68726792364093)) (node (node (lf 10403111059) (lf 131955623329876) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 123709890928845) (lf 3227941)) (node (lf 828746454143238280) (lf 1564857) (lf 1892455) (lf 3473751)) (node (lf 99517413499013) (lf 1794243) (lf 62129856897071) (lf 3441023))) (node (node (node (lf 10268778631) (lf 11274838056) (lf 10268778631) (lf 10268778631)) (lf 12819243183) (lf 121510330671253) (lf 210014908956734)) (node (node (lf 14295408787) (lf 16644833376) (lf 14295408787) (lf 14295408787)) (lf 170428463366166) (lf 6376054863) (lf 3457327)) (node (lf 12684796045) (lf 55531042086981) (lf 132506789404901) (lf 3539297)) (node (lf 96218610196615) (lf 15906611405) (lf 62129856716849) (lf 15771762704))))) (node (node (node (node (node (lf 155653) (lf 10939990040) (lf 155653) (lf 155653)) (lf 1035923583015338118) (lf 5436465223) (lf 1657386792527724592)) (node (node (lf 92919001325701) (lf 125355600674856) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 120960574849172) (lf 2072817)) (node (node (lf 99516071190661) (lf 131956697071716) (lf 99516071190661) (lf 99516071190661)) (lf 101716973658265) (lf 123710025162911) (lf 3391797)) (node (lf 120956615032972) (lf 15369609413) (lf 16175145191) (lf 3391845))) (node (node (node (lf 4630585349) (lf 1335454) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 1712209) (lf 2023603)) (node (node (lf 96216999387271) (lf 131953475846196) (lf 96216999387271) (lf 96216999387271)) (lf 11879686313) (lf 6376104027) (lf 3416479)) (node (node (lf 10256777027746147745798) (lf 16913465468) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12685107379) (lf 12986944728738600452128) (lf 3350935)) (node (lf 158331889188880) (lf 14430036103) (lf 876643) (lf 3285391))) (node (node (node (lf 1543577607) (lf 12080021539) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 132505178579089) (lf 1024123)) (node (node (lf 936845489248239752) (lf 16107724912) (lf 936845489248239752) (lf 936845489248239752)) (lf 12550840499) (lf 53332555767885) (lf 3473689)) (node (lf 18143619768329) (lf 1548461) (lf 1603340847750594596) (lf 3178833)) (node (lf 55528088969221) (lf 127557309087880) (lf 110016824868412175078228012) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 876579) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 14430134419) (lf 14020088513050138345532)) (node (node (lf 46730922074131) (lf 126458199326806) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163571348) (lf 14832804045) (lf 3375401)) (node (lf 10671579283) (lf 104466222612656) (lf 1612349146650951718) (lf 3178845)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 110620845065368920025317422) (lf 9663963152)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 7449731143) (lf 16175145169)) (node (node (lf 10268844169) (lf 131952670539816) (lf 10268844169) (lf 10268844169)) (lf 1450033) (lf 1540282755446358086) (lf 2040033)) (node (node (lf 14295408773) (lf 15772467302) (lf 14295408773) (lf 14295408773)) (lf 16711622825) (lf 1008928926708973774) (lf 3522869)) (node (lf 105014032031895) (lf 125908377247941) (lf 15638257833) (lf 3359079))) (node (node (node (lf 9463472261) (lf 1597598) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 62128917192781) (lf 1859795)) (node (node (lf 96217938911367) (lf 14228676692) (lf 96217938911367) (lf 96217938911367)) (lf 16174686381) (lf 104576584825608357357961242) (lf 3383707)) (node (lf 118208171548823) (lf 68723570860085) (lf 15101321425) (lf 3293509)) (node (lf 319523) (lf 8486466157489704943750) (lf 1925347) (lf 3441009))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 8855446076609906966672) (lf 1007675)) (node (node (lf 5570207763) (lf 16913031292) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 12839366271999406669900) (lf 3293467)) (node (lf 1261021641035644936) (lf 16980091053) (lf 128108474179749) (lf 3424597)) (node (lf 88255274414894044026257412) (lf 1695949) (lf 139104127590573) (lf 3441021))) (node (node (node (lf 22541666164741) (lf 16107044899) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 51132995510293) (lf 139104127525053)) (node (node (lf 46732801155093) (lf 16644751446) (lf 46732801155093) (lf 46732801155093)) (lf 4228276263) (lf 1826911) (lf 3506473)) (node (lf 120407194820755) (lf 680003) (lf 131407143297191) (lf 3318163)) (node (lf 3154452519) (lf 7315628109) (lf 1080995317913796814) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (lf 1333091880732508168) (lf 14027448463) (lf 1007667)) (node (node (lf 9731940485) (lf 13087703092) (lf 9731940485) (lf 9731940485)) (lf 62125695672361) (lf 12617996332616565440534) (lf 3187075)) (node (node (lf 1237015) (lf 16107044971) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 1004422578034032798) (lf 3473719)) (node (lf 122606218043535) (lf 56630687948871) (lf 136904835899561) (lf 3506535))) (node (node (node (lf 10000375941) (lf 15302115428) (lf 10000375941) (lf 10000375941)) (lf 1532077) (lf 12396716465226540220432) (lf 16712130791)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 16174686353) (lf 14967070931) (lf 3457297)) (node (lf 711652314142883974) (lf 1423205656064065580) (lf 106993846205060452603936802) (lf 3293511)) (node (lf 1368227) (lf 15637995657) (lf 62129722662989) (lf 3539313))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 5704933395) (lf 16846119099)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125460) (lf 139103053766869) (lf 3293473)) (node (lf 828746454143238280) (lf 12819325087) (lf 1044961022799544484) (lf 3359063)) (node (lf 99517145063557) (lf 1695939) (lf 1957999) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 16912449571) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 1531270608053633044) (lf 7449862207)) (node (node (lf 99516071190675) (lf 15033262176) (lf 99516071190675) (lf 99516071190675)) (lf 170428463464486) (lf 6510338135) (lf 3244331)) (node (lf 14832328853) (lf 1728707) (lf 9076843046387410583718) (lf 3473761)) (node (lf 6912598055) (lf 14832738501) (lf 1974385) (lf 125353990062096)))) (node (node (node (node (lf 873787397950718084) (lf 131951596797976) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 16040845519) (lf 1666398938913718322)) (node (node (lf 13758734477) (lf 125356405981236) (lf 13758734477) (lf 13758734477)) (lf 11879702697) (lf 1108003719927611542) (lf 3260675)) (node (node (lf 47830433718279) (lf 16912449643) (lf 47830433718279) (lf 47830433718279)) (lf 4228341787) (lf 53332689952801) (lf 3522875)) (node (lf 999903581552459926) (lf 14430101703) (lf 16175145129) (lf 3309933))) (node (node (node (lf 13221666949) (lf 2031774) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 132505178595473) (lf 16712130745)) (node (node (lf 792713258540826760) (lf 15436636262) (lf 792713258540826760) (lf 792713258540826760)) (lf 3959857203) (lf 1810525) (lf 3211543)) (node (lf 963857191810515078) (lf 12685107381) (lf 59930162520101) (lf 3244363)) (node (lf 29140078370853) (lf 127557309087940) (lf 68726792429645) (lf 3539315))) (node (node (node (lf 13355835527) (lf 15301640227) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 14430150867) (lf 1711436586065690716)) (node (node (lf 12013723795) (lf 16644735060) (lf 12013723795) (lf 12013723795)) (lf 101716973740197) (lf 139103322218709) (lf 3309861)) (node (lf 101165338640520) (lf 1564849) (lf 61029808136231) (lf 3490135)) (node (lf 125906229502117) (lf 1925339) (lf 7584211023) (lf 3473791))) (node (node (node (lf 11342520455) (lf 13087604776) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 120960574963908) (lf 1720442135247568958)) (node (node (lf 117110136283283) (lf 138553498501216) (lf 117110136283283) (lf 117110136283283)) (lf 1396149972701069334) (lf 12913153249393756520526) (lf 3178801)) (node (lf 14832279693) (lf 55531042021381) (lf 136904835916005) (lf 3228003)) (node (lf 127005338443943) (lf 14832738445) (lf 1657386792662171728) (lf 131951059927056))))) (node (node (node (node (node (lf 286725) (lf 92369177608216) (lf 286725) (lf 286725)) (lf 1384489) (lf 6376005711) (lf 16175194321)) (node (node (lf 10268778629) (lf 126455112319016) (lf 10268778629) (lf 10268778629)) (lf 16040583343) (lf 1761367) (lf 2072801)) (node (node (lf 117108257235077) (lf 16644866148) (lf 117108257235077) (lf 117108257235077)) (lf 136901614280873) (lf 123710025097375) (lf 3424565)) (node (lf 120958896783508) (lf 15369674949) (lf 132506789404841) (lf 3424613))) (node (node (node (lf 2483200005) (lf 11275583528) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 62128917192783) (lf 2056419)) (node (node (lf 113809185431687) (lf 16644472884) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 6241869907) (lf 3449251)) (node (lf 87421443301523) (lf 16845873339) (lf 1585320401457250336) (lf 3547567)) (node (lf 158336117121040) (lf 15503777927) (lf 1007723) (lf 3342703))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 16175079633) (lf 8389615707)) (node (node (lf 1204243) (lf 2031683) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 68725987057749) (lf 3490073)) (node (lf 18143619751945) (lf 2072765) (lf 1603336999258325028) (lf 3293521)) (node (lf 55528894341157) (lf 127557309071496) (lf 139104396091621) (lf 3375485))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14698569875) (lf 1711436585126035516)) (node (node (lf 46732801122323) (lf 14362173526) (lf 46732801122323) (lf 46732801122323)) (lf 828761849185206420) (lf 16980353237) (lf 3408169)) (node (lf 12550660251) (lf 1597507) (lf 13208364209366475784230) (lf 3277149)) (node (lf 8412526037914533249156) (lf 7315529805) (lf 132507192058063) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 116558433779736) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 11342585993) (lf 16644374568) (lf 11342585993) (lf 11342585993)) (lf 26941189333009) (lf 1540282755446358038) (lf 1974497)) (node (node (lf 14295670933) (lf 131956831289446) (lf 14295670933) (lf 14295670933)) (lf 16711622809) (lf 1008928926708973726) (lf 3359031)) (node (lf 122606218076311) (lf 125908377182341) (lf 16175145189) (lf 3408231))) (node (node (node (lf 10000343173) (lf 14228373588) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 53331750395921) (lf 1859763)) (node (node (lf 113810124955783) (lf 14362001475) (lf 113810124955783) (lf 113810124955783)) (lf 11879653521) (lf 14967087323) (lf 3178761)) (node (lf 118207768879239) (lf 68723570810925) (lf 123709958095056) (lf 3342661)) (node (lf 417827) (lf 14027382981) (lf 2056427) (lf 3457393))) (node (node (node (lf 4765048839) (lf 1597603) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 1728595) (lf 8255135803)) (node (node (lf 1812127763) (lf 117661971955796) (lf 1812127763) (lf 1812127763)) (lf 33538661834789) (lf 12839492372788973043788) (lf 3326235)) (node (lf 1261025489527685128) (lf 1564735) (lf 130307497435301) (lf 3473749)) (node (lf 99517413531813) (lf 1679555) (lf 8855504637150434525356) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 16107462768) (lf 22541666230281) (lf 22541666230281)) (lf 3154436111) (lf 1531274456545771588) (lf 1139548160517701820)) (node (node (lf 46732801122309) (lf 138552827412566) (lf 46732801122309) (lf 46732801122309)) (lf 4228276247) (lf 53332690034775) (lf 3522857)) (node (lf 981886983952621714) (lf 811075) (lf 9076870068535266394310) (lf 3375457)) (node (lf 2751782919) (lf 14027432133) (lf 1080995317913796782) (lf 116557896908816)))) (node (node (node (node (lf 1597575) (lf 126454038577176) (lf 1597575) (lf 1597575)) (lf 1333091880732491784) (lf 14966972615) (lf 811091)) (node (node (lf 11611021453) (lf 116560312827956) (lf 11611021453) (lf 11611021453)) (lf 62125695639569) (lf 1108007568553951430) (lf 3195139)) (node (node (lf 1677910035) (lf 16108052592) (lf 1677910035) (lf 1677910035)) (lf 4228358203) (lf 1843297) (lf 3506487)) (node (lf 122608365592727) (lf 56630687883271) (lf 15638241449) (lf 3539303))) (node (node (node (lf 11074117765) (lf 15436333158) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 15101206735) (lf 16712130775)) (node (node (lf 82209907429036952849072136) (lf 15301640259) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855234388183685070992) (lf 16846151899) (lf 3522833)) (node (lf 963857191877664914) (lf 12685107381) (lf 15504023779) (lf 3342663)) (node (lf 1466531) (lf 15638077637) (lf 62129722662957) (lf 3359091))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 6107619411) (lf 1135045110511911098)) (node (node (lf 12013707411) (lf 14227955796) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 14832853205) (lf 3326241)) (node (lf 84122707067016) (lf 12819226783) (lf 1062975421309026468) (lf 3408215)) (node (lf 125906229469349) (lf 1794255) (lf 7584211047) (lf 3383707))) (node (node (node (lf 9731907719) (lf 16912769148) (lf 9731907719) (lf 9731907719)) (lf 91277957943850287122137102) (lf 1531274456545656852) (lf 210014909087838)) (node (node (lf 117108257235091) (lf 15772418144) (lf 117108257235091) (lf 117108257235091)) (lf 170428463464470) (lf 6510338127) (lf 3309867)) (node (lf 12684845197) (lf 1859779) (lf 9076870068535266164902) (lf 3490145)) (node (lf 6912532487) (lf 15906480325) (lf 62129856946257) (lf 126453501706256)))) (node (node (node (node (lf 1089541) (lf 16644243480) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 14966972559) (lf 2056439)) (node (node (lf 918828891648401540) (lf 126455917625396) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702673) (lf 1108007568553853078) (lf 3293443)) (node (node (lf 5838675991) (lf 16913358972) (lf 5838675991) (lf 5838675991)) (lf 8254906427) (lf 53332555735073) (lf 3178813)) (node (lf 999903581552459918) (lf 15503843527) (lf 16712016041) (lf 3342701))) (node (node (node (lf 13221798021) (lf 16912728188) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 15101206733) (lf 16712016057)) (node (node (lf 936828446616682632) (lf 1597547) (lf 936828446616682632) (lf 936828446616682632)) (lf 3557187603) (lf 53332555817045) (lf 3375385)) (node (lf 1253401) (lf 16980091067) (lf 55531981545509) (lf 3260747)) (node (lf 55528357437477) (lf 114362498449544) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 11208417415) (lf 15302156388) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 14698586323) (lf 1711436586065690684)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740181) (lf 15101305045) (lf 3211559)) (node (lf 101165338624136) (lf 1548473) (lf 1612349146651181126) (lf 3539287)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 7584210991) (lf 3506559))) (node (node (node (lf 84122371432581) (lf 116559507521576) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 120960574963860) (lf 210014103650366)) (node (node (lf 10268876933) (lf 126459138850916) (lf 10268876933) (lf 10268876933)) (lf 12416622761) (lf 123710025195735) (lf 3211569)) (node (lf 14832607381) (lf 11953868503918561476612) (lf 15638257893) (lf 3309923)) (node (lf 127004935774343) (lf 15906480269) (lf 1657386792662171696) (lf 16644177936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966247473176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 7449747535) (lf 16175177937)) (node (node (lf 11342520453) (lf 11275165736) (lf 11342520453) (lf 11342520453)) (lf 16040452239) (lf 52232641470535) (lf 16712081633)) (node (node (lf 117110136316053) (lf 138553766936676) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280857) (lf 122610245099679) (lf 3473717)) (node (lf 120958896783500) (lf 14295801989) (lf 16712016103) (lf 3457381))) (node (node (node (lf 4630683653) (lf 12080889908) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 53331750412305) (lf 2056403)) (node (node (lf 96217938927759) (lf 138550545711156) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833321) (lf 6241869851) (lf 3514795)) (node (lf 118207768879251) (lf 9224227824150620029082) (lf 1585320401323032608) (lf 3178821)) (node (lf 1335331) (lf 127008023109831) (lf 1941739) (lf 3375473))) (node (node (node (lf 4764803079) (lf 548899) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 15101206673) (lf 8389615675)) (node (node (lf 1543675923) (lf 2031811) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 68725987057741) (lf 3522841)) (node (lf 10330320810210796666888) (lf 12685058221) (lf 13134568224772871192612) (lf 3375445)) (node (lf 55528894275589) (lf 647245) (lf 132507057823949) (lf 3391869))) (node (node (node (lf 13745036271623) (lf 1335403) (lf 13745036271623) (lf 13745036271623)) (lf 4228259887) (lf 1744981) (lf 16980484317)) (node (node (lf 29138736029701) (lf 15772336214) (lf 29138736029701) (lf 29138736029701)) (lf 846776247694688404) (lf 16980353229) (lf 3424553)) (node (lf 14698143899) (lf 565315) (lf 128108608413863) (lf 3342685)) (node (lf 8412526040113556504708) (lf 6241755205) (lf 132507192058031) (lf 92368640737296)))) (node (node (node (node (lf 1597573) (lf 117657945423896) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 14966989007) (lf 1007715)) (node (node (lf 11342651529) (lf 138549740404776) (lf 11342651529) (lf 11342651529)) (lf 62125695688745) (lf 1540278906820018198) (lf 138555110064352)) (node (node (lf 117110136283269) (lf 16644882534) (lf 117110136283269) (lf 117110136283269)) (lf 136901614182553) (lf 1008928926708908190) (lf 3408183)) (node (lf 105014032031887) (lf 8412670172895966150788) (lf 132506789388457) (lf 3424615))) (node (node (node (lf 11074084997) (lf 14362591318) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 62127843418129) (lf 1728691)) (node (node (lf 113811198828687) (lf 14362894422) (lf 113811198828687) (lf 113811198828687)) (lf 16174686377) (lf 16846135515) (lf 3211535)) (node (lf 118208171532435) (lf 1423171021246464044) (lf 1859683) (lf 3211591)) (node (lf 811043) (lf 15637995717) (lf 1941613) (lf 3482023))) (node (node (node (lf 9597689991) (lf 14227767331) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 5839167571) (lf 16980599003)) (node (node (lf 82814444134824463330082835) (lf 123159530176596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538661834773) (lf 123709890978005) (lf 3211553)) (node (lf 1261025489527668744) (lf 516155) (lf 1062977070778040516) (lf 3490133)) (node (lf 95119098552453) (lf 1794253) (lf 9298240007368015970476) (lf 3506557))) (node (node (node (lf 9739988966106397196292) (lf 2031651) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468967) (lf 12544200348022960848916) (lf 8255299647)) (node (node (lf 10182836929063844724740) (lf 125359358771296) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3422871575) (lf 6510338139) (lf 3162411)) (node (lf 10403094669) (lf 1614019) (lf 9076870068535266394278) (lf 3408225)) (node (lf 6912548903) (lf 14832771277) (lf 1080995317913600174) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 10201423896) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 16040714439) (lf 811059)) (node (node (lf 13758505101) (lf 117659824472116) (lf 13758505101) (lf 13758505101)) (lf 11215841098488869093392) (lf 999917328870719638) (lf 3227907)) (node (node (lf 47830433718291) (lf 2031723) (lf 47830433718291) (lf 47830433718291)) (lf 4094124083) (lf 53332690051153) (lf 3522871)) (node (lf 855771350710796430) (lf 12027664488512300269574) (lf 16712081641) (lf 3178861))) (node (node (node (lf 13221601413) (lf 1925278) (lf 13221601413) (lf 13221601413)) (lf 1433763) (lf 16174948559) (lf 16577781975)) (node (node (lf 82209907429036952849055752) (lf 15302418532) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1466419) (lf 14967070875) (lf 3358995)) (node (lf 963853893275631750) (lf 1548475) (lf 1876069) (lf 3162443)) (node (lf 1859747) (lf 14027366537) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 5839151123) (lf 2072701)) (node (node (lf 14161191059) (lf 15772319828) (lf 14161191059) (lf 14161191059)) (lf 11363464594523139899412) (lf 16980353243) (lf 3178789)) (node (lf 101165338640532) (lf 1564861) (lf 1062977070777794724) (lf 3424599)) (node (lf 125905424130181) (lf 1925327) (lf 62129856897103) (lf 3408255))) (node (node (node (lf 92919001325703) (lf 98967321215016) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 117112149942421) (lf 210014909087806)) (node (node (lf 12147925139) (lf 131956428636256) (lf 12147925139) (lf 12147925139)) (lf 170427658059798) (lf 6376087639) (lf 3326251)) (node (lf 14832328845) (lf 1613893) (lf 9076870067985174806694) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 62129856946225) (lf 9664552976)))) (node (node (node (node (lf 1409359877) (lf 138548666662936) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 16040714383) (lf 2023651)) (node (node (lf 1216014783430647814) (lf 12080472116) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16174686383) (lf 9076798001593970114710) (lf 3326211)) (node (node (lf 5838659603) (lf 16644964464) (lf 5838659603) (lf 5838659603)) (lf 94905178124558541550665754) (lf 1585320401457348688) (lf 3309885)) (node (lf 999903581552427150) (lf 13893165191) (lf 893035) (lf 3162479))) (node (node (node (lf 7231862348606289805445) (lf 11274616867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 16174948557) (lf 136905708339384)) (node (node (lf 936845489248256140) (lf 1925315) (lf 936845489248256140) (lf 936845489248256140)) (lf 483379) (lf 68725987057755) (lf 3408153)) (node (lf 18143619768341) (lf 1548469) (lf 59930162274341) (lf 3293515)) (node (lf 29139809902597) (lf 1044949476048404616) (lf 110016382146554406048989228) (lf 3449251))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 14295916691) (lf 1711436586065559612)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 15101305037) (lf 3309863)) (node (lf 155035032051730) (lf 1548465) (lf 1612349146651181094) (lf 3359067)) (node (lf 125906229436549) (lf 1679437) (lf 7449927759) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 117112082825364) (lf 16980582641)) (node (node (lf 12147957909) (lf 15301697636) (lf 12147957909) (lf 12147957909)) (lf 12416622745) (lf 123710025195679) (lf 3326257)) (node (lf 14832607373) (lf 11953940561512599404548) (lf 128108608659625) (lf 3342691)) (node (lf 127005338427527) (lf 8707854109071898083468) (lf 13577312605488510795824) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24961c984f10915 0x1dc2493c4e50cd9 0x24ae36089298f7e 0x3ac26281490a42) (w 0x7641a382e8925b 0x74c174492f8212 0x190c33c49318212 0x24d6227848c9267)) (q (w 0xefa49bc6110cf1 0x1f243c149398b16 0x27249dc7a90f07 0x3ac169493d87ee) (w 0xbfc171493f8572 0x1d4a4a1c33f1283 0x1f5438649458faa 0x52417a86bd128f))) (q (q (w 0x252e07589498572 0x1dbc4a6c7c90f8d 0x14844a8c65b129f 0x25562dd84c712a7) (w 0x8b41a881eb05e5 0x1a6436b86f30392 0x1c34886970d26 0x256614380b092af)) (q (w 0x1af24adc5d50ced 0x184c17a495d928a 0x1a9c3ec87150cf2 0x257e3ab875b0d4a) (w 0x6a4b0c6190919 0x11ec23e803b01f2 0x2596313847c92c7 0x11c24b3c2b905e9)))) (q (q (q (w 0x1f543e94969889e 0x6024b6c7c512d7 0x6a4b7c16301ee 0x12724b8c1250252) (w 0xe6c24bc4970c42 0xe1c23f449d8a02 0x1ea24bac10f12e7 0x17ec32d8977929a)) (q (w 0x25ee34588fa92f3 0xc240ad497d8d02 0xd4c1aa823e92ff 0x1d4c3ea87469303) (w 0x26163e187389307 0x261e18683091119 0x1f4c4c4c7d50ed9 0x8724c6c5251317))) (q (q (w 0x186a4c7c2a3039a 0x1c123dac6ab0f6a 0x1ebc3ac49918f7e 0x1f243a449938f22) (w 0x153a4cbc76f132b 0x26243a949998b2a 0x15ca4cdc48b1313 0x1ddc3ba499d8742)) (q (w 0x1a8c38182d48eeb 0x26861d0849a933f 0x261c402830b1039 0x269632186749347) (w 0x1d2a4d3c01f05a9 0x1c2416a49a98f7e 0x19d24d5c74f0d4e 0x1f0438e49ad8c22))))) (q (q (q (q (w 0x26c635387dc935f 0x19da4d9c38108f5 0x113c23749b58c86 0x26de1d1849688df) (w 0x48a4dcc7d50f89 0xa8c11f41238d76 0x9c413682f28d77 0x26ee1c0848284db)) (q (w 0xbca4dec3fd0cd9 0xae416a49bf8e1a 0x270e3ea87a69383 0x1f243d449c58f16) (w 0x1bd43b5873e938f 0xb8a4e4c22d0792 0x273607d89cb858a 0x6a4e7c59d0c7d))) (q (q (w 0x73417449d18746 0x8b435086f693a7 0x27564bf887c8def 0x15124ebc45b08f9) (w 0x175433e49d98c2e 0x2776272847c93b7 0x277e26a84e307b9 0x27861e083ed0785)) (q (w 0x6a4f1c7c90e05 0x1c22463c871118e 0x11ca4f2c74f0eee 0x1ebc3a649ab9356) (w 0x279e2a284730f0e 0x120a4f4c3a30935 0xe0427189eb81f2 0x16c42ea897893db)))) (q (q (q (w 0x1ddc3a749ef8c86 0x27ce262881e93e3 0x88a4e8c37113a1 0x1e2a4fac1b10366) (w 0x27e63c089f78faa 0x19e24fdc6490cf1 0x1bd411649fd8c26 0x27fe07881548deb)) (q (w 0x18043e9c9c30fa5 0x19da500c67d1387 0x7f41124a038fa6 0x7341134a058b16) (w 0x24dc2464a078546 0x282e07f815c9413 0x20ae411882b0035 0x2836095812d024e))) (q (q (w 0x21544578971105d 0x25c44164a0f941a 0x8924b8c8ab10a2 0x1f2a508c59b055e) (w 0x277c4b14a139322 0x277e3df87ca92c7 0x18c250aca130cbd 0x42c24144af895e)) (q (w 0xf7400d84e30702 0x285e4b1845d08be 0x55250cc4e31375 0x190c32f4a1b8116) (w 0x8e425a8654943b 0x16c446c4a1f8476 0x197426288d10d12 0x9dc1b14a218cbe)))))) (q (q (q (q (q (w 0x3f40ae4a2384fa 0x289e1fa85ce944b 0x1054514c4b70a15 0x154a515c19f032e) (w 0x194c3184a2d870a 0x28c6279848a945f 0x285a519c6ab0ea6 0x1840d98371073a)) (q (w 0x26143d04a359032 0x1d5a3d0c5e30792 0x122c3ec8a378f7e 0x1f643df87109473) (w 0x28ee33c82f30e23 0x1bcc51ec7bd0d2d 0x9642e74a3f800e 0x89a520c54f0aa6))) (q (q (w 0x290e2e7825304b2 0x1eac522c7bf0dcd 0x1cea524c20f148f 0x28f61e48007147a) (w 0x131c4a8c9510a3d 0x1f1c32f4a4b8b6e 0x253c32f4a4d8d46 0x29461c68a40949f)) (q (w 0x1cea529c2b905a1 0x28cc3a34a558f7a 0x295e26b84b89467 0x12e24dfc6ab137d) (w 0x59c52b4a5982ce 0x296e2e4854e94af 0xbca52ec61705e5 0xd2c11f4a5f8572)))) (q (q (q (w 0x7042a2433d867a 0x298e4c5867894c3 0x289a34fc6a10d3d 0x89c2a982530c12) (w 0x182618281d50aa2 0x1f74350c7750a3d 0x29961bb854e944f 0x25143e24a6788da)) (q (w 0x196c2fa867494d3 0x1db43e287d90a3e 0x1d4c3ab86ab0d4a 0x13cc32184c50916) (w 0x29ae2278681103e 0x1c54536c7770eb5 0x272e07b89ca94df 0x83a538c9310036))) (q (q (w 0x29ac40d4a738382 0x28d440683a1101e 0x196a51ac6890722 0x6e416a4a6b8c86) (w 0x29de0e0854894eb 0x253e32d894f0a4d 0x122a4cdc99b0a41 0x293c2904a79889e)) (q (w 0x29f653782f694f7 0x29fe08e82b90922 0x2a0e1c88a8189e6 0x2332363c6a90d8d) (w 0x10c42924a858742 0x2a264d487ca950f 0xddc545c65b08ea 0x2a362a885530b5e))))) (q (q (q (q (w 0x1d3c32f861108e1 0x1c2435286a70f96 0x1a5c00346a78e0a 0x1d2c23846978d32) (w 0xb4c3e586190d4a 0x238234cc6a70cbe 0x1c160dc81c1151a 0x1d2e2278a3308e1)) (q (w 0xb543a7c61908e1 0x532519c7030e92 0x13cc4174a8f80da 0x2a4e1f4865a9523) (w 0x1bb2373c9290dcd 0x1aa438b46ed8d52 0x24a634488a28e2f 0x222a54ac89b0b62))) (q (q (w 0x2a5e44186890b62 0x17dc1b1834d0ced 0x5940c34a998516 0x270607589c09537) (w 0x8b2354c6a90e15 0x3ac5194a3f947e 0x184c35382d29467 0x1bce379822c8d4f)) (q (w 0x2a7632d8a8908e1 0x1f1423886110cb5 0x1cec1e44a9f8e8e 0x29c619f8a708e77) (w 0x2a861a38335047d 0x11b4551c6110cbd 0x2a9635187490f8e 0x1dcc3d6c7af0f59)))) (q (q (q (w 0x1afa553c5270c06 0x1b92381c7030f92 0x9541714aa98f06 0x2ab607582d49557) (w 0x11ca557c5cb0aa1 0x1afa558c55306ee 0x2ad62398ab3932a 0x1a463498691000d)) (q (w 0x11c2349c1630335 0x8023a4c6a30e92 0x6cc19f8a711446 0x288e03083710602) (w 0x1ba2538c9450e01 0x7a454046e98f5e 0x1d6c4d88674956f 0x26c62278a308eb7))) (q (q (w 0xe445118ab7114d 0x288e1d088ed146a 0x1d2a55bca7d091d 0x5223a5c4c501d6) (w 0x1e7a55cc4711566 0x17d42f1832f135e 0xc542cf8273080e 0x196c4998675049a)) (q (w 0x1f143ec851f0cbe 0x1d5c35586a50eda 0x190c2798a310ea6 0x113c26285590722) (w 0x6a40d68aac8d4b 0xe443a586a48ea7 0x1a8c38782f68d4b 0x1c145158a330226))))))) (q (q (q (q (q (q (w 0x80443f827f04fa 0x3ac03081e90366 0x18fa351c2b90c86 0x18cc41786a30616) (w 0x13142b485670a2a 0x15a651a83a10d4a 0x18cc351c3010c7d 0x15a444b87058ace)) (q (w 0x28d41d08a230d4a 0x1a9608c814c8ad3 0x1b022b4c6810ad1 0x13cc4cd46c18f7e) (w 0x1d5e15c82f68e97 0x1e7e06f84bb08f9 0x123a4d7c38d0aa5 0x7a45414a238c32))) (q (q (w 0x15a43828895146a 0x2a0e0e082109467 0x1aae355870d05ed 0x15a62b48a331509) (w 0xc2c100823b12c5 0x116c03081b306e2 0x159c31983a70c7e 0xdc450b49638ad2)) (q (w 0x239c50bc0610366 0x2a160b181849467 0x15a4540839d1465 0xe440f48a3512c6) (w 0x28ce04a80be92c7 0x11ea51ac6130cbd 0x26242924a8187f2 0xe342414abb8922)))) (q (q (q (w 0x2afe279887e957b 0x285a560c16301b9 0xe7438289631142 0x190c33045698ad2) (w 0x18fc18685688cc3 0x2f22b3c5670c66 0x1f54371456980fa 0x612386c70d0e0b)) (q (w 0x16c432d496382ce 0x2b0e22d8498942f 0x1972562c30d0c7d 0x18c2563c5b9065a) (w 0x26143b44a1f943e 0x9fc05847698792 0x2b26047815c930b 0x29bc2474acb861e))) (q (q (w 0x2b36183863e94df 0x2b3e19b8343047d 0x2b4633a87d30bf9 0x14b2569c5dd051e) (w 0xfd42a84ad58a06 0x120a56cc55315af 0x2a242364adb86ee 0x2b76376820e9513)) (q (w 0x98256fc02f0789 0x185c2a14ae18b5e 0x1e14572c2d515c7 0x1f2c39287bf0e16) (w 0x11ac16a470b8fa2 0x196c2a185490c2e 0x7043e287010f02 0x280c2fe4ae78b62))))) (q (q (q (q (w 0x123c30a855c9407 0x2bae05380c095d3 0x19d2576c5d50ce9 0x1efc3ec49c39386) (w 0x15ec29a857295df 0x277c3c24af18c66 0x1252579c65d13bf 0x13f424a4af58a02)) (q (w 0x118c24d4af788c2 0x2bee307865a95f3 0x260e49a898308e1 0x123a4dcc9b90f15) (w 0x78c1704afd9326 0x17ba57fc2330586 0x17844e44417882e 0x161c31f4b018bbe))) (q (q (w 0x17f43df87aa9607 0x13dc4e44b058f1e 0xf942dc834f06a2 0x17f433b8675080a) (w 0x1efc3d387d90c02 0x158c3c5878f0faa 0x2c1e2ea864303de 0x17542d88b050abd)) (q (w 0xbc1724b058a62 0x17f2584c10302ba 0x17542ae4b0b9276 0x2c3e2ea85fc961b) (w 0x1e12588c60f0ab9 0x2bbc3c747858f7e 0x270e32189c295df 0x1e2a3c8c7af0f21)))) (q (q (q (w 0x21451247058e0a 0x2c4e2d8865c8f17 0x55a3c3c7af0f0d 0x18fa58ac15b005a) (w 0xc9a58bc6330af6 0xbc1744b1982ca 0x5940c24b1b805a 0x23642ea88d2963b)) (q (w 0x2c862ea855e963f 0x11fa591c0550ae5 0x25dc3014b25820e 0x18b417049778cb6) (w 0x1a7e34f8006964f 0x25da594c4fd092d 0x28406049778c86 0x2cb6298855e9657))) (q (q (w 0xb92597c3a50785 0x271c2fe4aab9556 0xd40c447c78f8e 0x11fc1c281e2938f) (w 0x4409a4b3185ca 0x1efc3c740118272 0x4e629a856c826b 0x11fa3c7c44f1305)) (q (w 0x295439447bf8062 0x4ea4c1c37f0792 0x95c0f1413b858a 0x107c4ac4a55806a) (w 0x24f601b893c92b3 0x29524c2c0591309 0x6d41644a558362 0x16b62d686548593)))))) (q (q (q (q (q (w 0x17aa2f8c5a90be1 0xdc41d545eb8b52 0x17b62d485ec8757 0x8021c7c36f071d) (w 0x6cc10142018366 0x17be2d485ee8407 0x173a2e6c5a70b99 0x169c2e845cf8b4e)) (q (w 0x78e0d881e28ba3 0x7920f0c1b103c1 0x6c40f341e58362 0x195631a863e83cf) (w 0x250a20bc5a9082d 0x167c2e1494381fe 0x17062cf85c08b87 0x7da2dfc59f0b7d))) (q (q (w 0xd9c1bf41f78356 0xe5e1b4839686ff 0xdf21ccc3690731 0x16842f1437d86ce) (w 0x14ce2d185328bc7 0x72a0e4c1a90391 0xbfc50541cb8352 0x281603d8a049417)) (q (w 0x2c0a503c2fd140d 0x169c5214b038c66 0x8f611e8afe9487 0x255a57fc5a11601) (w 0x1a7400349578352 0x1a5634a80068d3b 0x33a003c69b000d 0x1bbc11640cf8d6e)))) (q (q (q (w 0x8b6378822c8d37 0xc7a13ac6f904e9 0x1c6c18f46b78e32 0x1bbe39b83c8863f) (w 0xf22378c7390791 0x1cfc1e446f98e7a 0xf263a083c88e33 0x12aa38dc75f0955)) (q (w 0x1dec29944ab8ec2 0x1ce63bf85328e6f 0x186a299c77d0a65 0x1eec30d473d8f6e) (w 0x186e3dc861a8e7f 0x1c6a067c7d5019d 0x1f2435b471b8faa 0x1cf63e4873c8d6f))) (q (q (w 0x9d2359c7af0d65 0x1ddc36242758f5e 0x12ae3bb84aa8d8b 0xc7a35ac7250d69) (w 0x1f0434d431f8e4a 0x1bbe3e086ee8d37 0x8b234ac7c30d29 0x1f0c378422d8f86)) (q (w 0x1b663de86d88de3 0x1cc2392c7bd0e51 0x1ef439b47298f7a 0x1e3d180068e63) (w 0x1b2a37cc7a30df1 0x1dac36946cb8ed6 0x1cae3b5872a8da7 0x1d12399c76b0e65))))) (q (q (q (q (w 0x1dac34e47378ed6 0x1c663b587188d3b 0x1b82366c7230d99 0x1c8c39046e18e46) (w 0x1b5639186d48e43 0x6a37fc7230dfd 0xf4c00d4723917e 0xdce1b9801a87a7)) (q (w 0x6a1b7c36f0035 0x22f400d47419092 0xd961b2801a8e8b 0x6a1b8c3710035) (w 0xf3400d437586ea 0xf661ec801a879b 0x6a3afc87b0035 0x22ac00d4761916e))) (q (q (w 0x1dde465801a8ed7 0x6a3bdc8c30035 0x22ec00d477d915e 0x1e8e405801a8eff) (w 0x6a3d7c8b30035 0x1fac00d47b79126 0x6600c83dc8037 0xf723dcc84d07b9)) (q (w 0x541ee400f801e 0xf7643487b8802b 0x1d02391c8690e45 0x219c3a241a7834e) (w 0xd9642583648e83 0x1ce21bac1b706e9 0x6bc2994739835e 0x1cc60d787308a67)))) (q (q (q (w 0x1d823a2c8410ebd 0x21443b5475f90ba 0x1dae43a87768ec3 0x1df23bbc86d0ef5) (w 0x21843bf477b90aa 0x1dfe40187a28efb 0x1eda3d1c8590f5d 0x1f9400d47af908a)) (q (w 0x18262c986088037 0x15523dbc1c115c9 0x276416847b98b5e 0xe1c1b947bb8382) (w 0x136c23e848308be 0x2aac01781e28f7b 0x1e0c3dd47c185ca 0x6446347bb93c6))) (q (q (w 0x1f0e48c800f002a 0x1aa43c28ae305a1 0x16c432e87d10f96 0x1c5c17a47c98382) (w 0xddc23f47d58fbe 0x91c1f489c88fcb 0x1fae2a185450b3e 0x202e45185d51139)) (q (w 0x180a424c95f1269 0x1e1c2a1484b948e 0x183c42ac707109b 0x16c40e087c905a2) (w 0xbd23e4c7c90c26 0x44c24d4867856e 0x21ee01c82e090d3 0xdf211ec23d0586)))))))) (q (q (q (q (q (q (q (w 0x29540c448938e4e 0x2bec2a148ab85d2 0x28f2457c783129a 0x11d2459c45308a2) (w 0x22ee0a788b79566 0x185417481b90a89 0x22f623a846d01be 0x22f245fc2590b99)) (q (w 0x1a6245ec9950f06 0x8f417146998d4e 0xa7411f423d8586 0x45434b46a78552) (w 0x232e1a683629187 0x3041418095047d 0x2766102823d0186 0x14c42ea81ef0abd))) (q (q (w 0x27ee27789fa948f 0x2b8e212842b0791 0x146c57186490e35 0x19bc39e471b8a3a) (w 0x1c6c30186010a76 0x1bd434e80c90196 0xadc17a834f0dee 0x70c0f681eb05ce)) (q (w 0x85410981b9037a 0x32606f8145027e 0x32e10982f10295 0x129425382c1019d) (w 0x50c28f83c90d3a 0x1bdc37a806b00d2 0x33e1a780cb0ce6 0x33617a80cd02c1)))) (q (q (q (w 0x19b2253c6490ce9 0x25c17385cd0c52 0x14ee0c48a55012a 0x126a337c5b30bf5) (w 0x17e433e471b8c4e 0x82c17c4ae58a36 0x13bc2534afb8296 0x1bda253c5f915c6)) (q (w 0x17e457186770c96 0x7bc59645f993f6 0x2cce1618b189603 0x2cd60a682f10425) (w 0x149259bc2bf147d 0x11c259cc6010ce6 0x10942158b3b9166 0x176c0674b3d8a3a))) (q (q (w 0x180c30085b50b66 0x1a40a28b3c819f 0x6a41074b3f80d6 0x38c51f4b418356) (w 0x32c0de81c303da 0x11c25a1c2150426 0x1bdc45983c9097a 0x18042da85b30bb6)) (q (w 0x1a40358b3f0c06 0x193c1934b45828a 0x1f0c11f8163058a 0x28405480a7118e) (w 0x3040498097012a 0x2d1e48c88710186 0x1dbc5a38423019d 0x5145a28747132a))))) (q (q (q (q (w 0xd441a68b4300ca 0x231448b886f069e 0x33e0d087fd1076 0x180c229853f08e5) (w 0x7b43798b3d0d2e 0x85410981bd0386 0x26544a380c9168a 0xd4406786bf0d7a)) (q (w 0x231448b886f069e 0x141c2308a568193 0x11043e140cf8c9e 0x1945a38a578872) (w 0x2d1636387b2967b 0xd3c1a880c91686 0x326462891710de 0x2d26231812f01b9))) (q (q (w 0x2d2e07b8163058a 0x2045a6c075118d 0xf225a3c423168e 0x19cc37b851f097a) (w 0x18042da85b30bb6 0x1eac5a58b470c06 0x3243758a450eea 0x20ec3fe80cf167a)) (q (w 0x21bc48b88c5120a 0x6841a68351069e 0x1a9c3fe40c986c2 0xd8c375c8711232) (w 0x8140d080c9047a 0x1b1c59a40c9869a 0x8f43534b358dda 0x2d2c5a34b4f86c2)))) (q (q (q (w 0x2d4641d834d168f 0x2ce63bc87b31671 0x2cd459ec0cf1679 0x20ec1a68b511672) (w 0xd8411e86ea96a3 0x2d4610280b316a2 0x1b42188b351671 0x2cd45a887fc966b)) (q (w 0x12aa064c8db0192 0x2d0c571831b063a 0x7b40f588b30d3e 0x32c10980e901c6) (w 0x146c212842b167e 0x4fc17a40cb8a3a 0x19e449b861308e2 0xb9a18dc51d0a36))) (q (q (w 0xc7606f813f10ce 0x146e0e185b31479 0x170e38c879b0b85 0x26044ec892f1699) (w 0x2d3c2118b4706b2 0x2d2c10288711232 0x12f4228847090cf 0xccc325831f02c2)) (q (w 0x1c38f86f50d92 0x52c08a82ef0d3a 0x70c0f681eb063a 0x85410981b9037a) (w 0x1b1c38b86570596 0x7ac1208a3e800f 0xbe44c082bf0582 0x1a40a18b3d05ea)))))) (q (q (q (q (q (w 0x245c437887100d6 0x146a0b0c8c51232 0x180c30081150bb6 0x25ac3d6814b13f6) (w 0x7b43a3874d063a 0x85410980070372 0x21bc38b86c702c2 0x1ff441d88c5122e)) (q (w 0x22cc23640078342 0x84c0e1853f03da 0x51459d4161842a 0x14640b0806b00d2) (w 0xf2437b864b0cf2 0x16d42d985db0bba 0x1f7c301860113f6 0x219c00387510f66))) (q (q (w 0x20ec462891710de 0x6843fe8919169e 0x1e482820510e2 0x192c15f80cd0d6d) (w 0x1b3439086f70666 0x16cc2ed85dd0792 0xc6c30186010b6a 0x251c4b587ab13f6)) (q (w 0x1b943718a45132a 0x245c4628905000e 0x1e32b82cb10de 0x3a407181190d3d) (w 0x522066c14f029a 0x1a7a0b0c11501c6 0x334177c06b00d2 0x13d41e440cd82c2)))) (q (q (q (w 0x2b8c29385250986 0x148218fc0cd063b 0x13bc4fd83339316 0x176c1e4451b897a) (w 0x1eb430186010b66 0x33418f8ae30ee6 0xafc08a82f48d6f 0x7b40f586f70d3e)) (q (w 0x85410981c3037a 0x45416082f48d93 0x1b3417786c88d9b 0x1dc418e86e905df) (w 0x1af436186c1128e 0x2314482851b0d6e 0x236c003886f122e 0x1482003c8eb0192))) (q (q (w 0xc74064c4bd09de 0x146e086847c863b 0x1b2622d86b789ca 0x1dc637787630999) (w 0xef2433c1ef0ac1 0x13844d949d9873e 0x142428387c2947b 0x1c36488ea948b)) (q (w 0x1b262988b0c800f 0xbca003c349000d 0x130c4e44b0d8c26 0x19e428f85db0c96) (w 0xbda59ac9fb0cfa 0x7b459b4b3983da 0x2bec17c82f501d2 0x2040614afb8d9a))))) (q (q (q (q (w 0x1d45954b378126 0x2cee21c80c29657 0x2cf60498081001e 0x42459e84e70a75) (w 0x2d0e04a80ba967f 0xdec4594b478142 0x464238847506f2 0x2d462158526969b)) (q (w 0x6a40d7854310b5 0x230e08c88c296a7 0x129c2fc834f0ded 0x28452b80c0894f) (w 0x246459f88c700ea 0x81441d80cf1696 0xa543fe828b0be6 0x4c44db45f98682))) (q (q (w 0xe1c07d88c7136f 0x295e22d847b08fa 0x23aa59fc96b0d79 0x2d32003c0070bf2) (w 0x2bec28c84f5027e 0x2b94149828f166a 0x2b962d885408bf3 0xd9c1b688b51192)) (q (w 0x2cd6262852695f7 0x167c2d2865d1235 0x2d563218b12969b 0x1a6c5abc71d065d) (w 0x13144574b598632 0x216c4398b5b8b62 0x131432d4b5d8352 0x2d7e2cf85a51236)))) (q (q (q (w 0xc6a5b0c13f08e1 0xc72065cb410196 0x1dd4363831b819a 0x196c2d28b58863b) (w 0x116c28d4b418cca 0x196a5b1c4bb16b3 0x4c44f44b658b4a 0x2d9e284849693d3)) (q (w 0x17e25b4c62f08f9 0x245c28f85fb0ce6 0x1f443638717118a 0x1f2c4d487c512d6) (w 0x1f3c3ba87cd0f5a 0xa4c147886f1682 0x248c48284c50b62 0x231a2fcc2cb000e))) (q (q (w 0x17e25b5cb371656 0x1ff41458b6b0846 0x23ac41d8b4b052a 0x2db65a58b6a8bf3) (w 0xa2c29384231076 0x248c26282950ffa 0x1dbc4a68b4096df 0xb2c26285f916de)) (q (w 0x24142d888eb10de 0xa4c14780071246 0x110426a87c28bf3 0x2d2c5b58a570872) (w 0x1ff4145851f09d6 0x20ec2fc88db052a 0x2d043e7877511d6 0x16c4149828f10de))))))) (q (q (q (q (q (q (w 0xb2c0038923120a 0x2dbe2118b6a94af 0x2dbc5ac84bb14ad 0xa2c475883b1696) (w 0x17e446d82950ffa 0x295e2d88a6a8bf3 0x14c407d87e50a81 0xe841d1890f118e)) (q (w 0x180a3f2c45b12ea 0x25ac4d487ad0196 0x1f3c38b86c70dda 0x1f443e287cb0f9a) (w 0x16c4462891714ae 0x2d6c35f80cc8197 0x245c3228ae310de 0x6f41974a6b918a))) (q (q (w 0x199418c82cb14d6 0x196c3228ae30e42 0x16c40658aa7122e 0xc6a197c923118a) (w 0x1dd4462891710de 0xcbc3e887cf0d8e 0x231a065c9230196 0x20ec18dc12f0262)) (q (w 0x243c31b832f8936 0x1eb43f285fd0baa 0x295c3e587cd0f0a 0x32c46d845b12ea) (w 0x248c48285b111d6 0x236a065c5f9000e 0x17e625d84c516b2 0x1c47589230196)))) (q (q (q (w 0x99c1348676800f 0xdac1b3846c8197 0x1bbc3cb85c08e43 0x2c3406547e58b3e) (w 0x1bea065c26704ca 0x1d0a14cc2990d36 0x244c46084330dde 0x1d0e1a782f28df7)) (q (w 0x29ae31b83a10929 0x1d0a2e0c2470b81 0x1a7c3964743857e 0x2a9e1b3802706fa) (w 0x2c36133826505f1 0x10ca5b2c59f16c9 0x12c2b044338e6e 0x9a41328b2c8e6f))) (q (q (w 0x1ac074814e84cb 0x11d41bc88b284d3 0x1cda390c72108e2 0xf841be47378092) (w 0x2dc6298854096df 0x1a5c3b280e30999 0x19d25b9c73b0df2 0x19e22d2c5a50b42)) (q (w 0x11ac5534b758c96 0x2de619f82e896ef 0x15b25bdc3eb0a81 0x116c2404b7d8742) (w 0x1494203867496ff 0xf41b74b8189ea 0x1a9603486a49707 0x1d7a012c0250421))))) (q (q (q (q (w 0x2e160078019002a 0x2e1e0e1806b0429 0x5225c4c45b1341 0x4342404b8b8d8a) (w 0x6c45c14b8d88b6 0x2e3e18a82f49707 0x19da5c8c4f50cf1 0x5dc05f4b938c96)) (q (w 0x2a421d80be82ef 0x2e5600c83708877 0x2e5e38c879b0b7d 0x1dea5ccc7a50bc5) (w 0x239c00c800f002a 0x3ec5558b309737 0x19e2555c975058a 0x192c33d4b318fbe))) (q (q (w 0x139c26b87c28cf7 0x2e7e328866c973b 0x125a5b6c44916d9 0x198a5d0c31b148a) (w 0x90c12285430c1e 0x198e4a68783048e 0x2aa62a28aa90421 0x1bda5d1c53103de)) (q (w 0xbbc2de834f06a2 0x25344a386e90cb6 0x190c35f86bd0d86 0x1c16382821085df) (w 0xf8432d89df0a81 0x1ff41598b6c974b 0x2ea648f806d174f 0x236a5b6cb6d123d)))) (q (q (q (w 0x16ec56183c9019a 0x25340a6865b0226 0x21bc3bc876f0d8e 0x22ea5d5c8c5122e) (w 0x1a5c46d837b01d2 0x44c08a81191586 0xbd245dc8c510de 0x2c3437a834f057e)) (q (w 0x1af417789470cc6 0x1c6445d814d0d7e 0x245c437873b0792 0xacc5b648bb918a) (w 0x149c45d842d0ffa 0x17e4321891f1756 0x2db62dd8ba49177 0xe5c0e187050ac1))) (q (q (w 0x14c408a81190d3e 0xd3c37a470583de 0x251c3318b0d05f2 0x53435f86bd05de) (w 0xf2438c87290e0a 0x253a177c1ef0e76 0x14c417785bb16da 0x17e445d8637121e)) (q (w 0x231448b886f0c86 0x1a0c491466391d6 0x13d427586630e0b 0x2ea441d891f09de) (w 0x1c47589051076 0x2c0420585608cc7 0x29aa45dc1ef0a62 0xd4437a494f88b6)))))) (q (q (q (q (q (w 0x19e434e85bd069e 0x25344b581610cb6 0x1de43b7876d0d8e 0x248c32185f90a42) (w 0x231448b886f0d06 0x2c362e9867482c3 0x22ec2b08735072d 0x1db436389f7019a)) (q (w 0x3360f785310ef2 0x1a0c29085f91245 0x1a941348160974b 0x5865d287790d8e) (w 0x3345d4c6c70d49 0x58446d40cd8ef2 0x2eae1d083c282c3 0x1ccc37a4bad8b06))) (q (q (w 0x16f42f08397069e 0x2c0445d85610cf2 0x25344fb896b0cb6 0x1dbc3b686430bf2) (w 0x21bc3418ba51246 0x7bc29888eb122e 0x116c4ba832e8bf3 0x1f0a197c3a10c6e)) (q (w 0x20ea5d7c437087e 0xcbc0b04bb1948a 0x17e45d4877882c3 0x58448788eb174a) (w 0x1c48f8663120a 0x11245b5416191d6 0x6845d3883a865f 0x1c475891f02c2)))) (q (q (q (w 0x586192823c800f 0x29ea199c3331265 0x43423f45f98c86 0x2e9638b87948cc7) (w 0x2e9e27a84ef0e31 0x2ea627a84ef0e75 0x2ece2f2839d0ae9 0x21a24dfc9bf0dc5)) (q (w 0x13142904bb58722 0x2ee62168526976f 0xaae155829f047d 0x2eee0da81b105c1) (w 0x53c5dec92b0a49 0x127c3158572977f 0x2eee19f8bba9783 0x2e561cd83a31729))) (q (q (w 0x2f0e1738a550301 0x245400c80150eed 0x2f1e07d8370978b 0x196a4bac45b12e9) (w 0x142424a4bc98c8a 0xe3c1e04bcb8736 0xf741b74bcd93c2 0x4bc086847f0702)) (q (w 0x25d424a849b0a0e 0xf725e7c45b1796 0x275c1c0837109aa 0x25d45e7810d08fe) (w 0x18d45a5845b1796 0x18d422d8bcf93d2 0x15b4140820097a3 0x265c23a4bd38ae6))))) (q (q (q (q (w 0xf0c01883ba97ab 0x2f661c783ba97af 0x11fa5edc775063d 0x265c2384bdd81f6) (w 0x21ec1714bdf8a42 0xebc5ee837090f7 0xebe4ba845b0746 0x17c1d780170265)) (q (w 0xebe22d8ac3092a 0x234c46e81ef1609 0x291c4dc865a97c3 0x26e62d884c50c86) (w 0x17f25f1c9e90eed 0x150c5968be5840e 0x1e0c09a8be78f5a 0x2fa63eb87d90fb6))) (q (q (w 0x19d25f5c46306e5 0x2f8a4c5c5211316 0x81443688391556 0x20f24bac97508b6) (w 0x291c3c887db134a 0x13ac41a88330baa 0x25d45e7813d075e 0x161c340868908b6)) (q (w 0xebe31a83010c7e 0x2db4177806d0df5 0x148429380c909ea 0x14c42628643019a) (w 0x21ac46c890d1242 0x33648188c11226 0x1f443e786c717b5 0x16c44a9865b09de)))) (q (q (q (w 0x242442f84c50c86 0xbbe48888d31172 0xa4c253c4a70bf5 0x23745f085b1051e) (w 0x1bee42788d51152 0x32457d8b5f063d 0x1e9c3ed86fb16ba 0x1b1c3c1894d0eea)) (q (w 0x1e343c989f70f22 0xbbc2ea8a470f2a 0x1e5418e879285df 0xca44a68a20863b) (w 0x1d7c17b887b0e1e 0x125c31784630226 0x262c27589b7092a 0x157c2b186170722))) (q (q (w 0x190c2ea81ef063a 0x241c47e8833098a 0x23fc42d88b511a2 0x161c1d780cd05de) (w 0xc0431f86890d02 0x19da066c0070c6a 0x2d3c1b1834d17d2 0x175429886430b62)) (q (w 0x20d441e87e1067e 0x81441988371072 0x6541b142ef9776 0x1c8c24a849b0d4e) (w 0x1a9c59b419586e2 0x59c27483d10882 0x42404981890302 0x27a40ca431d867e))))))))) (q (q (q (q (q (q (q (q (w 0x78c12780ba832b 0xb84050807514aa 0xc740ca862f06e6 0x65619f823d1696) (w 0x1fb43fa89b90ffd 0x81428a81950ff6 0x1fca18ecbbb0342 0xbbc5e8831d032a)) (q (w 0x2eec34486810b0e 0x3340d083010c7e 0x1c10285150c6a 0x65605080ba819b) (w 0xbbe52a82c505cd 0x11f218ec689000d 0x233431f810d0c42 0x18fa18fc4bb098a))) (q (q (w 0x291c47183af8c66 0xc7c32d87c513ee 0x129a18fc6430b62 0xa3c14987a70fb6) (w 0x291c58289f70f22 0x129e2d881ef0baa 0x1c1808587063d 0xc7447484a711c6)) (q (w 0x214c45688e511c2 0x10442f7431d819a 0x129e34088ec863f 0x1e00380cd063a) (w 0x1e6a066c04d072d 0xc762df837f0e56 0x230c37dc1f505ed 0x1c8e37a86f30d3a)))) (q (q (q (w 0x20de20384030ab9 0x21ee04681e90449 0x25d61bd80e908e9 0x25e24dcc0d902d9) (w 0x2c2510c5d50c86 0x2aae0cd81990506 0x2b425a7c73d0fad 0x2f2568c5d50c86)) (q (w 0x190c5014b5d82f6 0x40c0ae4a038b62 0x4a43a24b5f810a 0x1eb42fd4bcf824a) (w 0x2c8e0298b2297a3 0x1232018c0310e89 0x2f6e290876d128a 0x1f607e807d02b9))) (q (q (w 0x1d125f0c0a7032d 0x1e41b94be380aa 0x2fb62c8863e97d3 0x1c45f7c12902b5) (w 0x55c028815c97e3 0x1a44393837e97e7 0x2fde2e5866c97eb 0x15ba5fccabf0a3d)) (q (w 0x15422b3c56d0ace 0x14d42a74bfb8a6a 0x116c24d4bfd8af6 0x300607b874497ff) (w 0x159a531ca630a41 0x300e319857b0a6a 0x11c2602c11d0919 0x176c33a4c0781d6))))) (q (q (q (q (w 0x12444c9855c9813 0x2b962988ae49817 0xeea4c9c9930ac1 0x1f4c2fd4c0d8742) (w 0x303e2ea8aed0fa7 0xd8a608c45b08f5 0xe1423d4c138d4e 0x25144fb8ae8982b)) (q (w 0x305e577867695d3 0x150a60cc945091d 0x4246004c1b8a62 0x13b422a8bda9803) (w 0x12a42384c1d897e 0x47424744a98946 0x308615c82d2983f 0x2e2e1698b8b0e11))) (q (q (w 0x308e23d803b08f9 0x309638987910ac1 0x11b245bc8b70291 0x20c5124c27932a) (w 0xb8c1628b829853 0x174c6014b8385d2 0x42c1c384829857 0xd960858364985b)) (q (w 0x30be28084350a59 0x552618c63716f9 0x18dc24d4c33810a 0x30de1c2847e986b) (w 0x55a61cc25903c1 0x18dc4d04c3b8612 0xdb41b488669343 0x2f665eb8bd8987b)))) (q (q (q (w 0x22e261fc30f139d 0x2b743c44c418b0e 0x624015815495bb 0x1aa43c44c4381fa) (w 0x311e31a8498988b 0x31263da870105a5 0x55a625c30105c5 0x161c4f04c4d861a)) (q (w 0xae439e4c4f8742 0xdac15c861a98a3 0x30f230dc64306da 0x30f643c8afb13f2) (w 0x314e24a805f0931 0x230262ac07902b5 0x31042cb859d187a 0x116c6294c3d8b22))) (q (q (w 0x27c430d4c418c6a 0xd9c1b580eb08e6 0x7fc20d85ee8c37 0x5262bc5730ada) (w 0x126c24b840f08c2 0x17431a83c313c2 0x4c424f49e180a6 0x316e2e2855098b3)) (q (w 0x17ea4f0c9e10ae5 0x53249dc5411276 0x1a044644c5d823a 0x13cc576864318bf) (w 0x28f622d8a3c98c3 0xd8a631c1a1150d 0x10dc1e24c659302 0x31a61d283c098cf)))))) (q (q (q (q (q (w 0x26da635c0ad033d 0x10f42964c6d8a06 0x31c61c2848298df 0x173a639c45f08f9) (w 0x117c61b4c7584be 0x31e6282852c98ef 0x31ee31b83a10ae9 0x231263ec25d0b9d)) (q (w 0x134425c4c7f8d16 0x320e2c4863e9903 0x22e42e98c0315f5 0x1e0c3ee8c610cea) (w 0xda4245875514da 0x31fc45884f306d6 0x318634088c90c86 0x22b263fc7ad0bfd))) (q (q (w 0xd92642cc610caa 0x27a457d8c3701f2 0x22a43c0845b1052 0x190c15c861b0f6a) (w 0xc3418088091122 0x195c31a836d06d6 0x30f46428c61115a 0x118c4d043658cae)) (q (w 0x18d44f08bd28c37 0x317a404c5870742 0x263433e436586ca 0x278629a88089053) (w 0x23023e0c08f0f81 0x275a1b2c3650d12 0x25c0614afb8202 0x52a62fc443187b)))) (q (q (q (w 0x139423d4ab39566 0xd961b288c498c3 0xef2642c3850775 0x4b424b8079081e) (w 0x32261d2856c990f 0x1262645c3851821 0x30e42a74c8d88c2 0x29d261cc62b0aa6)) (q (w 0x3d463b4a7581be 0x32461e7850e991f 0x562649c08f02b5 0x95c0f047c18f82) (w 0x325e0b48326992b 0xbda64cc0810779 0x643b04c9b92c2 0x327646b8015001e))) (q (q (w 0x125c24c83a917d5 0x3f43b04beb8c6e 0x9ec2f74c9f81e2 0x75416182e09943) (w 0x1aee14d86ba9947 0x11e601d8479071d 0x27225c4c6371711 0x254a652c34f06a2)) (q (w 0x782653c4c50c86 0x190c4c54ca9807a 0xcf45cf4cab898a 0x3b434f4b9f847e) (w 0x13145524cad81ca 0x5400c877e954b 0x52657c819001e 0xbd2658c435087a))))) (q (q (q (q (w 0x25144a3811d12c2 0x32d6190823e9967 0x2f1648a800f1789 0xb7606a82dd0591) (w 0x32de27184d51789 0x54a65cc32d0cbd 0x13644d94cbb8116 0x48459c81c8997b)) (q (w 0x1bd4379869d0db2 0xb441258664997f 0x19964a689e3065a 0x2822660c4030731) (w 0x3c40d34a0989e6 0x69a661c157162a 0x2fc4661812500fa 0x1ba414a820c80fb))) (q (q (w 0xbdc0418713107e 0x1f409287e3034e 0x44c03280511042 0x6b40d5815702ba) (w 0xc34344886b0352 0x2bf42b0407d81be 0x2bf62d885428fc7 0x196a5f8c59710d5)) (q (w 0x216c2d88b5313be 0x26b64d6848c9987 0x53a662c54510b5 0x17545f84cc780da) (w 0x2fc60d781ab0abe 0x3c00a8019034d 0x332608e82f6834f 0x1232665c71705ed)))) (q (q (q (w 0x33362798a7d94fa 0x217a667c1db155d 0x30da668c58717e2 0x18ac5164cd388b6) (w 0x2df629a8b7c99ab 0x19da66bc68110dd 0x37c5464cd98e22 0x33762758aec99b7)) (q (w 0x330c2628b63109d 0x18fc344886b0b22 0x18d466b88730c86 0x1a2c42b4b638602) (w 0x113c39e4b6396c6 0x2fc266fc1af035a 0x16c42a1878113ee 0x164442f886b10b6))) (q (q (w 0x6bc0d485870b2e 0x2bb25f8ccd710e6 0x217c670c64309e6 0x6ac6644ce38c66) (w 0x30ac42f4cc9835a 0x2c82672c67515da 0x217a590c1af0356 0x4d41808b21075e)) (q (w 0x19d21d7cbf10fb2 0x1a8a673c64309e6 0x2d8c42983af19c6 0x215c66b887317e2) (w 0x1a2443543af8d16 0x25a21d7c3af16c7 0xebc4374bf1898a 0x335e089849e875f))))))) (q (q (q (q (q (q (w 0x290a66fc64319bd 0x290e2a8855307ea 0x338e42d85b116a5 0x328e17e83351945) (w 0x21aa674c5d30bf5 0x166442d8b530b62 0x13540d345998b26 0x339a0d3c86509c6)) (q (w 0xe1424048658ba6 0x30dc1bb8cc499d7 0x37c0d781a908fe 0x6b439e844d05aa) (w 0xebc42181af0352 0x190c3c189e3109e 0x33143878cc8998b 0x2004186886e9993))) (q (q (w 0xfc42a74cc99992 0x2c86590885e99db 0x334431f4cef8c66 0x3324662878d19de) (w 0x160431f4cc590de 0x33145b145818c66 0x33946614cc590de 0x13143eb864309e6)) (q (w 0x337c3458857198a 0x2d8e4378b63198a 0x330e1fe825f0b99 0xd8a662c08f02a5) (w 0x130c5a84cc98516 0x3346279851e96a3 0x1d4c16a807d1001 0xebc42181a9035a)))) (q (q (q (w 0x2d8c340887280fb 0x2b6e06f8ada8ea7 0x21ba5b1c6a90f29 0xf8c26647538ea6) (w 0x100c3088a30899b 0x27942384b819702 0x33be1c883c099bf 0x33c61bb80df08fd)) (q (w 0x37c23e8bcb034d 0x6a40d682d51042 0x1d4c429845b0c6a 0x2c820d3c3af1086) (w 0x16441c283c10742 0x194340887319c6 0x21ac0d481ab0422 0x27dc3a988530d12))) (q (q (w 0x1c1c3c386e90e02 0xc2c32a41a7834e 0x69c41f875310a6 0x21cc1bb8c60835b) (w 0x1e343c185990a8a 0x216c42f85d50abe 0x20fc0d685930b12 0x6bc0d481ab034e)) (q (w 0x214c22d868910d6 0x131434c41a78ea6 0x162618589ce835b 0x1d4c42985998c6a) (w 0xdfc3928ba89043 0x2004075847519ca 0x16dc42d863f061a 0x190c262865b0b62))))) (q (q (q (q (w 0x1a04345887310ae 0x18d44318847000a 0x1a24435875310a6 0xebc42181a7109e) (w 0x1c244f8870112d6 0x157a002c6a90fa2 0x161c5a9885f0bee 0x6a40d5820f0b22)) (q (w 0x27dc344886b035e 0x1c1c3c386e90e02 0x160028821107e 0x140d3807d109d) (w 0xc24041815c800b 0x69e093861a80fb 0x21ba0d4caef15d9 0xdb42994005800a))) (q (q (w 0x6be1b687308357 0x31d21b6c36d0e71 0xfcc23c43af87fa 0x11e622d8c4687e7) (w 0x170a299c6330acd 0xf8c5b645678b3e 0x14341ea85108b87 0x15c430f85748a1b)) (q (w 0xf0401d8bcc8a23 0x223404687fc8ae3 0x223403d88c68aeb 0x1cc60688af88c37) (w 0x1ce625e84c30791 0x6223a9c53114c1 0x1cdc51f48019986 0xb441338315018e)))) (q (q (q (w 0x297c17b820f05aa 0xae438b86ed0d52 0xb42133c00503de 0x1aa4133820f048a) (w 0x99e0f782b90dda 0x99413989bf041d 0x1a72410cb0103de 0xbdc0138737018e)) (q (w 0x1e0c4a382d50a8a 0xae437286e313c6 0x7bc0e0853106ca 0x269c1334737800a) (w 0x99e1b282b90d52 0xdf432284530e7d 0xfa42fb85c10d3a 0x15142a187eb0046))) (q (q (w 0x83c02382670f12 0x1cac3cb87370422 0x22ec1b286f50d36 0x208429881ef0ac2) (w 0x2c042d081c10572 0x116439f4737800a 0x22cc39f44598c9a 0x1f94392864706fa)) (q (w 0x1f9600283e90e76 0x1cfc34884511125 0x1cdc3f2864d08b2 0x150c1f485f7048e) (w 0xd9413387890a8a 0x83c58085a11176 0x7bc2b08211008e 0x1ed2133c0050a62)))))) (q (q (q (q (q (w 0x71c16a445986da 0x7c403482108ac3 0x17de0028bf483e3 0x326a326c11d0f1d) (w 0x123a39fc947128a 0x15123f2c457022e 0x24d23f5c2d5188a 0xbca410c14912ba)) (q (w 0x157a41fc315062e 0x24045c2484394ba 0x213e08b848c908f 0x2f1a429cba505ed) (w 0x13042364857821e 0x1434f85f70792 0x47c16082f690b7 0x1324549846c90bf))) (q (q (w 0x3ba431c94d132a 0x3be00286910d72 0x55a181c3031989 0x23aa35cc12701e6) (w 0x23c505486b89e6 0x3c00c801a90df 0x24d23fcc7f9002a 0x21ce262851f1312)) (q (w 0x1eda45dc6111811 0x91c2b3495d8f06 0x2bb22b3c5fb0c02 0x96c65a4989931a) (w 0x6640c181850506 0x15424b425b8336 0x16d44e4428380a2 0x142a2854307d2)))) (q (q (q (w 0x18dc1d08af6931b 0x26fe1c38c98934f 0x28fe32484f70ce9 0x272252ec7350731) (w 0x298600284f709f2 0x2bde29283e30a41 0x2bfa57cc005160d 0x143484aff800a)) (q (w 0x1a5600286948d23 0x1a7a459c0051165 0x1434b469f800a 0x1a76002869c8d2f) (w 0x1bda37ac0050de9 0x1437946f7800a 0x1a6e002869a8de7 0x1c82116c0050459))) (q (q (w 0x145a04721800a 0x272600289c8960f 0x2dda14cc0050531 0x145b94b21800a) (w 0x2a9e0028aa69683 0x1c8a461c0051185 0x146524723800a 0x2db60028cac96a7)) (q (w 0x2432002c005197d 0x231a5b9c5db0bbe 0x7da5bbc0f101fa 0x1d925c2c69d0dbe) (w 0x2df2266c4cd0df2 0x1a7437a46f98afa 0x23840e0887e8ecb 0x1674047822696fb))))) (q (q (q (q (w 0x2fd62f8860c978f 0x93e12c824f0c19 0x56a356c6910d59 0x13e433e40898112) (w 0x311e08e88209813 0x6400780150f45 0xb3c0774c6191ea 0x14e4063804b0e7a)) (q (w 0x196c2458935004e 0x28dc238846d0cbe 0x1f5c3ec8995129a 0x113c1b2864319ce) (w 0x1a7c1e442cf89e6 0xbdc30b855e8a73 0x326638b8c7593ee 0x17841a88cd914bd))) (q (q (w 0x70416a4ca583e6 0x894017821e995b 0x97c12e8188996b 0x1bbc3b184ca84bb) (w 0x3be06380ee8ec7 0x32fe1c381050905 0xe1c241802d0779 0x1894316832699b3)) (q (w 0xae408e82f4864f 0x2c92672c71719c7 0x2fcc1718b830c5e 0x16a46444b25820e) (w 0x1ca41cc4b838b56 0xea462c4c898e76 0x33d6078815699e7 0x33de0ad80d102b9)))) (q (q (q (w 0x256a67cc1ef14bd 0xe142a7495b8c86 0x153a67dc5ab0b4e 0x1a2448c4cfd8b1a) (w 0x15442c8891899ff 0x16ac2d3820f0372 0x7bc4444d019112 0x3416363814a9a07)) (q (w 0x24041458d031a01 0x340e31a8bec9a03 0x31842ea8ce71736 0x2464340868b123a) (w 0xf4468086e312d6 0x33fc48a83db07ae 0x272267fc3611202 0x1a843d84d018b72))) (q (q (w 0x1ec60f782128d43 0xb441a7824d0e6d 0x251c4f182b919f2 0x1e0c2a186e313ee) (w 0x341e29881c10dca 0x247256ecadd0a85 0x1a243408915160a 0x33fc444828b03de)) (q (w 0x188c4a14cff9232 0x16c42798ad09a13 0x1a24345891518c2 0x342e1ed83d707a2) (w 0x7040f78d07041d 0x33fc18589189a1b 0x247434089189a1f 0x13cc32a8b9a9a23)))))))) (q (q (q (q (q (q (q (w 0x3184218859d1386 0xf6c1eb83d10d16 0x344448a89190baa 0xab415787f91a1e) (w 0xf5c1e8828b19fe 0x1a2c47a43d187b6 0x16a42c3853307af 0xf4448583db8b56)) (q (w 0x1fe608e873e87a3 0x84a67fc11d0921 0x1a7c52e4d0f80da 0x34462d885fc94bb) (w 0x24625c1cb830401 0x32a42a743d187a2 0x169c11a8ca98aa2 0x6bc39e42358b56))) (q (q (w 0x345608f848c9a27 0x55a68bc12502ad 0x2e0c2b74d1981ea 0xec06983709707) (w 0x3f4078837081a7 0x9342a14d1b82aa 0xcc0c24d1d8492 0x15843914d1f830e)) (q (w 0x48e34a81229a43 0x1bca037c6ad00dd 0x130432d46ad8db2 0x7bc17946458c8a) (w 0x348e31182e085e7 0x2e0a692c5d91391 0x27e439b4b838c66 0x2e0a4fcc1c11836)))) (q (q (q (w 0x8ee2d5823b0b52 0x1f24196832b13f1 0x8d448089f98b62 0x222411d890b046b) (w 0x8ee180830b1142 0x8d644482351141 0x299a5c1cd091589 0x1f5c4808a67932a)) (q (w 0x169c2278ce7059e 0x16a4299890b0baa 0x131434489150b56 0x1a0448e868b11ea) (w 0x40456582348b4f 0x239c2d388d71706 0x242c340891d0caa 0x16a434588f50a66))) (q (q (w 0x206434489150b56 0x6e42d88c1a846b 0x222467d821f1202 0x258417b81e903de) (w 0x1f7c38b83d1023a 0x1f6451b87d70f06 0x1a0448e85d519ce 0x14cc485823509e6)) (q (w 0x1a2448a85ab0b52 0x24d22d3c68b11ea 0x13142278cab16c2 0x265451b85a711ae) (w 0x13cc67387d70fb2 0x242c2ea8681123a 0x16a434588f50a66 0x8d434489150b56))))) (q (q (q (q (w 0x8d432a88e6846b 0x1a2411d8914846b 0x8d611a8681123a 0x157c2ce82071111) (w 0x1f643c181351836 0x81c2af423b8fae 0x81e3c181351836 0x8d4685823b19cd)) (q (w 0x24542ea85b10a62 0x1e145f3423b8d12 0x1f143e587cd13ee 0x2bec46b45a78a62) (w 0x169c32d84bb098a 0x8ec473859d1112 0x17542d88643046a 0x16a64858689122a))) (q (q (w 0x25ac1b1834d12b5 0x7041948c1b0f02 0x1c2d388a11626 0x206411d859d1112) (w 0x190c2d885d50b52 0xf6c4858689122a 0x247429b823507a2 0xbda11dc3d70d02)) (q (w 0xf460f78563176a 0x1bd41a68ba71475 0xf5e194832b06c6 0x8d411d85911201) (w 0xf6e08081568477 0x16a62da85b31391 0x16ae4af89610fa9 0xb423eaca3915d9)))) (q (q (q (w 0x341c54148198382 0x8ec31e82349113 0x8ee1948698846b 0x14c4450c1c115f9) (w 0x239e46186f291af 0x2cb247ac4f319fd 0xaec168490183d2 0x13d42ef86749217)) (q (w 0xdf6073837c922b 0x1e5a48ec4dd15a9 0x38c0a547978d36 0x70c1bd85449473) (w 0x2bf646181489507 0x1a7a37cc6370df1 0x7bc2b14b6183da 0x2ed62ed86009707))) (q (q (w 0x1a5a5f3c4470a59 0x249a67dc6f303da 0x12ec6454cff868a 0x342e1a78b929a13) (w 0x45e08b811b0d3d 0x1972693c1ef05f1 0x2724323c6470656 0x34ae21289c89a53)) (q (w 0x1b72696c64315d9 0x8d448c46dd845a 0x1b7636e81f6846b 0x2af248cc44f10c5) (w 0xdc0c44abd8216 0xc0e07f83029a5f 0x2bb4698c60f0abd 0x1c741984d338baa)))))) (q (q (q (q (q (w 0x131c5dc4d358d36 0x34de09086969773 0x1ba69cc85f0e7e 0x9cc2af4d3b8862) (w 0xd4434d4d3d84d6 0x1a5a69fc3310e3a 0x46c0a54d4181da 0x48434f4d4380d2)) (q (w 0x351e2fb846c9a8b 0x2dee1bc8b7b08d9 0x29726a4ccc10915 0x1b410a4d4b86ca) (w 0x353e034814a9a9b 0x15ca6a8c04d0421 0xd9c2fb4d5383d2 0x17de1f385f69aab))) (q (q (w 0x52c20480231305 0x5940cb4d57891e 0x24d42548d569ab3 0x113c238847307ce) (w 0x355e1c989c88953 0x356e2c184450775 0x1daa6aec2bf0de9 0x35860798d5f80f2)) (q (w 0xbfc07f833f1155 0x1ed439981aa9157 0xc643da4d638732 0x9600f80248633) (w 0x3596201840b0bf5 0xdfa146c28d0de5 0xd940774d678e56 0xd3c33d40ef8096)))) (q (q (q (w 0x2dd61a78b748cf7 0x70415c81bb12ad 0x35ae05080629ad3 0x35b632583150cf1) (w 0xbc41988245041d 0xa4c14786f29adf 0x1324260873a9ae3 0xa36148828c9ae7)) (q (w 0x11ca148c32b1215 0x27a2fbc4710bee 0x184c32d427184e2 0x35d617f82e89217) (w 0x8426bbc0471aa1 0x35dc24780490086 0x1e6634b87988093 0x155464ac0351929))) (q (q (w 0x7bc33884589aef 0x68a22cc2f705ea 0xd944c14671852a 0x153a6bdc0271af3) (w 0x172c0f04d7d8af2 0x36060f783989aff 0x8fa6bec5351af9 0x8d44c0423f846a)) (q (w 0x294611a8a509303 0xcf2304c2350c11 0x8d4550433d846a 0x290611a8a409543) (w 0x3a567c235159d 0x8d4353400f846a 0x5611a80148d4f 0x2cf200cc2350031))))) (q (q (q (q (w 0x8d41554b3d846a 0x2e5611a8b948557 0x2022609c2351825 0x8d435d4809846a) (w 0x278611a89e08d77 0x2e7a658c2351961 0x8d412d4b9f846a 0x8d611a8c6484b7)) (q (w 0x1bc10587430519 0xc62105c3650d2e 0xbac3da428d857e 0x1d0e12581ca8633) (w 0x2d4a632c24d0b7d 0x4943b54d83849a 0x2d5e34d8b569b0b 0x1df26c3c0190ed5))) (q (q (w 0x36260078019002a 0x362e4c086bb06c5 0x363600780190e89 0x361a6c7c61305a1) (w 0x22626c3c00f002a 0xb926c8c81101d6 0x204a0dac1b50362 0x17326c9c89b01d6)) (q (w 0x6243368095012e 0x15262d885489b2b 0x1e8a6cbc0670299 0x8fa6ccc0f101fa) (w 0x61404a8d9b82ca 0x365219ec33d0312 0xb8c174862903aa 0x10c428f4d958692)))) (q (q (q (w 0x367e21881a29b3b 0xefa12dc16304b5 0x546c64da187e2 0x368e13581f69b1b) (w 0x2bdc08b84030791 0x4fc07485250192 0x26f208bc36909e6 0x36540e6809d0c52)) (q (w 0x24c4174818905c6 0x26f602b819a8807 0x5946c54d95833a 0x362c4c08d949b17) (w 0x36966c581849b2b 0x2726d3c3630546 0x6041b183fb055a 0xfee6c589811b4a))) (q (q (w 0x328c2ca86bb044d 0x4a40a94ca383aa 0x49412d4da580ee 0x7de37081f684b7) (w 0x1b8607180e90d3d 0x96a6d4c5dd0ced 0x14c45bd425b802e 0xb426d5c783132a)) (q (w 0x359452e4dad8496 0x32d40f3821e9b5f 0x36c612481c8996b 0x15ba564c0ff1591) (w 0x45c2454db3882e 0x113c5368775126a 0x36d61268b56822f 0x197c32d831504e6))))))) (q (q (q (q (q (q (w 0x190c2628933134a 0x1e443ee8d329b6f 0x24d46dcc75914da 0x19d4615889c9b77) (w 0x4a44634c2b95da 0x1f746db4dbd824a 0x24d43aa8a6d129a 0x274c1fd4db789e6)) (q (w 0x8721fdc33f1262 0x6e46ca82a300ba 0x1e1c49a854909d6 0x1d1c3a68051128a) (w 0x37c0688473026e 0xcfc4988dbd07f6 0x44c2428871089e 0x365429583bc93a7))) (q (q (w 0x186c02e805f131e 0x24c40688377026e 0xcfc56483fb13a6 0x1a3448f8205090a) (w 0x44c6db88f910e2 0x13443e149d39076 0x16c49e83bc9593 0x65c0c3852b055a)) (q (w 0x26046c58d9506c6 0x256c5778b2c80b7 0x7a41a6890f0baa 0xa8c4c78363140a) (w 0x2a7425d861b00b6 0x23e4346891f0b62 0x231c40e811d1b6e 0xfec06f80f701fe)))) (q (q (q (w 0x814227833f1262 0x274c41d864310e2 0x14ae4c98c1e80b7 0x2a8249ec1f90449) (w 0xab41b180c1014e 0x21c421184310ffa 0x264e28287c2931f 0xd2418189311b79)) (q (w 0x274e34288f88607 0x100e1a080ff0805 0x177417d81f70e71 0x19f44fe89db0bb6) (w 0xbee0d087fc83ef 0x263c1b18525055a 0x10430d81f7069a 0x8141fd80f7118e))) (q (q (w 0x207441d893110e2 0x1c5c3b687dd0806 0x24d43ae894514da 0x247c1a084bb09e6) (w 0x3043fe44038d06 0x37c1fd883a931f 0x100c27988710f1e 0x2072201c92313a6)) (q (w 0x100c08e883b0606 0x16e1b2805b1246 0x26543628a6d0951 0x328a181c70f0e2a) (w 0x24c443882050c36 0x75419f82e901ee 0x27f60398b468807 0x16e02d84031209))))) (q (q (q (q (w 0x1daa201c5d51621 0x20ca588c08300ee 0x173a5a3c75f024a 0x256a6dfc55107ea) (w 0x25ac3da8b2d05d6 0x13452e4dc193ee 0x3416682875c9b87 0x17f2641c6331905)) (q (w 0x1940a54dc58486 0xafc5a78b929b8f 0x1a2c02d464b8c96 0x1ed41768932969f) (w 0x206c50b87c512d6 0x2054299852f0d12 0x174c32184f3089e 0x206a176c4c5059e))) (q (q (w 0xb3c17685d50d12 0x204c02d859d1b6e 0x21bc408881f098a 0xe3c49c42cf969e) (w 0x9ec650831f0796 0x7f450283a50a22 0x1a04167427b80f6 0x73411f42cf80b6)) (q (w 0x2a8417182e90586 0x13ac1458ad085db 0x23c44c08d9506c6 0x1e8c03d827b140e) (w 0xcfc1fd893101ee 0x20c434488f70b62 0x119c47d88ef10b2 0x1ec49e49398b3a)))) (q (q (q (w 0xbb4162829b0ed6 0x6d419f82e31262 0x6e411141b581be 0x34cc1c981e9131a) (w 0xd3c29885d51816 0x9ec0fb891106a2 0x10403d86891242 0xcfc49889cb0ed6)) (q (w 0x241c0da878f097a 0x1e0c3c887dd1b6e 0x1d543ac8a6d0e2e 0x24e427989350eba) (w 0xd941028467023a 0xb3c5a7805b0b3a 0x7de15289fc836b 0x13c421283931575))) (q (q (w 0xb3e2628ab884f7 0x6d2176c1630339 0x31f20dac05b0d02 0x348c2a985510706) (w 0x16744e786870c3e 0x7cc2af44f183aa 0x16dc68045d98bb2 0xb9431189ce8d0f)) (q (w 0x2343ff42e583aa 0x21c07b877e9273 0xb944018ca300f6 0x21c07b87a28eff) (w 0x24f642c8ca300f6 0x24c44e5807b0ed5 0x131443a833f1946 0x328c0d089389263)))))) (q (q (q (q (q (w 0x36dc279887517b6 0x24f4498811d089e 0x21bc27882e50efe 0x16c34081b500b6) (w 0x6d609287ae80b7 0xb9626884df0031 0x33dc09480fd0f5d 0x23c4138c931596)) (q (w 0x1dfe089815a89e3 0x13c602d84f11149 0x24c602d868b1149 0x4744988db71131) (w 0x16c45384f1100e 0x24c634088a489e3 0x2aca02dc05b09e2 0x19da278c4730042))) (q (q (w 0x1444487493984de 0x26360118472927b 0x22924fec2fd00b5 0x16e02d89fd0616) (w 0x155a4fec4df1591 0x52502c5c70706 0x11c6444a07873e 0x52c49a848f09f2)) (q (w 0x2a8622786bf0eaa 0x30a40ad8dbd1075 0x3b46d74ab3811e 0x123c298804d01ca) (w 0x1ed43d682f705a6 0x1f3438b86a9128a 0x113c58987d10f8a 0x371a55cc2b90b62)))) (q (q (q (w 0x4a46c24abb8d8a 0x10341d54ac9907a 0x14421d5c3c1078a 0xe4c6054b4f8ba6) (w 0xc0c6714c0b89f2 0x17c3b54d01823a 0x1eae4c887aa9b0b 0x251436289f10951)) (q (w 0x24fc254c7010e12 0x36563158a409323 0x154a4c8c11d1321 0x75c1c48daf8c3e) (w 0xbdc2048dc29b6f 0x370e227848f126a 0x13cc50e8a691269 0x305c5964a1d898a))) (q (q (w 0x37260dc8c1a982f 0x3442b880fd1b09 0x15c6047859d1596 0x89c11182770405) (w 0x309e61387d69b0b 0x62e6d3818b0309 0x369e10289871565 0x1e8a521c5351485)) (q (w 0x20c409481251852 0x369c10289870d16 0x1e8e10289871926 0x34409b80090221) (w 0x24fc55c84a89853 0x2d4c6724ab981d6 0x1d44672c4f70b6e 0x11c43c78a9d0802))))) (q (q (q (q (w 0xcb40c584bb13fa 0x20ec6148ab90652 0x1a34075891f0c86 0x119c4628871103a) (w 0x16c165844f090a 0x27224fec1130f46 0x302c6d3c4c90982 0x113c2d88531153a)) (q (w 0x4da605c5d50c86 0x3640b3852d1962 0x33926e5c185031a 0x1e3c54e875109f2) (w 0x27f2672c4bb08e2 0x329460549fd8d16 0x12ec6e54c0b8c86 0x4422785b1153a))) (q (q (w 0x119c24282cb1852 0x2ad26e5c05b0c86 0x1940e4814b0052 0x6e434d82210dae) (w 0xbdc4e0835103d2 0xc0c254859519c6 0xcac1968dcb120a 0x247c32182b91572)) (q (w 0x2314346835d06c2 0x268c0758113089e 0x27f4345805b040a 0x164c31f49fd8f46) (w 0xcb4672818a956b 0x20c46148ab90652 0xc2c34488f70c86 0x22c442c8d911022)))) (q (q (q (w 0x119c08989fd11f2 0x16c165844f090a 0x14f4239418b8f46 0x278c4ca873d1382) (w 0x2a7426484c11542 0x3ac22785b11816 0x2ae4196832b0572 0x13c229ec643023a)) (q (w 0x1a6c36b81c90052 0x12a467189c106a2 0xcac196853d0606 0x247c321811d1572) (w 0x231440e868d01d6 0x1a2c02d8205089e 0x65c20e80b089e3 0xab403d8d8b0336))) (q (q (w 0xd8c11182a30536 0x27041a681e90372 0x12a41948ce305ee 0x14f455c859d0606) (w 0x190c41882b9023a 0x2044185868911ee 0x23e445888591b22 0xb2c3d1818b09e2)) (q (w 0x25f4491418b80b6 0x232a0c5c18b09e3 0x197c499853d8652 0x25343ee89a30f47) (w 0xabc3aa8a6d01d6 0x13cc34789350f1e 0x131428a82050c86 0x16c08989fd9246)))))))))) (q (q (q (q (w 0x1f3c3d14ab98316 0x11c43a389f112d6 0x190c2278cc501be 0x145434784f3055e) (w 0x268c40e8923098a 0x1e8e55c818b040a 0x16c3d1811d13f9 0x1e5c2df47a38316)) (q (w 0x27f6075864c8f2f 0x75e0eb8a431b09 0x2a72521c5db14b9 0x113c3218ce70bea) (w 0x25ac3b7851f098a 0x2ae62388747132a 0x3c40ad81290eed 0x20e40478acb01fa))) (q (q (w 0x75a605c30b1036 0x1b4c37a41d78b26 0x1d5421886650346 0x2f6c4398351069e) (w 0x351a332c849126a 0x1dbc2db85b1132a 0x2ae2439c51f12a2 0x199255cc4c5089e)) (q (w 0xae427984c5089e 0x32ac2ea8cc08ccb 0x113c21881a30e96 0x1b3c43984f3098a) (w 0x4845b686950e6a 0x2ae407280ed0cca 0x1314605864309e6 0x1a240c5805b089e)))) (q (q (q (w 0x1daa332c3650f46 0x4a40928b1103ae 0xc2c2338571107a 0x199440f87a30d12) (w 0xc2c332881f1926 0x13cc32641d78f46 0x3ac326c4c50ae3 0x21ce2798ab88ccb)) (q (w 0x2ae60d084310a4d 0xbdc2ce82ad10f5 0x1d740d087170ffe 0xae408e8935188e) (w 0x75c075866509e6 0x1e8c0c5805b0616 0x75e6a4851e8317 0x1e8e23889970a3d))) (q (q (w 0x207410289a31565 0x265e0b3818290f7 0x1e3a4c8c0eb1321 0x6cc10f4ab389e6) (w 0xe4c29c41b38362 0xe445a74539872a 0x17dc01484729623 0x2d3e4f1899505aa)) (q (w 0x11c400184c31305 0x260e4ca8b4f08e6 0x23e2605c0a90181 0x62c614c68509e6) (w 0x33164e9818a988f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759802112935745219127364654724322785640452),(3,8412530502476195242009),(7,119860593524869),(8,117658348617879),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(18,1333088032240345093),(24,7268773850052505419816),(36,103374078441400680801665031),(45,761166616981053492),(55,19948161548430509430849540),(62,92919001415813),(68,828755250437603473),(100,1585320401255964704),(101,210027525054511),(102,1468220762757849127),(103,139102919516319),(105,7342691439533838475398),(119,2619671858843062804484),(139,1062184593820167800035664404501),(145,25994340200031293565616132),(154,3449191),(156,9076870068535266418886),(157,7896021713497137275014),(176,9261292448533922095272),(187,8154397726069541183630),(197,1135000021944164437),(202,6493970066010503446663),(211,127008022667411),(212,1616859344019447902),(213,222108194734179),(214,4612122914324513988628),(215,218259904036963),(217,1044936280432255139),(218,54407528636407517608443956),(228,10773348923201055662084),(229,10773348927599370608644),(235,58492969205788484080612352138458841094),(240,810742502202318980),(241,1026915284316102788),(242,1026919682362613892),(243,1026919682631049348),(248,10920936384940078211079),(251,779215654939140231),(256,95668787273862),(257,126455515504774),(259,8539926918379562255679575762018345),(261,6287809435231200363431465351954436),(278,1769972931565568044),(282,6936804530814794875039),(285,6973432260398871388180),(286,8412562077158187901096),(287,102266259734690),(295,8892402627796626940069),(301,8191345248066505703571),(302,130306893258900),(306,1612345298225864751),(307,7261835529744121292993717613133828),(308,10330559509787811454981),(310,170427658133519),(312,1216014784571498502),(314,128452426897000134244352014),(317,34155954870289456265691158),(321,122060220211335),(326,1860040527677202491),(328,1387177408666705956),(332,33853833920188962826453008),(341,132503634845858),(356,102266662445202),(359,309514329408786528776199782420),(366,102266997989525),(370,123709890871443),(374,999903581552402574),(375,68915708509049479213768845),(377,1396172513494843433),(381,1116971878934913049),(385,6308091860250353609142682482032660),(396,15237560097920202039335),(397,1117010915759415428),(398,33853944789819434383802372),(399,131957436063918),(403,1022421581635739802),(407,9150670524837828640913),(409,4612122919274463871008),(414,76472675441733133778714769),(434,67),(438,224307217989731),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(446,97926090784100854744162325),(447,1459221259950268420),(455,1026937276964839556),(459,1468220762757849094),(460,1468229558850871302),(469,8560325195776425787526),(471,138554573168781),(484,15053020595190753755202),(486,923326993851793540),(488,7261870235288525899611344568991785),(489,932334193106534532),(491,137701224161642992367692871638373014827416467110461478),(492,986377388634980484),(493,117110337642646),(494,119860593524899),(505,125359158239381),(509,6789217063577274540180),(513,1612356294147891270),(523,131957435981998),(537,14942367147398458343440),(541,8892262985418564313228),(556,8377645419075637552230083349258262),(567,12544200349122673803284),(572,1121518367436087446),(587,122060220711062),(590,123709488226454),(595,136903559970902),(596,6267527041043050268294787979460628),(597,129661795582611912733114394),(599,9076816019291618558130),(614,2515281262251981731508037960171586),(632,16912449632),(646,123160269340830),(648,1071984270166769830),(653,120960574963893),(661,31133455808773400576704537),(665,9187550532977523703905),(668,2150190460839210870385628521054212),(669,5132043909859618731993148339421329),(670,101166881431613),(676,13134644792563807584292),(688,11363649242107861958661),(691,61147003104704680988997221355635703874),(692,7674534665130284777605),(696,3579082729299831365652),(698,136348636086288),(704,136905372786872),(708,16712122537),(716,16711868585),(722,25636462686),(723,115154353777909426801123369),(724,2292182188181463838263381710028846),(725,1724930340168384534),(726,138555311210682),(735,13429734148748914294828),(736,13429788193594314162225),(737,4612235513113841639501),(742,1080994217999302828),(743,1135039063399170220),(744,1135037413527748780),(748,1612350795918622767),(753,13503521126143398363182),(757,131957436235982),(758,131957436235950),(759,131957436039342),(760,131407076245678),(763,6896266878942124250284575321800708),(764,4612122919274463854624),(772,76171514145718916993065096),(781,1116972981131706408),(802,1711436585126027349),(803,1711436585125765173),(805,495449840583950395),(806,4612122915425703108628),(810,136904768676024),(816,1711436585126035516),(817,117112082825397),(818,4612122915425703338009),(823,13577312605488041033805),(824,10625833520155381211160),(829,210014103650363),(835,2535581007852476998544656895000622),(840,1751936540138848260),(841,999903581552427155),(842,1769950938648330244),(843,1787965337157812228),(844,4612100396326377136148),(845,1751958533056086060),(846,1823994134176776196),(847,1842008532686258180),(848,1661881595122647120),(849,136905708339381),(850,1261030437799796743),(851,102266460979345),(852,3547445),(853,227052506890262),(854,1319612968828518444),(857,3481873),(858,3547409),(859,139102516822197),(860,968375087102369939),(861,102266461036706),(864,3449113),(866,3514649),(867,3547417),(868,1612350795918647366),(869,3318043),(870,170428463259667),(873,3318049),(874,3350817),(876,3252517),(878,262474118076930293647676858374),(880,15089819494548301324294),(883,2892073),(884,3481897),(885,136351925542928),(886,3547433),(887,14352044320389790793794),(888,14499618272979467206722),(889,1783483730447679532),(890,1819512527466643500),(891,1842030525603495980),(892,130857387729111),(893,1396172512689307655),(895,3350833),(897,2531609),(898,16644972668),(901,14056905428455328612372),(902,2548009),(904,3137847),(907,3547447),(908,14942340130748496445506),(909,1130538760830238870),(912,6896281739058667973788143892611076),(913,421967749342159459622477478531062644752388),(914,3252549),(916,3252551),(917,3318085),(920,1108003719121903763),(921,3318087),(923,108202661339683947062591529),(924,123314344747336099095494722),(925,14610298737421724516418),(926,1878068121400131634),(927,1860038328989302806),(928,80273342496875),(929,10773389486384832880644),(930,756685010740740136),(932,1878051627853299732),(933,3579082729299630407712),(935,1531274456545517588),(937,13134545706772720951337),(939,170427859386390),(941,188574432346206),(943,1026900988382969956),(944,954843394345042004),(945,262472305979671137239970709570),(946,262463237744553761983627837444),(948,12950091770787864870978),(949,1134987379439861884),(952,307041169708493863709275947074),(954,3514721),(955,1080944183911415920),(957,963850593599782998),(958,1035908187637710950),(959,101165338525719),(961,3416421),(962,3449189),(963,3481957),(965,12349284485),(967,3468402264857574031380),(968,3481959),(971,277331515939669825596911108140),(972,1643850149081956356),(975,117112081981461),(976,2271904730338006202848682145497134),(977,29319919527918515348176916),(981,3023157),(982,3481969),(983,810728206269186100),(984,1333122117772058632),(986,1860053722890649650),(987,107605761626495690282967060),(988,1031448572636463213),(989,15385039458423552778281),(990,9335065928322052685958),(991,959382179284066437),(992,68915560935102387431063700),(993,136354073264332),(995,1715933587817988144),(996,4612194980714644938793),(1001,1724940787072729168),(1002,36876406926329292692013126),(1009,31133455808773400576704534),(1010,1540278906014343187),(1013,30528992813381748808515604),(1020,1860038328989302809),(1024,8855504633851362640020),(1028,1121523315976626344),(1029,1080990366486618164),(1036,11363649245956354228265),(1040,28412966877236173258014740),(1044,4058720597062372016160),(1045,86871217586308),(1051,1612345298024800335),(1055,170428396429350),(1057,13209264933140576059430),(1059,1026940575633997924),(1060,423386199433396246),(1061,1337631218984419376),(1062,1914089222039158820),(1063,12617996332616565071891),(1065,197365692940310),(1066,1391671665264181284),(1067,7859209291242790887558),(1069,3791296842547965798877896812522907600360095748),(1071,170430141087763),(1073,15385147574503101579341),(1074,1720506457684451415),(1075,1612345298024710185),(1076,1108003719927611415),(1077,136353803935839),(1079,12148088985),(1081,4612194978517433884692),(1085,16644382744),(1092,3800484171886341963784),(1097,1747442840008957956),(1104,107599010140682713743925289),(1109,1026941673467609241),(1111,15385147566807594008612),(1113,262468981064678267941168398340),(1115,27808430103891370167156756),(1117,1720437186371412047),(1118,1032498819066746063026261762116),(1119,1080994217999302821),(1121,1787965337627713540),(1123,136349240836228),(1125,103366442483775),(1131,107599010140683813456879657),(1139,262463237744553761984097738756),(1146,1540284404713701401),(1152,1612380483202375781),(1157,1711436585126035507),(1162,1720442134777831503),(1164,15385147574503235821645),(1166,1013428127954239647),(1170,12618036870511105556559),(1171,1139548160517644476),(1172,136901278171188),(1173,2892057),(1174,309514329740841444447195701270),(1175,101167217877125),(1176,16980017204),(1177,210015110283326),(1178,1540282755446382614),(1179,210013029818430),(1180,1720442132025958439),(1181,34156213174253781957345348),(1182,9150657044827889516646),(1183,1387155418501259289),(1184,846776247694598292),(1185,12148162713),(1186,3383639),(1187,3383607),(1188,2287634973514098982932),(1189,3136225744846726570006),(1190,3416445),(1191,127008492937429),(1192,37783433354953239219109968),(1193,37783433354953239219109920),(1194,37783433323428041827393568),(1195,421967749281312230811522458248172875595780),(1196,131401304367238),(1197,1720443784716410942),(1198,126041880375618785197236244),(1199,188572552904726),(1200,1540282755446104086),(1201,990912327162519700),(1202,138003474981012),(1203,170428463489046),(1204,1531274456680013844),(1205,3383679),(1206,3137917),(1207,846776246419480716),(1208,954847243776589908),(1209,117112082432133),(1210,12544240884268098854917),(1211,4612194984565083340848),(1212,37783433377478385121067088),(1213,138555176222816),(1214,16711123040),(1215,92919001432200),(1216,105014904504479),(1217,38091568498561244912161653757231522440353801207814),(1218,113260906021007),(1219,12416393256),(1220,36876406926330942429200416),(1221,4501501003276764282912),(1222,12544168821172140580869),(1223,9150521906048984481808),(1224,262473514684107295089681145881),(1225,9150598493086273863839),(1226,3416405),(1227,990912325216272524),(1228,1062975421309026473),(1229,29319919527919614859722784),(1230,9076843046387410722982),(1231,1878030185027371028),(1232,127008023134358),(1233,12415467544),(1234,210015110414430),(1235,127008694296791),(1236,3449173),(1237,25692699239112873404039188),(1238,14094852763866106617878),(1239,8560320698775009263749),(1240,1540284404713824326),(1241,120960574963917),(1242,210015110414398),(1243,122060220391559),(1244,981886983952621719),(1245,120960574922900),(1246,8191210140077751656583),(1247,959381083127947397),(1248,1387155418031357977),(1249,4612194985664729186352),(1250,3023207),(1251,990895283188695173),(1252,262470492037476332793191841836),(1253,103366442524819),(1254,959370087072440467),(1255,136905707946153),(1256,968383332164452484),(1257,16980574304),(1258,7822108620468337147944),(1259,120960709206164),(1260,936862535100989575),(1261,1720437186975481918),(1262,139102516822164),(1263,3121509),(1264,1121523316177952936),(1265,3416373),(1266,2793781),(1267,30528992889958886600376340),(1268,1108003719927292039),(1269,120960574849171),(1270,14295867539),(1271,4612194981816908349520),(1272,3514709),(1273,9297843613625530097688),(1274,1044936279962443912),(1275,3383655),(1276,4612194981816908029993),(1277,210013231210558),(1278,3468402264857574285337),(1279,84122707058824),(1280,4169459608299785142320),(1281,4612194985665198800944),(1282,1085495068914720932),(1283,119860459266183),(1284,14094852756718811070486),(1285,12147957896),(1286,118207768879236),(1287,84122774044758),(1288,1085468676608802952),(1289,3121461),(1290,1391681012522254396),(1291,14020088513050473963612),(1292,14295867540),(1293,84122707067025),(1294,4612122915425703395350),(1295,76171403451742028532433071),(1296,4612194984565821636688),(1297,1540278906014556182),(1298,101165338525829),(1299,1724931989905834064),(1300,1008928926440472731),(1301,67707742001203571594543246),(1302,1044961022799683748),(1303,9076816018191502762162),(1304,1540284404713799750),(1305,936845491127328910),(1306,1711436584052031539),(1307,3449175),(1308,10330559500991047294984),(1309,549490835746865190),(1310,139102651064525),(1311,210014103625815),(1312,76171182117838041390874820),(1313,279808000333445830982183731204),(1314,1117015317564457119),(1315,1612350795918647337),(1316,1661854653530554404),(1317,37783433377471237355864141),(1318,1878069772278267964),(1319,1589839396126556220),(1320,623994323909329235074650570885),(1321,169328817643556),(1322,125355601207437),(1323,1711436585461653596),(1324,9224371956933029675167),(1325,9335097462319832735940),(1326,30830486412040401280090116),(1327,170428463489062),(1328,262472003526792244406432153644),(1329,4501442454832206561312),(1330,1062977070778040389),(1331,1032513327947685111154065711186),(1332,3121495),(1333,127008492937426),(1334,3514711),(1335,1400667318371532822),(1336,2810165),(1337,10920927384338698674214),(1338,1387199404939059250),(1339,13134568224770857803817),(1340,1540282755446382662),(1341,37783433305411993916112928),(1342,3468379744108309430294),(1343,3468379737511440990233),(1344,1067470223769706692),(1345,13134536697925339521029),(1346,990895282786042003),(1347,12987016787982039646225),(1348,1715922041267961924),(1349,37783433354950489835864084),(1350,4706086072895540145821421006397460),(1351,10330361346455935041553),(1352,117658348167263),(1353,14020088513049064480837),(1354,9187505468386833178676),(1355,9187505461789763412008),(1356,115459352577698210205507633),(1357,990895284665180300),(1358,37783433354950489835978772),(1359,15200680126069894455316),(1360,566247472896414388415185939322684907372564),(1361,1711436584052219964),(1362,15385147560759206117436),(1363,3099395315889445421062),(1364,30528992813375150933442568),(1365,67102983763327300746215558),(1366,11363577184513824161817),(1367,9335097462319832473764),(1368,841869352861222924863956205588),(1369,3579082729299831341076),(1370,1121531562514907305),(1371,3210102802481169088534),(1372,12987016787981905371153),(1373,1932119558366347284),(1374,125908847075461),(1375,963862685744357416),(1376,7748434239112925577363),(1377,1108007568553975958),(1378,136905708339353),(1379,14020088513050473570349),(1380,1134991228871409788),(1381,136900540309652),(1382,1121531562716209305),(1383,12685000866),(1384,4612194984565821653040),(1385,4501514520122959978537),(1386,1013430876867526815),(1387,8560320698774472663204),(1388,1044961022799618212),(1389,120960573808661),(1390,32644723813277031559643172),(1391,1044949475913932933),(1392,6936768500367971418221),(1393,123314603042287727034376258),(1394,13134644792563942072388),(1395,1020100375804530819952653279273),(1396,15237506057473788264470),(1397,7674638264415529607304),(1398,1720442135448969310),(1399,3137895),(1400,1121523316177813670),(1401,1607853794636169276),(1402,9076811512392852299974),(1403,1585320401457225760),(1404,2535581006945671939854045827956777),(1405,120960709206169),(1406,119996218070688392208875524),(1407,33551491928950896100589612),(1408,1612349146651205673),(1409,16711999672),(1410,4612194981816907989030),(1411,114852565035847539765919788),(1412,828761849185116293),(1413,1607847196761096240),(1414,210022760923230),(1415,1657386792527913008),(1416,1044962118283944007),(1417,14020088513050473963580),(1418,101165338640517),(1419,136904701681848),(1420,9224227824150620029087),(1421,846777897163235461),(1422,990895284665180308),(1423,1080990368634101844),(1424,3431436709216217350150),(1425,9076843046387410083975),(1426,959370087072440473),(1427,1022420481855627428),(1428,1013430327111630998),(1429,936845490187804807),(1430,1612349146651205670),(1431,1044962121102721159),(1432,237502699651134),(1433,9224227824150620053663),(1434,12987070831176964505632),(1435,114361021636741),(1436,1396143375027191815),(1437,932341889620869256),(1438,981896880765149317),(1439,3137817),(1440,168797668150216573936684183442075429158916),(1441,792728651904958600),(1442,3023129),(1443,8412404431376664789092),(1444,7932901679850289528979),(1445,118209647992979),(1446,208924121587772),(1447,69288037731723697135179020372218626054),(1448,12987016787981436035104),(1449,32039854985043497655459884),(1450,1711436585461653564),(1451,3910984495093021786156),(1452,120960709206197),(1453,126035128889805808591347748),(1454,8154397711225463095432),(1455,101167217713285),(1456,15089733912412425437188),(1457,2941237),(1458,208915598762076),(1459,968387732626989206),(1460,120960574709908),(1461,9150521906050125414545),(1462,15089819494550180372486),(1463,1459212464192790532),(1464,1603340847884836932),(1465,131956831281231),(1466,25636356155),(1467,136349710721158),(1468,101167217803412),(1469,107606942186589563183054925),(1470,8412679160296561352741),(1471,990910129817288852),(1472,945892588104166460805685567520),(1473,1612349146650951721),(1474,252559716987521837668862312452),(1475,10920927381589449711621),(1476,127008023158934),(1477,18135842874288826065534996),(1478,990910129817288885),(1479,1396149423549333526),(1480,1720442134375030846),(1481,210014103388219),(1482,8043748802220791185540),(1483,2271899778577775274351287710793772),(1484,15053047628335000698926),(1485,981902380337037398),(1486,139104865722574),(1487,9335115471767049961634),(1488,9150553446643297149060),(1489,3800484180132679155720),(1490,2941239),(1491,14942340134597927993410),(1492,14610298741271156064322),(1493,1044962121573073032),(1494,1085494518219407496),(1495,136355616866513),(1496,136354408882380),(1497,9076883579334148350118),(1498,1657386790648668208),(1499,12987070831177568526368),(1500,12987070831176427241489),(1501,12349513891),(1502,1265564827913945120),(1503,29319919473846178935898120),(1504,609136625549340423124380074134),(1505,68915708509054978114142356),(1506,1080983771162443888),(1507,9187307307807158861977),(1508,1711436585126035547),(1509,1108003719927685279),(1510,8560316187477793636484),(1511,6198822165229935296552),(1512,1914091971422290000),(1513,74357498236005667501834374),(1514,1589821251701473300),(1515,127557309087877),(1516,8560316187478465282246),(1517,29319919527919614859411478),(1518,959382182505652371),(1519,29319919527918515347783700),(1520,7010550965365929853073),(1521,7342560826347343609896),(1522,111225344864161877822070821),(1523,123709958094993),(1524,7785255666367503343748),(1525,8523395679379461947524),(1526,136905708314808),(1527,828749752879349895),(1528,12544348973408069525524),(1529,101165338624135),(1530,596758434119235748101247860910),(1531,9335178527112722612397),(1532,106393368089208984949096488),(1533,1062977070912282788),(1534,1121526065091354820),(1535,1108003720128938134),(1536,815243901531111464),(1537,1121527164602982497),(1538,1540282755446358041),(1539,12544200348022960726041),(1540,1720435536634175550),(1541,7674777876553733906568),(1542,1044962121573073092),(1543,4501514520123564343376),(1544,120960709206212),(1545,7010609527006506008721),(1546,125908847075538),(1547,4501501006575768682534),(1548,1860034480363323414),(1549,1603340847884836900),(1550,4612122917624860639254),(1551,1540278906820018201),(1552,169328817643540),(1553,120960574963845),(1554,1400676115538296870),(1555,1724929240522702916),(1556,139104864690263),(1557,7748497031952146771630088902131764),(1558,14765695109),(1559,123709823836367),(1560,1071984270166999255),(1561,84122707067013),(1562,1040449725517054102),(1563,125908377288852),(1564,70126147096801536703266948),(1565,92919001432212),(1566,936861434247258248),(1567,136905707823257),(1568,1121518367436087431),(1569,990895282383405189),(1570,2924853),(1571,9150346227177455542357),(1572,36875853429412795251048468),(1573,1121499673456427156),(1574,136899466543252),(1575,1121523315238346888),(1576,1878068121400131637),(1577,1108007568553951367),(1578,101165338640519),(1579,609139043437913678975786860679),(1580,74357129229057803179778183),(1581,9335137996365948010660),(1582,1261055726567235592),(1583,1085480221950484616),(1584,1008926177124515936),(1585,12987016787982039588881),(1586,13429734148748914294845),(1587,1085495067438252168),(1588,1044962120297414791),(1589,8191286718314182787207),(1590,123709487833223),(1591,123709958095053),(1592,125908847075476),(1593,120960574455955),(1594,15238406781248626540566),(1595,125908376780947),(1596,1013430876397756575),(1597,1071984270166909094),(1598,1135039063399170237),(1599,15680241429891399680048),(1600,9224385468831423414426),(1601,136904701313193),(1602,1044961021927227590),(1603,7933032305682778628231),(1604,262474119257666047147430658054),(1605,125908847091925),(1606,1108007568822427798),(1607,125908376821907),(1608,1008928925903593630),(1609,101166412406934),(1610,98967322140813),(1611,75564874335441879278280851),(1612,15976740414958627766294),(1613,12618969113984703447062),(1614,981901280825409620),(1615,954847243642388564),(1616,131957436039345),(1617,8449437547607555850376),(1618,67077121941551),(1619,4612172460519766794272),(1620,71335183677961894102401192),(1621,4612181467719021535264),(1622,11363649242107862130708),(1623,981897982155882520),(1624,123709689569415),(1625,1860038328989499417),(1626,574473093789347045242760929446),(1627,1080985420899663984),(1628,14020088513049064284205),(1629,828746454143238289),(1630,123709354033357),(1631,120960574496901),(1632,1468229559052197894),(1633,131957302001805),(1634,9150346227177522651221),(1635,10330361346455935025169),(1636,104466222612529),(1637,238047623168022),(1638,3579060208550566739990),(1639,9335097462319832539309),(1640,1585320401323090000),(1641,125908511531156),(1642,1044961021927252132),(1643,9076798001593970114583),(1644,990909029970133125),(1645,4706086072895540253909463344054357),(1646,1720497661390233703),(1647,1391662868097286164),(1648,14093875484396838723671),(1649,1396163717401845785),(1651,1720443784515035223),(1652,1657456062096048208),(1653,1031445275242807444),(1654,8560320698774741164228),(1655,127556503273543),(1656,117112081784853),(1657,74357461301979076927676551),(1658,101165338640531),(1659,101165338615944),(1660,1396172513494868009),(1661,2150098843603384418182525842767876),(1662,1085497267938148548),(1663,139105000063189),(1664,2150183032292206961375767458684948),(1665,136904567349432),(1666,1544748417559986184),(1667,1337625720956297257),(1668,125908511531101),(1669,25636487227),(1670,463926290513526825),(1671,10920688686960707051537),(1672,13577366650333441073200),(1673,126045163959114853190877234),(1674,1540282755446358035),(1675,828749752879448211),(1676,959367885968556179),(1677,7342533808598742532230),(1678,1603336999258267693),(1679,120958896783493),(1680,231997674965759239698600960165566782870690562478080018),(1681,1112492474403037348),(1682,18777597050402363529304283675741339692),(1683,1396172513494769686),(1684,517249969098023311461261407400700556984364),(1685,18777495616067495222851165422361100332),(1686,1720443784716410974),(1687,990900232534524037),(1688,1612356293946564646),(1689,14094924823110016024614),(1690,4575269945379467411500),(1691,14647106643978392584196),(1692,1022658469774725570910346330116),(1693,2292152470063443047189627539603460),(1694,1612345298024652847),(1695,4575269946479180464172),(1696,119989023840511190087385094),(1697,10330568516986596392967),(1698,15089828501747421822980),(1701,3763487110841554223108),(1702,10920688686960572833809),(1703,10330361342607443001351),(1704,10920792269752002215943),(1705,9076843046387410583591),(1706,3689691126247949647876),(1707,17614360255194815450199068847160803372),(1708,855786744209129614),(1709,1085494518890414276),(1710,1819512526996881452),(1711,9297848144166145523836),(1712,76169005046208986663125116),(1713,8376937254509023636203131195768838),(1714,1657386792527716423),(1715,1824012829767278596),(1716,51509734935509093717681610144325091332),(1717,59847953106111429574983815),(1718,210013029638203),(1719,6409974332736209771648329365880855),(1720,14610330271413866733609),(1721,119688268305299409180672066),(1722,846776246755074196),(1723,71335072983970160288530573),(1724,32040223973969267557703684),(1725,32040223973969267557703701),(1726,1085497268072390852),(1727,76473302878739515617616004),(1728,12027628455864977121286),(1729,269902968419197943425664540733),(1730,70126183868677649702387846),(1731,1135026966690889852),(1732,1035947774888738918),(1734,981897982156013608),(1735,1387176309222187044),(1736,8264952076524132671509),(1737,8412526029114077519893),(1738,76171182117838040384241860),(1739,10330320810210796642311),(1740,1008890439170834528),(1741,783720904035393691),(1742,12987016787982040137745),(1743,10625833546546344632344),(1744,8744801638765108428936),(1745,10847144917140509089798),(1746,6789163014883583885447),(1747,2535563671855448907461402672087084),(1748,1720442135448633391),(1749,15385048483766427336781),(1750,11363685274753373192237),(1751,1112516666678870180),(1752,10773348932546904498180),(1753,609139043437913678974176051366),(1754,4021867623168180912174),(1755,1112516666678648965),(1756,1544796801508032550),(1757,34155954856778657786282006),(1758,1116980129031184516),(1759,623994323909329235073576566948),(1760,8376944688194368188018378387767378),(1761,56830784619348350871507127334152060932),(1762,13577312605488510509093),(1763,1261083213888143380),(1764,1603372184301789285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693847,get4 s2693847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c742fd85db0ddd 0x35b412483310a7e 0xae407582d3155a 0x1f7423988210a3a) (w 0x29b435489950f5a 0x12f43ae87550eb2 0x23143c789350986 0x311c43d8cc501d6)) (q (w 0x247c32b844f00b6 0x21ec08e818b0d06 0x35b41248d3e8a3b 0x1f744c8895f1382) (w 0x24d43ae8a6d0d52 0x147408e88c50cae 0x62c02d887b188e 0x279c30b82d68a3b))) (q (q (w 0xdec0e3847313ca 0x7d41ca8ab685af 0x20862ca8db68a7f 0xc5443dc2491a69) (w 0x279604682269323 0x279e28e86810315 0xdb2623cb4f0fad 0x2c342994cc58d3e)) (q (w 0x33964fb8266961b 0xb543f5870106f6 0xae40e085311a0e 0x351e0df8d689a7f) (w 0x8441338ba50415 0xae40e08d0d1a0e 0x48429f4d4983de 0x1c5c1468d468a7f)))) (q (q (q (w 0x6fc66287510e8e 0x1d4435482d305aa 0x44c626428d8572 0x35a64c0819a998b) (w 0x15b40f48391156d 0x35bc1684d6d8ade 0x1aa467c834f1a8e 0x35be15c87170dda)) (q (w 0x1c2410589f11319 0x351c16a820f0422 0x1c3c3728cf9069e 0x7bc15c8365169e) (w 0x12c521420b9a7e 0x1e043768ce4931b 0x14c40e085430f12 0x28fc29c4a438572))) (q (q (w 0x47c49a4ce59462 0x175422784f319ca 0x36ac53687db1506 0x1e343c987910f06) (w 0x3396298844f148e 0x47c0ab80df0415 0x362e29f8a7d0226 0x331a547c1a1151d)) (q (w 0x2a1c4958cc78342 0xde42394a878342 0x1c244f189f11542 0x2702550c1c11382) (w 0x1c3c18189e30382 0x36ae075811d19c6 0x474075844f1541 0x1b1c104814a9543))))) (q (q (q (q (w 0x12a453e875d1382 0x113c08e82b9126a 0x341449a4db781d6 0x52c22c86bc9a0b) (w 0x27040dd82090dee 0x12a41a7835105ee 0x47415c8dab0606 0x11666db80eb089e)) (q (w 0x12a60758d3f1541 0x1d3435487870f6d 0x12f42544aa18ea2 0x3ac27984590f1e) (w 0x10945a04459823a 0x14945a880c900d2 0x3a4227814d17b6 0x25143b6875d0d8e))) (q (q (w 0x1442254c4f3126a 0x351c16a4dab8bca 0x95612a81e09b6f 0x25140d1876d1b39) (w 0x1a5453c899b0d9e 0x13cc1b2844f14ba 0x3b466f85608d9f 0x3940f686ce9337)) (q (w 0x48408f86ce94f3 0x29f453c878e8d9f 0x1b3e36782b9089e 0x139c4cd87c30802) (w 0x113c15c84bb09ae 0x34ec10a499b8d02 0x1bd46b885b50c06 0x3b4072869d0d2e)))) (q (q (q (w 0x1bb435487ad05aa 0xd443ae875903da 0x21242468a7d069e 0x70415c8365089e) (w 0xd9439c86ce94f3 0x337e1b280ed16da 0x28c4239837b14b9 0x1c04384894513e2)) (q (w 0xae41b28cdf05aa 0x8fa52ec44f0382 0xf340cf80ab8156 0x1f0c285809b0132) (w 0x6240b2816302ce 0x1bca04cc871030a 0xd44149837b1a72 0x180423982f1069e))) (q (q (w 0x25ac3d689f11812 0x1c043838709128e 0x109404c80df05aa 0x47c52e84010bb6) (w 0x266c53c81130242 0x23e441d8365090a 0x147444681c10572 0x247c4cdc681089e)) (q (w 0x1a141ac835d1852 0x207417f88a50d06 0xa342384d398d02 0x1f0c2008cdf1a77) (w 0x113c25d84d709ce 0x13cc28e888d06ca 0x199c0c44d9d8d02 0x372e2a9854f006a)))))) (q (q (q (q (q (w 0x37366de81510712 0x15cc20b82871455 0x121453e8d6d03d2 0x337c20080989b9f) (w 0x1474446848501be 0x84204cc83b0a2a 0x6fc01183911aa6 0x1d542fb84731462)) (q (w 0x2645a7828d0dca 0x373c090811f1b3a 0x20741b2844f1b9a 0x14d415c851d111a) (w 0x20ec48f8c290a2a 0x1a0448789050afa 0x2294341835906ba 0x34e4340881d05fe))) (q (q (w 0x367269cc68113a6 0x13cc36780030002 0x12ec340851d111a 0x139c26b87c30802) (w 0x7b453e40038d02 0x176c5f246cf8242 0x1aa43d6898305aa 0x1d743aa8759097a)) (q (w 0x1b3c49a8a7d0f1e 0x32224c1c44f0572 0x28c426184bd1aca 0xa343aa87a908e2) (w 0x2644c1811f169e 0x3734001866d0b5e 0x20ec487881d0afa 0x30a43678365120a)))) (q (q (q (w 0x1a0428e888d0572 0x247c47c899b089e 0x1a141ac835d1852 0x34e430e861f0d06) (w 0x1a0440e82ff114a 0xb5406f8cba97cb 0x1f7c14a86a90ffa 0x266c1a68c091402)) (q (w 0x29742ed8425068a 0x29e40e08113023e 0x23e4341891f17ca 0x30a415c86cf0d0a) (w 0x207428e888d089e 0x1094300499b8d02 0x1d6466f87ad0bb6 0xae436789350f1e))) (q (q (w 0x26469d4a01889e 0x1b3c5008113023e 0x1474446844f0572 0x2b8c5da4a0186ca) (w 0x1b3c1b28b6d19be 0x299252ec44f0572 0x29744c184730b5e 0x1d543ac89950f5a)) (q (w 0x260e1b2844f126a 0x1b940df80230429 0xa345a784730bee 0x260c089811f0132) (w 0xd8c1458a01097a 0x223422782b90d9e 0x15f429a83650a3a 0x311a04cc90f120a))))) (q (q (q (q (w 0x19040c4867901be 0x2abc08f866d04ae 0xd344c088490b96 0x14d42be83450132) (w 0x1b3c4cd89050006 0xd9422782b91076 0x1474446890f10e2 0x1a0c48f8c2917ca)) (q (w 0xe340868511f2 0x2661c480fd1b95 0x123430080c71319 0x1eb4238837b1462) (w 0x1dcc4ca88bd128a 0x113c28f876f0eda 0xa3625d88aa818f 0xa2c3758431018d))) (q (q (w 0x36f403c8152818f 0x272c49785f7918e 0x20ec438823501fe 0x8f414680c70682) (w 0xd0447c851d0a6e 0xe940ff8572818f 0x188c16188c7047e 0x333c4a189cb0132)) (q (w 0x31c48285350afa 0xd9400188a50682 0x2f944878871103a 0x1a14341891f1852) (w 0x35fc2a940038d02 0x1e446340998a9e 0x54c0ef82c5018f 0x154a0ffc2e905c6)))) (q (q (q (w 0x15ca146c38903be 0x23c4fa48bd80ba 0x299a497c8030612 0x260e3aa84bb0cce) (w 0xa4c6c76f0a3d 0x99a001c681122e 0x1e0c37487911506 0x704298870f0e26)) (q (w 0x1f7c699499b8572 0x1c746b7879513eb 0x47c10580ed0d22 0x7bc15c86cf14fa) (w 0xd9422782ff114a 0x245c28e888d103a 0x7bc15c8d8a8417 0x1474446881d089e))) (q (q (w 0x1a0c48f820b122e 0x25ac699471d8cae 0x3fc0ff4a0193ee 0x24146dc848d0226) (w 0x223422781ef19ca 0x1c7445289170a3a 0x20741b286570416 0x1a1447c8683123e)) (q (w 0xd1400186811852 0x7fe28e888c8007 0xc42105cdb30ae5 0x147238ec2050596) (w 0x13cc424451d922e 0x147628e888c9463 0xc4252ec03903c9 0x299e1028681027a))))))) (q (q (q (q (q (q (w 0x2a45b582ef017d 0x139c28f87c30846 0xbbe29d84bb09ae 0x25c3e1843916d5) (w 0x6140c4816702c6 0x15f429a89830a77 0x1db410280df05de 0x1b1c54787fd128a)) (q (w 0x260e227848d0eba 0x193c04a85cd0cd9 0x110405087c30176 0x2dac46384bb0872) (w 0xbbc08480f70f1e 0x113c24689450eda 0x199c532846e85df 0xb7c558446f8976))) (q (q (w 0x15f429a846f0a76 0x260c682806505de 0x1b1c4ca8a8f0ffa 0x123441d875d0eaa) (w 0x113c1b08a67023a 0x1a0c614890f0006 0x814340868511f2 0xc22c88a485df)) (q (w 0x1a1447c88c5122e 0x304c3fe44598d02 0x2124254834d0342 0x37c17182c3023a) (w 0x21c446289170cae 0xd3408e8a3088df 0x12a63fe88711826 0x194429dc3531665)))) (q (q (q (w 0x11bc543883b0952 0x247c61482ef08b2 0xc34288f90d06 0x1a0428e42ef8d02) (w 0x11641a282ee88b3 0x116603283bc85df 0x7fc08e81ef1b75 0x247c61489170006)) (q (w 0xe34082ef0d06 0x7fe4e08db1127d 0xe746d542ef8dae 0x12a61c18a5a88df) (w 0x1f0a150c2a115d5 0x6140c481670136 0x31e04280c68137 0x147632784d70cd9))) (q (q (w 0x2fea2e6c1e91621 0x1ea42fe46678af2 0x21265858c1a8daf 0x122213c4270a49) (w 0x276a024c6e50eaa 0x34924c1ccf90e22 0x25c1ff45d78bae 0x17241c184e70882)) (q (w 0x296e0dd82d09463 0x2812532c101193d 0x160c2374a058b1a 0x299e1f38b2088df) (w 0x324a53cc30f178d 0xdac4594aaf861e 0x2ac631b8bc09167 0x328a037c36500dd))))) (q (q (q (q (w 0xda46444aeb85fa 0xfee17e83fa9617 0x16a2343c59f0d0d 0xda429c45a98b3e) (w 0x175e2d085d68a73 0x99a325c34f0c95 0x22cc42d42678382 0x2c461b28dc290b7)) (q (w 0xb8a590c3491395 0xd2408684e516d2 0x96e078825a9667 0x2d3e4fb86e904cd) (w 0x19b24c9c4ff1325 0x17546a54b698c4a 0x10d40074bb58bb6 0x1aac35e4bc1887a))) (q (q (w 0x2f960b3819a978f 0x2ada5fdc1bf05a9 0x14ae08e852b0c2e 0x1c3617b870d041d) (w 0x1162604c1ef1219 0x169408b44598722 0x10d463c4c4789e6 0x64007837498f3)) (q (w 0xddc6774c89802a 0x6d609481b4993f 0x122a651c08f1035 0x278c4ae4cbb894a) (w 0x26b422b8bb492bb 0x257436b4ccf891a 0x337e49581488daf 0x28b404c8039138d)))) (q (q (q (w 0x14d4272857d070a 0x271e01c84828133 0x1492672c38d135e 0x11544e44b819702) (w 0x24c085818899df 0x1414054819e9a4b 0x14d42be8a2c9a73 0x67c20780c09a77)) (q (w 0x1d6c2454d538152 0x134c27087c28eb7 0x35fe13c823e9adf 0x2e1215dc2bb05a5) (w 0x17344d64d8b88ae 0x367647a873f0b9b 0x231a542c0f91509 0xd446c54dab81f2))) (q (q (w 0x2514659873f091a 0x3672659c11d06ca 0x13cc08e894512d6 0x2cc638b8b309b17) (w 0xa246cecd9b0339 0x33a26d8c411081e 0x16bc6c585110f4e 0x5428e858b074a)) (q (w 0x108c341891f1b62 0x260405d80c1012e 0x231c0fe81f70142 0x13946928a85055a) (w 0x6843fe883b068a 0x4740a5814900ca 0x23e400188db10e2 0x158465941f78d0a)))))) (q (q (q (q (q (w 0x23d42bf804d120a 0x278c4a28d8b0e7e 0x13cc0fb86bf0d7a 0x81408e855911f2) (w 0x24c434086850572 0x123422b8db683ef 0x7b41b284f3069e 0x251467182b905ee)) (q (w 0x1afc35e89e3128e 0x23d22bfc917023a 0x1c044a2896b199e 0x241448f81c105aa) (w 0xd1404c86831852 0x15fc0a58d4300d6 0x236c446868511f2 0xae40fb811d0006))) (q (q (w 0x204a04cc9310d02 0x13424841f79a76 0x1a0404c881c8aff 0xda41b5848a8133) (w 0x1340e08aa886d3 0x33ac5da890500d2 0x113430a848106ee 0x13942468491135a)) (q (w 0x25ac4a2800311b6 0x7040dd800486d7 0x32cc02688f4800b 0x13cc08e89450e7e) (w 0x1c5c3ef8a088917 0x13cc08e8ce312be 0x53469282fa9263 0x2e140208045118e)))) (q (q (q (w 0x231c0208bb4829b 0x1f7c33a8481006e 0x29f438b8611089a 0x6240a682f714fe) (w 0x24c41a8883b150a 0xd9408e848b0d7a 0x1a1447c84f30572 0xd1448f8559040a)) (q (w 0xde00188db09ca 0x1ff41b1829d0679 0x24c41a6883b151e 0x1a1447c8345023a) (w 0xc43888db09ca 0x23e4279836b0d7a 0xdc188888d0d0a 0x39c08e80df123e))) (q (q (w 0xde341809901c2 0x47439f857f1965 0xdc4524099928a 0xae400240378d02) (w 0x10e4210400586ca 0x12320a6c0a9073a 0x122e27b836b88aa 0x7de0dc81c103ed)) (q (w 0x20722bfc4571a29 0x297a498c681006e 0x2f2504c35103d6 0x104400a40bd8142) (w 0x48459c43ed87da 0xc261848da49553 0x1eee3dd8adb05b1 0x206256dc6f71731))))) (q (q (q (q (w 0x1c0c6104b398572 0xddc5b847038292 0x65c514819e970b 0x2a3a514c0a71aa6) (w 0x3541644b99823a 0x32b206ac6310902 0x1e2437686a9004a 0xae40e08a431836)) (q (w 0x1854612448183de 0x14ac30c8ab705ee 0x290e1bb8a768a57 0x2502612c0530785) (w 0x4742954941820e 0xdca614c1ef0a57 0x117c5f44cb387ba 0x333e65f847d02aa))) (q (q (w 0x120c094812506dd 0x4042728cbf199e 0x33a6054819c999f 0xf0268ac1ef1401) (w 0x2cac3a24d53873e 0xbfc5924da5966e 0xda42bf8d44964b 0x25ac4a28b8086d3)) (q (w 0x19d413985e29703 0x351630889370bc7 0x304a6d9c1010905 0x370e1a68dbb8586) (w 0x372e34b86d10345 0x373622084391b19 0x34526e7c62b0aa9 0x175451f4dd189e6)))) (q (q (q (w 0x23c2ca83c49ba7 0x47c69b4dd5870a 0x39c070869e9a6f 0x302e21c8c0a9baf) (w 0x1b7a6ecc10d07f5 0xe141df46df8e66 0xb3460d4ddb8b2a 0x17a40578288859b)) (q (w 0x17a62ca8a2c815f 0xeea6eec00f06e5 0x34526efc3c500aa 0x10fc0074de189d6) (w 0xe542484de3886e 0x115c427411b8236 0x2ba41788562909f 0xa546a6456393ee))) (q (q (w 0x3536156836295d3 0x22fe33688bf05cd 0xb9a6d4c6411b51 0xe342aa454d8a9a) (w 0xfd445f4de583be 0x120c313862f124e 0x139408683490d6e 0x5745f980308693)) (q (w 0x4e62f281388063 0x15b235bc0eb0291 0x17c412748bf8b0e 0x93e11783cb087e) (w 0xbda2f8c1eb19f5 0x38407385f11186 0x7cc60b4cfb8572 0x268c6494c1786a2)))))))) (q (q (q (q (q (q (q (w 0x802649c13d040a 0x379e2b7856d00c2 0x37a630e86231631 0x12526f5c61f1481) (w 0x1e0c5b84ded8736 0x215642a8cac9bdf 0x20ea6f6c5011bd9 0xcc04e4df18a06)) (q (w 0x356a019c187030a 0x2f146c4836f172a 0x356e00a8019001e 0x36265cd80031939) (w 0x18dc24a862b0aed 0x37d631584949be7 0x143a38dc61d0e35 0x37de24b849b0966))) (q (q (w 0x19f627a85db0cf9 0x3a40a7802308e9 0x1dbc4ca87790d8e 0x7d41ca852a9bf3) (w 0x1f5c10387d883eb 0x14c469685d515a2 0xce464b42078b62 0xcb452d43398ca2)) (q (w 0x188c31784948a57 0xdc41b9849494b7 0x13145c68760992f 0x10ac3374b8d8976) (w 0x37ee2bd85528cdf 0x6ca2ebc5d70bf5 0x1da427d4dfd855e 0x1da626f8c6e89f7)))) (q (q (q (w 0x11c2637c0e51a81 0x5cc5f34d4188a6 0x125c20c80b11436 0x4c281819f0336) (w 0x37843714dff846e 0x84c436819f1bc3 0xd8c14582b30172 0x1d1411d81ef00ca)) (q (w 0x37c0ad80130112 0x5c401830d02ae 0x14240584089801a 0x8dc00981970336) (w 0x1a2464982b48163 0x224058817106c6 0x1a040ab8875098a 0x37fc42c8871061a))) (q (q (w 0x208c11b8231069a 0x283c00980170ef6 0x2102044c803001a 0x344018a0f1926) (w 0x200a044c08919f2 0x1940ad40b19926 0x2e6401828b0426 0xb4c436853d12b5)) (q (w 0x55c43a80df0d12 0xc3405c88030d02 0x2c43a281ef10e2 0x1c5c4f186e90fbe) (w 0xae4044870f0e26 0x345078013002e 0xecc24d40899006 0x18d4562815b0163))))) (q (q (q (q (w 0x28b205cc45b061a 0x5c60db81b10b1a 0x3440180b9118d 0x2243b08013002e) (w 0x3400b877b141e 0x2992044c8030026 0x21c418681570026 0x285a05cc4671006)) (q (w 0x214c523423b8976 0x16743af874503de 0x4c00680170b22 0x165c3bb42b58572) (w 0x4c0068017056a 0x4c0068017118e 0x217205cc0b90226 0x21d43a289f9145a))) (q (q (w 0x1a24340892f10da 0x3400b80b910e2 0x2e60db81b10026 0x1a2431f8dbf1b5d) (w 0xbdc4cd885d0b22 0xae40db81b10462 0x1d1a15ac1ef0006 0x21b423884f31402)) (q (w 0x113c0ab868901be 0x200c3458859098a 0x44c0f7800310ea 0x3400b8745056a) (w 0x22405c88510026 0x2242ce892e8113 0x2264018871061a 0x22442282ff1775)))) (q (q (q (w 0x6c456c40899006 0x8c42a885cf036e 0x147a05cc1b70362 0x1bfc14b423197aa) (w 0xece1a88686856b 0x288229ec9670f5d 0x3342ae45978b5e 0x12fc5e440cd8abe)) (q (w 0x3400b88c68dff 0x164405c48038026 0x208e1808bba8173 0x1d7a422c60f1099) (w 0x17cc43a80b90b62 0x200c009800d002e 0x1c045a78706909b 0x320c43048518572))) (q (q (w 0x16740d9828b15a2 0x200c18584f31006 0x14cc20b8bd28367 0x120443085870c66) (w 0x4c00680170e8a 0x1dea11bc237036e 0x167418581b30caa 0x1d7c41187af046e)) (q (w 0x1a0443a80b9109a 0x4c00680170be6 0x29c460f40b99006 0x2e434588588367) (w 0x39c07087648173 0x3405c88c6846f 0x325a05cc013002e 0x18d4463480389d6)))))) (q (q (q (q (q (w 0x38c074869c9047 0x214e343865a909b 0x17ba42cc4ef09ea 0x21862b9856d0502) (w 0xdc44308587118d 0x2e41e983751046 0x340c11e48758be6 0xc0431f83630436)) (q (w 0x16b419a82e1066a 0x18c43e183010d02 0x208c1a6837306ea 0x2e41ec83cd07a6) (w 0x16741e88744847b 0x1f7c3ec8717026a 0x125431f84eb15da 0x208c05c837306e2))) (q (q (w 0x190c43a877d0baa 0xadc18086810ed6 0x33211ec8c7047a 0x208c2c443358e52) (w 0xf341ec83d30f86 0x1e444fa43d18172 0xbda2c4c7130e2e 0x16222d6c2b910d2)) (q (w 0x7bc2d68c9709d6 0xdcc1b883d10e8a 0x1ebc43a877d1046 0x1daa11ec0b9047a) (w 0x14f21e8c9330d02 0x349c3a2453d8602 0x211c58b85930efa 0x1ebc5c6863f142e)))) (q (q (q (w 0x1a043b5864312ce 0x1f5c38b894d0a7a 0x126c08983d10fbe 0x8f41b9837106de) (w 0xf4c3458c610c6a 0x200c05c83d9079a 0x8f646380b90c6a 0x29021e8c58717a5)) (q (w 0x1a2c3e1453d8b22 0x2e41e683d307b2 0x2a74422874c8b5b 0xa54301463188e2) (w 0x574045801b0862 0x37c0758caf061a 0x7045ad87a90c62 0x14f4262875f0b62))) (q (q (w 0x1d846c4844f0ed6 0x2e6c1b783750be6 0xf4c2d68c61047a 0x6e05c83d9079a) (w 0x285c485860f10a9 0x16b62d881c10e16 0x17cc32b853d0ebe 0x11fc06f83cd06ea)) (q (w 0xdbc1b9847b0976 0x1daa318c01b0172 0x6c23d863109ca 0x231c05c837306de) (w 0xcb40e28d8e8037 0x2342254631958e 0x167434583bb0782 0x17cc00d87450f86))))) (q (q (q (q (w 0xf4c1ec837106de 0x1d8200dc0b9079a 0xdbc3a0805b0cc6 0xf6411e8b9b06e6) (w 0x1ebc05c83cd07a6 0x18cc1e847418036 0x27dc523877d07a3 0xdc43218a170f8a)) (q (w 0x14f43af87410e8a 0xf4c1ec86570f86 0xdd405c836f079a 0x1a2c63047418be6) (w 0xdcc23d8761098a 0xf641e683d306de 0x231c3a084bb0172 0x1dac3318d888e83))) (q (q (w 0x8f41b9836f0e82 0x2e41e683d307b2 0x314a00dc01b0f5e 0x13f4629423d8a02) (w 0x198e6768a4087b3 0xfc40f0802f077d 0x1d06520854f04b2 0x1bd45d485db0cf5)) (q (w 0x1a7c34e86970e72 0x176c4d2467b8986 0x1d36082847e8d3f 0x1d8603b80830ef5) (w 0x24fa05ec0750179 0x2f620d9c44f0366 0x20623bdc587073a 0x200e4f1894d146a)))) (q (q (q (w 0x79209cc3a70271 0x7922a5c03d0a96 0x7bc3ab4823870a 0x208a422c11d0eaf) (w 0x120a411c47b1846 0x152e2a5859114ba 0x30e2434c03d138d 0x208c2a58875870a)) (q (w 0x30da2a5c86903ca 0x141c646482390ea 0xb443098b1290d3 0x1e243c386a90f9a) (w 0x11fa43ac5b11836 0x4bc434492f88b6 0x22f645e8bd2938f 0x27d627184d5001d))) (q (q (w 0xe9e31b83a715e9 0x60251ac5310fd5 0x5b206cc0d101b2 0x117c5ee416d8962) (w 0x299619585f094bb 0x28d201cc03900f9 0x13f4646407d8382 0x29c629a8dfa946b)) (q (w 0x11f21c3c3870e99 0x9dc6b5474d89aa 0x28a60508a2b1452 0x31f2562c4dd0a59) (w 0x90c16c43418682 0x16446424243848a 0x17e257ac89b15b3 0xe6c00745f989e6))))))) (q (q (q (q (q (q (w 0x10443bd4b4f972a 0x1dee45f88610796 0x290211dc94d0475 0x3f46194b5b8712) (w 0x2e562ed8da6971b 0x2bb25cdc1011799 0x1ca43788ba90c92 0xcd43794bbb8e5e)) (q (w 0x2f2634088a6866b 0x7bc6dc85891935 0x4c40978c9697ab 0x4d44214bdd97d6) (w 0x102427d48438e2e 0x285c615889a89f7 0x1dbc3b6894d12d6 0x1e4078801a9867))) (q (q (w 0x2c560ad8b1502ae 0x30ce5e486431865 0x2c54413878b0369 0x2bd20dac6891146) (w 0x30cc28f8423142e 0x2f7a57acbc90c86 0x227258ac4c5089e 0x314e1c883a10d92)) (q (w 0x202c2ce85a710ed 0x18d4581863f113a 0x340c44d88a30b62 0x293c28f4c859792) (w 0x10c45de4a4f898a 0x1f125dec1a1151e 0x17c2646c7d11932 0x6e45704c93857e)))) (q (q (q (w 0x325e14a8d0e95c3 0x131c54a8d651615 0x2aa40f48af515e2 0x326c44a84550722) (w 0x24d424688f512c2 0x2f245ea889d113e 0x2d5a4b0c11d09e6 0x14cc589852f1a3a)) (q (w 0x339c61585d31136 0x257c3ee834f06a2 0x2f24321889f14da 0x37c6a1495f89e6) (w 0x131c45d847d1616 0x1c5c57a87df0976 0x225422684550722 0x24d424688f512c2))) (q (q (w 0x1af43c087a712be 0x2f5444e8d8b0f8a 0x227c344863d1146 0x13cc18588771792) (w 0x22941868807023a 0xd3c1a88b5692bf 0xbe464982f4952b 0x2a5449987df0e2e)) (q (w 0x224432d865f0b7a 0x19e2589c643113e 0x1db42de896b152a 0x190c5db8ca714f6) (w 0x12ac1bc8b529927 0x1b2c30c815f08da 0xd442f886f505ee 0x854149892882bf))))) (q (q (q (q (w 0x147c203815f037a 0x1dd44d2867916ea 0x1c5c376896b1352 0x1f443e287cb0f9e) (w 0x324c0a2813f1626 0x21dc321889f1122 0x3a40718bc90616 0x57e452830d100e)) (q (w 0x16e454a813f05f1 0x196c32f8bb703de 0x25346198717113a 0x30ac3ef87d713c2) (w 0x57c44d86891146 0x21dc5e48643113e 0x225c18688070616 0x20220afc8a512be))) (q (q (w 0x22743c285410a5e 0x16c450b82070f96 0x12ae5e488770c86 0xddc669889b1252) (w 0x37c0af8895125e 0x22944af88970616 0x150634488a482bf 0x27dc62985870775)) (q (w 0x1f141bb889d0846 0x285c255820712a2 0x190c2a088a30b62 0x229418588771792) (w 0x2252255c95f112e 0xe4430a8af508e2 0x202c0f78b830abe 0x253409a89e1113a)))) (q (q (q (w 0x30ac3eb87d9132a 0x12ac44d86891146 0x21dc5e4864302be 0x22944af88970616) (w 0x116c4f4882682bf 0x275c61180f90f5e 0x12ec262889508b6 0x2022255c6351792)) (q (w 0x13ac1d084950c56 0x225c255815f0c6a 0x1506452830b12be 0x19dc3ef88430fb1) (w 0x1eb414985fc8d97 0x196c21587cd16a6 0xd3c1a886871442 0x1a24451880b0d96))) (q (q (w 0x13d42a0889d03de 0x225c255815f09de 0x2244185887712be 0x22945e48643113e) (w 0x1a1c642865a82bf 0xd3c44884ef09ea 0x2f2432186cb06a2 0x340c44d45419146)) (q (w 0x7bc5e48541040e 0x201a255c4ab1146 0x6d43e287a712c2 0x13cc6dc8d150b12) (w 0x229445184ab112e 0x229434481ef02be 0x12ac344880a8957 0x2272255c8a50ab2)))))) (q (q (q (q (q (w 0x22940af84ab1606 0x15061178cb48957 0x25ac3d7cbbb0199 0x23464f482793ee) (w 0x28dc3f48b7111ea 0x1f6421888070f06 0x339c60781b50fae 0x190c32a889709e6)) (q (w 0x22742f9880b0b62 0x21dc44d815f1906 0x16744528bc90956 0x6d62558877114a) (w 0xe144cc8a811bd5 0x18d444b805b112a 0x164c31f861f0c42 0x195c44f85f3036a))) (q (q (w 0x21dc0af88a51792 0x57e45289290956 0x6720dac5ab1265 0x4740da44ab82ce) (w 0x1a2c44c45ab89e6 0x3720afc8a502be 0x18dc09c47e9858e 0x201e66f85268273)) (q (w 0x12521dbc3b70905 0x9c077480b88b6 0x202e31a880a81df 0x30dc1c2862b0a79) (w 0x103440584e89087 0x157243bc3ef07aa 0x113430a84950722 0x15f414085728abb)))) (q (q (q (w 0x17bc31b83a10a6a 0x2145f445eb8bd6 0x22561e58c909123 0x19e209cc5790271) (w 0xea461a45e38bc6 0x1ec1cf8dda8753 0x22661c289ea912f 0x1ea23dfc1050f7d)) (q (w 0x27142fd489b9bde 0x11e40688370913b 0x2d2223cc80b1882 0x135452c416982d2) (w 0x11ec06984b8913f 0x12e626a899681a7 0xa743538acf1535 0x308c23c89d69147))) (q (q (w 0x226c2fe447988b6 0x2296095815a9137 0x35fa494c4f31701 0x4ca190c32104a2) (w 0x110405e495f88c6 0x1a9c1a98d58817b 0x265e6bb83fe92c3 0x11cc23883e71aa9)) (q (w 0x27ae23284ae938b 0x21b2517c465145d 0xdba0b8c0b902e2 0x1dda4d7c553135e) (w 0x26bc0ef87778036 0x2e605c886c935f 0x1dda436c4e10cd9 0x23aa52cc0f70212))))) (q (q (q (q (w 0x11ea540c8db0006 0xf4a54dc45d09aa 0xf1257ac0f5020a 0x2c4e1c0843f887e) (w 0x368a5c0c3151b69 0x6a36fc3990dbe 0xba40ef82e3058a 0x24cc13989a49777)) (q (w 0x133c26c87c29793 0x47453782f897d3 0x5940ce4a6f889e 0x30ce45180c29857) (w 0x5a261acdfd0171 0x18cc45f4169858e 0xce61a98338917f 0x227a1ecc46107b1))) (q (q (w 0x18dc5ee489f88ba 0x21de207887697bb 0x1b7a5c0c59f1701 0x168456d404d809a) (w 0x99e15c82668dbf 0x133256dc3dd1ab5 0x104c6d844cd87c6 0x1dee319877a8827)) (q (w 0x229a629c40916a5 0xbda642c81f01d6 0x35ea648c2b90606 0x324e236847116ca) (w 0x18342b782771bcd 0x15be48c8c9284ef 0x58c649c00f0eed 0xc144e74c9982ce)))) (q (q (q (w 0x28dc2464c9b8c6a 0x2bb44c587d9027e 0x2b2a09fc4f30baa 0x151c47e4c9f8202) (w 0x89c1bb83850372 0x1a1c04682ad0782 0xe4430a84550fea 0x2dd45e488bb18c6)) (q (w 0x1e143ba88f5091a 0x1f2c3e7894512d6 0x13cc08e88b90f8a 0x23d4026873e994f) (w 0x136279811d128a 0x3084046860902bd 0x2d5447e8c3701be 0x318c3fa8d4d0652))) (q (q (w 0x2dcc02687010eda 0x190c33c8ce7069a 0x13cc310861f040a 0x273c32a88e3194e) (w 0x243434588f10b3a 0x13634089110d12 0x23f42a3c5b10a8d 0x89c1bb83850372)) (q (w 0x1fd404682ad0782 0x123463183910c2a 0x1e0c51b877511ea 0x1343eb87d90fba) (w 0x1954471811d09e6 0x243434089110b3a 0x13634588f10d12 0x267218bc317171d))))))))) (q (q (q (q (q (q (q (q (w 0x182631b85350afa 0x2f24cec1031ae9 0x2540c340bd812e 0xd544c08acf171f) (w 0x8c00f87ea994f 0x341c529821110a2 0x70429882b903de 0x31ce07c8c72803f)) (q (w 0x15b40ea83ad04ed 0x35f433385350c6e 0x314c24642778af2 0x251c4a28c1f19c6) (w 0x3a40a543ad823a 0xa142f6456d80d6 0x101c20289a4850b 0x15e615689e4880f))) (q (q (w 0x1b2a2f6c51512f9 0x99a333c1ef0baa 0x844389806b0f22 0x27960e08d0705ee) (w 0x278c65680e704cd 0x1c4c3c886e90e1e 0x314e26e8c2c84cf 0x3202657c769169d)) (q (w 0x133c60a4c8182ce 0x6843ff44cf88ba 0x337e2ad89ac996b 0x61c0cc84ad09d1) (w 0x1b1c3bc892899db 0x17b449149298d7a 0x40c079876a8bdb 0x4740f78c908207)))) (q (q (q (w 0x248c1868b169923 0x14943388600962f 0x2b72338c76d0f4e 0x35c4178860f0b6a) (w 0x2dd433e86750cf6 0x25144b58a091622 0x1a5c3688671128e 0x13cc36780ed01ca)) (q (w 0x2b8c0e082b9089e 0xbc639c85db097a 0x19c63008d371ae1 0x25ac3d6893516ea) (w 0x1c04383837b128a 0x176c1788cad1356 0xae42278ae30e72 0xbc625e81c109e6))) (q (q (w 0xdec4a283691269 0x2db465689ab0e02 0x70415c844f0d9e 0x14bc541867086d3) (w 0x1dec2ed87830f5a 0xe64660876f0ee6 0x24d40eb8b750722 0x119c4a2896b1362)) (q (w 0x161c27985f3089e 0x3942188dca83af 0x32b4668852101da 0xbc40eb87010eda) (w 0x2c5c48383690e6a 0x248c464891b027a 0x23ec27986cf1222 0xae4447844f0bda))))) (q (q (q (q (w 0x52c10489c083af 0x29f43ae86c70d52 0x321408e82f1926a 0x113c27981d7103e) (w 0xae444785ed11f6 0x3ac17841d7914e 0xbc615c844f023a 0xda648d80ed1a91)) (q (w 0x26ac16a837b10a1 0x217c17b811d06d2 0x14fc44781ef1336 0x27121b4c44f0572) (w 0x27c442f82110046 0x1c1c38489470dd2 0x7bc4d582d50e02 0x19c622782b90a7e))) (q (q (w 0x1ba33dccc51245 0x1be108820f052a 0x1b8c4a3867b05ed 0x3ac07680e500de) (w 0xda433880df190a 0x75c29f888f03de 0xda622788a70572 0x13cc50087471389)) (q (w 0x47c186815701be 0xae429f81ef0226 0x70422785ed11f6 0x333444781bf1246) (w 0x17b447d82b903de 0x324229fc88f089e 0x70429f881f190a 0x232448d81d706d2)))) (q (q (q (w 0x248a0ebc8a7111e 0x75c49083698d12 0xc04581891083af 0x2f5229fc92303ae) (w 0x2484338c11d09e6 0x14fc44785ed11f6 0x1bc2e0436986d2 0x1bd40de8543041e)) (q (w 0x1e4434e82f91a7a 0x1d6416082bf0e2e 0x246c49a8a7d0eba 0x1b8c1b481ef1192) (w 0x2a0c227874716f6 0x14fc298888f0f02 0xb140428d5e857f 0x44c0acc7c102b2))) (q (q (w 0x207c07f8923060e 0x1e622e0c1d706d2 0x170453e82bf0582 0x2a0c0f7844f1192) (w 0x241c298888f0f02 0x4843f142bf8a7e 0x3fc0ac45c1872a 0xc1c15f873f0226)) (q (w 0x75c4918369103e 0x7bc48385310b82 0x566227853f111e 0xa340ad8d6102ad) (w 0xc1c2c88acd0c3e 0x75c4918369103e 0x24820acc11302b2 0x223c0f786891a66)))))) (q (q (q (q (q (w 0x1f743ac87911246 0x14fc0ac893514da 0x62c2f688fb09e6 0x18bc58441599236) (w 0xe143a0418b8f7e 0x153a0ebc5351a76 0x1daa15fc3831b42 0x2b22183c12d024e)) (q (w 0x41c0ab815d0316 0x1864179410785fe 0xbce0968c548317 0x41c46e815911da) (w 0xbc3b5436985fe 0x20f40958b4b02a6 0x564476833f1aea 0xda4081810711ba))) (q (q (w 0x285c1bf410385fe 0x97c1fe85d0820f 0xda62798bc882a7 0x30321fec6ef1125) (w 0x17c3bb453f8b0e 0x17060ad878b19ee 0x2724395864516dd 0x2b8a2e8c3e10dea)) (q (w 0xbd22f6c5b10dfe 0x19ee4a389451446 0x125c1d1808b1a35 0x1bbe3738ae88cfb) (w 0x13a61e583d509d1 0x152e23d854b19a9 0x18ac61c802f1459 0x1314227846c8e57)))) (q (q (q (w 0x147c1f2865a8e6b 0x112459543e5898e 0x15f40eb476b8566 0x1e660138d5483af) (w 0x30c21bfc72506fd 0xf745a747259bea 0xb140798c4a87bb 0x1f061f38a9281e7)) (q (w 0x52030c0610781 0x1c9211ec3d9047a 0x2d1a1ecc6370742 0x28a43af47258252) (w 0x65c0b28163047e 0x1f8e04a872510ba 0x1d7c22e832301b9 0x29c0508847047e))) (q (q (w 0xc8e42e81970152 0x211c44f8325047d 0x21740548193014e 0x1fe20c9c097012a) (w 0xcdc353828903d2 0x2722192c85d159e 0x19741f284550496 0xb443218a7d16ea)) (q (w 0x57c48381e90572 0xcdc35382630512 0x23fc567833f068a 0x1f1419488b510ba) (w 0x92e192876d0e02 0x28dc246844d08f9 0x100420d824a864b 0x1f6423e845d108e))))) (q (q (q (q (w 0x204c089817f064a 0x64c0ce84eb0e4a 0x25404981790646 0x211a0bfc09702ea) (w 0x1d7a125c4ff0a0a 0x5fc4708131025e 0x64c0ce824b11de 0x24c04b80950646)) (q (w 0x211a0bfc17502f2 0x5fa0c9c5090a0e 0x5fe04a885d1302 0x23f2191c4d512c5) (w 0x220c10086710aee 0xc9615982ad1206 0x23f434486711205 0x8045e185770622))) (q (q (w 0xd8c04688131106 0x1d7c16383250182 0xc9c11c88e111de 0x19c444143259026) (w 0xacc15688fd1206 0x14402e80c10aee 0x65c3928813064a 0x23bc0b28de9064e)) (q (w 0x33bc53e432591c2 0x240c15c8cb90856 0x2414625868902be 0x1f143b6834f0a3e) (w 0x204c32187f9036a 0x44c39280db120e 0x2a140cb84bb09ca 0x7a4029875f02c6)))) (q (q (q (w 0x1a9c13180c10512 0x23bc4708325047e 0x64c20d840f082a 0x22d447f84eb0496) (w 0x211c05484010126 0x260404b817f0646 0x302192c85d012a 0x1d7c028805d0826)) (q (w 0x67c3538163066f 0x26041928c2b033a 0x217419188470152 0x5fc0498097012a) (w 0x52c10482d4864b 0x1c5c36386a905ee 0x219418587df1106 0x330c49389070d1e))) (q (q (w 0x92c47782b90c0a 0x211c25a819311c2 0xc2c3474209881e 0x330c3388b9f1106) (w 0x104e477885d1206 0x1a2430582210621 0xc9c2bb88fd0826 0x824144823f1bd2)) (q (w 0x5fc42e80c106c6 0x2540f3817b01be 0x204c02e805f00a2 0x4340af824b0202) (w 0x64c47081970226 0x3e43af80a1033a 0x25c192816f0126 0x23f42c38c5682f7))))))) (q (q (q (q (q (q (w 0x240c4418671120a 0xacc1568de9064e 0x23bc470817b0d4e 0x65c125819300be) (w 0x5fc04b885d033a 0x284080881302de 0x24c19280f90ebe 0x17e04a885d1302)) (q (w 0x78c17483011209 0x37c6c9833f07f6 0x131442e811d0f1e 0x25409e8003120e) (w 0x64c47084eb0126 0x234404b824b11de 0x1c43af416f80be 0x92c0cb87e302c6))) (q (q (w 0x204c39280970326 0x1fa2038c09302de 0x8fc3af84b301e2 0x29c0508191108e) (w 0x25c04a885d0152 0x24c0b788130e4a 0x5bc4c0807082df 0x211a038c09510ba)) (q (w 0x59c0b186a7066e 0x25c0ce8c2b033e 0x2544c080710126 0xb1c58c407190ba) (w 0x8fc567875f0ca6 0x2a405380a1108e 0x25442e898100e2 0x2602038c093012e)))) (q (q (q (w 0x2b844e0416f90ba 0x1c3c4a389e3153e 0x9bc3e089c882f7 0x1f4433b8b9108ea) (w 0x1c24354896b13e2 0x2a2a0bfc6430e02 0x255c13080290b5e 0x4640bf89c10372)) (q (w 0xcac0bd82f514be 0xaa432182b90d32 0xb940be890711de 0x22d447f84bb09ae) (w 0x37c1a680c500e2 0x3dc0af80f11026 0x90425080f911a2 0x2174423816f194e))) (q (q (w 0x7920b7c0a902c6 0xfe40618261011a 0x329c56786a707de 0x1c442e898106a6) (w 0x58c07b816f02f7 0x2b3c0c0416f814e 0x1c442e80a702de 0x103c423416f82c6)) (q (w 0xc8425680bf07de 0x5fe42e81810306 0x64c676800311c1 0x23440cc80710496) (w 0x2fc13c817a8323 0x5fc0be819107de 0x3dc65380710332 0x5bc0cc817f01f2))))) (q (q (q (q (w 0x5be0b1807110ba 0x3640bdc355159d 0x5be038885d02de 0x60c25683ef108d) (w 0x65c05f80d1081e 0x2b3c053829d033a 0x5bc0b1807110ba 0x240c2fa89a482fb)) (q (w 0x1dbc28f89050d12 0x2a743a3899512d6 0x219a0bfc64308e2 0xe4447e8d2d15de) (w 0x220c481849b0a7e 0x64631a830b0d12 0x24120c9c4070a3d 0x142c0bf86150322))) (q (q (w 0x241c47784eb06c6 0x24dc45d8b5282ff 0x2824695851e8323 0x1f7c3ee87170eea) (w 0x22d447f84510322 0x24120c8c699065a 0x25ac69688fd0a7e 0x142c0c884710e8e)) (q (w 0xab418989031106 0x241c0bf86a70566 0xf7c1f784e711de 0x2a442388d105ca) (w 0x3e406b83f309d6 0x12ec256815f01be 0x25bc0c0819b032e 0x5bc0be80d9030e)))) (q (q (q (w 0x1c6038885d02c6 0x2a744ca85f51319 0x30aa06bc4c508e2 0x36635382a91302) (w 0xea20b7c40315d9 0x16ec1eb417d825a 0x7c652828b048e 0xae468681ef0902)) (q (w 0x2c0c486417f8c86 0x244c1b2830d02fe 0x1a04490868b11ee 0xc3458141918d12) (w 0x1e2c2e08b9a83cb 0x222c2ce8ca31596 0xc3409e85370322 0x1e45f741918d12))) (q (q (w 0x3c40928ac08497 0x1e2c41c824b0eee 0x240c5f686210c46 0x646344830d0322) (w 0x92c13cc1250eed 0xa7619f815e8513 0x3cc3bb80ff17e5 0x57c5af8689053a)) (q (w 0x2372079c191061a 0x2e020c8c8ed02b2 0x6d432d865f06d2 0x1e3c08b87cf0fba) (w 0x370c625431189e6 0x68406f87fb036a 0x13142798bdb0f1e 0x113c08e80b90602)))))) (q (q (q (q (q (w 0x340c003888a8643 0xc8447483259936 0x1a2c47b43218602 0x1a044908321064f) (w 0xc8640d815f067e 0x312a192c4850649 0x1fec086833f1b76 0x7bc3fc86bd1732)) (q (w 0x23d219bc0b90602 0x376444543a98ab6 0x6d41a68839066e 0x23a4279811d0172) (w 0x2484581890d064a 0x236419383010d02 0x57c344881b0642 0x1b414c432181e6))) (q (q (w 0xc3268158864b 0x1cfc3e2432781d6 0x12ec2d781ef0cb6 0x34ec2a58557121a) (w 0xb5448181b9070a 0xae444582cb195a 0x362c60487f8866f 0xe546a243d789e6)) (q (w 0x1b3c53f87df0802 0x1a5c2f88717178a 0x33ec3d283231432 0x1bdc06f80e101ce) (w 0x1c0429583370de6 0x23641a8834f07ae 0x47417881b51072 0x222c460891309e6)))) (q (q (q (w 0x1dda19bc6430572 0x27a465b8c23150a 0x2a7a1ebc45b1796 0x1f143b683e50b7e) (w 0x230c35543f3898a 0x2ab465681bf07e6 0x1e741eb88d901d6 0xd441a786f30dee)) (q (w 0x23044898a3b1072 0x222c15c852b0c86 0x32b4148823687e7 0x24344f089030382) (w 0x244c0f781ed03d6 0x222c15c852b1182 0x25343e08474846f 0x272417b870f132a))) (q (q (w 0x2a3431584990226 0x13bc27a86990656 0x230448983f309d6 0x2ab40dc84c50a56) (w 0x23640758cad1206 0x222c321883907ae 0x27844868ca50572 0x23640758cad1206)) (q (w 0x222c11b883907ae 0xcdc47486430572 0x27245d38192846f 0xcac3e084510dea) (w 0x1a6423a8cb908e2 0xf5c46c80eb098a 0x1dd43e88a091072 0x1aa44a3896b13e2))))) (q (q (q (q (w 0x23a411b87010e12 0xd7431e863b066e 0x248432188c11226 0x1c820c9c88b0d02) (w 0x20e211bc4c512ea 0x7c411b88d907ae 0x244c581890d122a 0x1ba4380896b0c86)) (q (w 0x18d438489f10e0e 0x222c68189030382 0xa462628470846f 0x32e466884330de9) (w 0xf94380896b06d2 0x1c243ba864309e6 0x17a19bc6a90fa2 0x228c32e8bed0b7a))) (q (q (w 0x272441c832d1bd2 0x2dcc19b84bb097e 0xc4c5f888d91606 0xf941a683630d4e) (w 0x13cc1b48ce70cf2 0x244c05c823711d2 0x25ac0c986431182 0x1f443ba89f10e02)) (q (w 0x1fec34089210d52 0x1a2c47b888b198e 0x1b1419080f31036 0x12cc0ce405f8e12) (w 0x5d441c8bc508fa 0x2ec220843902f2 0x1ddc03a80a30182 0x131446c8c2d18e6)))) (q (q (q (w 0xd7c1ab865f0976 0x2e402f8329159e 0x248435487d10c86 0x222c66387fb0d02) (w 0x3cc40d868b11ee 0x2a9a02fc7090d8a 0x7043a981f10f82 0x286448688431206)) (q (w 0x3ac07088d91606 0x1dda051c92101be 0x17a0bac10b01f2 0x1ba43c387d10146) (w 0x248432187070d52 0x23dc0c9888b0d02 0xc84079881b0d16 0x28e085897280bf))) (q (q (w 0xe142a584e31bd5 0x5fc481859117da 0x248446089130596 0x2c0c48686811116) (w 0x1a2c47b819311b2 0x5e619080f31036 0x240c681857111d1 0x3ac26282b9195a)) (q (w 0x222c0c9805f02f2 0x1a0449088f71036 0x17e19080f30d16 0xd8c35d8de90c7d) (w 0xc2c05c8c210652 0xcb457f41798b3a 0x29ec60e89551316 0x302a0c9c4f30c86)))))))) (q (q (q (q (q (q (w 0x6843fd808d055a 0x240c25d8cb70326 0x2864310884308fa 0x23644e78b03009a) (w 0xd3c0bc80df01d6 0x47441c81b5069a 0x1a0449088c109e6 0x1954474404d8616)) (q (w 0x1674185804d02f3 0x23d42ad890c809b 0x19544748d8b0ff2 0x64e4b58945134a) (w 0x1c040c984f302f1 0xc2c3408921009a 0x1a2c47b805f0b3a 0x13619080f31036))) (q (q (w 0x279202fc0eb0359 0x20fc192417983de 0x8442cf82471412 0x34346838267003e) (w 0x7bc15c81c10902 0x6b6385865a8327 0x114c4a386a91a41 0x196c54e8a9f0fa2)) (q (w 0x13211bc0eb0572 0x284c65c404d8d12 0x3ac64842478a56 0x9f613e820284cf) (w 0x220443f866510f9 0x1afc30c899e8627 0xb3e07586b7059e 0x1d92190c4f31629)))) (q (q (q (w 0xcb419582730096 0x2f6c07280ed14c6 0x1d2c32185f91956 0x131422784f30642) (w 0x5e615c817884e7 0x3202190cc6d0eed 0x188c5a4432589fe 0x4bc07c81631586)) (q (w 0xcdc0518776866f 0x9d219bc45b136e 0x9b42f081f30196 0x9ac43d40cb86a2) (w 0x9b617b82f5062e 0xc7213ac04d123d 0x290c241431787d2 0x1dda18ec4bb0cb2))) (q (q (w 0xd5e5c6815500f2 0xef21afc4d91375 0xe7c1dd402f805e 0x30ec184827887af) (w 0x67a13ccd7503a6 0x10e44c080150a0e 0x258405d80c1012a 0x4c403a80a1017a)) (q (w 0x66c20e81968613 0xe6c280842087d3 0xaac5678b1c87e7 0x311c5f8429f853e) (w 0x100e081881e87f7 0x299a0ecc1d91339 0x11c1cb440781c2 0x104e4b58ce6808f))))) (q (q (q (q (w 0x173a20ec6890bdd 0x14d453885510716 0x621c5c1e10af6 0xfe45fe4433945e) (w 0x14d46728a51071a 0x173c65444b38af6 0x13666138ce6896b 0x237a27fc0eb17e1)) (q (w 0x212c574450b8006 0x37c18e455b852a 0x7043c188af12ba 0x15c656989c8863b) (w 0x15de6168c730035 0x16ee321870b142d 0x339a2dfc5b1098a 0x278c3dd45c18fa6))) (q (q (w 0x12ec40145f58382 0x3ac2df45f58bea 0x1e003815e8b7f 0x339c49a804b1769) (w 0x104a305c4f31362 0x13fc075874701ae 0x35e32184f3089e 0x2a72018c0310905)) (q (w 0x18ac4d044ff889e 0x18f652687548c77 0x193626f84d1001d 0x14c1e18605063d) (w 0x14d457883d10502 0xc5f8815887a3 0xb1407d82e68ca7 0xdae276836a858b)))) (q (q (q (w 0x320a276c30116f1 0x31142a447258616 0x13b23a5c1c1195a 0xf0a276c15f021a) (w 0xfb61e0851107da 0x1d4e10289a31905 0x15fc23680270c15 0x1f2c4a2896b1352)) (q (w 0x2b1c694446d8f8a 0x113c262846c8c17 0x1502236c4f310e6 0x150620b8ca10ad6) (w 0x1dda2b5c9df14ad 0xa24626475f825a 0x20c4125878b1b32 0x1a2c408830d0b02))) (q (q (w 0x142e28588ce8b03 0x18cc6f3841707a1 0x2faa1e8c57b0a6a 0x25ac58644178ebe) (w 0x1fac380860f0a5e 0x11f41bb80df195a 0x183e0e082b908f6 0x1d7e1b2832d14c9)) (q (w 0x49c5f5476585a2 0x4ac5b34417882e 0x5743df83068f3b 0xc1e22d83db0202) (w 0x1eee262846d14ad 0x37c3c28a43125d 0x190c52b81ad0f96 0x1d7a3dfc1c10b62)))))) (q (q (q (q (q (w 0x6b23afc0e501da 0x204c0af81c10b62 0x201458189e10602 0x1314321804d0ea6) (w 0x16040f28681103e 0x1f8c439880e8fc7 0x16040268681103e 0xddc26c47e383ca)) (q (w 0x16bc6018bfd0ba6 0x11b43dd865b1026 0x1314321804d089e 0x16040f28681103e) (w 0x2b9c3af86aa89b3 0x57c3e481130572 0xc04409862b0936 0x2c0c4f088090742))) (q (q (w 0x18cc3f184d9101e 0x1343a98805102e 0x794340881f0c86 0x1efc25d860e89b3) (w 0x253c22d881309d6 0x161c3a9880513c2 0x16040268681103e 0x2034581830102be)) (q (w 0x15aa355c1e509b2 0x14bc30785430976 0x339c2e985330c56 0x16c43e4831d0fae) (w 0xe2a2b5c4f30b0e 0x34ec2598bfd04b2 0x203c2b58813070a 0xc040af81f70d56)))) (q (q (q (w 0x207c26c880d1606 0x201402685f30d02 0x7962c0875303ca 0x1dda0fbc45d0e99) (w 0x2b5c538407180e2 0x12ce5918b2e8717 0x202207fc0ff02bd 0x2f045eb44d98c76)) (q (w 0x183e08e882e8b03 0x377231dc5b11275 0x1aae21e84351962 0x1d361d28b230781) (w 0x237a3a9c00f1965 0x794089811d09b2 0x14402e83ec8ebf 0x18cc2c386a287db))) (q (q (w 0x11dc2a646a382be 0x5464944778c5e 0x137c17284d10a9b 0x153600c854c89a3) (w 0x1efe6fa88bd092d 0xe2e2bd85350715 0x13241bc8a89142d 0xd8c58c86ba8af7)) (q (w 0x362c3c046bb9302 0x16dc5d347e38a86 0x1d4e00a87528fd3 0x1f7432d83b30ced) (w 0xece32183650f9e 0x1a9413486e115f9 0x342c1d947fb86ca 0x200e3a3896b13e2))))) (q (w 0x20e607180e910b5 0x135e26b84e70a99 0x138626984e10a99 0xe2c1f88adf03c1) (w 0x8bc25a8ca90706 0x1a8c165872507a2 0x8be29a85870d02 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,51509734987502575367690101888523583492),(3,8412152194057900466201),(7,119860593524869),(8,117658348617879),(10,119860593524871),(12,119860593524883),(13,80273342496881),(15,463926290983329833),(18,1333088032240345093),(23,936857587298902149),(24,544757999374620307944253833256),(25,8117486230121823289488),(27,9335092931777203462169),(28,92919806763141),(35,1468220762757849097),(36,15348082927576656674823),(38,2039920),(45,761166616981053492),(47,4612122914324513988633),(48,1044942876897771655),(55,6003873029522664707172846482276356),(56,72543961608327426376499300),(62,31133566403653505653219348),(68,10939588632),(76,124825354434387695450136580),(77,74961518311344329976963220),(81,14295908485),(85,6862963503626974257287),(87,72845418439608621499465887),(88,9076847541189870796937),(92,1966243),(94,112710613344391),(99,136349710696585),(100,1585320401255964704),(101,15681453008141989330991),(102,108210888628097960200814670),(103,139102919516319),(105,41542878107970445532528149560772698246),(106,5071211535724672348083226269925556),(107,37783101264014818383667225),(108,8191151594932198842510),(119,2619748435429958017045),(121,16711360624),(127,10268876852),(129,138550613057660),(131,7708117872316525064986577489928196),(139,1062184593820167800035664404501),(141,12618036868861837647879),(145,25994340200031293565616132),(154,3449191),(156,1085494519158989007),(157,7896021713497137275014),(159,2474733777227801225469692737691669),(166,8781690632659352674449),(169,138554371768461),(172,138546787311701),(175,1474612),(176,9261292448533922095272),(180,968376734893375635),(182,995397782834733202),(183,14094924823110016024646),(184,15369674915),(186,131955690741894),(187,8154397726069541183630),(188,3800484171886341857302),(189,105016045355167),(190,1040449725516685447),(191,3732272884122063407058769423015977),(197,1396172514904227881),(200,138552828133500),(201,4132534598801453031449),(202,6493970066010503446663),(211,127008022667411),(212,1616859344019447902),(213,222108194734179),(214,309521886043794948979329105940),(215,218259904036963),(217,3210116313280722411545),(218,563001636306796566),(228,10773348923201055662084),(229,10773348927599370608644),(235,623994323872435739779399057576),(236,846776247359053957),(240,810742502202318980),(241,1026915284316102788),(242,16711999512),(243,1026919682631049348),(248,10920936384940078211079),(250,56630687506439),(251,14698586260),(255,762659319474357767117593583620),(256,95668787273862),(257,126455515504774),(259,4612194981816908365865),(260,1465236367294979593046699990484920628726939988892359770132),(261,74357793388417197140197542),(278,1769972931565568044),(279,136905305678053),(280,29319919527918515213860884),(282,6936804530814794875039),(283,93547249943546972459874456849548852230138823365197849),(285,15385579921719079870565),(286,9076811512392852275335),(287,102266259734690),(289,1387137825576951828),(291,37783433282871452972195881),(293,101165741318279),(295,8892375605099149762725),(298,851279296895164548),(301,999920074226868371),(302,130306893258900),(306,1612345298225864751),(307,2150190463861525459951848452857881),(308,10330559509787811454981),(310,93696326290079139970195478),(312,1216014784571498502),(313,309517049934625066598818816032),(314,1966192),(315,72846562344937014544752821),(316,72542485967893917231947924),(317,34155954870289456265691158),(318,126456656355462),(321,122060220211335),(322,131957436235967),(324,8855265905133464248452),(326,1044961022799421573),(328,12544348973407935283220),(332,33853833920188962826453008),(334,1548340),(335,8892321532763677384852),(336,8892267488468435869832),(341,132503634845858),(346,15089657353967874932752),(349,1387141674538803220),(351,8560320698774472671368),(354,959370086870974611),(356,102266662445202),(358,107598382906348208862437427),(359,309514329408655926586499080214),(363,30528513261090075635253253),(366,102266997989525),(370,123709890871443),(374,999903581552402574),(375,960734561463297069618152284164),(376,3468379745757778223129),(377,118209849270407),(381,1116971878934913049),(385,6308091860250353609142682482032660),(387,9298127404179836313724),(388,968362990998003847),(392,20771662150583564192132749380511014934),(393,554661822953375906528936394777),(395,4132561619850535206916),(396,15237560097920202039335),(397,1117010915759415428),(398,1032506372676074090985997901865),(399,131957436063918),(400,8855450583504914628740),(401,986405429000265876),(402,1126023616599310495),(403,436896998315434009),(407,9150670524837828640913),(409,4612122919274463871008),(410,59485184138905808780496886024922054700),(411,1080985970789752991),(412,1139513522008613011),(414,76472675441733133778714769),(416,1080994216388567221),(420,1139542662422634677),(427,1080948033275986066),(431,123709353992340),(434,67),(436,1720443783642538031),(437,1540284404982276118),(438,224307217989731),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(446,97926090784100854744162325),(447,1787984032748314628),(451,117112082473093),(455,1026937276964839556),(459,1468220762757849094),(460,1468229558850871302),(467,1040455223410835663),(468,103367253218159251729735705),(469,8560325195776425787526),(470,68623545440669773249277383509488795673),(471,138554573168781),(473,1059714456729608079676304638010),(475,990909030036832393),(484,15053020595190753755202),(486,923326993851793540),(489,932334193106534532),(491,1044949476652384391),(492,1071984270166966487),(493,117110337642646),(494,981902930092851399),(498,114860939934234693262360653),(500,932349587141902486),(502,8560329701575210754183),(505,8781663607213365256334),(509,1062268018666978446357702549529),(510,262470492258846274375257702404),(513,138550612819992),(515,3431405175223001194502),(521,1860055372963520599),(523,72544072572557129944342660),(526,136905238364334),(531,12986944728737727643665),(537,74357276762474696936931475),(541,8892262985418564313228),(543,1085495067304034440),(556,114362363207689),(566,14056981996249016885333),(567,132506654990502),(571,71637304380335269904613557),(572,9187478468785342161058),(576,486445391383273513),(581,188022595969046),(587,122060220711062),(590,123709488226454),(595,136903559970902),(596,1139538264443338957),(597,999919526551478414),(599,9076816019291618558130),(601,9076843046387410665607),(604,986405427054018700),(614,307041169708493863709477290050),(615,125909182669013),(616,131956496638158),(619,139104328851662),(620,1121523315238043798),(624,1139542661952872654),(628,1135030266232471759),(630,136903493189684),(632,16912449632),(637,262472306053458114634186285122),(639,37783433354950489970221076),(645,1139533865390080096),(646,123160269340830),(648,1071984270166769830),(653,120960574963893),(654,139104060399804),(661,11363757328498919055401),(665,9187550532977523703905),(668,262474421489161483201370275844),(669,1126003273486475423),(670,76171514195260165181767876),(671,1121523315238371524),(672,39881687943916751043487876138050945193),(675,107599010140682713744048164),(676,13134644792563807584292),(677,616564265711256720180036141224),(678,131956026753228),(685,34156139261143708042731537),(686,108207937653510898394652755),(688,11363649242107861958661),(689,15237506057473788264511),(691,61147003104704680988997221355635703874),(692,7674534665130284777605),(693,338959623232095763798859435113555721265188),(694,10330559509787341668357),(695,4650222659586080175621638772194707298239266894),(696,1360499282686944387093446715847649129130197033),(698,136348636086288),(699,120960574341233),(700,1044936279962452113),(701,37783433377473435775156301),(703,188022797295635),(704,1044958823239434373),(708,1400681613432176678),(715,8744319703021068714064),(716,16711868585),(722,25636462686),(723,115154353777909426801123369),(724,279807395833728110513388732462),(725,563003285574238233),(726,37783101282031963524636692),(733,309519165960700816063686017044),(735,309519165702428380784952115225),(736,37783101322573159217160272),(737,4612235513113841639501),(742,7748727289708029658852625431715862),(743,1135039063399170220),(744,4237311746851006945207732484035279731477020676),(747,61146779985817524438604509915531132972),(748,1612350795918622767),(753,115465919339359775612452942),(756,1031448573777354916),(757,1080995317578129614),(758,8276163990502839726534314276036674),(759,131957436039342),(760,262463237744544753136515039236),(762,126038375570805974517588009),(763,74960189934082597271519364),(764,4612122918174616682528),(772,127008962699430),(773,4237311749177297981555786200275051154778791982),(775,117658347577367),(781,1116972981131706408),(792,114859316620751259287593005),(797,37783101322569310993514564),(798,1544803399852851260),(802,1711436585126027349),(803,1711436585125765173),(805,60479716868155),(806,123709890871429),(809,1531277205459083284),(810,136904768676024),(816,1711436585126035516),(817,76171182117838041390915780),(818,4612122915425703338009),(819,549501283858890793),(823,13577312605488041173069),(824,4169428084752130580505),(829,1860034479557951510),(830,8191322731717636309137),(835,309519165997544756919495245870),(840,1751936540138848260),(841,999903581552427155),(842,1769950938648330244),(843,1787965337157812228),(844,4612100396326377136148),(845,1751958533056086060),(846,1823994134176776196),(847,1720443784716337231),(848,1661881595122647120),(849,16711999540),(850,1261030437799796743),(851,102266460979345),(852,3547445),(853,8302016733900568805522),(854,1319612968828518444),(857,3481873),(858,3547409),(859,10330559516384881221654),(860,968375087102369939),(861,619026845945415579448902959263),(864,3449113),(866,3514649),(867,3547417),(868,1612350795918647366),(869,549499634591449126),(870,170428463259667),(871,3468379744108309454855),(873,3318049),(874,3350817),(875,279807698323486957053413761044),(876,3252517),(878,262474118076930293647676858374),(879,33854018585804027250196524),(880,15089819494548301324294),(883,2892073),(884,3481897),(885,136351925542928),(886,3547433),(887,13023910245339240800273),(888,14499618272979467206722),(889,1783483730447679532),(890,1819512527466643500),(891,1842030525603495980),(892,130857387729111),(893,1396172512689307655),(895,1711436585126076507),(897,2213847997219260776468),(898,16644972668),(901,14056905428455328612372),(902,1844890602695607746582),(904,3137847),(907,3547447),(908,14942340130748496445506),(909,138003139313814),(910,1116994422614433833),(912,6896281739058667973788143892611076),(913,421967749342159459622477478531062644752388),(914,16711999657),(916,3252551),(917,574473397090852727759310225545),(920,1108003719121903763),(921,3318087),(922,12544348973408069525572),(923,108202661339683947062591529),(924,123314344747336099095494722),(925,14610298737421724516418),(926,1878068121400131634),(927,1860038328989302806),(928,41875550220003123967781196619742249125),(929,10773389486384832880644),(930,756685010740740136),(932,1878051627853299732),(933,309519165702297758803371040788),(934,9076843046387410567303),(935,1531274456545517588),(937,981900731069595794),(939,1396172512890789910),(941,4501501001627026997318),(943,9187519003377856675863),(944,7895967656007152246870),(945,262472305979671137239970709570),(946,51177813401379026006069153740953370628),(948,15101313229),(949,132501822644359),(952,307041169708493863709275947074),(954,3514721),(955,131951194325124),(957,616566683673625961724894675142),(958,1035908187637710950),(959,101165338525719),(961,3416421),(962,3449189),(963,3481957),(965,12349284485),(967,3468402264857574031380),(968,3481959),(971,277331515939669825596911108140),(972,3689691126248151072774),(974,968387732626989209),(975,117112081981461),(976,2271904730338006202848682145497134),(977,29319919527918515348176916),(981,3023157),(982,3481969),(983,4259929636046356571905761915381018138847576130),(984,1333122117772058632),(986,1860053722890649650),(987,107605761626495690282967060),(988,1031448572636463213),(989,4612194980717128245333),(990,9335065928322052685958),(991,74357498236003469619675304),(992,1711436586065436741),(993,136354073264332),(995,1715933587817988144),(996,4612194980714644938793),(1001,1724940787072729168),(1002,36876406926329292692013126),(1009,4706090988990061197346738375262233),(1010,1540278906014343187),(1012,1002769214922476091128368848962),(1013,30528992813381748808515604),(1020,1860038328989302809),(1021,123627313031444986157334553),(1024,8855504633851362640020),(1025,103065538317132801738752078),(1027,29319845686869884097708052),(1028,1121523315976626344),(1029,1121518367436087494),(1036,11363649245956354228265),(1040,135805055344773),(1041,70126147105799939059515524),(1043,562165247730158334401667718816080211836994),(1044,4058720597062372016160),(1045,86871217586308),(1051,1612345298024800335),(1052,462804790350093481308189430282136003452934),(1057,76171514195260164309352596),(1058,11437445244293854076953),(1060,34156213174254881670037540),(1062,14942245541958624911366),(1063,1540282755445891091),(1065,63140865403075485556377005533702864942),(1066,267425577478387965482737369108),(1067,7859209291242790887558),(1068,63140865403075485740866971965516628014),(1069,462804790350093481308189430282135533568004),(1071,170430141087763),(1072,74357793388417197140459718),(1073,15385147574503101579341),(1075,1612345298024710185),(1076,1108005919286091926),(1077,136353803935839),(1078,9335178530960543686844),(1079,12148088985),(1081,4612194978517433884692),(1082,37783101291044111051563044),(1083,76171514123198172359172303),(1092,3800484171886341963784),(1096,950348592085876873),(1098,123160269267102),(1099,8449568166842706763911),(1100,125908847075475),(1101,34156213174254881670201392),(1102,1616854396015837264),(1103,1126021967331893407),(1104,107599010140682713743925289),(1105,8117364618637360636044),(1106,968375085625974920),(1109,1026941673467609241),(1111,15385147566807594008612),(1113,32039670540121858879045636),(1115,27808430103891370167156756),(1119,1121527164602958022),(1121,1787965337627713540),(1123,136349240836228),(1125,103366442483775),(1131,107599010140683813456879657),(1139,262463237744553761984097738756),(1146,1540284404713701401),(1152,1612380483202375781),(1157,1711436585126035507),(1162,1720442134777831503),(1164,15385147574503235821645),(1166,1013428127954239647),(1170,12618036870511105556559),(1171,1139548160517644476),(1172,1265564827444174880),(1173,2892057),(1174,309514329740841444447195701270),(1175,118211795779732),(1176,1139537711398584407),(1177,210015110283326),(1178,1540282755446382614),(1179,210013029818430),(1180,1720442132025958439),(1181,34156213174253781957345348),(1182,9150657044827889516646),(1183,1387155418501259289),(1184,959370086871089305),(1185,12148162713),(1186,3383639),(1187,3383607),(1188,2287634973514098982932),(1189,3136225744846726570006),(1190,3416445),(1191,127008492937429),(1192,37783433354953239219109968),(1193,37783433354953239219109920),(1194,37783433323428041827393568),(1196,131401304367238),(1197,1720443784716410942),(1198,15385071001762416369684),(1199,7933050298088102748294),(1200,6530877072654057218190),(1202,138003474981012),(1203,170428463489046),(1204,1531274456680013844),(1205,3383679),(1206,3137917),(1207,846776246419480716),(1208,954847243776589908),(1210,12544240884268098854917),(1211,4612194984565083340848),(1212,37783433377478385121067088),(1213,138555176222816),(1214,16711123040),(1215,92919001432200),(1216,105014904504479),(1217,4169428083101185515561),(1218,113260906021007),(1219,12416393256),(1220,36876406926330942429200416),(1221,4501501003276764282912),(1223,9150521906048984481808),(1224,4575269946479180365861),(1225,1117016417612955807),(1226,3416405),(1227,4787215711312213236697871265726632),(1228,1062975421309026473),(1229,11474338740140002156585),(1230,846776246755074181),(1232,127008023134358),(1233,12415467544),(1234,210015110414430),(1235,127008694296791),(1236,3449173),(1238,14094852763866106617878),(1239,4868352778273971378819967776604294),(1240,1540284404713824326),(1241,120960574963917),(1242,210015110414398),(1243,122060220391559),(1244,981886983952621719),(1246,8191210140077751656583),(1247,959381083127947397),(1248,1387155418031357977),(1249,4612194985664729186352),(1251,1108005919286091923),(1252,262470492037476332793191841836),(1253,103366442524819),(1254,959370087072440467),(1255,136905707946153),(1256,968383332164452484),(1257,16980574304),(1258,7822108620468337147944),(1259,120960709206164),(1260,936862535100989575),(1261,1720437186975481918),(1262,139102516822164),(1263,3121509),(1265,3416373),(1267,92915846799445),(1268,1108003719927292039),(1269,9076816019291618295955),(1270,14295867539),(1271,4612194981816908349520),(1272,3514709),(1273,9297843613625530097688),(1274,121510330744965),(1275,3383655),(1276,4612194981816908029993),(1277,210013231210558),(1278,3468402264857574285337),(1279,84122707058824),(1280,1860048775423967270),(1281,4612194985665198800944),(1282,132506520756388),(1283,119860459266183),(1284,170427859460137),(1285,12147957896),(1286,118207768879236),(1287,84122774044758),(1288,1085468676608802952),(1289,3121461),(1290,1391681012522254396),(1291,14020088513050473963612),(1292,14295867540),(1293,84122707067025),(1294,4612122915425703395350),(1295,76171403451742028532433071),(1296,4612194984565821636688),(1298,101165338525829),(1299,1724931989905834064),(1301,67707742001203571594543246),(1302,1044961022799683748),(1304,139103590523025),(1305,936845491127328910),(1306,1108009218089869462),(1307,3449175),(1308,10330559500991047294984),(1309,549490835746865190),(1310,139102651064525),(1311,210014103625815),(1312,76171182117838041390874820),(1314,1117015317564457119),(1315,1612350795918647337),(1316,1661854653530554404),(1317,37783433377471237355864141),(1319,37783433305411993446514748),(1321,169328817643556),(1322,125355601207437),(1323,1711436585461653596),(1324,131953543258246),(1325,122060220711091),(1326,117111143178387),(1327,170428463489062),(1328,262472003526792244406432153644),(1332,3121495),(1333,127008492937426),(1334,3514711),(1335,3210116313280856506393),(1337,10920927384338698674214),(1338,1387199404939059250),(1339,13134568224770857803817),(1340,1121493075581239449),(1342,3468379744108309430294),(1344,139104865665236),(1346,990909028627636371),(1347,34155733495824480477544465),(1350,4706086072895540145821421006397460),(1351,10330613552982870114321),(1352,117658348167263),(1354,477416199211614252),(1355,9187505461789763412008),(1356,115459352577698210205507633),(1357,14698586308),(1358,37783433354950489835978772),(1360,12581165902558564524052),(1361,1711436584052219964),(1362,15385147560759206117436),(1364,1396163716596441095),(1365,67102983763327300746215558),(1366,11363577184513824161817),(1367,136900540309654),(1368,70126220933327874010955926),(1369,3579082729299831341076),(1370,1121531562514907305),(1371,3210102802481169088534),(1372,12987016787981905371153),(1373,1932119558366347284),(1374,125908847075461),(1375,963862685744357416),(1377,1108007568553975958),(1378,123709958037712),(1379,14020088513050473570349),(1381,136900540309652),(1382,1121531562716209305),(1383,12685000866),(1384,4612194984565821653040),(1385,4501514520122959978537),(1386,1013430876867526815),(1388,1121522215592526022),(1389,68010121102126211715170406),(1393,123314603042287727034376258),(1394,13134644792563942072388),(1395,1020100375804530819952653279273),(1396,10920981420936351916049),(1397,1031423831812882568),(1398,1720442135448969310),(1399,3137895),(1401,1607853794636169276),(1402,7859245309593845407878),(1403,1585320401457225760),(1404,2535581006945671939854045827956777),(1405,120960709206169),(1408,1612349146651205673),(1409,16711999672),(1410,4612194981816907989030),(1411,114852565035847539765919788),(1413,32040297760945562395926534),(1415,1657386792527913008),(1417,1085495067840979080),(1421,846777897163235461),(1423,1080990368634101844),(1424,139100570427539),(1426,117110606307481),(1427,1022420481855627428),(1428,1013430327111630998),(1429,936845490187804807),(1430,1612349146651205670),(1432,170982246170686),(1433,139102516609205),(1434,12987070831176964505632),(1435,114361021636741),(1436,1387164214594281513),(1437,932341889620869256),(1438,981896880765149317),(1439,3137817),(1440,168797668150216573936684183442075429158916),(1441,792728651904958600),(1442,3023129),(1444,7932901679850289528979),(1445,118209647992979),(1446,208924121587772),(1447,981902929958592674),(1448,12987016787981436035104),(1449,32039854985043497655459884),(1450,1711436585461653564),(1451,3910984495093021786156),(1452,120960709206197),(1453,76171182117838041390874757),(1454,8154397711225463095432),(1456,15089733912412425437188),(1457,2941237),(1458,208915598762076),(1460,1139540463332327612),(1461,9150521906050125414545),(1462,15089819494550180372486),(1464,1603340847884836932),(1466,25636356155),(1467,136349710721158),(1470,8412679160296561352741),(1471,990910129817288852),(1473,1612349146650951721),(1474,1603389776487833701),(1475,10920927381589449711621),(1476,127008023158934),(1477,18135842874288826065534996),(1478,10268885125),(1479,990895283725615249),(1480,1720442134375030846),(1481,210014103388219),(1482,20771479621279251839931340023090495532),(1483,2271899778577775274351287710793772),(1484,10330613578272711319569),(1486,139104865722574),(1488,9150553446643297149060),(1489,3800484180132679155720),(1490,2941239),(1491,14942340134597927993410),(1492,14610298741271156064322),(1493,1044962121573073032),(1494,1085494518219407496),(1495,136355616866513),(1496,136354408882380),(1497,9076883579334148350118),(1499,12987070831177568526368),(1500,12987070831176427241489),(1501,69217939977471082215030897),(1502,34155733495824480477560849),(1503,29319919473846178935898120),(1507,154484739457046),(1508,210015110283311),(1509,1108003719927685279),(1510,8560316187477793636484),(1511,6198822165229935296552),(1512,1914091971422290000),(1513,74357498236005667501834374),(1515,127557309087877),(1516,8560316187478465282246),(1517,29319919527919614859411478),(1518,8523395679379462021252),(1519,29319919527918515347783700),(1520,7010550965365929853073),(1521,7342560826347343609896),(1522,999919526551478422),(1523,123709958094993),(1524,1117016417478811854),(1525,8523395679379461947524),(1526,136905708314808),(1529,101165338624135),(1530,596758434119235748101247860910),(1531,9335178527112722612397),(1532,106393368089208984949096488),(1533,11363433067675876753413),(1535,1108003720128938134),(1536,815243901531111464),(1538,1540282755446358041),(1539,12544200348022960726041),(1541,932341890560434312),(1543,4501514520123564343376),(1544,120960709206212),(1545,7010609527006506008721),(1546,125908847075538),(1547,549499634591768623),(1548,1860034480363323414),(1549,1603340847884836900),(1550,4612122917624860639254),(1551,1540278906820018201),(1552,169328817643540),(1553,120960574963845),(1554,1044949476048167047),(1556,463918595072925721),(1558,14765695109),(1559,123709823836367),(1560,1071984270166999255),(1561,66498594654009828322672776),(1562,127555698237603),(1563,125908377288852),(1564,70126147096801536703266948),(1566,936861434247258248),(1567,136905707823257),(1568,1121518367436087431),(1569,990895282383405189),(1572,36875853429412795251048468),(1573,1121499673456427156),(1574,136899466543252),(1575,1121523315238346888),(1576,1878068121400131637),(1577,15101239429),(1580,74357129229057803179778183),(1581,9335137996365948010660),(1582,1261055726567235592),(1583,1085480221950484616),(1584,1008926177124515936),(1585,12987016787982039588881),(1586,13429734148748914294845),(1587,1085495067438252168),(1588,1044962120297414791),(1589,8191286718314182787207),(1590,123709487833223),(1591,14647097636781151133702),(1592,125908847075476),(1593,14765695123),(1594,15238406781248626540566),(1595,125908376780947),(1596,123709823770783),(1597,1071984270166909094),(1598,1135039063399170237),(1599,15680241429891399680048),(1603,7933032305682778628231),(1604,124809201172684),(1605,125908847091925),(1606,1715931938080210966),(1607,125908376821907),(1610,98967322140813),(1611,10920981420936486133777),(1612,8855365009064680710278),(1613,136903627546793),(1614,981901280825409620),(1615,136903493230745),(1616,131957436039345),(1618,67077121941551),(1619,8117427669032143896721),(1622,11363649242107862130708),(1623,8302034752147771941026),(1626,9297807599672186118169),(1629,12617996335915704442950),(1630,123709354033357),(1631,120960574496901),(1633,131957302001805),(1635,10330613552982870097937),(1636,104466222612529),(1637,238047623168022),(1639,1139527814586032281),(1640,1585320401323090000),(1641,125908511531156),(1643,9076798001593970114583),(1644,990909029970133125),(1645,4706086072895540253909463344054357),(1646,1720497661390233703),(1647,945889556972060246200029601814),(1648,14093875484396838723671),(1649,1396163717401845785),(1651,1720443784515035223),(1652,8191286718314182819985),(1653,1031445275242807444),(1656,117112081784853),(1657,74357461301979076927676551),(1658,101165338640531),(1660,1396172513494868009),(1662,1085497267938148548),(1663,139105000063189),(1664,2150183032292206961375767458684948),(1665,136904567349432),(1666,28412966877232324765974536),(1668,125908511531101),(1669,25636487227),(1670,463926290513526825),(1672,13577366650333441073200),(1673,126045163959114853190877234),(1674,1860048775423967273),(1675,828749752879448211),(1676,959367885968556179),(1678,1603336999258267693),(1679,120958896783493),(1681,1112492474403037348),(1682,990909028627521669),(1686,1720443784716410974),(1687,990900232534524037),(1688,1612356293946564646),(1690,4575269945379467411500),(1691,1787976885251268612),(1692,8301967182756440096913),(1695,3800484189479333339156),(1696,1531274456545263635),(1699,6287809440369762416709180925820934),(1701,3763487110841554223108),(1703,10330361342607443001351),(1704,10920792269752002215943),(1705,1044948926157881479),(1706,3689691126247949647876),(1707,17614360255194815450199068847160803372),(1710,1819512526996881452),(1713,8376937254509023636203131195768838),(1714,1657386792527716423),(1715,1824012829767278596),(1716,8191129076934062063766),(1718,4990062092083231716573771790172182),(1719,1139547059999383758),(1720,14610330271413866733609),(1721,119688268305299409180672066),(1722,846776246755074196),(1724,32040223973969267557703684),(1728,12027628455864977121286),(1729,269902968419197943425664540733),(1730,70126183868677649702387846),(1731,1135026966690889852),(1733,15238055566997742870553),(1734,981897982156013608),(1736,8264952076524132671509),(1738,76171182117838040384241860),(1739,10330320810210796642311),(1740,1008890439170834528),(1741,783720904035393691),(1742,67102393535080832861200526),(1743,10625833546546344632344),(1746,62870636630566821218623528),(1747,2535563671855448907461402672087084),(1748,1720513053948624943),(1749,1117009815576559748),(1750,11363685274753373192237),(1751,1112516666678870180),(1753,120960574849177),(1755,422001312409900257559334009408367641116678),(1758,1116980129031184516),(1760,8376944688194368188018378387767378),(1762,13577312605488510509093),(1763,1261083213888143380),(1764,1603372184301789285),(1766,981899629007347752),(1767,1062975420302393508),(1768,15237519568273341603881),(1769,1720437186975457367),(1770,1031441426616230041),(1771,15089733919008555704326),(1775,127557309071495),(1776,1337691692459679785),(1777,132505782591621),(1778,8707894651364685815941),(1780,1112493574183149727),(1781,76171440408285519812329668),(1782,1108009217821393103),(1784,136354543165655),(1785,8781690632659889864870),(1787,74357203016031898994720918),(1788,13023815693936053395461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ba1c5c2c70865 0x3e40fb422f8d12 0x1d2c06f81f687a3 0xae44bd888111de) (w 0xe3a219c6810d46 0x64005822f07a2 0x11fc16e89ea896b 0x161c319863f08f6)) (q (w 0x2b9c41242dd88ca 0x26944b5882d1066 0x287a41fc6431522 0x5ac515819d01b6) (w 0x174c20e8287107e 0x119435186330a66 0x2b9a06dc6810322 0x1d7c477844f1832))) (q (q (w 0x36c46788df1102 0x20241c881910c86 0x1c941ac82750ef6 0xe2c25a82dd0d12) (w 0x8bc34086a30032 0x36e2c386330c7e 0x113c573857b0759 0x5ae3e4832d06ca)) (q (w 0x5ac467845d0145 0x23cc44088ef0c86 0x794351897b11be 0xb76250822f0d02) (w 0xe2e22e84af1845 0x28ac1c5883f0321 0x107411c82870592 0x4dc16e85330ba6)))) (q (q (q (w 0x218440483a506e2 0xd6413a80b90a9a 0x79409e86890e4a 0x8bc34086a30596) (w 0x36c2c386330c7e 0x10442598bd281b7 0x36c1ce88bf0e4a 0x107206dc5870c66)) (q (w 0x161c31985730502 0x113c6b64281917e 0x14cc46f88cf023a 0x79435182b90c66) (w 0x9ac02286dc8593 0x1aa44b3814b195a 0xcac3ae87170d8e 0x6cc2478ab7065a))) (q (q (w 0x233c08e80eb089e 0xae446f88f311de 0x22bc2038548808b 0x1d540f6878312ba) (w 0x47415c848f156e 0x1f8a0d9c1c10b62 0x16c40e081b30c2a 0xc4c18585408367)) (q (w 0x234402685f30366 0xb241ce82cb0cca 0x1a040c880450b0e 0x1a8c11783910742) (w 0x16ea022c55903ca 0x1c940268b7d0b62 0x233447080eb098a 0x6440f286a311be))))) (q (q (q (q (w 0x1e0445041b38d02 0x9ae3328d8b11a2 0x233c0b584f705e1 0x190c13588f311de) (w 0x161c0f286a3009a 0x794392831282d7 0x5ac34081910d46 0x6cc34081910a5e)) (q (w 0x141c418416b845e 0x141c41641b398c2 0x371c1e0426b993a 0x8c43bc83770d8e) (w 0x141c41e42318a3e 0x8c42628d870593 0x103c0d9826b01d6 0x2f6408984eb0846))) (q (q (w 0x5ac1d089a1092a 0x1a040f286a30c66 0x36c315822f0b0e 0x125434082c88367) (w 0x2f2c41e42318c66 0xe8434082311b0e 0x8ec02642318c66 0x20cc17b847d0e1e)) (q (w 0x4cc32181e90e62 0x2f2c20d83ed0a22 0x1a8c15c813d07aa 0x2684089858703ca) (w 0x8ee31983a1092a 0x1c94026874b1049 0x304406f83771066 0x322428384ad13ae)))) (q (q (q (w 0xe8424a82310476 0x18ac35182b90c66 0x191c44386dc8463 0x16c417b8631195a) (w 0x82438b86a9129a 0xd7405d87df0fae 0x32844d28263009a 0x174c18f844b0e4a)) (q (w 0x15c1e185110c0a 0x44c008805100ba 0x18cc31f82b90ab2 0x10411782310b0e) (w 0x11f406f84eb074a 0x6cc3158c89095a 0x1a8c0f2813d01b6 0x1074143819680af))) (q (q (w 0xe942c3851106b2 0x28ec1a6819680bb 0x143402e81e900b2 0x13ac35182b90c86) (w 0x18cc31f84b700ae 0x8bc0d982310b0e 0x23a202bc0db1912 0x209202ec8e10a8e)) (q (w 0x183c54887e1177a 0xa1c031819f00ea 0x18e1d285110bde 0x20cc41281c10ad5) (w 0x1640cf80bb905e 0x1341ac843300c6 0x18cc31f86890e4a 0xddc11782310b0e)))))) (q (q (q (q (q (w 0x32240d981e51536 0x16602b80db0d46 0x15c02c889f0021 0x8c431281e5027a) (w 0x36c644822f0366 0x308c1e8836e8023 0x322400884d508f6 0x36c0d9862b036e)) (q (w 0x295c4ef8a768023 0x15e47788810b62 0x362c3c28b7d00b9 0x20ca02cc7c50f96) (w 0x1db463187f300e2 0x295c4708d8b09e6 0x1a8c392805700b2 0x8c4297858703ca))) (q (q (w 0x15dc25d85f3045e 0xf4c07c847f06ee 0x6cc00881b70146 0x20c202bc0db0c56) (w 0x6cc11886a30176 0x144202cc22f01b6 0x67c20d840f184a 0x1c941ac8059015a)) (q (w 0x18cc31f805707da 0x441ce83d50b0e 0x33c42a24011809a 0x7043808781195a) (w 0xae4392888f1b16 0x1a044bd858703ca 0x4447689070d46 0x18ac29781b30462)))) (q (q (q (w 0x46117868101b6 0x313c38481131575 0x64407589c109b2 0x1a040f286a311ba) (w 0x30441f7853e80af 0x138c2bb40598702 0x2ef441e87ff017a 0x164476811d09e6)) (q (w 0x1a8c44781c100ae 0x134340897b03ca 0x8bc34089070e4a 0x11414040578022) (w 0x11600883cb02d6 0x11ec2bb862b0e99 0x18cc02cc38109c6 0x17602680110b0e))) (q (q (w 0x14bc404804511bd 0x270438387870a86 0x1342d8805d119e 0x79447788810382) (w 0x1c943518057045e 0x23845be85be80bb 0x8bc0f28045119a 0x17402687250d46)) (q (w 0x161c319805900ae 0x622022c04d0022 0x2f5c016802b07de 0x144287812f079a) (w 0x2c0c62787bf06ba 0x2e402283a109b2 0x161c319804d0be6 0x1c9400883cf0796))))) (q (q (q (q (w 0xae21e854c8023 0x180a008c68b0021 0xbda022ca7707c2 0xae438b86a90eca) (w 0x1662ed8b5280af 0x331c02ec92b1571 0x1c6211855a80c7 0x2ee32e8a131841)) (q (w 0x36e1968dad0cb9 0x2d520b5c02907f9 0x6ce696819792da 0x191c6b281c70ba1) (w 0x306c60b8c0f16e2 0x17541b285b10d92 0x1eb43ec81350f06 0x25343218ac70fb6))) (q (q (w 0x1320dbcd2d0fae 0xa2441a41e58be6 0x8be26e8c728413 0x8c6231812f0931) (w 0x31f211dc1b91519 0x348c1c186690d12 0x16740ea8daf0aa2 0x2aba135cbed0c3e)) (q (w 0x25c44ea4281941e 0x355a143c205011e 0x23d41f2836b069e 0xa1c406811d19c6) (w 0x253451b8775158e 0x1f5c3ec87dd0e2e 0x339c65284f30fbe 0x235458f88cd119e)))) (q (q (q (w 0xa1e321836511a6 0x2a3419481d10d75 0x35c075882f0d32 0xb262628643186a) (w 0x279a140c281101d 0xa04262846d16ca 0x1874681859d0592 0x2fb441086230c3e)) (q (w 0x279a140c04d0616 0xa1c14088df11e6 0x2fb434088210322 0x13418586891a06) (w 0xa060af868b0022 0x9ae140830504d5 0x25e43e2842b104d 0x14c42ea85b1142e))) (q (q (w 0x9b416a42818c86 0x1e5438b86a905a6 0x318a143c0eb0572 0x642164c8c31752) (w 0xc2c340859d0caa 0x8dc2bc87f685bb 0xcb419584310372 0x16c402f8979035a)) (q (w 0x167416e8643098a 0x17541b280eb0616 0x237a0d6c5310bb2 0x6b447989e70caa) (w 0x134185859d0d16 0x31442348b70835b 0x14c432185b114ae 0xb2211bc94d0f06))))))) (q (q (q (q (q (q (w 0x246c14387ff0cde 0x6e42bc823712f6 0x1dd43d3856105aa 0x1e343c989f70d52) (w 0x16742ea81ad0f2a 0x3ac1858681009a 0x1fd20d6c3650572 0xb5455c81b90af2)) (q (w 0x1f443e786a90eea 0x244432184c5142e 0x4415c81ad11e2 0x1a04026859d0d16) (w 0xa020d6c0eb0616 0x16c46f4237922a 0x8dc471405b91e6 0x25ac4d483fb11ca))) (q (q (w 0x285c3e287cb0f9e 0xd94321805b098a 0x6b40af8c9b0322 0x1a04026868b0022) (w 0x145c44e87ae80b7 0x34b448a8281098e 0x6b62d886430a62 0x17f46b282650c15)) (q (w 0x1eb437f86c90cde 0x1f643ed894d026a 0x326c0af81ad0fae 0x233c46a88a9119a) (w 0x190c00888d30d16 0x1bfc0b541358b62 0x1e0c4a68b711836 0x17043eb842b084a)))) (q (q (q (w 0x23742d8813519ce 0x234c46a8b1f119e 0x1a2c008805b1152 0x16e3408689009a) (w 0x1314227813f10e5 0x1954470413f8c86 0x234448388fd027e 0x1a2c008805b11de)) (q (w 0x1a042ce804d04d6 0x2294419405b8616 0x2b2a0b5c30b011e 0x5ac470887301be) (w 0x5ae4098681120e 0x238c0d6c5d50359 0xd94008859911ca 0x16c432d87c512d6))) (q (q (w 0x279a11bc643009a 0x25ac11b84f30b4a 0x16c4262865b0f8a 0x20f211bc04d0c86) (w 0x64440f808f114a 0x134135816b046e 0x5ae02d830b0d02 0x108c3c18b850789)) (q (w 0x190c6968c0f0fae 0x7a458242378b62 0x167453c82230516 0x24041124223811e) (w 0x21243c0828b13ee 0x23c11181b91836 0x23bc40885d50b62 0x167400888f112fa))))) (q (q (q (q (w 0x4d427982368447 0x234446e880d011e 0x88c0b588d3163e 0xc2c344868100b6) (w 0x1a2c008826b009a 0x24411405b8b3a 0x18844488acd0756 0xe142c8801108fe)) (q (w 0x34c23e4135991e 0x57a069c64f09a6 0x289c696416b8602 0x1f345718c7e8447) (w 0x131454e865b08a2 0x2654228829084cb 0x34b411187d715c6 0xa5c13285b7174e))) (q (q (w 0x1bdc37a822d0dfa 0x21e42ea8643194a 0x13140088885110e 0x17c195832d01d6) (w 0x1a2c44081e51116 0x9ae19f853a84cb 0x16bc54b81db04c1 0x1f5c0f9894d160e)) (q (w 0x256c3658241012a 0x304c353834d1302 0xcfc3458881098a 0x4444285d51082) (w 0xc0432181e51116 0x4c44b041f382be 0x312c1b18c010142 0x21fc0f982c306a6)))) (q (q (q (w 0x57c180833f027e 0x68441287e704ca 0x220400888851082 0x7ce0f2888b0d16) (w 0x55c078824b0035 0x794445878b179e 0x20940f988051346 0xa04681888283e7)) (q (w 0x44442888710f2 0x2afc27984f5098a 0x22142ea86431316 0x13140f2888b0022) (w 0x9960f9868b1102 0x27241d9877516a1 0x262c65284f509de 0xa0626285d50c86))) (q (q (w 0x57c02f832d0656 0x7cc13289a30602 0x44442888710f2 0x794445868b1102) (w 0x67406c817683e7 0x28cc0548d8c82ef 0x3132132c4e309aa 0x201455f812b0202)) (q (w 0x221421881a10446 0x22040f2888b0022 0xa1e0f9887d0d16 0x994211887717f1) (w 0x13546c682870fce 0x256c3ee877509c6 0x21041a6898106b6 0x220432b8011110a)))))) (q (q (q (q (q (w 0x21f40f2888b0d16 0x2d72132c4bb03e6 0x2b6407c810b17c6 0x253450b88831086) (w 0x339c11187d70846 0x175432b887f157e 0x190c4458011110a 0x5da14bc4e30976)) (q (w 0x2a414b88770a12 0x13541438d8d0fce 0x22040f2884109c6 0x7cc43e86570d16) (w 0x5de41282650976 0x20144d181010061 0x1e0c57288828063 0x339c3eb8a191086))) (q (q (w 0x275c241887f06ee 0x4444285d50cae 0xa2c6d242659116 0x8dc2d8889b076a) (w 0xe1403a8abf1106 0x1a2c44088410612 0x22142ea81f310fa 0xddc0f2888b0022)) (q (w 0xc40d087e7104a 0x994639810b0e8a 0x794345888102ee 0xef211bc1f310fa) (w 0x1f541c880751b9a 0x11ec43f8abf089a 0x1d1411b8c111536 0x6843f382650216)))) (q (q (q (w 0x444428c730062 0x794445868b1102 0x5dc32181f310fa 0x2afc5a7880a8063) (w 0x138c26a898b09d6 0x175444088410976 0xc43218011110a 0x222c34581f310fa)) (q (w 0x104c35e417783ca 0x44c098814910fe 0x2844b08da4846f 0x262421184310fce) (w 0x444428841157e 0x1a2c44081e51116 0x18d422d89e8850f 0x22142ea8237050e))) (q (q (w 0x201406f86430022 0x99408587450202 0xc40bb8c731102 0x21f40f2888b0d16) (w 0x295a018c82503e6 0x1faa0bbc1ad12da 0x223a0d6c37b038e 0x55a018c0310d02)) (q (w 0x40450c41f38256 0x9961598c3c846f 0x1e72143c16307d1 0x160c63d42978736) (w 0xb764ba88c28593 0x24ca018c0311119 0xd0c04e430196a6 0xc161e783230972))))) (q (q (q (q (w 0x1602184c39b190d 0x37142a14313934e 0x2d640af431f8b6a 0x436086815e867f) (w 0xd4e3bc86c718b9 0x329a17fc2ff02bd 0x26041548a33031e 0xdee592815e8553)) (q (w 0xe2e11082df0449 0x57a1a3c34702bd 0x250c0af41cd839a 0xb86170815e875b) (w 0x57a171c2e302bd 0xba40af42e785ce 0xece4b7815e85d3 0x57a088c2cb0221))) (q (q (w 0x3dc0af41098212 0x3ee07d815e81ef 0x57a087c10f02bd 0xbf40af42df85be) (w 0x74e0e9815e85fb 0x57a16dc2db02bd 0xcec0af42c38586 0x7560ea815e8677)) (q (w 0x57a0edc1db02bd 0xb2c0f041df83be 0x79e16581e683c3 0x57a1daca0b02bd) (w 0x2c9c0af43cf9636 0xfee5a5815e87a3 0x57a09dc13b02bd 0xb2c61c44079896)))) (q (q (q (w 0x106e437815e8827 0x57a20ec6b902bd 0x348c0af443390ae 0x1196455815e8897) (w 0x57a236c2cb1b21 0x272c0af449595d6 0x12be599815e895b 0x57a25acb2102bd)) (q (w 0x25040af428d851a 0xde1658036896f 0x57a06ac2cb01a9 0xb2c49844b99bca) (w 0xd261a4815e89a7 0x1d0226ccd7502bd 0xd040af450d8596 0x95616582548683))) (q (q (w 0x57a287ca5d02bd 0xb2c64a4511939a 0x5860b0815e8a67 0x265a29dc9af02bd) (w 0x29640af453f8596 0x15165dd815e8a83 0x57a13bc27702bd 0xb2c0eb41038206)) (q (w 0x151e165854a83af 0x57a165c2cb0e55 0x9e40af4549933a 0x100e201815e84f3) (w 0x57a162c2c502bd 0x11dc0af41d983b2 0x146e28d815e88ef 0x57a135c26b02bd)))))))) (q (q (q (q (q (q (q (w 0x44469415f8716 0x4646a7438b91b6 0x14c42ea80cc8a97 0x355430887c0819b) (w 0x15ae238847508a6 0x15ce26a84e30a99 0xae417b8a0911cd 0x11c430a855e8af3)) (q (w 0x16661a78d468b0f 0xa3c035834f0e45 0x13410782110526 0x1c1c37488ad11ca) (w 0x251c17b811514be 0x7bc0b582b90e02 0x44471830b10fe 0xbdc08a81190b32))) (q (q (w 0x2394380894714be 0x7bc0b582b9115a 0x44471830b10fe 0xb54073872280d7) (w 0x297c5048599069e 0x46408a81ef0572 0x157a2ddc2f70b6b 0x138c2ea853d0a5e)) (q (w 0x1e442c883850a8e 0x5ac15c82f70e26 0x1342f9868103de 0xc2c43f801111c6) (w 0xfa40b988428a5f 0xd642a3857309c6 0x17cc1858591070a 0x14bc3078113009a)))) (q (q (q (w 0x15aa2a3c16b0d02 0x26544a686c50a96 0x13142dd870f0e2a 0x27040df868b11be) (w 0x23942a388cd01d6 0x4447181ef115a 0x1ac185887f0a56 0x5ac15c868111da)) (q (w 0x131411d45478a6e 0x30da11dc0eb1382 0x2fea2afca2d14ea 0x251c2da456b81ce) (w 0x23940a082110dc6 0x238c29581ef115a 0xb54185887f0022 0xae4035868111da))) (q (q (w 0x14bc470421182d6 0x2704466821102f2 0x21fc0b5801111c6 0x2df2035c06b0616) (w 0x5ac185806b0a8e 0x297c1a7857880d7 0x23a2108c1bf0376 0x1a2c475452f8d12)) (q (w 0x1d44df88c68a8f 0xae21a802a8af3 0x14ea190c3fb0641 0x14d42be83bb074a) (w 0x18ac61b45b58a1e 0xf1402a84330a76 0x373a219c50f0776 0x43c01f847f075e))))) (q (q (q (q (w 0xebe28788c703be 0x14ee2118431131d 0x10c429d89610ff9 0x13cc50045bb90e2) (w 0x16e435687428b7f 0x71443a45d18b62 0x30b46d545ef865a 0x41412a85548c0b)) (q (w 0x95623d84830c56 0xf3661680f90799 0x183e56d85f30a99 0x13f434683371069) (w 0x31b441a4337934e 0x336423e80d10efa 0x127421a83a70736 0xcdc30740d188b6))) (q (q (w 0x34622d8cbd01a2 0x126a19bc45b1979 0x8f40998a3507ba 0x2ca400a41339bda) (w 0xdbc09683a3093a 0x32fc07a808908f6 0xcdc068845b027a 0x18d4636883a8113)) (q (w 0x111448e882a81a3 0x3e461680d10eee 0x1ddc222891c81a3 0x3e4068823d0266) (w 0xcdc22d8089185a 0x22626e845b08fa 0x251439f85cd0921 0x185c43340d192d6)))) (q (q (q (w 0xe00181588267 0x8cc3fe86eb1685 0xe0c2e38cfc82b3 0x1e40968154847b) (w 0x1ac186880e825b 0x16540ea855680d7 0x18845f688ea866f 0x378c1e2436f986e)) (q (w 0x65c4ad43a78b1a 0x1b2c3c88d30832f 0x13140bb43dd8e26 0x171e61f88ea89fb) (w 0x25fc0ab80f10ec1 0x36122e6c8eb061e 0x283c09487610072 0xc3c00885cd024a))) (q (q (w 0x20bc2e388eb0c72 0x4a634088ea8073 0x33e2187c37b1199 0x23aa1bdc1ef07ba) (w 0x4041b743dd8a5e 0xdbe475806b119a 0x4f405981a30501 0x131412386f50da6)) (q (w 0x22b40bf88e106de 0xae42a388df00d6 0xf742ea837b069e 0x23b43218ca510fe) (w 0xe400888e30d02 0x25da059c8e511d6 0xa5421889c30fd2 0x91c37a80b30fde)))))) (q (q (q (q (q (w 0x32941a7836f098a 0x5fc321837b11c2 0xae434088ed0baa 0x151c46f88ad11ca) (w 0xe443f83dd00d6 0xe6475801111c6 0x13f44708bf30a89 0x4447188ad11ca)) (q (w 0xf74035854711be 0xa7407f830f11d6 0xe601c812911da 0x30da059c66b0b9d) (w 0x97c01f41298202 0x2be201fc1dd0aaa 0x243c3fe8923052a 0x14cc2b4891711d6))) (q (q (w 0xfc1b285cf0aaa 0x1ba0bfc45b0c56 0x1b8c42f8aa9000a 0x16fc2c48351069e) (w 0x7bc15c84f306f6 0x23ac48788f90baa 0x9d40bf87bd122e 0x741c8813d0062)) (q (w 0xe7c57a837108b6 0x15f41e583bd0832 0x37541e285910b1a 0x5c41c28c8f1122) (w 0x12e405982e682ff 0x31c401f817f03be 0xf2c1cf8af506e2 0x16341de862b0c5e)))) (q (q (q (w 0x323c0b88891078a 0x138c3a9403f870a 0x36cc647845d007e 0xfc42e7403f870a) (w 0x30fc4cc81d1175e 0x18ac31083850bd2 0x1c32059c03f08ba 0xd5c08982b903de)) (q (w 0x5fe446891f052a 0x5fc0dc85970aa9 0x247c3fe81d7121e 0x2ebc4918439081a) (w 0x286409a84bb0ea6 0x18ac1c281011b66 0x11740b8803f0846 0x2ce059845b191e))) (q (q (w 0x1d4a09ac40d001d 0x26641e083f1081a 0x117431583850b2a 0xfc64781711122) (w 0x104c254813482ff 0x21b209ac62b0782 0x1d4c27083f104aa 0x19b20ebc45d0c4e)) (q (w 0x77631384e504aa 0xa543018dd10f4d 0x23e448f890f0ffa 0x7742d78039111a) (w 0x16342be81d70872 0xe1405981350b22 0x1aac211889108b6 0x323c22e8171007e))))) (q (q (q (q (w 0xfe31783ad02fe 0x31a2059c43913b1 0xfc09441358afa 0xb41658c36807f) (w 0x52094c385010e 0xdcc11e807b18ce 0x31cc315845d0826 0xe140b8847b157a)) (q (w 0x10dc44b417f8b1a 0x117c3a9841306e6 0x75e2c6838502e2 0x77600a843707ad) (w 0xdd41dd86070a9d 0x75c61b80f906e2 0x138c26a81dd02e2 0x75e1c2858d02fe))) (q (q (w 0x13540eb8129074d 0x4a62c6838502fe 0x1d4c0ee828d07a5 0x286461b81f70c56) (w 0x143c2c68171021a 0x207a094c3850252 0x11743a9417f996a 0x47438141d788be)) (q (w 0x23d466f809883bb 0x2514279811d0ff2 0x7bc49e409992d6 0x2f428941f783d2) (w 0x2ce03a80b3002a 0xa540dc87b90bf9 0x1eb405987fd15d2 0x2bb43ef87db0dda)))) (q (q (q (w 0x190c487888d0baa 0x377c315857d0b2a 0x8bc27588c708f6 0xe145628c5309ba) (w 0x133c0158089123e 0x274c491812911f2 0x2be2059c03f103a 0x3e463b422f8722)) (q (w 0x10542bc83bc84ab 0x10e40548b6b01b2 0x15dc05e81d684bf 0x95412f857308f6) (w 0x4a448f838502e2 0x2cc41d81a10ffa 0x243a12fc03f103a 0x25ac4d642818ce2))) (q (q (w 0x9543bb42cb928a 0xc3e094808100ea 0x664209817308f5 0x4341c2840f0772) (w 0xa140cf436f8216 0x10c45df42858842 0xa14275850511f2 0x247c1c283bb0afa)) (q (w 0x97c01f881d0252 0x231c1cf80ad01be 0x1441b780f90216 0x186c4638205015a) (w 0x1ff403280f90216 0x1492028c83b061e 0x23e4142c43106a6 0x4a448f84eb0a0a))))))) (q (q (q (q (q (q (w 0x19412f803f103a 0xd4e66988eb0ffa 0x4a448f84f30509 0x23ac3fe806504be) (w 0x23e401f881d19a6 0x20ec1878353158a 0x13946ca428580a2 0xa141dc8483186e)) (q (w 0x4a41c283cb00a2 0x1442b98c7080a3 0x143451642858252 0xd4e09483850952) (w 0x10c43018b45198d 0x13ac568436f852a 0x248c1b788f9158a 0x243c29f85af0b92))) (q (q (w 0xe141a9857d0772 0x1ec02a80df103a 0x1ff448f8295118e 0x2264085861b061e) (w 0x43409480510ae6 0x153202ac03f050a 0x1441c280551536 0x18ac60a40558252)) (q (w 0x4a4028857300aa 0x33ac1fc834080a3 0x4a422f851101f6 0xafc2578a4080ab) (w 0x153c02a88c7074a 0xe1429a857d051a 0x2234140812900a2 0x20740288171092a)))) (q (q (q (w 0x156094891f007e 0x3ee475810d19a5 0xe7c1d7405580aa 0xac1de84db17d2) (w 0x1441c28129099e 0x1e4409982f68217 0x124c3ae87590e2e 0x3054226852d09d6)) (q (w 0xe4448781ef0216 0x23ac1de85b5023a 0x23e426780890056 0x5c424a888d00aa) (w 0xfc40e8129070a 0x434241405580a2 0x1844634133870a 0xb9c162815f021e))) (q (q (w 0xfe42e78c7d04a6 0x43c6a988c680c3 0x19ac6b782e7058a 0x17a4316806102bf) (w 0xe142ca81d5066e 0xb9a030c0510252 0xe140af8c7d021a 0x57e1fc80510252)) (q (w 0x57c0ed84e50b9d 0x28b20afc3f90252 0x30a20b8c62d05b6 0x1bbc3fe42818722) (w 0xefc21184390a4e 0x23e425d8d6f0502 0x25ac6704285923e 0x12ec21185270eda))))) (q (q (q (q (w 0x248c48f88f9121e 0xafc14083be857f 0x243c66988eb050a 0x155c29a81b905be) (w 0xe140b8815f0a9e 0x97c01f881d0252 0x2234085805500a2 0x19c448f405580c2)) (q (w 0x23e401f881d0252 0x243c030888d0216 0x4cc07d80550afa 0x18628a868e80ab) (w 0x51a07dc0b30252 0xa540898601168a 0x1ff424b85d500da 0x10e4207890f111a))) (q (q (w 0xef42be85950846 0x37c6b7839b0782 0x247c1c28cd31916 0x97c01f881d0252) (w 0x3ea085c0fb00a2 0x17544d6413389ca 0x51e4a2896b09e6 0x25ac4a284f31359)) (q (w 0x5240a386bc82bf 0x247c059825f02e3 0x23ac01b890f0252 0x207407d80550216) (w 0x1dc2140c113007e 0x29b457b87dd147e 0xb2c2468bdb0eda 0x113413d84f30baa)))) (q (q (q (w 0x4cc14080df19d6 0x245c46284670226 0x247c059865704be 0x15401b890f0252) (w 0x23ac01f881d01f6 0x10e42a641338216 0x2942dd883a84f7 0x12842a68d250eee)) (q (w 0x1ff421284cd1462 0x13cc2908c630a4a 0x1db42728899068a 0x97c48b88c508ce) (w 0x247c059865700a2 0xfc40e80fb0252 0x146099810b11d6 0x13cc2ea811d0595))) (q (q (w 0x243c09480b3123e 0x207407d8055006e 0x14408588eb007e 0x1460ed82e6806f) (w 0x31aa02ac8cb12cd 0x1f4456340b38262 0x24c08481888217 0x184466e855c8267)) (q (w 0x25342b741db8baa 0x97e001844f132a 0x2702140c65104d5 0x6a436442858422) (w 0xafe66181868353 0x1944272892702ca 0x25ac49c8a5e85b7 0x132a16fc351128e)))))) (q (q (q (q (q (w 0x197a187c6f70ece 0x46434843378f3e 0x1f4c33b4341822a 0xdbe0758b8a86a7) (w 0xba2113c2270061 0xd141714371853a 0xc261c7830886e7 0xdd61fa83f10779)) (q (w 0xc21cdc62d05c5 0x107441541d583aa 0x3fc0f943a785fe 0xbfc0428079074e) (w 0xd1c0ec43a78072 0xe9e1d383b483b3 0xc221d7c1df0a91 0xa184cdf7112a))) (q (q (w 0x12bc54043b58e6a 0xee61d382ff090a 0x8d21e5c2ff0bed 0xbfc0e68279055e) (w 0x9aa13cc4d90362 0x8d434782ab02c2 0x9e417f81d9075e 0x5861dc84d90362)) (q (w 0xbfc0b084ad0795 0x6040b6846482c3 0x76655a803082db 0x5b626c8a5502d9) (w 0x2fcc0ab813b0759 0x4ee1d3848505fe 0x9e65f98d170eed 0x57209dc2ff0276)))) (q (q (q (w 0x4ee17f813b079e 0x6c415582c30759 0x24d407789b08363 0x265451b86530e6a) (w 0xd3433c87d70fb2 0xe9c09e81b106c6 0x5b2077c64305fe 0x144425b803f0586)) (q (w 0xbfc20d80ef105a 0x5844188a9109b2 0xe9c242813b0d12 0x3bc341810281df) (w 0xa7409d868d0276 0x1dc01840ef81fe 0x1cb4083873480ef 0x10ac5b68995129a))) (q (q (w 0x2bb411183950fae 0x190c262844f0faa 0xd9443980ed09e6 0x1e2c14440ff81de) (w 0x21cc41a80df02ae 0xc3400885f301fe 0x366413c40ff81e6 0xc34344824b0f16)) (q (w 0x3fe34580ff1062 0x17546968aef1705 0x1ddc0938cf48207 0xe4186878b05e6) (w 0x3fe07985f301fe 0x16c4838d3f0061 0xc01c84671a06 0x7cc06f80111222))))) (q (q (q (q (w 0x1a0418680ef107a 0x3fe07f80030072 0xc3409580b11149 0xc3418340b18c6a) (w 0x41e34080ff11ba 0xd34145832906c5 0xc44c18d0d003e 0xa244bf412781de)) (q (w 0x23c3108387107a 0x241c2798127139e 0xe43448921007e 0xc344bd80111222) (w 0x41e34081070322 0x1664037802505a9 0x1b8c380839510be 0x13cc2df81030b12))) (q (q (w 0x190c36582b906ca 0x9601885d503de 0x233c0128d030071 0x41c186813d0d16) (w 0x16c07980ef11aa 0xc2037c0ff0716 0x16c4240805b80b6 0xe2c079806f11a2)) (q (w 0x1be08380ff01de 0xfc47740ff993e 0x253419b8c20824f 0x1224696413b93c6) (w 0x1e343eb82f71706 0x5860f785d50e1e 0x3bc4fc868b024d 0x3fc018810700de)))) (q (q (q (w 0x942cf8ad0824f 0xe34497416d89e6 0x20cc1ed8101141a 0x5b401c86550162) (w 0x4ec19483630516 0x190c037830d027a 0x17541bd834d13f2 0x49c08380ff0062)) (q (w 0x168c01240b181de 0x113422d873d0072 0x190c037813d0162 0xae409380ff020e) (w 0x18d45ff402581de 0x2e0c01c81130722 0x1c3c3c6816105ee 0x3bc15c81ef004a))) (q (q (w 0xc42ea806f020e 0x1e2c104402581fe 0x1bc2f9830d07b6 0x960798011004a) (w 0x2e4a037ca110061 0x34c5a740b1862a 0x34e1d1845b147a 0x30c25883ef001d)) (q (w 0xd840c481811676 0x2dda079c09306ba 0x288207fc02505e6 0x259a083c5b7098e) (w 0x4447141279662 0x58c07b818482c3 0x243c103890482db 0xe5a0c0c91f1246))))))))) (q (q (q (q (q (q (q (q (w 0x6c02641b1884a 0x166c018401b918e 0xae222802a8413 0xfca13cc2c70671) (w 0x110c1324289886a 0xaae26e8be684cb 0x210a163c9190005 0x35c00142f38252)) (q (w 0xbfe3dd800281af 0x1e5a05cc0b9082d 0x178460b43078b3e 0xc562d087a0861b) (w 0xff219bc59f172d 0x3b40d6433986ce 0xd862cf85d0835b 0xa08bc4f3022d))) (q (q (w 0x6fc002427384e6 0x6fe0758d00800b 0x48a022c5b30089 0xc742fa412386ca) (w 0xa8e1518030863b 0xc2152c2a50061 0x73c01842a7854e 0x7360e68030839f)) (q (w 0xc214dc29b0061 0xabc01842ad855a 0xd9e2c98030855f 0xc21c3c59d0061) (w 0x1654018438d8b1e 0xeb62c28030874f 0xc21d7c58b0061 0xbf4018430b8616)))) (q (q (q (w 0xac6158803085fb 0xc210bc2170061 0x234018421b8436 0x23e0478030811b) (w 0xc2041c0830061 0x1cc018407f80fe 0x1ee03d803080e7 0xc20e9c1d30061)) (q (w 0x7ec01841f983f2 0x7f60fe803083f7 0xc20e8c1d10061 0x8640184087810e) (w 0x87e10f80308433 0xc210ec21d0061 0x8840184225844a 0x80610282008063))) (q (q (w 0x7820f1c20503c5 0x169418041e1840a 0x153c12c81e0840b 0xc2c31f42218aa6) (w 0x115427b8c048603 0x52c01082d48773 0x350434e43cb81ce 0x291424c43cf909a)) (q (w 0x155c2a883830c3e 0xf4e2ab83890636 0xf5e48b80111211 0x21521eec12b092d) (w 0x2a8423886190c2a 0x9440a43f18382 0x1e4c0b743f38022 0x1a9c465416f8fba))))) (q (q (q (q (w 0xfd615b82c305ea 0x13e061804f017d 0xffc12b803503c1 0x4341b840358aaa) (w 0x95e2d8831c817f 0x10442598bd70035 0x1be42be85350bd6 0xb5218ec3a10c6e)) (q (w 0x30b215ec0e1057a 0xca40c2437193ea 0xc061c3830087f3 0x27dc68a84fb1705) (w 0xff62ea88f31162 0x8442fd84050b11 0x24fc5568da70cb2 0x1f1438087a7158e))) (q (q (w 0x22c426484c107fa 0x329415c81ef11e6 0x17541bd834f0c86 0x126c1c8810287fb) (w 0x18d4620813109d6 0x76c3da43ff88b6 0x7820edc9f712d6 0x163421f41e1849e)) (q (w 0x69c18e424f8706 0x103e3718212881b 0xe445e6803d0781 0x89411381e90aca) (w 0x104e31582208823 0x2b62207ca01081d 0xa9c11344158846 0x594055801a854f)))) (q (q (q (w 0x2ae0cd819f02c6 0x29ca20bc02511f1 0x9be1478d1104de 0x123215dc32b0575) (w 0x18fa20cc48f0812 0x1cc0ca441b870e 0xe14209847a832b 0x7142a144138b22)) (q (w 0xcb42de8af30b7a 0x1086279811a883b 0x89a018c1cf0061 0x7e4029823f039a) (w 0x3c00d4053843e 0x982007c019002a 0x560e88095054a 0x662e581d10aa1))) (q (q (w 0x73e03b80830035 0x7461298259044d 0x30404b80a50a99 0x2a4007404f809e) (w 0x131c32c85d6814b 0xac56a4253897e 0x562e5801484b3 0x3162130c1cd054d)) (q (w 0xba431785410746 0x4c00d42a785c2 0xa42006c017001a 0x13144ca894d1546) (w 0x2cdc027801a8027 0x110413d4017855a 0xab41b14017802e 0xe8e19487f504f7)))))) (q (q (q (q (q (w 0x10fe156808d044d 0x9ea20bc4171021 0xb0c17044438652 0x25415280c2888b) (w 0x117e55c87ee854b 0x12a2232c4d70cd9 0x3ca240c5350afa 0xd1c02840818102)) (q (w 0xa742a0854480a3 0xb0422987b481e7 0x19840138316868f 0x13144a68013154a) (w 0x10c0a081228027 0x10e15c852a804f 0xeda091c0ef1025 0xeec1f683ef079a))) (q (q (w 0xe041d08b890782 0x2940604141801a 0x1802052c2b118be 0x3061a686731992) (w 0xd8a158cb6918b5 0x2c469a43b7930e 0xeee6b384728163 0xf362958819060d)) (q (w 0xfb6169899105a9 0x1ff21f7c0bd16ed 0x2965d78575014a 0x1aa435b85611185) (w 0x122607582b90d8e 0x308c52280d31741 0x2d3c5d040d3947a 0x3d40be801a891b)))) (q (q (q (w 0x4ac41d40f588b6 0x561a5801482fb 0x118451a861d0649 0x4ac296802b0697) (w 0x1eac2b3448f8a06 0xd4e2ea83528927 0xa4c0dd8a49161d 0x17540f7837b16a6)) (q (w 0x24340c989028377 0x241c1ff8832892b 0x1d2a24cc2b900fa 0x126448888fd0572) (w 0xddc0088d09092a 0x275c0ba80df1822 0x322c40944958976 0x205440f881b040e))) (q (q (w 0x7943408011092a 0x3425d847909d6 0x236223cc6350602 0x234a24ac921098a) (w 0x6ea24cc911098a 0x1314263868711aa 0x17541bd8351069e 0x246c07583ec8377)) (q (w 0x2354391449b91ba 0x126c26280430ad6 0x16243808757022a 0xd3c0f782b91a2a) (w 0x12a62ea837b06a2 0x1c1c3d68d3f0acd 0x237424d84c301d6 0x13bc28b84f50376))))) (q (q (q (q (w 0xae41bd83510952 0x4424c85d506ca 0x126e4f9880c8377 0x1de41a886a907d9) (w 0x12a615c85251052 0x87c113807304f9 0x270419481b904f6 0x762039c2ad127e)) (q (w 0x2d8c208421f8616 0x9f604682ad00e6 0x1ffc0bf84310951 0x241c298838704fa) (w 0x237448d80eb043e 0xc2c00884990baa 0x6dc468417f8936 0x5fc26288d503b2))) (q (q (w 0xc2c0088499092a 0xc7c2ec80b082ff 0x1e543d987df06de 0x6b424488c30f12) (w 0x2ea40ec89070a62 0x175446e891b0986 0x146415c80110932 0x76619689c88163)) (q (w 0xd4a10fcc210576 0x23442f785b116a6 0x131426388d51a06 0x145c27a80b10c86) (w 0xc2c1b2817f09de 0x125424c849b0376 0xff2058c6350022 0x5fe00888f1090a)))) (q (q (q (w 0x1f1a0ddc30b1a05 0x90e2dc8ac70486 0x1b220bfc17f0375 0x6dc2048405113a) (w 0x107405d832b1392 0x5fc47785310b62 0x190c26084c9194a 0x25ec23688f70baa)) (q (w 0x22c440888f1119e 0x1a0423c80b111e6 0x12a2058c01103ca 0x2914055417f8baa) (w 0x2dfa13ec9810377 0xd4e0ba801b1a5e 0xd4c0048a3d0919 0xd1425d80cf150a))) (q (q (w 0xd4e341883b001a 0x29e0538279047d 0x34e006845b01a5 0x1ada1a9c0b106a5) (w 0x9fc0cf8113178e 0x342a1fec2b903d2 0x84198814f167e 0x24fc4e081ff0492)) (q (w 0x8638f86db01d6 0x90400e89810155 0x1adc37a81131186 0x25ac36280cb1a16) (w 0x1c043838709128e 0x3415c85d50042 0x174c24980208197 0x2ea4065890f0df2))))))) (q (q (q (q (q (q (w 0x13ac28b84f5174e 0x130c25e88c5122e 0x8641d8537123e 0x1ff40658a311489) (w 0x109421887190e76 0x195c462891702fe 0x20ec29b891f01d6 0x7ec4c08d9c8197)) (q (w 0x17ac20f8019148a 0x1be429a84810c12 0x8200cc00d074e 0x4bc0dd40218a32) (w 0x5c5188b3d1302 0x1ff42ba8015055a 0x243c01080cb0342 0x195c41d80cf0032))) (q (q (w 0x236c26184bd103a 0x3405888f906a6 0x252c3158cd6802b 0x13ac2e986731862) (w 0xdba00cc3a10c6e 0x2ac42ff8113048a 0x98c0fd86f50b52 0x59415f866c8043)) (q (w 0x184416b40cb8ca2 0xcc44a586771186 0x5fe68580eb16a6 0x5fc12080cb047d) (w 0xebc00c8d0b0042 0x1f7c066890f0742 0x1ca424487950f66 0x13d45d38ba90e3e)))) (q (q (q (w 0x121427585170a32 0x195c46289170976 0x247c1a284c3097a 0x3441d82b9120a) (w 0x1de4244873a8043 0x3ac25485250bb6 0x14ec15280a68197 0x1ff42ba82ad16d6)) (q (w 0x29e00684230862 0x25c066c09504f9 0x2c0978163030e 0x6843fe8575002e) (w 0x33c01080a70196 0x231448b84bb1076 0xd1426184bd0cae 0x3448288f9123e))) (q (q (w 0xd4c40e801511b6 0x230c136400b8162 0x251c49f89c10ad6 0x1fec35f86bd13c6) (w 0x146427a8ba90e72 0x44200ac2b90986 0x9e4451833d0126 0xd1460983630472)) (q (w 0xb40ac4021801a 0x61c0b1818f0222 0xd544c0833d012a 0x5454387fd0042) (w 0x245c25d871d1076 0x20740758657118a 0x2c00688db068a 0x2c447c8353123e))))) (q (q (q (q (w 0x5ec0cd400b8d06 0x24ca00ac163150a 0x25ac56389a500b2 0x190c3b7876d129a) (w 0x340978014805b 0x2c4005868e802b 0x32e1968b5280b3 0x30b400a89d1092d)) (q (w 0x186c5894111801a 0xc6c0888a4513da 0x20ec088cc2d0412 0x5fe1a18b8e82f7) (w 0x131425d817b11b5 0x33ca0bdc8f91246 0x64c48741878c6e 0x116c616801b030e))) (q (q (w 0x236c01b89050be6 0x29120c3c4bb098a 0x5ec22d81871366 0x248c26288db00b2) (w 0x12ec47c881d0016 0xfdc06a40598162 0x188c314862d148a 0x5a406e80150306)) (q (w 0x16407c812f02c6 0x131446d845b0976 0x2c447c800b1246 0x7fa005c0b11076) (w 0x2d6c18d40158db2 0x1184192834b0c4a 0x20ec1d3876904b2 0x16600586850976)))) (q (q (q (w 0xc6c68f83290175 0x1da412c8c990696 0x12ec41d8c6d185e 0x16c446d80eb0c86) (w 0x247c3428923120a 0x2c40e808900b2 0x241202cc00b1be2 0x1bb43d840b18f92)) (q (w 0x1b414a86010f66 0x2f9c29687fd0846 0x207425d890f0baa 0x356005891f00b2) (w 0xf6206ec5dd1729 0x354617857d0bd6 0x2c6f8800b0976 0x14b403887fc81ab))) (q (q (w 0x248c2d884bb17ce 0x37c40e0891f0d0a 0x2c40e80d5120a 0x1a2c005868d00b2) (w 0x1dc5bb400b8016 0x16641d88a503e6 0x2412038c00b130e 0x243c15c807d007e)) (q (w 0x11ec06f80f506ee 0x236c22d847d1846 0xd201fc00b0976 0x189438d82210762) (w 0x1f0c1c185c90cda 0xd1425d8c43052e 0x248c067800b0256 0x2e8a01ac83b00e2)))))) (q (q (q (q (q (w 0x1d5c072846b004e 0xae469f899b035a 0x9e0e084850a62 0x22441ba871b0cd9) (w 0x29140d383a11342 0x12ec0958c430172 0x1de006800b068a 0x2ddc0a883090171)) (q (w 0xe8431b80ff01fa 0x147432889b880fb 0x61440083570cda 0x1dc0d3834500fa) (w 0xd44828027121e 0x12ec038803f08ce 0x248c34189230016 0x131457d88da804f))) (q (q (w 0x2c25d88f9004e 0x12ec247883a804f 0x2c012800b004e 0x9e2ec83348017) (w 0xd627280d31075 0xc6c049807f1675 0xfe15680a9033e 0x1aa44ca872105dd)) (q (w 0x37e427a81190682 0x12a440387790ede 0x2f82038c0eb0a4e 0x9e40bf823f1302) (w 0x15d400b812f02c6 0x29c03881a10ffa 0x2c2ea883b019e 0x195c48f88c5122e)))) (q (q (q (w 0xd446d88f9001a 0x56203bc90f103a 0x2a401f8981011a 0x142403881a10ffa) (w 0x2c2ea883b014e 0x195c48f88c5122e 0x207447c803511b6 0x3403b8b9d121e)) (q (w 0x25ac1f6893680ef 0x1de43b682df0d52 0xae43d1851f0c22 0x1f400c807080fb) (w 0x127a038c3af01d6 0x5c231807f825e 0x1c40d087fd0aea 0x20ec31b88c50742))) (q (q (w 0x245c075807d09d6 0x20ec06780a70016 0x236c47c8657123e 0x5e03b881d006a) (w 0xebc52285070281 0x5c3474035929e 0x2ebc5eb8ba0802f 0x1de341801680e3)) (q (w 0x3a03eca151841 0x1c205cc4e309aa 0x44427184d5169e 0x2ba038c00d0412) (w 0x366c01940af87fa 0x21c0184033801a 0xc6c143801a8063 0xcc05982030062))))) (q (q (q (q (w 0x236c10484e9015e 0xde45d34031948a 0x22dc496801d0392 0x2c089831b059e) (w 0xc2059c8c5122e 0x66c0b387c3007e 0xc603882af148a 0x24b42908df91185)) (q (w 0x1ff42ba82a4807f 0x37e459a8bb90846 0xd344c089491186 0xfc5d383df0062) (w 0x1bd419488c50166 0x329419686f30db2 0x190c03e832b121e 0x245c491800b11f2))) (q (q (w 0xc6006807111b6 0x59c152812f1ad1 0x15d42248b6b0a0e 0xc40d087fd014a) (w 0x5c15788f9103a 0xe3a018c00d00ee 0x18341df825d0076 0x4e42f280330432)) (q (w 0x13a421b8bb3015e 0xce1d083ad0c6e 0x33cc4c289590591 0xcc00784610956) (w 0xce31b82af06c6 0x127c3eb844d0e91 0x252400c81130cee 0xe8431b86430666)))) (q (q (q (w 0xa9405980aa8033 0x112404686d9166e 0xd4401986f30dea 0x245c5228019069a) (w 0xcb41958329055e 0x2c47c864300fa 0x3446d83ad1246 0x1bd45d3803e8067)) (q (w 0x13ac00c403b8de6 0xf7c01d83510666 0xcac46289170066 0x23e4321807d065a) (w 0x236c1d689230016 0x1184283807e8033 0x1ff4052844916d6 0xd41d080190342))) (q (q (w 0x23e440e80310c6e 0x6603b8017055e 0xc6195832d0de5 0x64075807111b5) (w 0x5e41d8017103a 0x20ec4878a45129d 0x32b438089f7148e 0x37c01b89050572)) (q (w 0x116c48f8a3d13ba 0x253c50c8bb08033 0x5dc385890f01be 0x245c005848514ae) (w 0xdc48285b1118a 0x24140e080191246 0x247c00b88f9006e 0x26543a78cac8033)))))))) (q (q (q (q (q (q (w 0x28cc11a403393c6 0x1c74054843901b2 0x33c1a287c3148a 0x1c740104035801a) (w 0xd427384410552 0x18c41d800d0ffa 0x247c00588db01d6 0x207400b801911f2)) (q (w 0x862d883f08033 0x15200cc0190d1d 0x4546db40358e3a 0x245c01a82b90232) (w 0xc6a01dc81d118a 0x18dc5c48bcb06e2 0x241422d8193121e 0x5c40e883b006e))) (q (q (w 0xcda01fc0190be6 0x149c06483e109ea 0x1de423a865b176e 0x1afc3638995129a) (w 0x2cdc06640558c86 0x112415982650186 0x53c08987fd00ca 0x3407586b7198e)) (q (w 0x1afc019805480e3 0x17cc462800b00e2 0x15602f832d01d6 0x196c30c856b062d) (w 0x26544a6847108ea 0x852038c0eb13c6 0x28240a18d470532 0x231448b80350232)))) (q (q (q (w 0x1c438786e5103a 0x190c2f9881d0016 0x2dac06286831246 0x1c63fe84490566) (w 0x1c2437989f105b9 0x245c01a803b1412 0x3ac019870f118a 0x1ff41598071103a)) (q (w 0xcb419480550342 0x1a0c491805f0656 0x23e400c80170016 0x20ec40e803f11b6) (w 0x662d68904802f 0x1f04018802906fd 0xb7c4e0847514ae 0x1af44f18995129a))) (q (q (w 0x3ac34c86430d7e 0x1b4c03381a48067 0x329401886f50d2e 0x114c0118a6b121e) (w 0x245c2388475089a 0xcac3218515118a 0x20740758699065a 0x248c04488db0016)) (q (w 0x8e00b85030d0a 0xf2c0188a570029 0x27c435482df0f9e 0x52401187510e8e) (w 0x3ac34c86430296 0x22446d80330572 0x5c3428923123e 0x560058917103a))))) (q (q (q (q (w 0x8e24e834b0f85 0x140c3b480150226 0x8fa00ac83b002e 0x344c04035801a) (w 0xfe0068ace8077 0x304a02ac00d0d4d 0x345f54067801a 0x1de0068cce80e3)) (q (w 0x30ca03fc00d17b9 0x3444840af801a 0x3360068cae8167 0x362069c00d053d) (w 0x3421940d5801a 0x3d6006867c81b3 0x2aa07cc00d13a1 0x341fa40ab801a))) (q (q (w 0x36006805281ff 0x2e0c20280470425 0x1f7c06087291532 0x196c37487910f5a) (w 0x1c4c38b85890062 0x1d5c652837b191a 0xca432185d503de 0x11c18e890e808f)) (q (w 0x12140118113025e 0x1a1449189170016 0x1c743b4883b123e 0x3ac00c864300fa) (w 0x247c40e808911b6 0x2c00b86851246 0x1a3400a80171be2 0xe841894015802e)))) (q (q (q (w 0x11e321807c802f 0x52029cb631959 0xf7441d40c182fa 0x2140f0411189d6) (w 0x4be2c6824f140a 0x26845d780b31759 0x69c31b812b10d2 0x55c07881ce8273)) (q (w 0x16400a414182b6 0x16600a813d1346 0x13ac088825b01f1 0x22c04b80ae8223) (w 0x147c21184310ffa 0x1f0c0888d150eda 0x2c49180cf173a 0x20ec14b80c1171a))) (q (q (w 0x2e9a04bc01500b2 0xa5421889c3020e 0xfbc52240af8baa 0x2bc3fe80f51436) (w 0x25c32182470dea 0xdec41d834f06a2 0x2c15c80590182 0x175400a8917118a)) (q (w 0x25e48788f9123e 0x34fc5d0812f1209 0x40407888db01f2 0x20ec0958b8d01be) (w 0x544878059012e 0x8f444489048183 0x2d24555862d148a 0x554463806502c6)))))) (q (q (q (w 0x2e340608a1b025a 0x25c41d812b052e 0x243c00a805903de 0x140c3b4802280cb) (w 0x54032883b0256 0x248c1a284648047 0x2cc06f83750032 0x1c6c1ab87c3081a)) (q (w 0x4ac14b88691342 0xe840d386370016 0x16400a891f0046 0x4e441d40599076) (w 0x5600a802300b2 0x1aa438b81ef0509 0x1d443ca85868047 0xc02011c02303de))) (q (w 0x5dc46840598c6a 0xa40ff406591aa 0x2ce0ed87c4812f 0x20cc321853114ae) (w 0xc18572 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8322211925),(2,6287809446716622969688733140688914),(3,8412152194057900466201),(5,14429167669),(6,574460400068223070638363279400),(7,14631420108),(8,2040039),(9,1032479775828391192233274474540),(10,16644759605),(11,1044962122244219013),(12,614087172869461625979296620564),(13,9798992004),(15,463926290983329833),(16,309519165702405862786815303700),(17,18279035132504036852375517833568919572),(18,2039961),(19,59485244996039046928677399369762684972),(21,15101280465),(22,7160000109254926541966853192302645),(23,936857587298902149),(24,14610384314609596538926),(25,695760085179688264457116885017),(26,12483674284),(27,16644874453),(28,14362550358),(29,12819202207),(31,1548462),(33,1387177408263987241),(34,911231467481404650877782196265),(35,563000534983155732),(36,15348082927576656674823),(38,2039920),(39,72543592894139377095082119),(40,1031422182813761588),(41,13245217137626236395540),(42,12483698833),(43,8782592875429484397964748338118660),(44,16711868456),(45,16711843880),(46,10367579129515149041681),(47,4612122914324513988633),(48,138555110064225),(49,34155733486817281222803473),(50,37887298060225242308103738965558460482),(51,855787295777161361),(53,136903560470614),(55,1085468676407230504),(56,1040453574142902404),(57,6247556631622966589752288020332569),(59,139102516404377),(61,9195020328),(62,4612235508163488948244),(63,1040453574142976132),(64,101714758869125),(65,84121834528808),(67,9195003944),(68,15101255893),(70,9731907624),(71,10268778536),(75,6247705145133938900292068507426841),(76,15237447501879384940548),(77,74961518311344329976963220),(81,14295908485),(82,9150670547927571955728),(83,76473708391820324906868776),(85,8191210147224912838788),(87,8214685408644813444548354524913681),(88,74961813094416700242567209),(89,943384666806015522146343469106),(92,14832804046),(93,4612235516959581970452),(94,112710613344391),(95,117110337732660),(96,4990037328141817596122070917021749),(99,136349710696585),(100,1585320401255964704),(101,2535563670948496279326199938261045),(102,1013431976580538567),(103,139102919516319),(104,15238055566997541543958),(105,1085488468354916500),(106,999896434726805646),(107,4169401057656674099225),(108,72544109497569378330771508),(109,114859316620756203868667949),(110,2535581008456939921866618655162412),(119,1253428),(121,8855468580859315888180),(123,10000425012),(125,138555109974229),(127,93698687824666223289204758),(129,4612194981816438407209),(131,4612194981816639815757),(132,10000310324),(133,15938549896716266938413),(134,14295408692),(135,117107988668468),(139,129661205300309603727384597),(141,12618036868861837647879),(145,125351036878872),(147,549490835746889750),(148,16175112405),(153,990895281846394932),(154,1040457421158416519),(157,126038375953625141144420405),(159,37783101291041913840508953),(160,101165338640424),(163,15237519568273341603862),(166,8781690632659352674449),(169,138554371768461),(175,1860047125753815062),(176,136903559790678),(181,16711622708),(182,990895282786033716),(183,1927602769834524742),(184,279805582297411199889548951572),(186,131955690741894),(187,2535581006945672002919285763260482),(188,3800484171886341857302),(192,76171477301772567651794985),(197,1396172514904227881),(200,138552828133500),(202,6493970066010503438376),(203,4612194981816908103740),(212,4501514517374651056198),(213,222108194734179),(215,218259904036963),(216,98531623699649384388550662),(217,4612194981816908365884),(218,563001636306796566),(219,37783101304556012197101621),(223,262473514684107295089815363609),(229,10773348927599370608644),(230,95118829191208),(232,8744801627218558124072),(233,90718635196456),(234,125905154768936),(235,117112150016204),(236,20771337592410081520240228794521526318),(238,3210003713942310035476),(239,125905155432500),(241,1026915284114505769),(242,2040049),(243,1026915284114505781),(248,10920936384940078211079),(250,56630687506439),(251,9150657044827888492583),(252,96218475716648),(254,127004801294376),(256,95668719894569),(258,945823972414286739894553821228),(259,4612194981816908365865),(260,16175145000),(261,74357793388417197140197542),(264,767554863326364489163036991513),(267,97317987590184),(269,128104984256552),(270,6789194543930004275240),(271,51177813401390209603075898020060315668),(272,70126147164355527891656745),(273,37783101291041914310328400),(274,8560118009300832550952),(275,8560118009300698333224),(278,1769972931565568044),(279,4036509030292569337209723201912873),(280,1108007568553533587),(283,14295867545),(285,51179983923792155208082830949207154713),(289,762608847633171727719290216468),(291,37783433282871452972195881),(293,101165741318279),(297,500916415587222887709215670744273933254700),(298,15369674899),(299,126038375570812574338818089),(300,1013430877068910751),(301,999920074226868371),(303,1032478868691268590847188967502),(304,72846340749789057327202344),(307,2150190463861525459951848452857881),(308,10330559509787811454981),(309,137451504132148),(311,911213334036886345598858813481),(312,1216014784571498502),(313,32040113279997874037760032),(314,1966192),(315,72846562344937014544752692),(317,855787295642624040),(320,139100771573812),(321,122060220211335),(324,1071980420802404494),(326,1044961022799028276),(328,12544348973407935283220),(333,11879702568),(334,1548340),(336,8892267488468435869832),(337,11879686184),(339,4990067040820483842164485721940020),(341,123709958037649),(342,11879456808),(343,16174686248),(344,626470506366942364320038092964),(346,15089657353967874932752),(349,1387177408666705940),(350,1387137824704372755),(353,12550823988),(354,959370085729984564),(355,1878068120661958733),(357,1860047125552488470),(358,107598382906348208862437427),(365,76473413554718501531771039),(367,227057338851375),(368,846777896962129972),(369,846777896961998900),(370,123709890871443),(371,846774597487591476),(372,846777896022474804),(374,999903581552402574),(376,3468379745757778223129),(377,9298280535365206507668),(381,1116971878934913049),(382,12415565864),(383,508962289740341333),(384,16712122408),(385,6308091860250353609142682482032660),(386,8080633258426521223300),(387,33853944789819433645621292),(389,16711622696),(390,67077122334767),(391,2150173130585465956268739333046316),(392,20771662150583564192132749380511014934),(394,277332120254960645426268094510),(396,15237560097920202039335),(397,1117010915759415428),(399,111234309995293603084910637),(400,8855450583504914513972),(401,986405429000265876),(402,1126023616599310495),(403,436896998315434009),(407,9150670524837828640913),(411,277331515718263861816842534956),(412,32039855012066195602448388),(413,12685107252),(415,120960709206068),(419,1860053722890674195),(420,1139542662422634548),(427,1080948033275986066),(431,123709353992340),(432,309519165997400627436425879556),(434,67),(435,136904835899432),(436,1720443783642538031),(437,1540284404982276118),(438,224307217989731),(441,1139511872741081140),(445,495452588020768809),(446,97926090784100854744162325),(451,16712015912),(453,14227914836),(454,132506789388328),(459,1468220762757849094),(460,1468229558850871302),(461,1022420481855356980),(465,69520245219307597798375440),(467,15638241320),(468,103367253218159251729735705),(469,8560325195776425787526),(471,15638257704),(473,846764150986211380),(474,1531277205459083332),(475,855787295105818664),(476,188022595969049),(477,1002834194205556931943454638084),(484,15053020595190753755202),(485,93097618525725993520513029),(486,419248647505930095806747381927993737068585),(487,1002834193910409017964586123268),(488,1022420481855488052),(489,614089594669226572198767263903),(491,876646),(493,117110337642646),(498,114860939934234693262360653),(500,932349587141902486),(502,762608544811195802385639653396),(505,16710942744),(508,120956615032893),(509,118208171499572),(511,5050852369907325216230192140050473),(513,138546787024920),(515,1121499673254854708),(519,34155954856757214356750344),(521,75264081870705449968771113),(522,1121522215592443985),(523,15033171992),(524,1540278906820091926),(525,136905707946024),(528,12618036870511105089543),(531,12986944728737727643665),(541,8892262985418564313228),(543,1044936279626752040),(545,855785094001434664),(546,846779546632224820),(549,1112492474402897972),(556,114362363207689),(559,871574470501428349508562632729),(566,8264825944947502260245),(567,132506654990502),(571,71637304380335269904613428),(581,188022595969046),(587,122060220711062),(595,136903559970902),(597,999919526551478414),(599,139102516609076),(602,139100570148916),(614,307041169708493863709477290050),(616,131956496638158),(617,1139537709519003701),(630,136903493189684),(632,16912449632),(638,2535581006945672002919285360599106),(639,37783433354950489970221076),(645,1139533865390080096),(648,959370087072161844),(653,120960574963764),(668,262474421489161483201370275844),(670,76171514195260165181767876),(672,131951395651636),(675,15101247574),(677,1261030437329993735),(685,34156139261143708042731537),(687,762641190346958614216835506226),(688,11363649242107861958661),(689,15237506057473788264511),(693,11363433067675876794373),(694,10330559509787341668357),(696,1360499282686944387093446715847649129130197033),(697,131956228137166),(698,136348636086288),(699,120960574341233),(701,37783433377473435775156301),(703,188022797295635),(704,1044958823239434373),(708,1400681613432176678),(723,115154353777909426801123369),(725,563003285574238233),(736,37783101322573159217160272),(737,4612235513113841639501),(753,115465919339359775612452942),(758,8276163990502839726534314276036674),(759,4612194981816908029997),(760,262463237744544753136515039236),(764,4612122918174616682528),(770,1117013668162347142),(773,4237311749177297981555786200275051154778791982),(792,114859316620751259287593005),(797,37783101322569310993514564),(798,1544803399852851260),(802,1711436585126027349),(805,60479716868155),(806,123709890871429),(809,1531277205459083284),(817,76171182117838041390915780),(819,549501283858890793),(823,13577312605488041173069),(824,4169428084752130580505),(829,1860034479557951510),(835,309519165997544756919495245870),(841,999903581552427155),(842,1769950938648330244),(843,1787965337157812228),(844,4612100396326377136148),(845,1751958533056086060),(846,1823994134176776196),(847,1720443784716337231),(848,1661881595122647120),(850,1261030437799796743),(852,3547445),(857,3481873),(858,3547409),(864,3449113),(866,3514649),(867,3547417),(869,549499634591449126),(870,170428463259667),(871,3468379744108309454855),(873,3318049),(874,3350817),(875,279807698323486957053413761044),(876,3252517),(879,33854018585804027250196524),(880,15089819494548301324294),(883,2892073),(884,3481897),(886,3547433),(888,14499618272979467206722),(889,1783483730447679532),(890,1819512527466643500),(891,1842030525603495980),(893,1396172512689307655),(898,16644972668),(904,3137847),(907,3547447),(908,14942340130748496445506),(910,1116994422614433833),(913,421967749342159459622477478531062644752388),(916,3252551),(920,1108003719121903763),(921,3318087),(923,108202661339683947062591529),(925,14610298737421724516418),(926,1878068121400131634),(927,1860038328989302806),(939,1396172512890789910),(941,4501501001627026997318),(945,262472305979671137239970709570),(949,132501822644359),(952,307041169708493863709275947074),(954,3514721),(959,101165338525719),(961,3416421),(962,3449189),(963,3481957),(967,3468402264857574031380),(968,3481959),(972,3689691126248151072774),(977,29319919527918515348176916),(982,3481969),(986,1860053722890649650),(987,107605761626495690282967060),(992,1711436586065436741),(993,136354073264332),(996,4612194980714644938793),(1002,36876406926329292692013126),(1010,1540278906014343187),(1021,123627313031444986157334553),(1025,103065538317132801738752078),(1036,11363649245956354228265),(1051,1612345298024800335),(1052,462804790350093481308189430282136003452934),(1058,11437445244293854076953),(1060,34156213174254881670037540),(1062,14942245541958624911366),(1063,1540282755445891091),(1065,63140865403075485556377005533702864942),(1068,63140865403075485740866971965516628014),(1069,462804790350093481308189430282135533568004),(1071,170430141087763),(1072,74357793388417197140459718),(1073,15385147574503101579341),(1077,136353803935839),(1081,4612194978517433884692),(1103,1126021967331893407),(1113,32039670540121858879045636),(1121,1787965337627713540),(1123,136349240836228),(1131,107599010140683813456879657),(1146,1540284404713701401),(1157,1711436585126035507),(1162,1720442134777831503),(1170,12618036870511105556559),(1172,1265564827444174880),(1178,1540282755446382614),(1181,34156213174253781957345348),(1186,3383639),(1187,3383607),(1190,3416445),(1192,37783433354953239219109968),(1193,37783433354953239219109920),(1194,37783433323428041827393568),(1197,1720443784716410942),(1198,15385071001762416369684),(1199,7933050298088102748294),(1202,138003474981012),(1203,170428463489046),(1204,1531274456680013844),(1205,3383679),(1212,37783433377478385121067088),(1213,138555176222816),(1214,16711123040),(1219,12416393256),(1220,36876406926330942429200416),(1221,4501501003276764282912),(1225,1117016417612955807),(1226,3416405),(1234,210015110414430),(1235,127008694296791),(1236,3449173),(1242,210015110414398),(1243,122060220391559),(1246,8191210140077751656583),(1248,1387155418031357977),(1251,1108005919286091923),(1252,262470492037476332793191841836),(1259,120960709206164),(1261,1720437186975481918),(1262,139102516822164),(1265,3416373),(1268,1108003719927292039),(1271,4612194981816908349520),(1272,3514709),(1275,3383655),(1276,4612194981816908029993),(1277,210013231210558),(1278,3468402264857574285337),(1279,84122707058824),(1281,4612194985665198800944),(1283,119860459266183),(1284,170427859460137),(1291,14020088513050473963612),(1294,4612122915425703395350),(1298,101165338525829),(1305,936845491127328910),(1307,3449175),(1308,10330559500991047294984),(1309,549490835746865190),(1315,1612350795918647337),(1317,37783433377471237355864141),(1319,37783433305411993446514748),(1321,169328817643556),(1323,1711436585461653596),(1325,122060220711091),(1328,262472003526792244406432153644),(1332,3121495),(1333,127008492937426),(1334,3514711),(1335,3210116313280856506393),(1339,13134568224770857803817),(1342,3468379744108309430294),(1344,139104865665236),(1346,990909028627636371),(1347,34155733495824480477544465),(1351,10330613552982870114321),(1354,477416199211614252),(1358,37783433354950489835978772),(1366,11363577184513824161817),(1369,3579082729299831341076),(1372,12987016787981905371153),(1377,1108007568553975958),(1378,123709958037712),(1384,4612194984565821653040),(1385,4501514520122959978537),(1386,1013430876867526815),(1393,123314603042287727034376258),(1394,13134644792563942072388),(1395,1020100375804530819952653279273),(1396,10920981420936351916049),(1398,1720442135448969310),(1404,2535581006945671939854045827956777),(1408,1612349146651205673),(1410,4612194981816907989030),(1411,114852565035847539765919788),(1413,32040297760945562395926534),(1415,1657386792527913008),(1429,936845490187804807),(1430,1612349146651205670),(1435,114361021636741),(1436,1387164214594281513),(1440,168797668150216573936684183442075429158916),(1446,208924121587772),(1449,32039854985043497655459884),(1450,1711436585461653564),(1451,3910984495093021786156),(1456,15089733912412425437188),(1458,208915598762076),(1461,9150521906050125414545),(1466,25636356155),(1467,136349710721158),(1473,1612349146650951721),(1475,10920927381589449711621),(1480,1720442134375030846),(1484,10330613578272711319569),(1486,139104865722574),(1490,2941239),(1491,14942340134597927993410),(1492,14610298741271156064322),(1493,1044962121573073032),(1495,136355616866513),(1500,12987070831176427241489),(1502,34155733495824480477560849),(1508,210015110283311),(1509,1108003719927685279),(1512,1914091971422290000),(1519,29319919527918515347783700),(1522,999919526551478422),(1526,136905708314808),(1530,596758434119235748101247860910),(1531,9335178527112722612397),(1539,12544200348022960726041),(1541,932341890560434312),(1543,4501514520123564343376),(1549,1603340847884836900),(1550,4612122917624860639254),(1551,1540278906820018201),(1552,169328817643540),(1558,14765695109),(1572,36875853429412795251048468),(1576,1878068121400131637),(1577,15101239429),(1581,9335137996365948010660),(1585,12987016787982039588881),(1586,13429734148748914294845),(1590,123709487833223),(1591,14647097636781151133702),(1594,15238406781248626540566),(1596,123709823770783),(1606,1715931938080210966),(1611,10920981420936486133777),(1618,67077121941551),(1629,12617996335915704442950),(1635,10330613552982870097937),(1637,238047623168022),(1640,1585320401323090000),(1641,125908511531156),(1645,4706086072895540253909463344054357),(1648,14093875484396838723671),(1649,1396163717401845785),(1651,1720443784515035223),(1652,8191286718314182819985),(1663,139105000063189),(1665,136904567349432),(1666,28412966877232324765974536),(1669,25636487227),(1672,13577366650333441073200),(1673,126045163959114853190877234),(1674,1860048775423967273),(1676,959367885968556179),(1678,1603336999258267693),(1686,1720443784716410974),(1691,1787976885251268612),(1692,8301967182756440096913),(1701,3763487110841554223108),(1704,10920792269752002215943),(1710,1819512526996881452),(1713,8376937254509023636203131195768838),(1720,14610330271413866733609),(1721,119688268305299409180672066),(1724,32040223973969267557703684),(1728,12027628455864977121286),(1729,269902968419197943425664540733),(1733,15238055566997742870553),(1739,10330320810210796642311),(1743,10625833546546344632344),(1747,2535563671855448907461402672087084),(1748,1720513053948624943),(1758,1116980129031184516),(1760,8376944688194368188018378387767378),(1764,1603372184301789285),(1769,1720437186975457367),(1771,15089733919008555704326),(1775,127557309071495),(1776,1337691692459679785),(1780,1112493574183149727),(1781,76171440408285519812329668),(1785,8781690632659889864870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52032c8a900c9 0x14c58040f180b2 0x44c56140538572 0x251c68a875709d6) (w 0x241c0ba8cd281eb 0x116c4f485d500a6 0x18d40088911107a 0x37c2b989d680a7)) (q (w 0x18d422d8bcb00a6 0x3ac0114053907a 0x246c2ea805311ba 0x9d400886811222) (w 0x1a0440f405386ca 0x3c400a800b00a6 0x27a42b9857680a7 0x3e622d88351796))) (q (q (w 0x16dc1088ba70b11 0x2d9432d82d50dea 0x32943e28701069e 0x190c07a837b048e) (w 0x7bc1b282b90baa 0x3d631a801101f2 0x1644010c02111f9 0xd1c3a341118022)) (q (w 0x4ae1b283cf0d2e 0x1ed43e8845110a5 0x4ac2b587010d52 0x177401886f5035e) (w 0x190c12383650bb6 0x22ca095c32b0572 0x25e454e84250856 0x6c4e3800e825b)))) (q (q (q (w 0x16bc2ab83890706 0x18ac5e589e9025a 0x27042b5823b0372 0x2e9a096c2b90c6a) (w 0x269437a84750f82 0x25ac16f89f10fa2 0xd9438087090d52 0x4ac096812f8c86)) (q (w 0x190c12388350a6e 0x152c02f832b0572 0x44400889090066 0x8600888d30042) (w 0x230c2c48c8d10b1 0xae416a856b0422 0xdec1a781ef06ca 0x329403e80310baa))) (q (q (w 0x4641cb40338c86 0x25ac3ab8b83122a 0xcc380894713ee 0x32942ea80310e52) (w 0x2d92019c64300fa 0x190c01985a30166 0x3d401082b9090a 0x15ca010c2750c6a)) (q (w 0x275c07c80c11796 0x18d4008845b19a6 0x204118801a8167 0x16243f6804109d6) (w 0x1bd439180af0d3a 0xdec1238ca5069e 0x190c0f7882d1a06 0x235446980650baa))))) (q (q (q (q (w 0x38407580e70166 0x2c242802101be 0x9d400a86350022 0x14c1b280f10572) (w 0x2e9c57181068043 0x12c0d8406589de 0x16243b687570a46 0x68c0328d150206)) (q (w 0x1bdc3698733015e 0x91c652834f0dea 0x7bc2ea864306f6 0x12140108817102a) (w 0x9d400a80110016 0x14c1b280f10572 0x334c1ff81748043 0x23c44fc88ef1062))) (q (q (w 0x23c2025c0110112 0x233a032c0110d16 0x23cc01140818d16 0x175434580eb06ca) (w 0x9d402580650102 0x8c34588108047 0x5400580530042 0x79400a802501e2)) (q (w 0x131c2b8400b802a 0x5632184f3097e 0x13341f583e71275 0x31443eb40218ee2) (w 0x23ac32484a51ba6 0x82011c5310016 0x23ac0018917118a 0x8629885d50016)))) (q (q (q (w 0x5bc3088a6d1249 0x12e27983930352 0x23e402580230041 0x2c47589230d0a) (w 0x248c5408037120a 0x248c269890f0016 0x182010c00b11d6 0x1aa408540238cae)) (q (w 0x32940df821f16a6 0x2722029c0eb0c86 0x1f4435482bb0486 0x130402940618c16) (w 0x195c07d88db0992 0x245c00588eb0a6e 0x13e43ea4053918a 0x113c02980658726))) (q (q (w 0x2c47580fb11b6 0x24ea029c6430cae 0x182040c3e707c6 0x23143b180eb061a) (w 0x14c40408643122e 0x6a2030c5d50b62 0x2be321839309f2 0x1f5c3c182cd0e79)) (q (w 0x13dc2528dd30366 0x16c429880af00c2 0x2c4758053120a 0x32c62440538c86) (w 0x3ac32182b9037e 0x231439d81af089e 0x236c29b8061922e 0x2c475865701f6)))))) (q (q (q (q (q (w 0x28dc08e84188167 0x176c27c89a50fb2 0x236c22784c90166 0x195c00588eb01f6) (w 0xe9443040b3923e 0xc94302861d0c4a 0xac21a845d060a 0x13ac56282ab1076)) (q (w 0x26f430240c198a6 0xaac18281670956 0xd3463c89930f86 0x23ac08e81271076) (w 0x32e62986430016 0x1d8c1ef80c18182 0x12ec48b88c511b6 0x26d2078c3af11f2))) (q (q (w 0x2d4c07acce30e22 0x2ec195832d01ba 0x3c426480eb0c86 0x2c4758917118a) (w 0x3c648f89050b62 0x28dc3188935061d 0xd441a786a9129a 0x49c3ef87d70fb2)) (q (w 0xf1c2ed84f9134a 0x2cc482811d01e2 0x190c00588eb122e 0x840118053121e) (w 0x1812059c81d123e 0x32c1c0835f1bbe 0x13dc260802b11b6 0x243c1d780b30942)))) (q (q (q (w 0x23ac01188f900a6 0x8425d881d0016 0x99c46d4053923e 0x245c462853701f6) (w 0x2ce32b800b11d6 0x204424828f0c15 0x2bc0e084a30b4e 0x24140c085b10a62)) (q (w 0x231448785d50166 0x195c00588eb122e 0x182057c643123e 0x2c47585370ab2) (w 0x3ec46d84c10992 0x13e417840618cae 0x23ac07d88db00c2 0x3542030c6570016))) (q (q (w 0x32a034c39900d2 0x245c462871907be 0x13ac0348cbb0976 0x8b437a82ab0e5e) (w 0x1ea4574826f0ffa 0x70412b86e50eaa 0xcac196801511f2 0x2c47585b10f92)) (q (w 0x1b5a00ac8c5122e 0x3ac06e8da7051e 0x245c462801511b6 0x1f24196832b0b62) (w 0x2b9c1be8a76802b 0x25ac393878312ba 0x2b4c4d2869b0fae 0x541e385db09f2))))) (q (q (q (q (w 0x16c43e4832b065a 0x2bc2ac8061120a 0x245c010864300a6 0x2c475891f103a) (w 0x375c38083ec802b 0x4740fa8351028e 0x231457689db0c26 0x1a1447c84f3122e)) (q (w 0x8600588eb1246 0x375c34b81c705b1 0x1aa451b8421109e 0x8427987df0fb2) (w 0x248c34288f9118a 0x3472010c00b11d6 0x4745a981470f02 0x231427989db0a62))) (q (q (w 0x1a1447c804b122e 0x29c41d40539246 0x14c3ee877519a2 0x19c4491868511f2) (w 0x231439d83c90042 0xdc482804b122e 0x248c34288f91502 0x19ba010c00b11d6)) (q (w 0x2daa025c42b0d42 0xb6c2118a8500aa 0x1ff4668834509ca 0x1f740d0883b0eea) (w 0x17543248dd31316 0x1a1447c84f3123e 0x24140258021006e 0x1a1447c84f3006e)))) (q (q (q (w 0x17545408015103a 0x23ac49184d3121e 0x25a2010c91f0016 0x3d2025c8db01d6) (w 0x13e45308b530bba 0x32a029c32d0656 0x7141af84dd14c2 0x294c06f88f9069e)) (q (w 0x1f416f8d8b19c6 0x2c4758917118a 0x195c07d89050c86 0x1aa438b87c5103a) (w 0x3ec4828a170fa2 0x1f241d786430cae 0x18632b80fb120a 0xcb4029869f0409))) (q (q (w 0x1f144b5806100d3 0x231407d8905142e 0x2c475881d122e 0x197a030c6430cae) (w 0x27c44b587cf00d2 0x3ac22784710e8e 0x245c462806111b6 0x5400588eb103a)) (q (w 0x243c0108643123e 0x23e426e80c080c3 0x207400588eb1b16 0xf7c03ec3af0042) (w 0x247c2db865b0f8a 0x1f2401080150c86 0x195c07d8905123e 0x12434b40af8042))))))) (q (q (q (q (q (q (w 0xaf46b880e70c2a 0x70402287b70a86 0x2414057832b00fa 0x207448b88c501f6) (w 0x243c32b800b11d6 0x1f44354894d07be 0x1eb43e587850f8a 0x1842db865b0f9a)) (q (w 0x540108643123e 0x236c07584fe808b 0x23ac03085b7008a 0x247c00a881d0016) (w 0xee2022c0210c86 0x2c47587c5128a 0x1d5468980308093 0x474093848b06a2))) (q (q (w 0x115427b86430572 0x1f660388da80c3 0x3ec4828049142d 0x236a024c6430cae) (w 0x11427b804913fa 0x5400588eb103a 0xce2022c91f0042 0x2b9460d85c30052)) (q (w 0x24142d8853113de 0x195c48b846701f6 0x34b427c804b0c86 0x1f2c4b589a90f0a) (w 0xa600588eb0f8a 0x11c43a3896b00d1 0x3ec46d80eb089e 0x197c32d89050b6e)))) (q (q (q (w 0x245c462802914ae 0x1143218657103a 0x2c47580150042 0x3ec03e4029923e) (w 0x26544a68a57120a 0xa422a8dd30fae 0x2c475881d008a 0x247c0108657002a)) (q (w 0x1b943d4826e802b 0x30744aa81d88043 0x100405281a103ba 0x5448b88c507aa) (w 0x2c475881d023a 0xcb449489c88053 0x7740a48c1d12aa 0xd442798643023a))) (q (q (w 0x46a022c5ab069e 0x1c8c34e871514da 0x1f1438080db0dea 0xae407380e10132) (w 0xd3c1a884f30c86 0x54c5fa40498b56 0x15d422480c30542 0xa402281a10ffa)) (q (w 0x13cc1a8834f0092 0x245c46286430b56 0x243c40e800b11d6 0x4a448282af0412) (w 0x12e00a86831246 0x4a402581791209 0x47400a832711b6 0x243c00588eb103a))))) (q (q (q (q (w 0x1a634688f88097 0xcba025c0150096 0x68405c87fd150a 0x308402280290652) (w 0x4a44828917118a 0x190c00a832711b6 0x16ac1a7835109e6 0xa640e800b11d6)) (q (w 0xfa03ec1a11b2d 0x15d422483230542 0x1a7403e87fd014a 0x1bd401480df01c2) (w 0x1af438083cb01b6 0xd441a78d8b0f8a 0x231415786430b56 0x160c08e82b9122e))) (q (q (w 0x248c00a832711b6 0x2c475881d09a6 0xca415983628053 0x1c0454788190ffa) (w 0x16ac6c5834d0d7a 0x4a448280290e3a 0x47415c832711b6 0x248c00a8583103a)) (q (w 0x1a400588eb09a6 0xd200ac0150096 0x18342f285e70136 0x6245d7816502a6) (w 0x4a42c18323030a 0x5600a883a8053 0x1cfc2bf8b750be1 0x36f201fc94512d6)))) (q (q (q (w 0x12e0ad815d020a 0x2a0400a80771075 0xd203ec00b1246 0x12c46d40998546) (w 0x131431e89348137 0x20ec27986430136 0x2c4758015011e 0x26e03e8015130e)) (q (w 0x287446d80370161 0x29600588eb123e 0x1f2057c3db11b5 0xf32052c09b014a) (w 0x1c043b6865d07ca 0x131c12340b18f8a 0x124420583150dbe 0x2c44a2815f06d6))) (q (q (w 0x190c0da8351069e 0x2c43540b18572 0x4c09488da8167 0x278c59c8043120a) (w 0x243c2f987570e1e 0x4c2ac80b08027 0x17cc00588eb118a 0x346446340138166)) (q (w 0x12c12580851b7a 0x26c00980a48087 0x23c3bf401380fa 0x4c00a8987002a) (w 0x2a0403b80148097 0x9cc6cf8a4e80ef 0x31bc36884f30c86 0x3ec46d84c50d32)))))) (q (q (q (q (q (w 0x231448f87c9120a 0x484025813d122e 0x5400588eb0026 0xa204dc07d0cae) (w 0x241400f890f06ba 0x236c01b810101a6 0x195c00a84bb098a 0x294c5ba8004803f)) (q (w 0x1c5c354896b05be 0x7c32f87d10f8a 0x23ac48b84f30c86 0x20ec03e809b0016) (w 0x4c00588eb023e 0xf6c540401f8096 0x2c08980151246 0x29626280ae8137))) (q (q (w 0x47c5ba800505a1 0x1aa44b58bc90572 0x197c3e887c50e2e 0x13cc04d8643014a) (w 0x5400588eb122e 0x7c02580130226 0xda43888a08800b 0x7e01d80aa8027)) (q (w 0x8c00580771245 0x248c34180239076 0xd340f48a3a8097 0x23c10483b7044a) (w 0x8c1948987055e 0x23ac2798015000a 0xae402586430016 0x1cdc5d2875680ef)))) (q (q (q (w 0x1f7c0f48cca811f 0x23c48785e308de 0x23e20082b90be6 0x31c0b1835907d1) (w 0x1f0c047811302aa 0x8dc02189050646 0x10e00a80370202 0x10b418386a90ac1)) (q (w 0x1e8c54e8d370ea2 0x68c6378ab30ca6 0x113c26282730d9e 0x4f4462804311b6) (w 0x8c2f98329002a 0x1bcc15c864309e6 0x1bd436986f70f4a 0x2c47580770026))) (q (q (w 0x12c1958917065a 0x2892002c83b000a 0x261c0a08dbd0106 0x662011c83b002a) (w 0x10e5bb8173015a 0x36f4125835917c9 0x612025c0fd16ee 0x59c025815d06ba)) (q (w 0x14b412d802b018e 0x3f46de80428097 0xd5c1ac86928087 0x2be4487407782ae) (w 0x245c4628391073a 0x39402b87d08107 0x241400c81c114ae 0x7404183bd0712))))) (q (q (q (q (w 0x44c0928dbd018e 0x236c21a804300ee 0x12c25d84dd09a2 0x8c48b86851246) (w 0x23e448f800b11d6 0x243a00ec015000a 0x1c041c18d15026a 0x8c3e48c21120a)) (q (w 0x243a021c01500f2 0xe0c09a83bd045e 0x1b5a025c917118a 0x241400c85b101ba) (w 0x10c195832d0096 0x231406f8b7700f2 0x8c00588eb122e 0x5411b88db087a))) (q (q (w 0x88200cc00511f2 0x15f429a83c5010a 0x103a021c0150046 0x243c0f78af908b2) (w 0x245c46283830086 0x10f4011800b11d6 0xd5a021c00511f2 0x1f241fc8163031a)) (q (w 0x137c00c8043120a 0x20ec00e84eb1326 0x23e448f802300fa 0xa5400cc015000a) (w 0x763fe8023123e 0x74011c00500d1 0x2dac6de89fe803b 0x111c00c828b166e)))) (q (q (q (w 0x1447c801d0116 0x16011883b002a 0x205a00ac11d07e5 0x9440f4019804a) (w 0x8e0128812803b 0x203a021c0251019 0x158c4ad40398072 0x1a1a025c5d512d6)) (q (w 0x374c685865d09f2 0x1aa44b587d11a5a 0xae465282d30e02 0x206a02bc6430baa) (w 0x1a2c0024025804a 0x44340891080d3 0xe1404a81e680ef 0x15cc2bb847b032a))) (q (q (w 0x23421f82ad1816 0x20f43b68c630ffe 0x13cc051811d02be 0x1a04310801d0baa) (w 0x1dc185830112fa 0x2c00284a7070e 0x1e434088dc80f3 0x2c00284a70006)) (q (w 0x1de03b800480f3 0x25ea03ec6810009 0x1e403b807d0ce2 0x1de0058005094e) (w 0x1dc00ec6810039 0x3a03bc275000a 0x18ac33140798872 0x1f61c283c508f6)))))))) (q (q (q (q (q (q (q (w 0x24ea041cc2d0825 0x5dc29885b10a2e 0x22b41bb838511c2 0x2382042c5d511ca) (w 0x12ec27181771bd6 0x2394456865708f6 0x2140db408b8c42 0x106c045838511c2)) (q (w 0x2394471806b070e 0x1dc008800b11be 0xdac29c408f800a 0xae408e88f50796) (w 0x2ea04dc4f3109e 0x1142d881a10746 0x11f41c280df11fa 0x24241b2864308f6))) (q (q (w 0xc04310830b0022 0x1a1c030813a808b 0x147c4a8876f0b62 0x302a051c4f30c86) (w 0x1fd4046c2ad011a 0x15cc20080a30862 0xd441a780450976 0x49c3108835069a)) (q (w 0x23c400a84f30602 0xd9432180111212 0x2d341858442808b 0x259c04d834d0fee) (w 0xf946318657023a 0x1aa44a68a370eea 0x1f643ee87170d8e 0x13cc67387df0fae)))) (q (q (q (w 0x18ea04dc5d50c86 0xddc1c288ef0a62 0x27bc29e88ee8147 0x28c23d84bb09c6) (w 0xf0a051c5d50cae 0x11ec03d8381140e 0x1bea052c3870aee 0x15c09d8dd70e1e)) (q (w 0xae432180530792 0x14e27c84f7023a 0x14c217808d0fe1 0x13ac44f80a50ae6) (w 0x20c430e88f306ca 0x187c31080a30846 0x1c042af40538602 0x14c0db82cb11de))) (q (q (w 0xae408e861f0c42 0x175404d88f30602 0x1403b8387008a 0x1ec00d4045811e) (w 0xe7c2b94053810e 0x14c03e83c10756 0xe1c008838504aa 0x116022827480fb)) (q (w 0x238c2c8808b17d9 0x94a043c06b0022 0x17bc19587a90a2e 0x23843e4825702ee) (w 0x22b403b8085010e 0x1400888e311ca 0xe1404340858016 0x1dc042820711c2))))) (q (q (q (q (w 0x14005801111c6 0xbcc06f8046810b 0x23f404184bb09c6 0x11e32b80110f92) (w 0x33442ed86590b81 0x2b8c525802d16a6 0x1d52016c643065a 0xb4030836b04ae)) (q (w 0x4c37b8643024e 0x11c00a832d0656 0x13cc00889091172 0x242c2b5869c8027) (w 0x1f340f886f5057a 0xcac37280210d52 0x95c2f787890f0e 0x16c40e088d70f92))) (q (q (w 0x2143388012802b 0x4e0028077008a 0x2fb405683590339 0xbcc6f5817502e6) (w 0x20c2c8857309c6 0x2043b14021870a 0x23bc29885b1002a 0x13dc27c88310042)) (q (w 0x22c423386570baa 0x13ac00888f111e6 0x1f7c38b8844802b 0x5400888f11a5a) (w 0x1dc005801311be 0x4e13a8045000a 0x2c01c84f3082d 0x6dc01140158026)))) (q (q (q (w 0x1f4009801907e6 0x2c00280770cae 0xe4420a4015802a 0x20c25d81030446) (w 0x13cc1f989f90046 0x2c20b8039002a 0x9400280770026 0x1434580050026)) (q (w 0x5606b88d28027 0x1aa43b7807308bd 0x1ac0088751132a 0x25a010c0050016) (w 0x4bc0188aad0db2 0x238c47285d5194a 0x3ac00580050022 0xcb419582b9098a))) (q (q (w 0x11d430884fd00be 0x239445680210522 0x1314075801111c6 0x2c03b8013119a) (w 0xcc0028387000a 0x238c46680eb098a 0x4400588df11ca 0x860098077000a)) (q (w 0x1fb200ac0110029 0xca41a681a104f6 0x22a402b85ab02e2 0x1241858015023a) (w 0x35c45488d5002a 0x8403b8013000a 0x4433888d2802b 0x4c002801501ae)))))) (q (q (q (q (q (w 0xe4c3ea40158042 0x113c2648da714c2 0x16dc53040238c86 0xcb4011878f153a) (w 0x190c02b8ca50656 0x23cc458811d089e 0x44478813d08da 0x140108015119e)) (q (w 0x216a00ac01300ee 0xe544ca894d14ae 0x88c3ea87d70856 0x19467380e501da) (w 0x190c2ea887309e6 0x641f984c5089e 0x2c01c80130086 0x105c002807706ca))) (q (q (w 0x7940348275002a 0xea439f4005800a 0x2e279894502be 0x1d6a009c0410035) (w 0x5627c85df0726 0x2eaa010c29b0131 0x961d789a70056 0x2da016c44100f1)) (q (w 0x1b40d082950862 0x1dac59b801a8063 0x1d402740338566 0x154022cb370036) (w 0x11240194047805a 0x1262c0807e8067 0x25940eb8325001d 0x3e26e835f18f2)))) (q (q (q (w 0x122016c02d0089 0x140c1d789a70742 0x12617e80be808b 0x120a027c29b0069) (w 0xd144ee8cff08ee 0x259400284e5021a 0x15e00284e5021a 0x198c315810d08fd)) (q (w 0xdc1c2859101b2 0x15c01b81e5000a 0x15e1e88550806f 0xbe417a81eb1ab9) (w 0x126002804880bf 0x217c3f284191b01 0xd94394869708ae 0x2d4c02f4061823a))) (q (q (w 0x146a02fc3650e32 0x31d2034c00509ba 0x14077406b928e 0x1d6077881c80e7) (w 0x89c12881d100ad 0x1d202bc00503aa 0x2ea42134075800a 0x2a3c66388c31682)) (q (w 0x1414040778d4a 0x33c1fd802c80f3 0xb603c8055000a 0x12f40d0826900ed) (w 0x15c02740558986 0xb8403d82c3044e 0xe9c0ea829d01e6 0xac202bc00505fa))))) (q (q (q (q (w 0x131449185c5068a 0x75401b88db0976 0x336a03bc005071a 0xbf403ec2e907a2) (w 0xdc46d8643053a 0x247c03b838d03aa 0xf4c41d4077800a 0x23ac2e28c5b0c56)) (q (w 0xe3403b80031246 0x247c01b88db03aa 0x1403e4077800a 0x236c262870480fb) (w 0x319432f4081806e 0x1fec35f894d0cb6 0x2ea45d383c90f36 0xfec01987fd1772))) (q (q (w 0x32427984f511d6 0x190c48f89170a42 0xc42041c0051076 0x143218917023a) (w 0x20c01982fa810b 0x23ac1fd883b123e 0x1dc29b883b010a 0x236c491891f0102)) (q (w 0x243a041c005006e 0xcdc13b88630316 0x27ec4da8b910ba6 0x23ac2d7824d152a) (w 0x190c042865b0cbe 0x247c04089170a6e 0x1c5c01b88db1246 0x25ac3b7894d0ef2)))) (q (q (q (w 0x1d403b80830eda 0x247c341800506ca 0x15e2f9805680ef 0x9c46d4408180ee) (w 0x7c0208bf7013e 0x62408485410636 0x1abc05b80b50122 0x13d4378896b0d66)) (q (w 0x130c35e86c309d6 0x331c54384bb097a 0x1b414a843100c6 0x20ec01687fd0342) (w 0x17cc48b803711b6 0x152031c005068a 0x1ac435986c10ee6 0x12ec0c480910062))) (q (q (w 0x7ac0e5820c8063 0x2e74200809f0452 0x24436d86af0312 0x2dc05a884d0d2a) (w 0x1b1c37686b50d4a 0x10c40188ab90ef2 0x1ff40d0806d052a 0x3a4071883b005a)) (q (w 0x23ac1a2806301be 0xd9429b80031246 0x17cc48b803711b6 0x1403a808100ee) (w 0x15632b868e8063 0x1dc2f985150062 0x17602e8b988063 0xc2021c0370085))))))) (q (q (q (q (q (q (w 0xcec2224063809a 0xd9c03e4077800a 0xc2040c00503aa 0x15fc3cc40438086) (w 0x218c51b8395076a 0x1f5c3ec87d5132a 0x190c67084f310e6 0x340c01c8003089e)) (q (w 0xfcc002816b0a6e 0xe603180310086 0x10e55c86e7192d 0x2332041c003094d) (w 0xdc1c58d030ce2 0x21e002805702d6 0x1314321829d0101 0x18c0438d030106))) (q (q (w 0x14018830b0072 0x22e002829c8103 0x21c041816b1a05 0x378406a408d800a) (w 0x6e414580a1041e 0x1f41b1882f0fde 0x5ac14e80f31a06 0x190c02186cb069a)) (q (w 0x19c42ea808d098a 0x164404385f303de 0x3fc2034043800a 0x45c3fa80df0e2a) (w 0x131408e805d10e6 0xa74681808311c6 0x4402183d702d6 0xc40408005010e)))) (q (q (q (w 0xb8a018c03900c6 0x140b54039800a 0x17600282e68087 0xeca031c00505d1) (w 0x14086407d800a 0x21e002810e8103 0x77a046c0050585 0x141fd408f800a)) (q (w 0x1e00280068123 0x112a04bc005067d 0x145ab4099800a 0x27e00284b48137) (w 0x2c1a051c0050519 0x141a440a5800a 0x2b60028a948157 0x100a057c0050a21))) (q (q (w 0x1427640b1800a 0x2d600282c48167 0x12ba05bc0050a35 0x1407b40bb800a) (w 0x306002826a817f 0x422061c0050a81 0x1409940c7800a 0x32e00283608193)) (q (w 0xbf2067c0050641 0x141b940d7800a 0x36e002839a81b3 0x5b206ec00503a5) (w 0x140e640e1800a 0x39e00282a681cb 0x32075c00504c1 0x14091400d800a))))) (q (q (q (q (w 0x16002805081db 0x23e2028c07b0785 0x6a077c031009a 0xb1c41c40c7818e) (w 0xe543878303132a 0x3c608e8a6f05f2 0x3be13a868d01dd 0x3ba01cc08b0071)) (q (w 0x10c681405780ae 0x2c3a079c03111f2 0xd8a065c20f0196 0x15b4065828b0116) (w 0x1ac35e86e30f4e 0xd341a783510086 0x7bc2ea806501e2 0x15c47c801111e2))) (q (q (w 0x644227811d0c86 0x3cc28588df082e 0xdc29b88cf11e6 0xc6077803106ca) (w 0x1bd2032c68509e1 0x28e2078c293051e 0xc9406640f3822a 0x174314862f14b6)) (q (w 0x22c06780c3011e 0x236a047cc6d0a06 0x1a2c40e40cd8d16 0x3d6345890e819f) (w 0x3bc2f9808f1075 0x23e018868b0062 0x1bd46b985b90cb5 0x2a0207bc69d0d2e)))) (q (q (q (w 0x332041c1910106 0x58447540f9806e 0x3142238b6a81f7 0x32c07b87fd0516) (w 0x1b8c3d3856d192e 0x1ac1a783510d7a 0x199c00a8c8d03ea 0x20c32181ef0baa)) (q (w 0x23ac08e844f122e 0xe442e981f6802b 0x25ac33d82f9136a 0x8ac052406b928e) (w 0x216c07b8d730b6e 0xc0c36640a58d2e 0x292062c11d01c6 0x6a052c1ed03d6))) (q (q (w 0x97c02084bb01c2 0xbe4537870f1a96 0x31408e808b014a 0x1f1435e87470ada) (w 0x6d427b84f900d6 0x245c32183650a6e 0x1cc40e883b023a 0x15c07c808311d6)) (q (w 0xdc018808f01de 0x7b41758d6280d7 0x3dc0708012814b 0x1b1c3e784bb0ada) (w 0x190c3a889f11006 0x2c2c26484708027 0x272000c00101d2 0x1426884df0152)))))) (q (q (q (q (q (w 0x30c070807d05da 0x46a580410036 0x217c17b82b70026 0x13ac339808b014a) (w 0x34420c848b183e 0xd9429b8947128a 0x113c48b86430be6 0x1cc40e883b023a)) (q (w 0x15c07c808311d6 0xdc018808f01de 0xd441a7834d121e 0x1b841dd400180d6) (w 0xb1c39e836d0356 0x35cc32d4013889e 0x18420c848b0d0e 0xbac009870f0eaa))) (q (q (w 0x474227864303da 0x532009c351069e 0x134426f809d0a0a 0x30c070807d000a) (w 0x176c07b80410036 0xb043ee86750ba6 0x24d453e8a6d056e 0x190c01885f306ca)) (q (w 0x28c08e844f01de 0x832002c57d0a6a 0xa4c3fd8473028a 0x369c12483c91af2) (w 0x196c32e84c91ae6 0x1427b84f90d0e 0x1d1c2b6808b0026 0x43e286bd0dc6)))) (q (q (q (w 0x28c035834f06a2 0x5448785350afa 0x1cc40e811d1076 0x14dc4758917089e) (w 0xdc041864306ca 0xc4047805701f2 0x6018868b01de 0xd8a002c4e5012d)) (q (w 0x1ba009c08b0076 0x39410e401581ae 0x18a018c0d70546 0x10600d803781ba) (w 0x5603d81f90029 0x15e06b80bb1079 0x39434782af0025 0x35c05d80d70092))) (q (q (w 0x6c043803680d7 0x15e0358056806f 0x102035c09901cd 0x2bc020406f8186) (w 0xe604080388083 0x4a01bc0af006d 0x1a3c157820901d6 0x1ee06b809100a6)) (q (w 0x7f4018804f0449 0x1e4341805300de 0xebc1a280d70122 0x13e05f80c68063) (w 0x1b464b80f316c1 0x1cec36a87fb034a 0x5401a40838792 0xe402080e5011a))))) (q (q (q (q (w 0x35c04080490116 0x1c03d883a802b 0x1cc40e88eb11f2 0x17545e840358002) (w 0xc4292890f0ee6 0x19b42d7883b014e 0x19041a2891f0976 0x84009883a8083)) (q (w 0x364031808d01ca 0x236c0208bdf01be 0x184406b8345000a 0x20ec01687fc800b) (w 0xb6039881d0342 0x4c400f80e500d5 0x1400fc4eb1076 0x27c0378009005a))) (q (q (w 0x1a0c47c80d7068a 0x243a002c03511d6 0x20ec05380311312 0x1a0c47c891f005a) (w 0x1bc0048005003e 0x27c1a288eb0d06 0x2074003803501ae 0x16000807311f2)) (q (w 0x188c01c400980b2 0xb60268004803f 0x106c25d8621016d 0x13f4466830b02ee) (w 0x238407d88ad094e 0x2ca018c00111ca 0xc401640359b92 0x26002800911be)))) (q (q (q (w 0x296c098804f00b9 0x2e9c0784031892e 0x1a040588207160a 0x1e9c3ed866f1a16) (w 0x17540f789f70f22 0x3b41f98019148e 0x14000800706ca 0x2b2003c02d0012)) (q (w 0x7bc3338b050526 0x16c42d38b550c86 0x1a044bd80198baa 0x1c47788f311e2) (w 0x240028011005a 0x1c1413a40058002 0x2600a8274800f 0x30742fc8d8312a5))) (q (q (w 0xd9432184f312aa 0x2e6400586bc802b 0xcc01487fd121e 0x22c08e80e101a6) (w 0x24c0f1400b8102 0x2a421d80b51466 0x6843fe82b30066 0x12ec05c8401002a)) (q (w 0x6d432b8baf0016 0x20ec045832309e6 0x47448b89050102 0x1403a891f0002) (w 0x236a003c009000e 0x2600380050006 0x13c00980e500c5 0x212005c0d70116))))))))) (q (q (q (q (q (q (w 0x2403a88db098a 0x1e0268005000e 0x2aa004c0011209 0x7c18040158be6) (w 0x2ac488401f81ae 0xb600f80568053 0x1e40708323008d 0xd142f9808109ca)) (q (w 0x4745de87fd1076 0xb4003892309e6 0xce0028073103a 0xb42f986710051) (w 0x1c019801d0022 0x15200ec001000a 0xa6003801d0be6 0x108c1c38051006d))) (q (q (w 0x6a460783290722 0xfcc2d882070366 0x432184f301da 0x17b412282b4805b) (w 0x303c56887c50862 0xce0d9830d028e 0x22c01c808d00cd 0x16ac5de834d0fea)) (q (w 0x13cc08e801f0ce2 0xa4021802d0022 0x760038005003a 0xc0c8868111b5) (w 0x7e00e8005090a 0x1cc07682ff1019 0xbfc46d40298002 0x14003801d0012)))) (q (q (q (w 0x234409f88fc8013 0x81c019402d8002 0xd9417f88d511a6 0x16c432184f3023a) (w 0xa40048011005a 0x14003801d003e 0x23ec33f88f8800f 0x5400388f7000e)) (q (w 0x26000800711f6 0x56026800711f1 0x2cb44ad84870631 0x27dc4b5804b0596) (w 0x175429880090c86 0x23bc47c801111e2 0x1c20b811d002a 0xd200ec001000a))) (q (q (w 0x242d8801d0f02 0x23bc47c801111e2 0x260008015000e 0xc321844f1b81) (w 0x4447885d50a62 0x1400488cf11f2 0x400a800711de 0x295c18f8022803b)) (q (w 0x743e287810f4e 0x23cc458864b061a 0x14c40018643089e 0x23e400888f10baa) (w 0x23bc0028009119e 0xe0008015000e 0x20400740058112 0x2603980ce800f))))) (q (q (q (q (w 0x257a007c68d0005 0x4653580710506 0x9d200ac03d005d 0x1c001400f801e) (w 0x13e401f40079076 0x764a2848b0e76 0x7e001851500c9 0x35c045809100dd)) (q (w 0x140406d88608047 0x5c02980110e62 0xebc02283a1004a 0xc00785f30c6e) (w 0x2600480028023 0x5e000868b1209 0x9618f8d0b004d 0x13ac41d89b70045))) (q (q (w 0x1a2c00785f31a5a 0x192c04d40238006 0x2b9418f8b5508d2 0x1f6c3c1894d0f5a) (w 0x175448b80230fae 0x3c00b830d0a62 0x1a2c00280cd0c86 0x20dc01240058006)) (q (w 0x27dc4b587850f5a 0x27bc3e287cb0f9a 0x1a2c48b800514ae 0xc00b85310baa) (w 0x22c0084005801e 0x4f400280f501ae 0x1600f80030012 0x20ea004c019001d)))) (q (q (q (w 0xc34584bb04b2 0x80413f82888023 0x2b546368df30c9a 0x20ec2e9850300fe) (w 0x269c01583a1134a 0x295c3e2896b0006 0x540184019801e 0x64275883b00fe)) (q (w 0xac1d0868b0116 0x269c0088003134e 0x1a2c48b800901ea 0x7c0028003002e) (w 0x463178068800b 0x1600285470005 0x35c00180110071 0xd3404d81968023))) (q (q (w 0x3c00983630482 0x6e403b40158116 0x5414580211092 0x1754298830d0c96) (w 0x7c00785b10c86 0xebc006401581ae 0x4c005823301ca 0x85c105400b81ae)) (q (w 0x37a403b86250436 0xa6c010835b0182 0x22c00a890f0016 0x4446d844f1076) (w 0x17cc48b890501ae 0x2e000800f000a 0x2e005801100b5 0x672006c4471655)))))) (q (q (q (q (w 0x25428280a90076 0x3840b1807d05ca 0xa543fe844716d6 0x22c001800f0516) (w 0x1b145c380828023 0x17c38987150dd2 0x6d412085db09ee 0x14541a6803b1406)) (q (w 0x2c48b800306ca 0x1d441d857b023a 0x1400388db089e 0x3c00f89050c86) (w 0x251403040138002 0x1ecc3d3801d0e2e 0x156c30181bd0386 0x15ec08e891706ca))) (q (q (w 0x16c4321844f0022 0x1d446d883b120a 0x1c007801f000a 0x20a00ac0010016) (w 0x1bb44a6856d0c8a 0x14543d987a90d8e 0x2c48b800306ca 0x113c03a857b023a)) (q (w 0x190c002800711b6 0x3c00f89050b62 0x2c2c33d40178002 0x52c26086730d7a) (w 0x4743218a9d1a0a 0x191200cc005089e 0x352c1e48c1f14d2 0x6407480e30dc2)))) (q (q (q (w 0x5421480171a22 0x15ec1b289170012 0x16c4321844f0022 0x1446d883b120a) (w 0x1b4003800f003e 0x1e00080750016 0x1ecc17c86731a21 0x1b8c37689470e7e)) (q (w 0x47400381ed192e 0x1d441d89050022 0x2c007801f000a 0x264c06a40018002) (w 0xc05080bd001a 0xb942948ce8800f 0x1932004c0e102c6 0x6c09b80c91a72))) (q (w 0x43fe80070012 0x4f400580110026 0xc03a808b1076 0xc3458005090a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h80 h91 h96 h100 h108 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3920,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z983 u91 91),Z1958,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u100 Z180 100),Z4025,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1168 85),(R Z2168 u122 122),(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u78 Z498 78),Z4143,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u96 Z1433 96),Z2413,Z3563⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1749 100),Z2678,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3961 u15 15),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,Z2009,(R u121 Z2937 121)⟩,⟨⟨Z331,Z4045,Z331,Z331⟩,Z1218,Z2276,Z3328⟩,⟨⟨(R u27 Z532 27),Z4163,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1475 85),(R (R Z2458 u44 44) u64 64),Z3604⟩,⟨Z795,(R u100 Z1799 100),(R u37 (R u21 Z2716 21) 37),Z3820⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z1076,(R u100 Z2050 100),Z3105⟩,⟨⟨(R Z404 u80 80),Z4095,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 (R u27 Z1251 27) 57),Z2335,Z3434⟩,⟨Z567,(R u96 Z1539 96),(R (R Z2562 u52 52) u58 58),Z3670⟩,⟨Z898,(R (R u100 Z1868 100) u108 108),Z2777,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u121 Z2102 121),(R Z3182 u64 64)⟩,⟨⟨Z462,Z4125,Z462,Z462⟩,(R Z1336 u122 122),Z2372,Z3506⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u128 (R u96 Z1650 96) 128),(R (R Z2618 u52 52) u59 59),Z3739⟩,⟨Z930,(R u37 Z1906 37),(R u63 Z2824 63),(R Z3897 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,(R u37 Z1969 37),(R u128 Z2900 128)⟩,⟨⟨Z184,Z4029,Z184,Z184⟩,Z1180,Z2188,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u78 Z502 78),Z4148,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u96 Z1437 96),Z2426,Z3569⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1754 100),Z2682,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3967 u15 15),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),Z2021,(R u121 Z2941 121)⟩,⟨⟨Z335,Z4081,Z335,Z335⟩,(R u96 Z1222 96),(R u37 Z2287 37),Z3339⟩,⟨Z543,Z1500,(R u128 Z2464 128),Z3635⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R u101 (R u85 Z2742 85) 101),Z3827⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u100 Z2056 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u1 Z411 1),Z4099,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1282 u91 91),Z2346,Z3446⟩,⟨(R (R Z588 u28 28) u44 44),(R u78 Z1545 78),(R (R Z2567 u52 52) u58 58),Z3708⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),Z2796,Z3875⟩⟩,⟨⟨⟨Z149,Z4008,Z149,Z149⟩,(R u21 Z1133 21),Z2122,(R u128 Z3199 128)⟩,⟨⟨Z474,Z4129,Z474,Z474⟩,(R Z1340 u122 122),Z2376,Z3512⟩,⟨Z656,(R u37 (R u1 Z1672 1) 37),Z2636,Z3752⟩,⟨Z936,(R u37 Z1911 37),Z2842,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨Z247,Z4036,Z247,Z247⟩,Z1194,(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨⟨Z509,Z4152,Z509,Z509⟩,(R Z1444 u91 91),(R Z2433 u127 127),Z3575⟩,⟨Z765,Z1765,(R u100 Z2687 100),Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3972 u15 15),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1061 85),Z2031,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z349 u69 69),Z4085,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1227,(R u101 Z2311 101),Z3394⟩,⟨Z556,(R (R Z1524 u14 14) u32 32),(R u57 Z2490 57),Z3645⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1850 100),Z2764,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1310 u28 28) u58 58),(R u78 Z2359 78),Z3471⟩,⟨Z594,(R u63 (R u27 Z1571 27) 63),(R Z2589 u122 122),Z3715⟩,⟨Z922,(R u101 Z1892 101),Z2804,Z3879⟩⟩,⟨⟨⟨Z172,(R Z4012 u60 60),Z172,Z172⟩,(R u21 Z1143 21),(R (R Z2140 u44 44) u58 58),(R u63 Z3227 63)⟩,⟨⟨(R u78 Z486 78),Z4134,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u27 Z1358 27),Z2387,Z3519⟩,⟨(R u78 Z703 78),(R u101 (R u65 Z1698 65) 101),Z2643,Z3760⟩,⟨Z946,(R u101 Z1934 101),(R Z2858 u127 127),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3935,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z291 78),Z4041,(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1206 u32 32),(R Z2219 u108 108),Z3322⟩,⟨⟨(R u27 Z520 27),(R Z4157 u60 60),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u21 Z1456 21),Z2439,Z3591⟩,⟨(R Z772 u80 80),(R Z1788 u36 36),Z2691,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3977 u15 15),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u100 Z2044 100),(R u128 Z3083 128)⟩,⟨⟨Z385,Z4089,Z385,Z385⟩,(R u57 (R u27 Z1239 27) 57),Z2325,Z3412⟩,⟨(R Z563 u91 91),(R u96 Z1530 96),Z2547,Z3663⟩,⟨Z883,(R u100 Z1863 100),Z2768,Z3840⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u57 Z2083 57),Z3178⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1314 u28 28) u58 58),Z2366,Z3491⟩,⟨(R Z615 u108 108),(R u128 (R u96 Z1639 96) 128),Z2594,Z3721⟩,⟨Z926,(R u101 Z1898 101),Z2813,Z3883⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4020,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1157 85),Z2161,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z492 78),(R Z4138 u60 60),(R u78 Z492 78),(R u78 Z492 78)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u63 Z2399 63),Z3540⟩,⟨(R u78 Z714 78),Z1729,Z2674,Z3764⟩,⟨Z968,(R u101 Z1939 101),Z2869,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3921,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z988 u91 91),(R u37 Z1959 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z181,Z4026,Z181,Z181⟩,(R u85 Z1169 85),(R (R Z2169 u108 108) u122 122),(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z499,Z4144,Z499,Z499⟩,Z1434,Z2415,Z3564⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z1750 100),(R u100 Z2679 100),Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3962 u15 15),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1039,Z2011,(R u121 Z2938 121)⟩,⟨⟨Z332,Z4046,Z332,Z332⟩,(R u96 Z1219 96),(R u37 Z2278 37),Z3331⟩,⟨⟨(R Z534 u15 15),(R Z4165 u60 60),(R Z534 u15 15),(R Z534 u15 15)⟩,(R u85 Z1478 85),(R Z2459 u64 64),Z3613⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u100 Z1800 100),(R u37 (R u21 Z2719 21) 37),Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3983,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),Z2053,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z405 u80 80),Z4096,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1268 121),Z2340,Z3436⟩,⟨Z570,(R u96 (R u78 Z1540 78) 96),(R (R Z2563 u52 52) u58 58),Z3689⟩,⟨Z899,(R (R u100 Z1869 100) u108 108),Z2778,Z3868⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,Z1129,(R u121 Z2106 121),(R Z3183 u58 58)⟩,⟨⟨Z463,Z4126,Z463,Z463⟩,(R Z1337 u122 122),(R u78 Z2373 78),Z3508⟩,⟨(R u78 Z645 78),(R u96 (R Z1653 u80 80) 96),(R (R Z2619 u52 52) u59 59),Z3742⟩,⟨Z932,(R u37 Z1907 37),Z2829,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R u37 Z1970 37),(R u128 Z2902 128)⟩,⟨⟨(R u100 Z185 100),Z4030,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1182,(R (R Z2191 u44 44) u59 59),(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u78 Z503 78),Z4149,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u96 Z1438 96),(R Z2429 u127 127),Z3570⟩,⟨Z762,Z1755,(R u100 Z2683 100),Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3968 u15 15),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),Z2025,(R u121 Z2942 121)⟩,⟨⟨Z343,Z4082,Z343,Z343⟩,(R u96 Z1223 96),Z2299,Z3341⟩,⟨Z545,Z1507,(R u128 Z2469 128),Z3639⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R u101 (R u85 Z2745 85) 101),Z3828⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),Z2061,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u1 Z415 1),Z4100,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1288,(R Z2351 u14 14),Z3447⟩,⟨(R (R Z589 u28 28) u44 44),(R u78 Z1546 78),Z2583,Z3710⟩,⟨Z908,(R u101 Z1889 101),Z2797,Z3876⟩⟩,⟨⟨⟨Z155,Z4009,Z155,Z155⟩,(R u21 Z1140 21),Z2135,Z3204⟩,⟨⟨Z475,(R Z4130 u60 60),Z475,Z475⟩,(R u27 Z1352 27),Z2382,Z3514⟩,⟨Z657,(R u37 (R u1 Z1677 1) 37),Z2639,Z3756⟩,⟨(R u27 Z941 27),(R u37 Z1913 37),(R Z2853 u127 127),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z284 78),Z4037,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1195,(R Z2196 u59 59),Z3318⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1447,(R Z2434 u127 127),Z3577⟩,⟨Z768,Z1782,Z2688,Z3791⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3973 u15 15),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1062 85),(R Z2034 u36 36),(R u121 Z3027 121)⟩,⟨⟨Z353,Z4086,Z353,Z353⟩,(R u96 Z1228 96),(R u101 Z2313 101),Z3395⟩,⟨(R Z559 u91 91),(R (R Z1526 u14 14) u32 32),Z2511,Z3649⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1854 100),Z2765,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1311 u28 28) u58 58),Z2361,Z3473⟩,⟨(R Z612 u80 80),(R u96 Z1582 96),(R Z2591 u122 122),Z3716⟩,⟨Z923,(R u101 Z1894 101),Z2806,Z3880⟩⟩,⟨⟨⟨Z173,Z4013,Z173,Z173⟩,(R u21 Z1144 21),(R (R Z2141 u44 44) u58 58),(R u63 Z3231 63)⟩,⟨⟨Z488,Z4135,Z488,Z488⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u63 Z2388 63),Z3521⟩,⟨(R u78 Z704 78),(R u101 (R u65 Z1703 65) 101),Z2644,Z3761⟩,⟨(R u27 Z954 27),(R u101 Z1936 101),Z2859,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3936,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1028,(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u78 Z293 78),Z4042,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u96 Z1213 96),(R Z2220 u108 108),Z3323⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,(R u21 Z1461 21),Z2444,Z3596⟩,⟨(R Z773 u80 80),(R u100 Z1796 100),(R u100 Z2692 100),Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3978 u15 15) u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),Z2047,(R u128 Z3085 128)⟩,⟨⟨(R Z400 u80 80),Z4090,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1242 57),Z2329,Z3424⟩,⟨(R Z564 u91 91),(R u78 Z1532 78),Z2548,Z3665⟩,⟨Z894,(R (R u100 Z1865 100) u108 108),Z2770,Z3841⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4001,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4121 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1316,Z2367,Z3495⟩,⟨(R (R Z616 u80 80) u108 108),(R u128 (R u96 Z1641 96) 128),Z2613,Z3722⟩,⟨Z927,(R u101 Z1901 101),(R u63 Z2814 63),Z3884⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4021,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1159 85),(R (R Z2164 u108 108) u122 122),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z495,Z4139,Z495,Z495⟩,(R (R u27 Z1367 27) u59 59),(R Z2404 u15 15),Z3545⟩,⟨(R u78 Z715 78),Z1732,Z2675,Z3769⟩,⟨Z969,(R u101 Z1940 101),(R (R Z2880 u52 52) u64 64),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3922,(R u1 Z6 1),(R u1 Z6 1)⟩,Z989,(R u37 Z1960 37),(R u128 Z2893 128)⟩,⟨⟨(R u100 Z182 100),Z4027,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1170 85),Z2170,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z500,(R Z4145 u60 60),Z500,Z500⟩,Z1435,Z2417,Z3566⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1752 100),Z2680,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3963 u15 15),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,Z2019,(R u121 Z2939 121)⟩,⟨⟨Z333,(R Z4047 u60 60),Z333,Z333⟩,Z1220,(R u37 Z2281 37),Z3333⟩,⟨Z539,(R u85 Z1482 85),(R (R Z2460 u44 44) u64 64),Z3620⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u100 Z1801 100),(R u37 (R u21 Z2720 21) 37),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u100 Z2054 100),(R u57 Z3111 57)⟩,⟨⟨Z406,(R Z4097 u60 60),Z406,Z406⟩,(R u121 Z1271 121),Z2341,Z3437⟩,⟨Z576,(R u96 (R u78 Z1542 78) 96),(R (R Z2565 u52 52) u58 58),Z3694⟩,⟨Z901,(R (R u100 Z1870 100) u108 108),Z2790,Z3873⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z469,Z4127,Z469,Z469⟩,(R Z1338 u122 122),(R u78 Z2374 78),Z3509⟩,⟨(R u78 Z647 78),Z1659,(R Z2620 u59 59),Z3746⟩,⟨Z933,(R u37 Z1908 37),Z2838,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1010 u28 28),(R u101 Z1985 101),Z2908⟩,⟨⟨(R u100 Z186 100),(R Z4031 u60 60),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1188,(R (R Z2193 u44 44) u59 59),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u78 Z504 78),Z4150,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u96 Z1439 96),(R Z2431 u127 127),Z3572⟩,⟨Z763,Z1758,(R u100 Z2685 100),Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3970 u15 15),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2026,(R u121 Z2943 121)⟩,⟨⟨Z344,Z4083,Z344,Z344⟩,(R u96 Z1225 96),(R u101 Z2304 101),Z3351⟩,⟨Z547,Z1518,(R (R Z2483 u80 80) u108 108),Z3641⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),(R u101 (R u85 Z2746 85) 101),Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),Z2064,(R u57 Z3124 57)⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1293,(R Z2354 u14 14),Z3449⟩,⟨(R (R Z590 u28 28) u44 44),Z1553,Z2586,Z3712⟩,⟨Z920,(R u101 Z1890 101),Z2802,Z3877⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,(R u21 Z1141 21),(R (R Z2138 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨Z479,Z4131,Z479,Z479⟩,(R u27 Z1353 27),Z2383,Z3515⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1678 1) 37),Z2641,Z3758⟩,⟨(R u27 Z944 27),(R u101 Z1932 101),(R Z2854 u127 127),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3933,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨⟨(R u78 Z287 78),Z4039,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1201,(R Z2217 u108 108),Z3319⟩,⟨⟨(R u27 Z515 27),Z4155,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u21 Z1449 21),Z2435,Z3578⟩,⟨Z769,Z1785,(R u100 Z2689 100),Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3974 u15 15),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),(R u100 Z2042 100),(R u121 Z3028 121)⟩,⟨⟨Z378,Z4087,Z378,Z378⟩,Z1231,(R u101 Z2316 101),Z3399⟩,⟨(R Z561 u91 91),(R u96 Z1527 96),(R u121 Z2516 121),Z3651⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1856 100),Z2766,Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R Z3155 u127 127)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1312 u28 28) u58 58),(R u78 Z2362 78),Z3475⟩,⟨(R (R Z613 u80 80) u108 108),(R u96 Z1587 96),(R Z2592 u122 122),Z3718⟩,⟨Z924,(R u101 Z1895 101),(R u63 Z2811 63),Z3881⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4014,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1154,(R (R Z2143 u44 44) u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z489,Z4136,Z489,Z489⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u63 Z2390 63),Z3524⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1704 65) 101),Z2645,Z3762⟩,⟨(R u27 Z956 27),(R u101 Z1937 101),Z2862,Z3911⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3937 u60 60),Z35,Z35⟩,Z1036,(R u101 Z1999 101),(R u121 Z2935 121)⟩,⟨⟨(R Z296 u69 69),Z4043,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1216 96),(R Z2221 u108 108),Z3325⟩,⟨⟨(R u27 Z522 27),Z4159,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u21 Z1462 21),Z2450,Z3598⟩,⟨(R Z774 u80 80),(R u100 Z1797 100),(R u100 Z2693 100),Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3979 u15 15),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u100 Z2048 100),(R u128 Z3096 128)⟩,⟨⟨(R Z401 u80 80),Z4093,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1245 57),Z2330,Z3432⟩,⟨Z565,(R u78 Z1536 78),Z2551,Z3666⟩,⟨Z896,(R (R u100 Z1866 100) u108 108),Z2771,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,Z1317,(R u78 Z2368 78),Z3500⟩,⟨(R (R Z617 u80 80) u108 108),(R u128 (R u96 Z1645 96) 128),(R (R Z2615 u52 52) u59 59),Z3724⟩,⟨Z928,(R u101 (R Z1904 u69 69) 101),(R u63 Z2815 63),Z3885⟩⟩,⟨⟨⟨Z178,Z4023,Z178,Z178⟩,(R u85 Z1166 85),(R (R Z2166 u108 108) u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z496 78),Z4141,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u96 Z1431 96),Z2409,Z3546⟩,⟨(R u78 Z716 78),(R Z1734 u36 36),(R u100 Z2676 100),Z3773⟩,⟨Z972,(R u101 Z1941 101),(R (R Z2881 u52 52) u64 64),(R Z3915 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,(R u37 Z1961 37),(R u128 Z2899 128)⟩,⟨⟨(R u100 Z183 100),Z4028,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1171 85),Z2181,(R u128 Z3307 128)⟩,⟨⟨Z501,Z4146,Z501,Z501⟩,Z1436,Z2421,Z3568⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1753 100),(R u100 Z2681 100),Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3964 u15 15),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,Z2020,(R u121 Z2940 121)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,Z1221,(R u37 Z2285 37),Z3337⟩,⟨Z542,Z1496,(R (R Z2461 u44 44) u64 64),Z3632⟩,⟨Z830,Z1808,(R u101 (R u85 Z2736 85) 101),Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3989,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u100 Z2055 100),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z408 1),(R Z4098 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),Z2343,Z3439⟩,⟨(R Z586 u28 28),(R u78 Z1543 78),(R Z2566 u58 58),Z3707⟩,⟨Z903,(R u37 Z1873 37),Z2791,Z3874⟩⟩,⟨⟨⟨Z146,Z4007,Z146,Z146⟩,(R u21 Z1131 21),Z2117,(R u128 Z3198 128)⟩,⟨⟨Z473,Z4128,Z473,Z473⟩,(R Z1339 u122 122),(R u78 Z2375 78),Z3510⟩,⟨(R u78 Z648 78),(R u37 (R u1 Z1666 1) 37),Z2630,Z3749⟩,⟨Z934,(R u37 Z1910 37),Z2839,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨(R u100 Z187 100),Z4032,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1189,(R (R Z2194 u44 44) u59 59),(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨Z505,(R Z4151 u60 60),Z505,Z505⟩,Z1440,(R Z2432 u127 127),Z3574⟩,⟨Z764,Z1763,Z2686,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3971 u15 15),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),Z2027,(R u121 Z2944 121)⟩,⟨⟨Z346,Z4084,Z346,Z346⟩,(R u96 Z1226 96),(R u101 Z2310 101),Z3384⟩,⟨Z551,(R (R Z1521 u14 14) u32 32),Z2488,Z3644⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1847 100),Z2753,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3995,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨⟨Z429,Z4115,Z429,Z429⟩,Z1294,Z2356,Z3470⟩,⟨(R (R Z591 u28 28) u44 44),(R u63 (R u27 Z1566 27) 63),(R Z2588 u122 122),Z3713⟩,⟨Z921,(R u101 Z1891 101),Z2803,Z3878⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4011 u60 60),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1142 21),(R Z2139 u44 44),(R u63 Z3226 63)⟩,⟨⟨(R Z480 u14 14),Z4133,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u27 Z1355 27),(R u63 Z2385 63),Z3517⟩,⟨(R u78 Z702 78),(R u101 (R u65 Z1692 65) 101),Z2642,Z3759⟩,⟨(R u27 Z945 27),(R u101 Z1933 101),(R Z2856 u127 127),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z288 78),Z4040,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1203 u32 32),(R Z2218 u108 108),Z3321⟩,⟨⟨Z516,(R Z4156 u60 60),Z516,Z516⟩,(R u21 Z1452 21),Z2437,Z3579⟩,⟨(R Z771 u80 80),(R Z1787 u36 36),(R u100 Z2690 100),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3976 u15 15),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1065 85),(R u100 Z2043 100),(R u121 Z3039 121)⟩,⟨⟨Z379,Z4088,Z379,Z379⟩,Z1235,(R u101 Z2317 101),Z3401⟩,⟨(R Z562 u91 91),(R u96 (R u78 Z1529 78) 96),Z2541,Z3661⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1857 100),Z2767,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R u57 Z2080 57),Z3158⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1313 u58 58),(R u78 Z2365 78),Z3488⟩,⟨(R (R Z614 u80 80) u108 108),(R u128 (R u96 Z1636 96) 128),(R Z2593 u122 122),Z3719⟩,⟨Z925,(R u101 Z1896 101),Z2812,Z3882⟩⟩,⟨⟨⟨Z175,Z4017,Z175,Z175⟩,(R u85 Z1156 85),Z2152,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z491 78),Z4137,(R u78 Z491 78),(R u78 Z491 78)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u63 Z2394 63),Z3525⟩,⟨(R u78 Z706 78),Z1712,Z2646,Z3763⟩,⟨Z959,(R u101 Z1938 101),Z2863,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3938,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1037,(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4044,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u96 Z1217 96),Z2222,Z3327⟩,⟨⟨(R u27 Z528 27),(R Z4162 u60 60),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1470,(R (R Z2456 u44 44) u64 64),Z3603⟩,⟨(R Z775 u80 80),(R u100 Z1798 100),(R u37 (R u21 Z2710 21) 37),Z3818⟩⟩,⟨⟨⟨Z87,Z3981,Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2049 100),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z403 u80 80),Z4094,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 (R u27 Z1248 27) 57),Z2332,Z3433⟩,⟨Z566,(R u96 (R u78 Z1538 78) 96),Z2560,Z3668⟩,⟨Z897,(R u100 Z1867 100),Z2776,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u121 Z2100 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,Z1328,(R u78 Z2370 78),Z3505⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u128 (R u96 Z1647 96) 128),(R (R Z2616 u52 52) u59 59),Z3733⟩,⟨Z929,Z1905,(R u63 Z2823 63),Z3886⟩⟩,⟨⟨⟨Z179,Z4024,Z179,Z179⟩,(R u85 Z1167 85),(R (R Z2167 u108 108) u122 122),(R u128 Z3301 128)⟩,⟨⟨(R u78 Z497 78),Z4142,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u96 Z1432 96),Z2412,Z3551⟩,⟨(R u78 Z717 78),(R Z1735 u36 36),Z2677,Z3774⟩,⟨Z981,Z1957,(R Z2883 u64 64),Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
