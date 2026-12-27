import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2752831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772336214) (lf 57349) (lf 57349)) (lf 4058562945784431820814) (lf 50583239802948) (lf 68727664771132)) (node (lf 1171471) (lf 8254890043) (lf 68725987057741) (lf 3244331)) (node (lf 102814874558611) (lf 11953940565911115702276) (lf 59380406452260) (lf 116557896908816)) (node (lf 127005338427527) (lf 5167947789) (lf 9298226494919463764140) (lf 15436374118))) (node (node (node (lf 2483101701) (lf 17047519332) (lf 2483101701) (lf 2483101701)) (lf 11215841098488869093392) (lf 9076798001593970114710) (lf 9445881521099197104318)) (node (lf 10403111059) (lf 4094074925) (lf 139103322218653) (lf 3260743)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 9076870068535266394310) (lf 15033630816)) (node (lf 101716705222821) (lf 7449731143) (lf 1153052362329948336) (lf 136350717116456))) (node (node (lf 4765048839) (lf 29140480991253) (lf 16711852185) (lf 3252619)) (node (lf 117110136283283) (lf 139100905971869) (lf 52232641437727) (lf 3211615)) (node (lf 1351717) (lf 40136939708425) (lf 16712016101) (lf 123155772080156)) (node (lf 1532077) (lf 53331750395977) (lf 2056371) (lf 14228676692))) (node (node (lf 110512261111943) (lf 4228276247) (lf 8255168603) (lf 3293463)) (node (lf 5838659591) (lf 507964) (lf 15101321437) (lf 3285391)) (node (lf 125906229436549) (lf 876635) (lf 1958123) (lf 15033171998)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 8389615675) (lf 136352864600136)))) (node (node (node (node (lf 1106053) (lf 125359358771296) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 14295802005) (lf 141304224653533)) (node (lf 44533509398537) (lf 12685107355) (lf 51132995575837) (lf 3211569)) (node (lf 119859250946194) (lf 125908377247941) (lf 1044961022799544484) (lf 136349106503696)) (node (lf 26940786663461) (lf 15906513101) (lf 17114718439) (lf 16912769148))) (node (node (node (lf 4630814725) (lf 138553901154406) (lf 4630814725) (lf 4630814725)) (lf 11879686289) (lf 14430150809) (lf 17249067261)) (node (lf 46731190509587) (lf 8389107757) (lf 139103053652125) (lf 3195211)) (node (lf 123705863938201) (lf 12027736550504854511622) (lf 9076870068535266164902) (lf 1925272)) (node (lf 8560118009301034123428) (lf 14966989007) (lf 1007699) (lf 109963242962996))) (node (node (lf 13355835527) (lf 29140413874196) (lf 16711753881) (lf 3326211)) (node (lf 117108257235077) (lf 1564735) (lf 140202833862871) (lf 3318163)) (node (lf 55528894308389) (lf 43985364631560) (lf 128108474212521) (lf 15771861020)) (node (lf 1532067) (lf 12396644407632502292496) (lf 1126035161941164210) (lf 15436636262))) (node (node (lf 92919001325701) (lf 4161159190) (lf 14832853147) (lf 3195173)) (node (lf 83573018345606) (lf 1630403) (lf 6913040483) (lf 3187075)) (node (lf 3154452519) (lf 1794253) (lf 68726792429645) (lf 1925150)) (node (lf 15906349229) (lf 5704933395) (lf 16980599003) (lf 123159530176596)))) (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 52232641372183) (lf 1153060609606910140)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 139103322218715) (lf 3178821)) (node (lf 51131384569877) (lf 8412670170696942895236) (lf 61029808365639) (lf 1245214)) (node (lf 26391030841380) (lf 15906611405) (lf 17114718383) (lf 109962437656616))) (node (node (node (lf 13221666949) (lf 16912449643) (lf 13221666949) (lf 13221666949)) (lf 3959857203) (lf 16711868617) (lf 17249050873)) (node (lf 46732801187861) (lf 68723570810909) (lf 9298167940976408625308) (lf 3342667)) (node (lf 303139) (lf 127008023109831) (lf 128108608659657) (lf 10469228572)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 679987) (lf 125356405981236))) (node (node (lf 1122313) (lf 101716973625493) (lf 1117010369560772760) (lf 3227913)) (node (lf 117110136283269) (lf 516127) (lf 1008928926708973774) (lf 3228003)) (node (lf 88253503491431971867082756) (lf 14027399365) (lf 136904835670185) (lf 286750)) (node (lf 3288703013) (lf 14027448465) (lf 17114783975) (lf 2080963))) (node (node (lf 110512261243017) (lf 136901614280873) (lf 53332555817045) (lf 3326245)) (node (lf 10268893321) (lf 46734412161093) (lf 1876069) (lf 3309947)) (node (lf 6912548903) (lf 1794243) (lf 16980484325) (lf 11275624488)) (node (lf 3288719399) (lf 14698586323) (lf 16846119099) (lf 15772319828)))) (node (node (node (node (lf 1597587) (lf 15301697636) (lf 1597587) (lf 1597587)) (lf 3288703017) (lf 51682885550102) (lf 140203773386943)) (node (lf 5570207763) (lf 8389107771) (lf 139103053766813) (lf 3342661)) (node (lf 121508719763613) (lf 56630151028807) (lf 56631426072614) (lf 1597592)) (node (lf 97318121824421) (lf 5436465223) (lf 131407143362735) (lf 125355600674856))) (node (node (node (lf 2617319431) (lf 138555109113976) (lf 2617319431) (lf 2617319431)) (lf 12550840499) (lf 16711950549) (lf 3162371)) (node (lf 10182981059645083369476) (lf 139100906021045) (lf 53332690001999) (lf 3178845)) (node (lf 1351843) (lf 8486430125394151096454) (lf 15638257833) (lf 13087506460)) (node (lf 876591) (lf 8781650092566125265038) (lf 2023635) (lf 136351522422836))) (node (node (lf 9740061023700435124228) (lf 828761849185206420) (lf 6376104027) (lf 3277077)) (node (lf 5838659603) (lf 12819316910) (lf 6510329948) (lf 3244397)) (node (lf 125905692598437) (lf 647245) (lf 909419) (lf 1597470)) (node (lf 7315234853) (lf 15101206729) (lf 17249018041) (lf 125357748158536))) (node (node (lf 112710479126669) (lf 136351858458792) (lf 51133398294557) (lf 3309863)) (node (lf 6789122479188201341064) (lf 55530236715013) (lf 59930162274341) (lf 9663922192)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 16980484269) (lf 14228414548)) (node (lf 3154436111) (lf 14698569875) (lf 68727731888189) (lf 123159664394326))))) (node (node (node (node (node (lf 155653) (lf 136353804124246) (lf 155653) (lf 155653)) (lf 11879702695) (lf 50583239802900) (lf 563017030879117372)) (node (lf 113809185431687) (lf 4228341787) (lf 53332555702301) (lf 3260715)) (node (lf 120407060603027) (lf 125907840344261) (lf 130307497435301) (lf 117657408552976)) (node (lf 783718705347707014) (lf 7315628109) (lf 1957999) (lf 1335403))) (node (node (node (lf 4630585349) (lf 15435915366) (lf 4630585349) (lf 4630585349)) (lf 11879702697) (lf 15101255893) (lf 9445881518900173848766)) (node (lf 7748434236364146507923) (lf 4094074909) (lf 139103053717709) (lf 3293511)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 9076870068535266394278) (lf 15302066276)) (node (lf 128105521160357) (lf 7449862223) (lf 1153052362061512880) (lf 138549740404776))) (node (node (lf 11208302727) (lf 33538661720085) (lf 16711950537) (lf 3260675)) (node (lf 99516339658901) (lf 139100905906333) (lf 12913153249393756454942) (lf 3244383)) (node (lf 29140078370853) (lf 44535120437257) (lf 15638241481) (lf 125354795368476)) (node (lf 1433763) (lf 53331750395921) (lf 1859795) (lf 14362894422))) (node (node (lf 84122371432581) (lf 3422871575) (lf 4501428942933745877018) (lf 3244315)) (node (lf 10256777031044682629126) (lf 507952) (lf 15101321425) (lf 3309935)) (node (lf 6641602578041397330052) (lf 1486246157188972620) (lf 1925347) (lf 15301640222)) (node (lf 12684992677) (lf 1728595) (lf 8255135803) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 121510330671253) (lf 141304224653501)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 68725718556701) (lf 3277117)) (node (lf 1286173) (lf 125908377182341) (lf 1062975421309026468) (lf 138548129792016)) (node (lf 22542605918217) (lf 14832738501) (lf 16040911055) (lf 2080931))) (node (node (node (lf 11074117765) (lf 17047535718) (lf 11074117765) (lf 11074117765)) (lf 11879653521) (lf 15101255881) (lf 141304359002337)) (node (lf 46732801122323) (lf 8389107741) (lf 9298167940976811344076) (lf 3244363)) (node (lf 123705863938193) (lf 127007486189767) (lf 9076870067985174806694) (lf 16644243576)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 1007667) (lf 116560312827956))) (node (node (lf 11208417415) (lf 32988905898004) (lf 1117015867253227720) (lf 3350935)) (node (lf 117110136316053) (lf 516155) (lf 140202833862863) (lf 3342687)) (node (lf 55528088969221) (lf 43985364615176) (lf 16712016073) (lf 136349911810076)) (node (lf 1925307) (lf 123709085573321) (lf 17114800375) (lf 1597547))) (node (node (lf 110512261111941) (lf 3355754518) (lf 14967070875) (lf 3227941)) (node (lf 117657945956498) (lf 1728707) (lf 13060772241828668530722) (lf 3195259)) (node (lf 25841275035655) (lf 1695939) (lf 68726792429613) (lf 16643981342)) (node (lf 15906218125) (lf 6107619411) (lf 16980598971) (lf 125358553464916)))) (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 3288719401) (lf 51682885648454) (lf 1153060609606779068)) (node (lf 7674638256168252833928) (lf 1548349) (lf 123709890977949) (lf 3227973)) (node (lf 414364153013288972) (lf 8412670172895966150788) (lf 56631493189671) (lf 1335448)) (node (lf 22542538801160) (lf 15906480269) (lf 16040714415) (lf 116559507521576))) (node (node (node (lf 13221798021) (lf 16913358972) (lf 13221798021) (lf 13221798021)) (lf 3557187603) (lf 14430052505) (lf 141304224751841)) (node (lf 46732801122309) (lf 68723570745373) (lf 1826911) (lf 3178833)) (node (lf 319523) (lf 127007486173319) (lf 128108608659625) (lf 10940022812)) (node (lf 483373) (lf 13893165199) (lf 67076786634802) (lf 126455917625396))) (node (node (lf 40134925950983) (lf 103915996881045) (lf 1117015867253129368) (lf 3178773)) (node (lf 1237015) (lf 4228243487) (lf 1843297) (lf 3309923)) (node (lf 88255274378863047984037892) (lf 15638012101) (lf 9150634525732254580904) (lf 1335326)) (node (lf 4094042157) (lf 14027432137) (lf 17114783959) (lf 116561655005256))) (node (node (lf 1155085) (lf 136901614280857) (lf 68725987057755) (lf 3211559)) (node (lf 10268876937) (lf 55530505183301) (lf 59930162520133) (lf 3342715)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 15906676941) (lf 12080930868)) (node (lf 4228259887) (lf 14295916691) (lf 2072701) (lf 136353669906516)))) (node (node (node (node (lf 873787397950718084) (lf 15772450916) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055115281) (lf 14967038151) (lf 9445881521099734106334)) (node (lf 3422740499) (lf 33539064504349) (lf 139103322218709) (lf 3162439)) (node (lf 6936696433977169445004) (lf 56630687899719) (lf 60480052314150) (lf 13423018056)) (node (lf 101716168335525) (lf 6376005711) (lf 1153052362330144976) (lf 126455112319016))) (node (node (node (lf 4764803079) (lf 17047683192) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 15101239449) (lf 3187075)) (node (lf 99516071190675) (lf 139100906021021) (lf 53332690001951) (lf 3244381)) (node (lf 1368227) (lf 8486466154191170060422) (lf 136904835915977) (lf 109961632350236)) (node (lf 10994736881380318609442) (lf 1712209) (lf 2023603) (lf 138550545711156))) (node (node (lf 9740205138888510980100) (lf 846776247694688404) (lf 6241869907) (lf 3293461)) (node (lf 2080563207) (lf 4228358193) (lf 53332622934096) (lf 3309933)) (node (lf 99517145063557) (lf 745549) (lf 876643) (lf 13422362654)) (node (lf 7315365933) (lf 123709085524113) (lf 1153058410315186360) (lf 126457259802696))) (node (node (lf 112711552966797) (lf 136351858360472) (lf 53332555767885) (lf 3326247)) (node (lf 1269787) (lf 55531042086981) (lf 59380406698052) (lf 92368640737296)) (node (lf 96218610196615) (lf 7315529805) (lf 15906480301) (lf 14362632278)) (node (lf 7449468967) (lf 1744981) (lf 68726792364093) (lf 125358687682646))))) (node (node (node (node (node (lf 155655) (lf 138552827412566) (lf 155655) (lf 155655)) (lf 12819243183) (lf 46734747664404) (lf 68726725247036)) (node (lf 113811198713999) (lf 8254906427) (lf 68725987057693) (lf 3309867)) (node (lf 120409073885339) (lf 125908377215173) (lf 1062977070778040516) (lf 123154966773776)) (node (lf 1035923583015338118) (lf 14027432133) (lf 1648378493627318350) (lf 1925283))) (node (node (node (lf 2483200005) (lf 15772467302) (lf 2483200005) (lf 2483200005)) (lf 11879702673) (lf 14430150857) (lf 9408965512754617893054)) (node (lf 1220629) (lf 8389107765) (lf 121510330736797) (lf 3342663)) (node (lf 423372451913875470) (lf 12027664488512367419398) (lf 8781695141208057757862) (lf 15436284006)) (node (lf 128104447385737) (lf 6375989263) (lf 1153051262549885104) (lf 17047027752))) (node (node (lf 13355786375) (lf 32988906012708) (lf 15101141145) (lf 3293443)) (node (lf 117108525703317) (lf 851282596235411612) (lf 12913148743045081579550) (lf 3277151)) (node (lf 55528357437477) (lf 43985364631620) (lf 15638241449) (lf 126454307012636)) (node (lf 1532079) (lf 53331750363153) (lf 1859763) (lf 15033983072))) (node (node (lf 92918464454789) (lf 4228177943) (lf 14967087323) (lf 3326235)) (node (lf 118207768879251) (lf 491568) (lf 9445746397716005126304) (lf 3342703)) (node (lf 8412490009117514285188) (lf 1695949) (lf 2056427) (lf 15435874334)) (node (lf 11611185293) (lf 5839167571) (lf 13946297033705294348346) (lf 17047289928)))) (node (node (node (node (lf 1335429) (lf 15033262176) (lf 1335429) (lf 1335429)) (lf 12819226767) (lf 990909030104334484) (lf 139104127525053)) (node (lf 7674566190327676371080) (lf 12819325107) (lf 105181121531399715726917660) (lf 3326269)) (node (lf 33537051025429) (lf 7822338331541218279556) (lf 1062977070777794724) (lf 17046831120)) (node (lf 26940786663433) (lf 15906480325) (lf 16040911023) (lf 98967321215016))) (node (node (node (lf 13221601413) (lf 16643981419) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 16711950551) (lf 17249067257)) (node (lf 29139004465157) (lf 33538661785629) (lf 8265136760400524181660) (lf 3260747)) (node (lf 123705863905425) (lf 127008023060679) (lf 15638257893) (lf 16912679036)) (node (lf 8560118005452542083208) (lf 14027448463) (lf 811091) (lf 117659824472116))) (node (node (lf 13355901063) (lf 101716973740197) (lf 1008923978503880856) (lf 3178761)) (node (lf 99516339626117) (lf 4228341791) (lf 140202699612375) (lf 3162467)) (node (lf 55528894341157) (lf 114912455614661) (lf 16712016041) (lf 138548935098396)) (node (lf 1053944579064430754) (lf 14027448521) (lf 16712130791) (lf 16644595832))) (node (node (lf 92919001391241) (lf 4161060886) (lf 9224371956933029675162) (lf 3260709)) (node (lf 117657945956486) (lf 1859779) (lf 15504023779) (lf 3219847)) (node (lf 56628003282983) (lf 1794255) (lf 13429720636300764741676) (lf 16912449566)) (node (lf 8707709976289488437388) (lf 5839151123) (lf 17114816731) (lf 126458065109076)))) (node (node (node (node (lf 1597575) (lf 17047486560) (lf 1597575) (lf 1597575)) (lf 26941189333009) (lf 51682885648406) (lf 1139548160517701820)) (node (lf 1543675923) (lf 4094124085) (lf 139103053766869) (lf 3260741)) (node (lf 414364153013239820) (lf 1630279) (lf 60480052543558) (lf 11275534376)) (node (lf 26391030841352) (lf 8707854109071898083468) (lf 140203773452495) (lf 117659019165736))) (node (node (node (lf 1105927) (lf 2080875) (lf 1105927) (lf 1105927)) (lf 483379) (lf 16711868569) (lf 17249050849)) (node (lf 10182836931262867980292) (lf 95509714816837451367415836) (lf 53332690034775) (lf 3211601)) (node (lf 417827) (lf 127008023044231) (lf 16712016103) (lf 92369446043676)) (node (lf 876589) (lf 16040845519) (lf 2056439) (lf 12080472116))) (node (node (lf 40134925950981) (lf 846777897163571364) (lf 1117015867118911640) (lf 3195157)) (node (lf 2080563219) (lf 4228341791) (lf 53332690051153) (lf 3342691)) (node (lf 88255274414894044026257412) (lf 13490495625) (lf 1925227) (lf 11274616862)) (node (lf 7315267629) (lf 15101206733) (lf 16577781975) (lf 117661166649416))) (node (node (lf 86321394720901) (lf 136901614182553) (lf 53332555816989) (lf 3227943)) (node (lf 12416393365) (lf 55531042054213) (lf 59930162520101) (lf 10201726992)) (node (lf 6912598055) (lf 1679437) (lf 15906676909) (lf 1597603)) (node (lf 7449485359) (lf 14698602707) (lf 68727732019293) (lf 138552693194836)))) (node (node (node (node (lf 1089541) (lf 136354743648356) (lf 1089541) (lf 1089541)) (lf 3288702993) (lf 14430036119) (lf 9445881521099734106302)) (node (lf 3025491222364862709779) (lf 68723570860085) (lf 139103322218701) (lf 3211591)) (node (lf 8117288054694580748428) (lf 47833655336967) (lf 128108608413863) (lf 14228324436)) (node (lf 92919941079177) (lf 7449747535) (lf 1153052362330144944) (lf 11275165736))) (node (node (node (lf 2617434119) (lf 17047715964) (lf 2617434119) (lf 2617434119)) (lf 12550824083) (lf 16711852233) (lf 3195139)) (node (lf 117108257235091) (lf 103915996946589) (lf 53332689936415) (lf 3277149)) (node (lf 1466531) (lf 1646665) (lf 136904835915945) (lf 116558702215196)) (node (lf 1433773) (lf 53331750412361) (lf 2056419) (lf 17047126068))) (node (node (lf 84122371432583) (lf 846777897163456660) (lf 8255152219) (lf 3326229)) (node (lf 47830836371463) (lf 4161241136) (lf 6510329936) (lf 3342701)) (node (lf 125906229469349) (lf 745551) (lf 1007723) (lf 14227767326)) (node (lf 11879686309) (lf 14027399313) (lf 2056315) (lf 13422649416))) (node (node (lf 918828891648401540) (lf 4228358203) (lf 68725987057749) (lf 3162411)) (node (lf 10404369013426501156891) (lf 55531042021381) (lf 59380406698020) (lf 98965710602256)) (node (lf 127005338443943) (lf 6241755205) (lf 139104127590605) (lf 15033720928)) (node (lf 4228243471) (lf 51132995624981) (lf 68727664902236) (lf 126458199326806))))) (node (node (node (node (node (lf 1161947396767268868) (lf 17047404630) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 16040468655) (lf 50583239688212) (lf 139105067180253)) (node (lf 113261375774854) (lf 12819341499) (lf 68725718556749) (lf 3326251)) (node (lf 102265051635858) (lf 125907571875973) (lf 1062977070778040484) (lf 125353990062096)) (node (lf 1384489) (lf 14832771277) (lf 1648378493627121710) (lf 16644333688))) (node (node (node (lf 4630683653) (lf 136354877866086) (lf 4630683653) (lf 4630683653)) (lf 11879686313) (lf 16711868629) (lf 141304359002361)) (node (lf 29139004465171) (lf 4094009373) (lf 139103053717661) (lf 3162443)) (node (lf 88521223381137) (lf 12027736546106405347334) (lf 9076843046387410583718) (lf 1245291)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 1007715) (lf 13087703092))) (node (node (lf 10134610055) (lf 32988906012692) (lf 16711950489) (lf 3318163)) (node (lf 99516071190661) (lf 1135011022429847708) (lf 140202833862875) (lf 3293535)) (node (lf 29139809902597) (lf 40136872591368) (lf 136904835899561) (lf 10469859356)) (node (lf 1925295) (lf 12396576851988690042896) (lf 1728691) (lf 15302418532))) (node (node (lf 110510650499205) (lf 4161159206) (lf 14832853203) (lf 3178789)) (node (lf 118207768879239) (lf 1614019) (lf 1859683) (lf 3252619)) (node (lf 1368103) (lf 1679555) (lf 1941613) (lf 876574)) (node (lf 15906218149) (lf 6107603027) (lf 17114833147) (lf 117661971955796)))) (node (node (node (node (lf 1597573) (lf 15772418144) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 1761367) (lf 1153060609606910172)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 51131384569883) (lf 8412634141899923931268) (lf 1892455) (lf 10470227996)) (node (lf 26940786647049) (lf 13758931085) (lf 17114718415) (lf 13087604776))) (node (node (node (lf 11074183301) (lf 16644923512) (lf 11074183301) (lf 11074183301)) (lf 434227) (lf 15101255833) (lf 17249067233)) (node (lf 46731190509573) (lf 68723570810925) (lf 9298167940976811344028) (lf 3293515)) (node (lf 88521156264080) (lf 127007083520135) (lf 136904835916005) (lf 2080920)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 811059) (lf 123157382692916))) (node (node (lf 13356032135) (lf 103916265447589) (lf 1117015867253227672) (lf 3211529)) (node (lf 117110136348821) (lf 516143) (lf 140202699579599) (lf 3195235)) (node (lf 55528894275589) (lf 14027399367) (lf 15638012073) (lf 17046929436)) (node (lf 1417261) (lf 15101206735) (lf 16712130775) (lf 16913031292))) (node (node (lf 110511187435657) (lf 101716973658265) (lf 1810525) (lf 3309861)) (node (lf 117657878806662) (lf 1613893) (lf 8634112179769926238370) (lf 3277179)) (node (lf 2751782919) (lf 1925327) (lf 13429788191944845393964) (lf 2080798)) (node (lf 1433647) (lf 14430150867) (lf 17114816699) (lf 14227955796)))) (node (node (node (node (lf 1335443) (lf 126459138850916) (lf 1335443) (lf 1335443)) (lf 3288719377) (lf 47834259308566) (lf 1153060608667254972)) (node (lf 3422724115) (lf 4094124061) (lf 121510733455517) (lf 3293509)) (node (lf 121508719730843) (lf 47834058006599) (lf 60480052543526) (lf 12080840756)) (node (lf 26391030824968) (lf 1695823) (lf 140203773452463) (lf 123156577386536))) (node (node (node (lf 1543577607) (lf 2081003) (lf 1543577607) (lf 1543577607)) (lf 417811) (lf 15101239497) (lf 17249018081)) (node (lf 10182981046450943836164) (lf 103916399665309) (lf 53332690034719) (lf 3293521)) (node (lf 811043) (lf 7896134315035445444742) (lf 15638257865) (lf 98966515908636)) (node (lf 483375) (lf 14966972559) (lf 2023651) (lf 15772057652))) (node (node (lf 40134926016521) (lf 846777897163571348) (lf 1794139) (lf 3227925)) (node (lf 47830836371475) (lf 4228243487) (lf 53332622934096) (lf 3178861)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 893035) (lf 12080021534)) (node (lf 4094009381) (lf 14027432081) (lf 2039929) (lf 123158724870216))) (node (node (lf 95118293082253) (lf 101716906541208) (lf 68725718605909) (lf 3260711)) (node (lf 12416393353) (lf 46734143692805) (lf 55531981545509) (lf 85771570872336)) (node (lf 6912532487) (lf 5436448837) (lf 16980484301) (lf 13423108168)) (node (lf 4228243495) (lf 14430134419) (lf 68727732019261) (lf 17047388244)))) (node (node (node (node (lf 1409359877) (lf 138553766936676) (lf 1409359877) (lf 1409359877)) (lf 3288670225) (lf 122609976533143) (lf 9445881521099733975230)) (node (lf 10134659219) (lf 68723570860061) (lf 123709890863261) (lf 3227975)) (node (lf 8117414157133615939732) (lf 56629748359175) (lf 131407143297191) (lf 14362542166)) (node (lf 101716705222823) (lf 6375989319) (lf 1071986469257216176) (lf 15771959336))) (node (node (lf 4764917767) (lf 1482805) (lf 14295834777) (lf 3227907)) (node (lf 99516339626131) (lf 139100905971885) (lf 52232909938719) (lf 3342685)) (node (lf 1859747) (lf 44535120453701) (lf 128108608430249) (lf 117658213859356)) (node (lf 1417379) (lf 53331750412305) (lf 2056403) (lf 13423370312))) (node (node (lf 92919001325703) (lf 4228276263) (lf 6376087635) (lf 3277079)) (node (lf 5838725143) (lf 4161241136) (lf 6510313552) (lf 3211631)) (node (lf 125906229502117) (lf 876623) (lf 1941739) (lf 14362001438)) (node (lf 12685025453) (lf 15101206673) (lf 8389615707) (lf 15772221512))) (node (node (lf 918828892453707908) (lf 4094124083) (lf 53332555767837) (lf 3195179)) (node (lf 10404369013426501148690) (lf 11953940561512800755716) (lf 55531914428452) (lf 109960827043856)) (node (lf 127004935774343) (lf 7315497029) (lf 139104127590573) (lf 15302156388)) (node (lf 7449600047) (lf 51132995510293) (lf 68727664902204) (lf 14362173526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb822f2c55d0bc9 0xc6c209483f85a2 0xc8425c84129083 0x3340ad825c9087) (w 0x211e1f28414908b 0x21262fe85a90801 0x9aa425c53f06ad 0x1062426c5190b5e)) (q (w 0x20c047484f8636 0x188203fc37300fe 0x16fc30d485185b2 0x16ac13445b98b72) (w 0x21562d8841490a7 0x37c42bc22f04d1 0x216e2f3860e90b3 0x105a42ec3e50805))) (q (q (w 0x21861f2885f81be 0x216a33bc6e10ced 0x15c43d848638c4e 0x16d430748658f76) (w 0x21a6274851490cf 0x1104435c4490fa5 0x1f8421f87f290db 0x10f438e486d90da)) (q (w 0x21be436872b0e36 0x21c622484470fad 0x2044439c4450fc1 0x110c390487190e2) (w 0x21d6438872b0e36 0x216a43bc3e50825 0x1e8c3cc88798ae2 0x1bb4354487b8f4a)))) (q (q (q (w 0x21fe2f3861290fb 0x220613782730f41 0x220e3eb843f0fd1 0x2216222843b0fa5) (w 0x10cc3fc48839106 0x11143ea48878fae 0x13fa443c887085e 0x15c428248898b5a)) (q (w 0x1d6c22287609117 0x1e3413a87b8911b 0x179c30848819102 0x2246315887e911f) (w 0x224e39b80cb0e79 0x1ee244ac5bb04ad 0x99a44bc7a90892 0x9220fcc1fd03f2))) (q (q (w 0x173c40341fd845e 0x15c430b48998b96 0x191e32386609137 0xd8c34286c90d5d) (w 0x8ec12b46618376 0x1a1a44fc0c1113b 0x13fa343c1bb0c96 0xb0430948a18b5e)) (q (w 0x1e5413787ac9147 0x30c06287aa914b 0x1f3400d40c59126 0x15dc30b47cd8f0e) (w 0x112440148938952 0x10d43ea48a78866 0x176a454c8a70fc2 0x1d82455c5cb0c4e))))) (q (q (q (q (w 0x4ec0d648ad8252 0x159c30b48af8272 0x22ce1f284049163 0x184a45ac5e908d9) (w 0x16c420248b788de 0x1a1634281ba9173 0x6a45dc4a11145 0x91a3acc7530eb2)) (q (w 0x18b440348bd845e 0x230610882e4917f 0x1eaa461c83f0e21 0x1cba462c71d04e6) (w 0x177430048c78c5a 0x232e31687f69193 0x1722466c2d10eb9 0x16ac30048cf8be2))) (q (q (w 0x234e2d8824691a3 0x1c4246ac2c904cd 0x21f436f48d785a2 0x5040c848d986c6) (w 0x60c0cf85a291b7 0x173439786230412 0x179c30d48dd8276 0x238606f871091bf)) (q (w 0x18fa2ecc5d911b9 0x1c34088dd8dce 0x239615f81cc91c7 0x1032473c1490321) (w 0xae447248e988de 0x23ae18a834491cb 0xd8c00388dd0d55 0x23b6014819291bb)))) (q (q (q (w 0x1aaa477c22f0489 0x169c27e48f18dce 0x176446385da91e7 0x109c19b83a7075e) (w 0x13c2e682e9087a 0x141a2ecc51f0a3a 0xa4c12b48f58afa 0x23e62d7826691ef)) (q (w 0x73247dc22f04cd 0x13fa161c2bb0586 0x192c32448fd8292 0x192e11d80a28c93) (w 0x23fe20085ad09f5 0x60a480c5670bf9 0x241602789038276 0x172244ec0bf1139))) (q (q (w 0x2c420149078bd2 0x186a485c47f1213 0x168a464c41b1192 0x2324226834f869e) (w 0x9c40cf8717054a 0x1c74397847d09a6 0x17342ed851f0bb2 0xcda464c8c70a3a)) (q (w 0x188c1d7841b069e 0x60c1048203121b 0x2324027813b05d2 0x14742e6851f0e5e) (w 0x21dc38f48c9918e 0x179c30d841b0966 0x2324396490f862a 0x1c74463872f121e)))))) (q (q (q (q (q (w 0x176628f85cd0bb2 0x1362463c2a5048d 0x243e25988c988fa 0xdca463c22f118d) (w 0x168c2ce83a70af6 0x7842cd491185d2 0x106c31141e18b46 0x166c0f085809227)) (q (w 0x80c0cf8182922b 0x24662f781cc922f 0x168a48dc2a505c9 0x1fda48ec337074e) (w 0xbd4200491f884e 0x248e1dd84de9243 0x18fe320863f000d 0x1602320c2f5080d))) (q (q (w 0x24962ce85a30712 0x14242b382ef1091 0xfd446749278a0e 0x1ea417a87b09253) (w 0x24b61bf85fc9257 0xc42497c21105c5 0x5f40e643118066 0x238e47181ba9263)) (q (w 0x6ea499c3c509bd 0xb2431246818d02 0x24de2d585fc926b 0xd8a49cc5a709f5) (w 0xadc0e646ab8d56 0xf14386493b857a 0x24fe2d48600927b 0x18c441e49418802)))) (q (q (q (w 0x70416c49438c5a 0x251e23f8406928b 0x9224a4c5710a0d 0x78c12b494b9172) (w 0x15fe2bf8506929b 0x10024a7c6310bb5 0x18e4003495188f6 0x11fc20146398c76)) (q (w 0x1db24a9c74d0c77 0x11fc26c495585a2 0x256625d875692af 0x136248cc5651231) (w 0xaac170495b8966 0x257e177840092bb 0x18724b0c2d104d9 0x4ec48b49638bce))) (q (q (w 0x25961f28416922f 0x9aa4b3c22f04d5 0x14224b4c4170b62 0x16c420b496b8616) (w 0x25be46682e292db 0x91a4b8c2a50bfd 0x12ec3b6497391a2 0x236031808c92eb)) (q (w 0x2424bbc4350bb1 0x37c3b6497980da 0x91a4bec41712f7 0x2606158897f8162) (w 0x9124c1c2d111f5 0x112419b4985854a 0x262606f876e930f 0x262e3b784bb0825))))) (q (q (q (q (w 0x13141b1887d0d81 0x23603a808c898b 0x104a43ec21f05c9 0x1104465498d8b52) (w 0x8ac4bc48cb8bb2 0x22fc1f2898a92f3 0xc544bb88cb0c5a 0x60c13a85da917f)) (q (w 0x13c2e6813b1197 0x25de45f85d90a3a 0x244c31183af130d 0x112448e491385d2) (w 0x80c02782e9086a 0x147c2ec88bf12ee 0x111c40a45d98a3a 0x244c10488ca917f))) (q (q (w 0x22fe027813b117e 0x4ec0c182091219 0x232e027891705d2 0x15942f689111231) (w 0x110c19b490d8276 0x5f4486861b075e 0x173428e89171196 0x1c8402782e90a3e)) (q (w 0x10b439048cb8bb2 0x17342ed85d91196 0x176445f872f0a3a 0x14762e6851d0a3e) (w 0x205228fc1410495 0x22fe28e85d90c6e 0x22fa465c2d10ec1 0x1d8228ec51d0c5a)))) (q (q (q (w 0x260c3b048bf81be 0x9242d784fc921b 0x244e245885c9223 0xe262d183890b39) (w 0x176a48ec48b0805 0x25de2e685350c6e 0x261e17a88890809 0x70411c816504a9)) (q (w 0x263e2d685189317 0x10124c8c5670c21 0x264e19e83e51256 0x9724cac3150a55) (w 0x170412b49978186 0x101423780a50c26 0x264428049998802 0x97412b81410b82))) (q (q (w 0x26764c784169337 0x60e104804b0305 0x105a4cfc5710c21 0x16f430e49a18636) (w 0x26962e282549347 0x14aa4d3c5c504b1 0x192400349a98baa 0x26ae2e885228c93)) (q (w 0x1f944d6c3e51341 0x146a4d7c7f7100e 0x71416349b18636 0x26d624586049367) (w 0x9624dbc4e90a2d 0x24077494d929a 0xf7c04940ef8016 0x26ee01581229373))))))) (q (q (q (q (q (q (w 0xc6c4dec4e90a31 0x3b400880ea937f 0x3ae058891c8023 0x2462076c4ed0a41) (w 0x2706311861f0b22 0xbfc1b188f10d25 0x183c2de850a91e3 0x18842da86229387)) (q (w 0x188e06f87648c43 0x27163f182f5103d 0x271e01581e502c9 0x271a0c1c13b0305) (w 0xba419c49c78272 0x13be17684ee8673 0xc4a19bc2e9066d 0xb9c186431385ce))) (q (q (w 0xc3e173830e861b 0xcea0c2c13b0309 0x157c2c0433b85d2 0x59609c81648b03) (w 0xc420b1c13902c5 0x155c2b7431185ce 0x15b62ab856c8adf 0x5420bcc13302f1)) (q (w 0x15642c341518262 0x16162ac85848b0f 0x54a275c55b09d5 0x4c40aa41538262) (w 0x236093808c8263 0x262a0aac0df12c1 0x121426c49618392 0x1fe00a807e9317)))) (q (q (q (w 0x1a322c645000d 0x190c003463d8c7a 0x190e33e81ba800f 0x6ea33ec67f0375) (w 0x1a9c1b141bb8d06 0x1a0e35483628cff 0xd8a353c6ad06c5 0x1ac41b146a98d5e)) (q (w 0x1ab636884ea86c7 0x13aa357c6d509d5 0x1b4c27546b18d9e 0x13ae36684ea8d9f) (w 0x1792366c6ef0bc9 0x1bac2f246d18de6 0x179637885e48da7 0x190a34dc6e90d35))) (q (q (w 0x1ba433f46438dd2 0x13ae37484ea8cff 0x19a232ac6ed0ca9 0x1bb431e46698dda) (w 0x19f6376867c8c7b 0x1ac2341c6ed0d05 0x1bb436946b18dda 0x194637386508da7)) (q (w 0x19aa32bc6e70cad 0x1b9c33a466b8dce 0x1a4e37386928ceb 0x1ab234fc6e70d3d) (w 0x1b8433646ad8dce 0x1a5637086948cdb 0x1a350c6e10d41 0x1b840dd40078dc2))))) (q (q (q (q (w 0x1a9e37086a68377 0x1a5a32dc6c90cb5 0x1b2435146978d92 0x1ade36486b68d47) (w 0x1912363c6c90d8d 0x1b2435446458d92 0x19c634786708d53 0x19ea332c68f0cc9)) (q (w 0x1a3c32e467b8d1e 0x1a36347868c8cbb 0x6a1b5c36b0035 0xb9c00d42eb85d6) (w 0x1a3e3e5801a85cf 0x6a174c2e90035 0xd9c00d42ed85da 0xdc61b8801a86cf))) (q (q (w 0x6a364c78f0035 0x1efc00d46d58f8e 0x1b9e3e0801a8dc3 0x6a374c7cf0035) (w 0x1f0c00d46eb8fa2 0x1bbe3e4801a8ddb 0x6a378c7190035 0x1e9c00d46f38f8a)) (q (w 0x6e39c801a8e33 0xdca00cc01906e5 0x3c1b947398eea 0x5600a8372801f) (w 0x13ba1b9c7850e71 0x1e0c34744ef827e 0xbb609f82ec8d1f 0x1b3a357c1370d5d)))) (q (q (q (w 0x4dc27546cf826e 0x1ac609b86b089d7 0x1b2209bc1370d59 0x1dfc36a46ad8ee2) (w 0x1b563bb86e08d93 0x1ba2370c7790dcd 0x1e2c37546e78f12 0x1bae3bd86ec8dd3)) (q (w 0x1bc2376c7810ddd 0x1df437946ef8e26 0x1bce3b987188de3 0x1fa00dc7330035) (w 0x16bc124407f8012 0x1ce60a489108e33 0x14023bac2d110b1 0x228412247778292))) (q (q (w 0x8c447147858292 0x643e6478f8466 0x1e9e417800f002a 0xb443dfc0df04d1) (w 0x8e42ba82c68f83 0x166a3e1c2590a0e 0x523e2c57307aa 0x19823e3c4c70996)) (q (w 0x13fc2ab81d506fe 0xc6c3d947c989fa 0x83c16c47cb8f52 0x1f3e2f388df0c3e) (w 0x1f4626084bf0d51 0x20be41082f50fc9 0x20fa450c2d10eb5 0xa8c41f49118556)))))) (q (q (q (q (q (w 0x272e23784d89393 0x2736102820d0115 0x8e4017c02f04a9 0xf9c46e496192c2) (w 0x50427f48dd87d2 0x100405285ad04ba 0x22e412349cf880e 0x274e2f3861e93a3)) (q (w 0x258611c896104ad 0x26da4eac5c10c29 0x12dc26c49d782e2 0x276e196852a93b3) (w 0x10024eec23704d1 0x174c4e949df88e2 0x278e23889d893c3 0x1daa4f2c4cd0f4d))) (q (q (w 0x17ac30949e785a2 0xad40dd868a93d3 0x27ae0b885188d17 0xb443af49ed89d2) (w 0x27c61c8861293df 0x9aa4f9c0750125 0x5437449f582de 0x24a4fbc837001e)) (q (w 0x100a033c07500ce 0x29447449f988de 0x27ee23e84de91d3 0x155c2ae85ff1061) (w 0x27fe2ae85fc93fb 0x1802500c2350b65 0x281614f8a038bc2 0x15ba503c5d30c49)))) (q (q (q (w 0x28262ab867f0dae 0x5040c94a0b83aa 0x283e0138500941b 0xf1c359c67f0d65) (w 0x284e0ea856e9423 0x162450ac62911bd 0x28662ad84fc942f 0x239250dc62913c1)) (q (w 0x287609d85610416 0x9b250fc5af0a31 0x99a510c1f303e2 0x155c4ff4a2383e6) (w 0x28960e9860493ff 0xbec47f4a278ad6 0xa645014a298ad2 0x28ae01f85189407))) (q (q (w 0x28b60fa81f1136d 0x1452517c4e909f9 0x28ce1cf8a318746 0x168a515c03d1455) (w 0x13a427d4a358b12 0x283e0a58a0e946f 0x28e61be83830a01 0x28ee12d85c10c25)) (q (w 0x1b7251ec3831415 0x28fe2ab8a130d0e 0x1482520c38309f5 0x290e2c48537065a) (w 0x1032522c4e91455 0x139c27e4a4787de 0xa4c1704a498a42 0x29362b3860e9497))))) (q (q (q (q (w 0x2862527c56b0a01 0x74c2ff4a198aae 0x13d42d94a518ad6 0x24e42ff44f58bea) (w 0x24e601982e68beb 0xb82529c5fb0a01 0x294252ac299059a 0x64a528c56b11e6)) (q (w 0x543644a57804a 0x289252cc00f0032 0x16243124a2583aa 0x179c314861294b7) (w 0x174c2c4852894bb 0xfbc067840c94bf 0x24e609c893894c3 0x23fa531c1410a01))) (q (q (w 0x1892532c37706f6 0x13e43024a678bba 0x29ae16982e294d3 0x29b62ab855b09f5) (w 0x237a537c4a70e61 0x15e44474a718b1e 0x643ac4a73857e 0xddc1bd884894eb)) (q (w 0x1aa436d856c94ef 0x29ee2b385a494f3 0x1a1253ec5df0c01 0x297253fc2130432) (w 0x18a45394a818582 0x3c00a86ea94e7 0x1482541c8010032 0xcb42c484210b86)))) (q (q (q (w 0xb3c1714a858a6e 0x2a2616582e0950f 0x16f43124a8b8532 0x2a142908183151b) (w 0xcb42ea858914be 0x297e14b82e08307 0x118a542c2ef068d 0xf9c2004a8f821a)) (q (w 0x12a424c87a69523 0x2a562f586149527 0x13fa54bc2f9068d 0x14dc0c14a9989d2) (w 0x275c1d085188307 0x24254dc17109d2 0x82c0e64a9d810a 0x16f42f585270a42))) (q (q (w 0x2a7e30b86130af2 0x1842550c5eb0c21 0x2a8e0e688e50af2 0x652527c145149d) (w 0x5449c4aa582d6 0x2aa6007830e954f 0x162430d85bd0a45 0x1482555c5350c5a)) (q (w 0x16242ec861b0b7a 0x2aae31685351556 0x277a543c213150d 0x8d413349df87ce) (w 0x11ec1e084de955b 0x20dc00c89f6955f 0x18c4160889293ef 0x2ace313888e9563)))))))) (q (q (q (q (q (q (q (w 0x184c2b3846f11fd 0x189255ac5e71566 0xf0c26f43b18762 0x4f409c82548787) (w 0x2ae62e08258956f 0x34c55dc3150841 0x2afe1498940957b 0x34400d4ac1939e)) (q (w 0x177c2fe4ac3819e 0x2b0e0608ac2958b 0x149c290820b1205 0x13be2b184ee958f) (w 0x95a564c2d105c5 0x5c40c8402f805e 0x27c64f88ab29597 0x136a4c8c2931321))) (q (q (w 0x163c48a44db8776 0x2b3e03c8122959b 0x2b462bb84a310b5 0x2b4e067893b04ad) (w 0x1372205c40b04b5 0x2b561de8345073e 0xb92535c21714d5 0x289e5138ad78552)) (q (w 0xb8a56cc4b70ea9 0x28b41714adb9442 0xc645184add859e 0xbcc2b484fa9463) (w 0x2b861c6830e95bf 0xd12518c4e91461 0x28cc26e4ae38632 0xbfc34b86da9467)))) (q (q (q (w 0x24443b54ae58ada 0xb3c0ba826695cf 0x2bae0bb826a95d3 0x2bb628a81770649) (w 0xe761ce83990a29 0x1b7c2c34a339466 0x2b0617a8ac095df 0xb92578c5890b3d)) (q (w 0x12f426e4af3843a 0x2bde2b3860495eb 0x54257cc2f51281 0x14dc2904afb83b2) (w 0x174c5214afd8b12 0x18942c185169487 0x2bfe30085dd0b4e 0x172c290851d0a45))) (q (q (w 0xebc20f83368a3b 0xda4257404d809a 0xf1426e441f8962 0x12c60618256895f) (w 0x183a040c0810121 0x183a580c5710c6a 0xe9c19b4b038ae2 0x2c1e17a8346960b)) (q (w 0x13a4584c56709f5 0x2c3625d84d89617 0x1422587c0df108d 0x1a4417f4b11934e) (w 0x263c4204b138c72 0x15d40af8506931f 0x2c562e685da8aeb 0x148a58bc5350bb5))))) (q (q (q (q (w 0x13722ecc5210bb2 0x13b42834b198976 0xef432e83629637 0x2c7e2a085da963b) (w 0x13b42824b218c5a 0x18c458f4b238a5e 0x14bc27685d8963f 0x7645044b258b9a)) (q (w 0x15c44338b1e964f 0x54433586aa90cf 0x2cae17a84fe9653 0x81c3104b2d89d2) (w 0xaa451282e4965f 0x116422f84029663 0x4cc09a826688bf 0x4d627685c88267))) (q (q (w 0xb8a599c18d05c5 0x8ec49c4b35843e 0x24e6206825d04ae 0x139259bc5910c41) (w 0x2cee31a8b3987be 0x17442ca832b0a41 0x9bc0ae825c967b 0x17442c4861a967f)) (q (w 0x2d0e15282e09683 0x16ca5a2c2811401 0x1441a34b47845e 0x2d2e26586209693) (w 0x140c2064b4d8b1e 0x2d462378a5c969f 0x8bc5a9c2a312fd 0x2d5e1688b4296ab)))) (q (q (q (w 0xa46148828f0c3d 0xc322fbc5f709f5 0xc342844b599126 0x173455548f591ea) (w 0x2d6e0b881549557 0x2cd25aec15d04b1 0xfdc0514b5f85a2 0x2d8607280bb0476)) (q (w 0x1682550c5711541 0x13b42844b63840a 0x131c2f6846c96cb 0xea41d5862088db) (w 0x175419685288753 0xeae1528604865b 0x2d9e1eb80790125 0x267a5b4c2c11135))) (q (q (w 0x168a5b5c5e70582 0x5042864b6d879a 0x2dc62c9859c96df 0x136a5b9c1870aa5) (w 0x163c2d144db8966 0xea61d485a096eb 0x20fa5bbc47d0801 0x18d444d4b798526)) (q (w 0x15c4314860e96f7 0x11bc5264b7d8bce 0x18b42ed4a4d89f6 0x126c315885a96ff) (w 0x2e0e06582589703 0x18525c2c535129d 0x4441704b8788de 0x57405d82589713)))))) (q (q (q (q (q (w 0x2e36164892e9717 0x1422538c4cb14e1 0xf3c56644098812 0x9aa566c62f06ca) (w 0x643704b8f90aa 0x2e463f88015001e 0x2e4e05d80c70dc1 0x9ac165809511c5)) (q (w 0x9525cac26715d2 0x6ba5cbc15d0472 0x14825ccc17d0446 0x17442944b9b8ba2) (w 0xcc0b14b9d8b12 0x2e8628281e3173f 0x183c2de8ba38a0e 0x2e9631885711136))) (q (q (w 0x2e9e05580b30c91 0x1bba5d4c47d1281 0x1ca400780150032 0xfcc060864a9757) (w 0x2ebe42a8268975b 0x183c0f482870399 0x1e3c1234bb18c26 0x3e4037844a8f1f)) (q (w 0x2ed61ff88bc9767 0x19ac07089f502a5 0x2ede34286810c8a 0x9145dcc1d90c09) (w 0x10420b4bbb855e 0x25025dec0e104d6 0x2425dfc48b0556 0x290a5e0c3df025a)))) (q (q (q (w 0x15dc4474a4389da 0x2f160af857e9787 0x258a5e3c18704f5 0x1d425e4c5890ba2) (w 0x1372099c13305a2 0x12cc31047518776 0x2f362a68b7e9797 0x10825e7c38d0619)) (q (w 0x11f442e4bd18b7e 0x2f562b685fe97a7 0x161a5ebc33f09ad 0x163c5b648d991b2) (w 0x2f662c4851c96db 0x2f6e07c80710895 0x2c5a5eec0510325 0x14d45ec4b178c5a))) (q (q (w 0x2f7e019830c97b3 0x16925f0c5790c2d 0x2f225f1c57707aa 0x32c5c94bc98c52) (w 0x2c5e2e88b169727 0x4d22ecc5cd0bb1 0x18c443341358b9a 0x2dae3148b6a90cf)) (q (w 0x2e2a5ccc5391731 0x121c5144b8b84de 0x27c62f389f09453 0x29421b7c36f1599) (w 0x174452d4a5183a2 0x2ad63138ab494b7 0x149629285b70a51 0x2e2a294c5cb1641))))) (q (q (q (q (w 0x189c4f84acd8476 0x29961bc8a6493e3 0x29da590c5411749 0x5240fe4a77890e) (w 0x11c423d83629717 0x23f627488fc974b 0x2d3a5b4c4a116d1 0x184c30b8a3b0b7e)) (q (w 0x2d3e06782c1094e 0x168c2c98019154d 0xc3c0d181a106a2 0x734019838d02ca) (w 0x4e40f3840d04ae 0x16fc2e085eb0bd2 0x228c51d86170aca 0x68625380cf0582))) (q (q (w 0x9f404a8a2b11c5 0x644124824503e6 0x5c411788fb04d6 0x74c12241a38266) (w 0x5c411781a30322 0x238e51681908347 0x8bc0d1801f0491 0x52427481710326)) (q (w 0x2a9e0a782488347 0x2c4a5f2c3e51241 0x18ac46f4b138266 0x2ce63178b3897cf) (w 0x4225f4c17104d5 0x271c0b281210016 0x17a424c88a28243 0x2fae2a6894e938f)))) (q (q (q (w 0x2f7a5f6c38d0c2d 0x2fc62838bef8716 0x219e2b888670a0a 0x24842028ba71749) (w 0xf642284bf38266 0x9fc1334bf589ca 0x23e428b4bf784fa 0x2fe60fa81f311f3)) (q (w 0x13a45fdc31b0a29 0x296640d8a5897fb 0xafe2bc82bf0c2d 0x2ffe248849d14b1) (w 0x16440f48bb11381 0x15dc52c84c711be 0x29c45ff88910c1e 0x7a62f3877f1036))) (q (q (w 0x130a258c26f0961 0x20d452cc6830d82 0x174c1fa842097ff 0xd8c23b84009803) (w 0x4cc3248b131807 0x36411b826a980b 0x121c4968400980f 0x18e432980b4925b)) (q (w 0x9bc5ed4c098266 0x21dc1cd834897b7 0x7440984c0b862e 0x303e3338130981b) (w 0x201a608c30f0819 0x15ba609c76f0976 0x16b427f84fb03b2 0x305e31388de982b))))))) (q (q (q (q (q (q (w 0x306606c80e11811 0x306e2e984c90841 0x127e1ea849f09c9 0xf2e1e584cb09c9) (w 0x38a60ec2a90c01 0x307e1348267007a 0x1032610c6a5064d 0xde426c4c238b86)) (q (w 0x4cc3e44c2589ba 0x18e609986388f93 0x18f2003c133000d 0x4cc46e463d8266) (w 0x1926099864891bb 0x191231fc1330c7d 0x4cc34246458266 0x1a1e09986868d0b))) (q (q (w 0x190a340c1330d01 0x4cc33e46438266 0x6ee09981ba8cfb 0x29fa330c1330cc1) (w 0x4cc3454a7f8266 0x28fe0998a3e8d17 0x1e3a5cac1331729 0x4cc5d3478f8266)) (q (w 0x4ce0998bb6974f 0x2ede10883bb0b49 0x200a613c3bd0cc1 0x1c7a614c72b0852) (w 0x30a4615c4270882 0x1f9c21a871c9853 0x191433c8178985b 0x30c635386bc985f)))) (q (q (q (w 0x1982619c6450d09 0x30b261aca11043a 0x912616c5d71852 0x5243ca4c378292) (w 0x59c0d34c398ff6 0x1f8c1e2870a9877 0x193631c864c987b 0x30fe0a986450cdd)) (q (w 0x20aa60bc5cb182d 0x1bc2620c5cb0b9a 0x203c00c800f002a 0x15dc1e9859a9887) (w 0x311e3248362988b 0x12645d54c498732 0xb2c53f4c4b8952 0xd12626c2e105ca))) (q (q (w 0x145a627c3bd062e 0x2fb2628c26b0b5e 0x17a42564bed8716 0x922629c6110c2e) (w 0x17043074c558292 0x149409d893098af 0x91c0128c3e9263 0x2e9c3574c59848a)) (q (w 0x91262dc31b063a 0x2546044c5d829a 0x12e425a86aa98bf 0x318e1788c4698c3) (w 0x244c20080af0152 0x319618e831707ca 0x148a633c1670a55 0x13c2904c698a5a))))) (q (q (q (q (w 0x1a7c1934c6b8a46 0x2c3c3b44c6d8d56 0x31c60b888fa98df 0x174c2598c6f1001) (w 0x15842b2861d0c42 0x31ce0b8819498df 0x1412610c6491841 0x10525cfc507173e)) (q (w 0xbd440d4c7581b2 0x31e6168876898ef 0x198263dc243080d 0x10441364c7d859e) (w 0x76c27e4c7f937a 0xa843434c8183ae 0x30c1634c83852a 0x1a92642c25504b2))) (q (q (w 0x1982643c3250c92 0xbd447e4c898552 0x263e18d898e91fb 0x2672326c64d00b5) (w 0x18724cec32301c2 0x5c44c74b8d971a 0x177c23b85fc9917 0x323e0b88266991b)) (q (w 0x287e0b88a1f04cd 0x912648c5bb04a9 0x18544194c938282 0x325e0658256992b) (w 0x1fc264cc2a511dd 0x16b45fd4c9b8852 0xc6c4f64c9d9082 0x52c17c84fe93db)))) (q (q (q (w 0x328617a8404993f 0x13ea651c47d1581 0x91257dc4ff15f6 0x31e41704ca58462) (w 0x32a613282e0994f 0x2a42655ca450c89 0x32be17a8cad88ee 0x29fa658c6430dad)) (q (w 0x29fc1724cb38c8a 0x51410c8196996b 0x1ace35983c8996f 0x32e60a582fd09fd) (w 0x32ee0b983231379 0xf041798a4109bd 0x1a040b7863e85e7 0x177c22c85fc997b))) (q (q (w 0x178414e85fe997f 0x330e16486209983 0x3f2662c0410c91 0x19f433940fd8506) (w 0x29144b24cc782f2 0x332e1f2892c9993 0x31de2968c77068d 0x31ba03ec07d0245)) (q (w 0x18bc0e581c705b2 0x20dc394843b0fe2 0x30c5ed480f901e 0x33362d3851698df) (w 0x3022667c171180d 0x21543e04cd182de 0x1982669c4bb01be 0x12041e14cd5896a)))))) (q (q (q (q (q (w 0x203c66987688787 0x2f2e1648bca8ed3 0x1a0266bc0e10c7d 0x62447d4cd98596) (w 0x5dc4ce4cdb85be 0x7dc0ff851699bb 0x307c003865e99bf 0x148c18a8c76983f)) (q (w 0x5c441285d50a56 0x20042b1856102ce 0x255c3a44c778ed2 0x1ca406580c30fe2) (w 0x17544ed4749901e 0x15840b38171104a 0x11f434545638ac6 0x255c26c81d30426))) (q (q (w 0x1e7c407855505c6 0x158c5fb8c9b0aab 0x158e63c879f0e52 0x31e43cf8b3318ed) (w 0x1e7c5fb85548f3f 0x1f7c64d8c79194e 0x1da440087290ac6 0x11bc64a4555994e)) (q (w 0x1fc417a89cf1946 0x157c2b287df0852 0x1da4400880f0e52 0x1d2459f84331036) (w 0x329c14987691002 0x1ca43db855504de 0x15945c384d88aab 0xa9441982930abe)))) (q (q (q (w 0x15562aa880f194e 0x22222afc2f7080d 0x1ca6490856385ea 0x1d265a985b11215) (w 0x20042b08565140d 0xb642aa84b30ed2 0x71e0e581c7106e 0x72e164816711f5)) (q (w 0x6522aac0b30c7d 0x1586193803b0082 0x104c2b2c03f18bd 0x25923b4c3e5108e) (w 0x1a7c05a8561012a 0x1e7e1b186ab0cba 0x1ede00f814b032d 0x274a3efc0d70e21))) (q (q (w 0x2c4c20047f18c56 0x203e19184169003 0xd8c17f84591521 0xdc4b2481b8d32) (w 0x20960b98323032a 0x1002419c6351175 0x161a41bc2fb1482 0x22264db89bd0742)) (q (w 0x242e34c82ff1805 0x33224edc45d0b65 0x1af424643238646 0x174446f46a78d4e) (w 0xd742464a078b12 0x290623b8a7c86bb 0x13641cc84710d55 0xf9426e8413184a))))) (q (q (q (q (w 0x2a4653284de94fb 0x311a599c56b0bfd 0x5c44eb8c070ab2 0x300e0208192970f) (w 0x2da263bc6b90919 0x2da641088150c6a 0x198436b85e117a9 0x17fa5eac4770cfe)) (q (w 0x2f5463b4c798bc2 0xdfc2004c778cfe 0x326e2f285b2992b 0x5c46398c0d0325) (w 0x329e3228c210cde 0x332641e8b690e9d 0x33860c98c0d0329 0x338e01183411625))) (q (q (w 0x25c2672c37709bd 0x92a673c5570aba 0xe6426e4ce98546 0xa840a6824a99d7) (w 0x2cce1548b3299db 0x26da677cb0f0e21 0x1d6a678ca2f0312 0x2c3c3b04cf3888a)) (q (w 0xbd45878cf299eb 0xf942028cef19ea 0x33e6315887899ef 0x1c8c390846f0e5a) (w 0x1f7c5894cfb8e5e 0x36432447df807e 0xfc3ef831706c6 0x15cc2638baa8fbf)))) (q (q (q (w 0x150c2d283cb1672 0x1bd41ed812b0c5e 0x1c6c0cb8211043e 0x1f7c17b80230052) (w 0x33ec48984770e1e 0x11bc20988470e5e 0xf94201840506fa 0x33821e5c7230e42)) (q (w 0x2c4a1edc5b304c6 0x1f7e1be803f01b2 0x1abc337845d07b5 0x1924322836307b7) (w 0xc5c1a0831b01b2 0xfc1be83e50fbe 0x1ef467c87b08fbf 0x2e7267dc7af0f76))) (q (q (w 0x20544058cfd8a62 0x5c467988090fae 0xa40c98167161e 0x211c3ef82f70046) (w 0x1f7e1f28413062a 0x31da67fc1310321 0x31de23b86610532 0x2c4a680c29918f1)) (q (w 0x338c18d817111da 0xbdc18b8c469a07 0x100c3ef84049a0b 0xf2e67b83cb07ca) (w 0x3414324864507b5 0x340c67183e505ee 0xf6e1be803f01b2 0x96c0a082630325))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c2ff80c30526 0x18bc43c88311226 0x100c2378847106a 0x156c2d9822d0aae) (w 0x26c671855d07ca 0x20343da88190b66 0xf2c2ae855b0e4e 0x100c202837d19ee)) (q (w 0x211c1f28413007e 0xc840b686608797 0x33de6758c6c8fbf 0x341e34081450321) (w 0x29f2684c2810b65 0xfc06c8a7d8c7e 0xbf442383e50826 0x175c207844e9a17))) (q (q (w 0xd5a686c4d307f6 0x20ac03783dd0a62 0x343e41087e50e1a 0x18a443c88a30e85) (w 0x33f44144d118bce 0x343c688881f0fc6 0x65c0c9821f02ce 0x340c6718b130052)) (q (w 0xdf4177846f01b2 0x11fc23e803f062a 0x14c4432850499fb 0x1ec442187b309da) (w 0x31b40018d029087 0x33f43d4884311e2 0xbbc68583db1a1a 0xf94209803f06fa)))) (q (q (q (w 0xf6e23e8471108e 0x50450c8ce30325 0x8b404d825b04c6 0x1d1c2d980c30582) (w 0x156c39387b51062 0x11f423f83db0aba 0x104c1be803f0796 0xf944238403080a)) (q (w 0x28ec2b38a628797 0x122462343db8c2e 0x295a421c0af08f2 0x940cb4a57803e) (w 0x1acc1a54a63803e 0x18d41ed4c47862e 0x20543a78b690582 0x2da6540873087b7))) (q (q (w 0x156c2d943db87b6 0x14dc5ce4ce38aba 0x33cc40587d719fb 0x121c23b8ce3188e) (w 0xf6c388876f0eda 0x87c0b3826302e2 0x7c0128a630326 0xffc23780a50ed2)) (q (w 0xf942098315108e 0x20d462643db961e 0x342e05786450222 0xc5c4218a6d1031) (w 0xffc237887919e6 0x343601f80950c56 0x1a040a283210d5d 0x338c0c885b31086))))) (q (q (q (q (w 0xb3c13082650bca 0x4441f282dd0596 0x18fc324848b08f2 0xfc04a80af0c8a) (w 0x34344068c4c9a1f 0x4445878cef1a16 0xfc04a80af0c8a 0x1db442383e50826)) (q (w 0xf2c58783db0916 0x85610a86809a17 0x34360a182a10495 0x15ba689cb0f0ead) (w 0x52439c824b03b6 0x16242768b9a8e73 0xc5c17f4d158a5a 0x1ae435e867f0d2a))) (q (q (w 0x1b3a34ac37d091a 0x1af618b831b0d52 0x23c4348832109d5 0x17e42d986bd05fe) (w 0x326a190c37d0d2a 0x13ae18b86bd0d52 0x345e4fe82a51061 0x346624384770d55)) (q (w 0x1cea10ac21b0429 0x64a10dc7d70942 0x1a0410a81f10c9a 0xa746524d1b8c7e) (w 0x11bc6858cfa994b 0x178414f860299f7 0xd761ac835c853f 0x342e10c82a705c9)))) (q (q (q (w 0xdf468286cf13b5 0x7f420184050292 0xc6c1f2822f19c6 0x23ec0c5834a9a3b) (w 0x1b4424682cb06f2 0x52462d85b308ba 0xffc35f822f07ca 0x6440b486809a3f)) (q (w 0x5a40fc82009a43 0x178c0998a7f059e 0x10042d982f11a0a 0x161468e8d1f18b6) (w 0xf9467183170636 0x2d4c32486e50c8a 0x7e60a18149045e 0x100c202837d1625))) (q (q (w 0x347e0b88b9498b7 0x20061ac835d1001 0x348e22e82810da1 0x7f2692c60d0a15) (w 0x316a693c0b3028e 0x19141f28b8b1a3a 0x349c0fc4d299a4e 0x34820fcc0d901c2)) (q (w 0x914150829514fe 0x32541b14d2b845e 0x7e45208d190c0a 0x8bc6718d2b0486) (w 0x191431f864907ca 0x3640708d291a4e 0x62c47d41f9862e 0x192435f8800992b)))))) (q (q (q (q (q (w 0x338c0a18d1e9003 0x2c44008c21045e 0x2fdc68d4d2d87ca 0x34b40c8824503a6) (w 0x338c4008c2102e2 0x34b605883e5045e 0x338c69681491a55 0x18fc32283e5045e)) (q (w 0x338c1528c4c9a5b 0xdfc3024d2f845e 0x346460284011a63 0xf946974c058c7e) (w 0x34a40fc8d2d0c8a 0x7e607080d91a4e 0x1d92696c8790ed9 0x34964cf8d2509da))) (q (q (w 0x98c2008ce31085 0x34ce0cb81910682 0xbd44908a6d1085 0x34de68784009a6b) (w 0x2c4c1ad80ff0225 0x37c1f28d0f0802 0x38406c863f0cc6 0x118c08682dc81ff)) (q (w 0x43668f85ab04c2 0x1b94610858713ad 0xa142d944638c92 0x28b4231466384ce) (w 0x99416f44639842 0x210c200834119c2 0x34cc09881d7036a 0x34120dac6450cde)))) (q (q (q (w 0x338c2d98a7f0bc6 0xd041788ce104c6 0x6d43378cfb0802 0xc5c322831b0d9e) (w 0x104c0fc83cb0ed2 0xf9442380d901c2 0xe040eb80fe836b 0x2c4c0c88ce30d02)) (q (w 0x99413082cf0596 0xf9468782e30802 0x104c07080d90c7e 0x3fe423876907ca) (w 0x329c20083591625 0x36410f864d19f6 0xf2c0da80ff01c2 0x211c1f2841303f2))) (q (q (w 0x99c141811281ff 0x193410a823517ee 0xe046108ca702e2 0x18fc1ff8b1306b2) (w 0x29042ef8a8e8227 0x33fa0dac48b07ca 0x158460281710566 0x3194589811306b2)) (q (w 0x122c20089ff036a 0x7e41e5876901fe 0x192435283e50826 0x38406c86450cde) (w 0xc5c69a40ff908e 0x514086411387ca 0x275c5c381910ab2 0x1da40898c2102e2))))) (q (q (q (q (w 0xf2c1ff80d901c2 0x211c1f2841303f2 0x341a086c0ff05f6 0xb8c13282cf0596) (w 0x3fc31f810d06be 0x34dc42380d901c2 0x104c0fc83cb0ed2 0x297a086c84707ca)) (q (w 0xd7c3228a7f0596 0x1da407f811308c6 0xf9420981f90796 0x43442380d901c2) (w 0x37c1ed875681ff 0x3fc0138401015e 0x211c20981f90796 0x2df441840ff87ca))) (q (q (w 0x2e94086c8351032 0xcfc26e4113974e 0x75c089840483af 0xc5c01f83e508de) (w 0x75e5eb84008227 0x91a089c3e50226 0x341411984eb1a12 0x10140fcc3e50d7a)) (q (w 0x11c423d8ba5174e 0x104a10ac31707ca 0x44e1f288470226 0x104c089847d03ad) (w 0x364694411387ca 0xf942098847007e 0x2cc53e41d787fe 0x104c01f809504c3)))) (q (q (q (w 0xe06423828387ca 0x11bc423810d0505 0x4361f281d7080a 0x2cc589837709ad) (w 0x4342018401012a 0x211c1f28413007e 0x242a086c0ff0226 0x2cc5d3839906ee)) (q (w 0x100c20089ff09ae 0xfc089810d08fa 0x3fc1f288470826 0x16cc1408c4c821b) (w 0xc5c27586bd0d52 0x5c46718cf719c6 0x940c9841304c6 0x211c3b48001003e))) (q (q (w 0x11f423d847107ca 0x4341e580ff08fe 0x104c0138564821b 0x44e1f288470802) (w 0x43607f810d09b1 0x8cc32486dd0e71 0x92423d847d05fa 0xe040a48403080a)) (q (w 0x28642098847007e 0x4341f280ff0292 0x283c6758a0a83af 0x11ec23f87690f6e) (w 0xf2c08680ff08e2 0xa061f2841303ae 0xa0614084d901fd 0x135c17e81b51891))))))) (q (q (q (q (q (q (w 0x28a44ff84010226 0x104c01f828108fa 0x3fc1f28847012a 0x3fe0eb83cb021a) (w 0x1d8a086c31d03f1 0x147c4e141b596fa 0x75e2b8889b0526 0x7e6178831d1a09)) (q (w 0x64a140c03b1805 0xa0420b803d006e 0x105c06c86388503 0xdf424686950d72) (w 0x27606c809c8507 0x16cc1d1851b0d9d 0x1b3468e836302d2 0x191462d86490266))) (q (q (w 0xa6c087809d000e 0x117c5de8ce31a4e 0x10141be822f048e 0x7f40a183e50806) (w 0xe0606c84168267 0x3184478863f021a 0xdf409982830972 0x349c201840508be)) (q (w 0xf941178bbd19c6 0xb2c64a8348821b 0x1b441cf839b1002 0x16cc23086cb0986) (w 0x34ac0a18d1f0d5e 0x2e9c0588ce30f82 0x434055863f0c8a 0x349c1f2822f177a)))) (q (q (q (w 0x16cc14286d08267 0x8bc47d851b0d5e 0x4ce09980fe8507 0xa0c132818905bd) (w 0x347c1938585082e 0x191469581430486 0xbc425a86e50d4a 0x2e9c25c8ba50802)) (q (w 0x2ac31f8ce318c2 0x8bc5de8d27021a 0x43607f813307ca 0x2ac322863f1a55) (w 0x2ef4086814903fa 0xf941178d2719c6 0x14c53f8aa4821b 0x4ce47886a90cc2))) (q (q (w 0x65436b82130c85 0x105c01b803d0ada 0x130a099c133073e 0x1a0c32486c101ae) (w 0x62c1a440d786c6 0x1a6435782ff0a36 0xf2e1bf856c850b 0x11842d943db8c0a)) (q (w 0x13b42c48c6888c7 0xdfc099448d8ba2 0xf945018a410c0a 0xc7402983468267) (w 0x121c1098bd48a3f 0x1924142456585ca 0x35c06c839b0746 0x17e419085b3082e))))) (q (q (q (q (w 0x117c123847d090e 0x3ac201840503fa 0x8bc5de8ce31a4e 0x5c428d40d787ca) (w 0x2ac3228d2e81d7 0xf941178bbd01ae 0x35e08680ff1a4e 0x5a447381f311f5)) (q (w 0xa7415786450d0a 0x5240fe82450156 0x349c6718bbd01ae 0x35e1f2810d045e) (w 0x2052086cbf50e41 0x19ba142c6290c6a 0xd2467082ff0d2e 0xe6c20b8037007a))) (q (q (w 0x105a190c001073e 0xc740298ce1007a 0xc8435488f10cde 0x2df43b743218002) (w 0x16f428245858ec6 0x193605488428bc7 0x5c411b8d0518d9 0x13040aa87c1082e)) (q (w 0x20d234ac3e501be 0x1a5e4118819091a 0x59c0b781710d2a 0x10141be845f02aa) (w 0x141234cc3e50806 0x13b42b886a58a5a 0x6d435cc8211056 0x1af61cf83a301d6)))) (q (q (q (w 0x296440c8cf91019 0x2772366c6bd17fe 0xbbc366473981b2 0xa401181928d9b) (w 0x1b323b4cc070c92 0x10141be846f08be 0x1db434c83e50806 0x12343d946cd8d32)) (q (w 0x3082400c7b10f7a 0x3322473c02703f2 0x1004237864d1a22 0x5c4400869711ce) (w 0x55439c816702de 0xf9406f841705a2 0x1a5e25f84c10d9a 0x59c0b8848d1051))) (q (q (w 0x207c41e815511cf 0xec67046978d2e 0x105a4eec16f1217 0x18f4070816f1216) (w 0x1a5c3ab46698cd2 0xc9a485c0ff01ae 0x27743b4869b02e2 0x206c17f86710d22)) (q (w 0x349234dc35b06c2 0x29fc0cb87630282 0x191435785b3046a 0x179c01382ef0c92) (w 0x2a4398481b8c56 0x18ac45d81b51036 0xf944d0831d0bce 0x268435c87610682)))))) (q (q (q (q (q (w 0xbbc1f284110d36 0x1a6e2308361004e 0x160c2d788d50c41 0x1ae60b880eb0a32) (w 0x1d8c28585b70f9d 0x50412d82b90c1a 0x8d41318a7f0322 0x1abc0da85b3045a)) (q (w 0xbbc052862b0d72 0x9c04a86450c92 0x235631486b89037 0x15f453f88db0a15) (w 0x12b4276823504c6 0x1abc0da880b0b66 0xfec40d880911aa 0x192417780ff0966))) (q (q (w 0x35c60c810b0c8a 0xf9420b80e1012a 0x118434d876f004e 0x35c07f836108ae) (w 0x29641788326836b 0x301c20b8ce302e2 0x1a8400280d9012e 0x130c36086c50cd2)) (q (w 0x35c07f83e5036a 0x3c53a41b5804e 0x71c24e8491002a 0xe5c35e876106c3) (w 0x1a5c36682ef036a 0x6d648580ff01ae 0x6d4200846f0b09 0x3fc06b869707ca)))) (q (q (q (w 0x3fc06b86970eda 0x17442c48be6836b 0x1a5e27686a48b0b 0x1a6e3d887b310ca) (w 0x1fa0e6c1c70399 0x71c492407f838e 0xb0e0e382c28d43 0x2452352c1c71275)) (q (w 0x71c47246bd838e 0x3e0e3800e8d9b 0x6200ac1c70029 0x71c3e34019838e) (w 0x206e0e38a9e8f8f 0x2aa2432c1c71545 0x71c56948d5838e 0x23960e38bb091b7))) (q (q (w 0x6d20e3c1c71261 0x8d4331490b8be6 0x156468180ea8cc7 0x301c52b80b4922b) (w 0x19246728362924b 0x33941904931804e 0x12e406b83e51262 0xffc48580ff096a)) (q (w 0x1ac436985b29277 0xc9c17884ea8d63 0x105c16586b10d3a 0x1406c80970e72) (w 0x12e42f983e51276 0x1ac607f890b096a 0x20d441185d1142d 0xb8c12f85b28da7))))) (q (q (q (q (w 0x97e5a28a7f0bca 0x19743678c4d124a 0x11fc23d8ba50d52 0x35c1f286b10802) (w 0x242c36984b50972 0x1ac607f84b30be6 0x1b3c626825f0ed1 0x11ec5d286a90642)) (q (w 0x1b4c3588403080a 0x17cc25980d707ca 0x242c07f84b50972 0xddc1a18b1284bf) (w 0x199c20084df19c2 0x295c604863908fe 0x1da448a83628d63 0x1ac4201840508f6))) (q (q (w 0x97c0b88c07133a 0xf9448584b9096a 0x20c212fc0d701fe 0x19b409846b193fe) (w 0x764098490b8cb2 0xc9e1938416922b 0x280249dc48d0e49 0x19b4606499d8bc2)) (q (w 0x302432c8281104a 0x19b606b83e5016a 0xc840fc8d0318d9 0x209606b80ff07ca) (w 0x4ca4eec00f0de5 0x2a415589311662 0x1ac407f84b50972 0x2ddc013825f08fa)))) (q (q (q (w 0x333c336413387ca 0x9b40b789308cdb 0x24543024a018e72 0x29fc1a082a9032e) (w 0x1aa447886610cd6 0x280c25a84b918c2 0x105c50082cf19ca 0x1ac401381331832)) (q (w 0x12e425a847d16ee 0x97c06b80ff07ca 0xa0448580b48267 0x864172490b800a) (w 0x1b3a2b2c565142f 0x4c42d981910a26 0xa6415485f914fe 0x3464354866b0aca))) (q (q (w 0x317c04b8417073e 0x116406b83e51812 0x6422b2c48701fe 0x29fc48a82e304ca) (w 0x18e432284170cce 0x16ac2618bbd073e 0x290430086050d82 0x122c50282ab0cd2)) (q (w 0xf9405480af1222 0x19a609980d701fe 0x1b1409b84630985 0x301c0b481bb0d02) (w 0xe7c4858c09012e 0x2962231cc19082e 0xaa4520860506fe 0x19b4501813308c6)))))))) (q (q (q (q (q (q (q (w 0x9c60c8417073e 0xf9433480d70802 0x1ce4668446381fe 0x9c23182d102aa) (w 0x19a406b83e50802 0x5541cf8a5888c7 0x159460c816f082e 0x19a409980d707ca)) (q (w 0x118c24380ff08b2 0x1a0409b85b28acb 0x99417082990bf2 0xe7c20b813784c6) (w 0x84c10c817118ee 0x121c2b28a6314ae 0x3fc1f2866908c6 0x2ce403e44638266))) (q (q (w 0x57c0b08129093e 0xa4c12d862f0e8e 0x27f4116846f0916 0x2064406883513fe) (w 0x118c39387b519c6 0x3fc25980d707ca 0x1f609980a504be 0x1a12099c18d05c9)) (q (w 0xb8c1548463859e 0x1b3c4ce8a7f189a 0x3ac06b83210c8a 0xe7c20b80d90746) (w 0x2f4c22f840514b2 0x1f420184870d32 0x4da24fc3e501fe 0x65c0c982130432)))) (q (q (q (w 0x3ac24f80290046 0x29641cf83a3082e 0x121c5e9845f080a 0x1f434c83e50806) (w 0x1f434c876701fe 0xc84498407d81fe 0x100c20083770152 0x35c1f2847f09be)) (q (w 0x3fc25a84b91062 0x4de12f807d036a 0x23c4412809709d5 0x306450082cb082e) (w 0x10044188137004e 0x12d425c83e50806 0x35c12f81b501fe 0x16245cd449f80fa))) (q (q (w 0xbc43f185310acb 0x20a418a84ed093e 0x9c60c866d082e 0x35c1f284030802) (w 0x1f412f883d103e 0x239c40f449f826e 0xc843b445f9907a 0x19742fc8925080a)) (q (w 0x4dc24f847b174a 0x20c40da84b9096a 0x3fc1f2825f00fa 0xdc20b407d81ae) (w 0x1f7c4714137832a 0x105c1cf8c6d0cc2 0x13e42b5828118be 0x290430086050bc2))))) (q (q (q (q (w 0x248451480d701fe 0x1f41f2840105fa 0x16cc04b8c08836b 0x32fc27c84f30502) (w 0x2cd402d425f88c2 0x5b44db819503fe 0x2d43cf8687000a 0x194432b8a7f0552)) (q (w 0x248450182fd036a 0x2f4c63083630d52 0x12e425a847d16ee 0x28a406b80ff07ca) (w 0x16c0ca416d80fa 0x29643288a7f14d6 0x1f7c35586a90cc2 0x25420b839f18da))) (q (q (w 0x5ac09b405b800a 0x19fc3218a7f073e 0x2d460486530cb6 0xaa412f805b026f) (w 0x100450181b505fa 0x3fc1f2885d1242 0x5b403e8a2901ae 0x1cbc317810c80b7)) (q (w 0x15846808a7e821b 0x32ec140841709f2 0x296434f863f01ba 0x296206ec6ab0d52) (w 0x293c0b5c66105aa 0x5c41cf8c6d05ea 0x301c39c841702d2 0x28a41f2800501b2)))) (q (q (q (w 0x3fc22c847d00fa 0x5ac3df8a5882db 0x6d603e8a2901fe 0x348212fc1690321) (w 0x15ac4ce83219a36 0xc8224fc63f09e6 0xacc30143218c7e 0xa7c27e83210b4e)) (q (w 0xaac5348281093e 0x100402d80a9015e 0x1f41f284031242 0x13e4140849e80b7) (w 0xa641548320853f 0xa0427e85a70bfe 0x5a416782008567 0x1a0453f83a50746))) (q (q (w 0x80631f86451a32 0x38420b839f01b9 0x51427b899d0402 0xbf417a829f0566) (w 0x11f403e8a2907ca 0x16c0b680ff08b2 0xe7c654841681bb 0x1edc52b8213036a)) (q (w 0x13fc14085af1812 0x3fc22c847d01ae 0x374202816d0916 0x17ec03e856b07ca) (w 0x8d409b41b580b6 0x15ac0da802509ea 0x3fc22c8a2901ae 0x101402d816d0916)))))) (q (q (q (q (q (w 0x6d603e83e501ba 0x283c14c82a9026d 0x37420281b50bea 0x16c22c848b02da) (w 0x28a406b80ff07ca 0x1114406405b80fa 0x27fc17a847d0fba 0x1f402d872714da)) (q (w 0x3645c3832680b7 0x7cc34240dd800a 0x8d413681450ac2 0x5bc1408cbb082e) (w 0x37431f80e1177a 0x12d463086a90d3e 0x193420240dd8972 0x20dc65c8b86826f))) (q (q (w 0xf942748a9b1976 0xbec06e416d80fa 0xf94490840105fa 0x3720dac07d01fe) (w 0x3fc1f282fd05ea 0x8060da847b00fa 0xa7e3db8a13141d 0xb2c28081db0569)) (q (w 0x2d41a587390316 0x1014492829f01ba 0x1a3436d8c4d0402 0x11ec5d286a90cba) (w 0x12d40da847f09aa 0x35c07f83e50972 0x55206ec05b00fa 0x5b452c8c6d02de)))) (q (q (q (w 0x100417d892101ba 0x3fc1cf807d07ca 0x80625f876c836b 0x25f402d80ff036a) (w 0x1b1214fc05b07ca 0x130c16782cb0376 0x16bc60c87c104d2 0x20dc0a58145080a)) (q (w 0xf943538a3905f6 0x37402d807d01ae 0x1db20ddc0ff08b2 0x32e431f42b38982) (w 0x1f0439c816f0b5e 0x1db435582d102aa 0x116415981bb0912 0x16c03e80ff053e))) (q (q (w 0xc8625f8710853f 0x6d4193c8bf082d 0x1d821d2c0dd07ca 0x37407f83a5097e) (w 0x6400a86ec874b 0x330c63f449f801e 0x17e64eb81710b06 0x16143b246038966)) (q (w 0x1dbc259862b0c06 0xe9403e829f01fe 0x12fc0da8416874b 0x3fc1f283a501be) (w 0x210c34a8404836b 0x6ec39c816f0912 0xf9426082d102aa 0x6ee07f81b508b2))))) (q (q (q (q (w 0xae43b285d10f9d 0x1dbc1d2c62b1122 0x5b40dd80dd0ec2 0xa7c0da846f08b2) (w 0x6ec3ab80ff0966 0x275c36940d781ae 0x156403e80ff0966 0x16e02d80d71062)) (q (w 0x16f430d407d8e2a 0x3761178bbc81af 0x3fe1cf839b0689 0x27720b6c0dd174d) (w 0x9620dac019002a 0x130a0ddc13d0272 0x1ab214fc35906b6 0x1f3a2c2c00f0032))) (q (q (w 0x95c301c5bb0472 0x5b61f2816c8ca3 0x38451046698e2e 0xb3c39c82e30c7e) (w 0x1a5659886848cdb 0x12e41bb866906c5 0x100442e84df096a 0x2684478466987ca)) (q (w 0x1a5650186948d33 0x7cc17046d38cda 0x1a5634a874785ca 0x19223b4c05b0ea9) (w 0x1b4c3b6479f8152 0x21741f28401004e 0x12e425d8c610d52 0x152458847b7896a)))) (q (q (q (w 0x1efe40f87e302ba 0xf942008ce50f6d 0x1f7e2d582448f6f 0x1ce405a89110e59) (w 0x29641b1865d05a2 0x210e2608710904b 0x8fc2008027104a 0xc8442e83e50f6e)) (q (w 0x197439c80b4904b 0x29641b182d11222 0x1a5632286948cbb 0x25460c80e10556) (w 0x9c11f839f082e 0x238e42e83e50802 0x10432182cf04d9 0x239e05a8c090ca6))) (q (q (w 0x13cc28986870d5d 0x1ce460385b3059e 0x306420b88e7012e 0x32fc5208c1d0556) (w 0x238c32ec65d08c2 0x9c11f87b71406 0x1abe42e83e50802 0x55439c8cc5082d)) (q (w 0x29641b182d101be 0x1abc159820111c7 0xf9420080270f6e 0x1b1c369420190ba) (w 0x16ac3e084c30d86 0xd6c1ac80271996 0x1efc159c3e50802 0xbc417d82ef014a))))))) (q (q (q (q (q (q (w 0x1e8a1acc3e50802 0x16c10083590566 0x1d52100c85d0f6e 0x9bc32e805b0982) (w 0x9c11f87b7104a 0x80442e83e50802 0x21743db82b31406 0xd6e2998b6486b3)) (q (w 0xd643d1826f0e59 0x3162100c05b0402 0xa945dd824509f2 0x2ac06e822f0756) (w 0xd661f284010806 0xd6432e84c10ead 0x100401387b700b6 0x80450183e50806))) (q (q (w 0xf9420187b70566 0x31640e882de8567 0x5d4367465d848a 0xa842f286810b66) (w 0xa0c132865d052a 0x105c22289c509e2 0xf94471839f0746 0x191431f881300b6)) (q (w 0x1b2c11787c1053e 0x144e28981788507 0x1044134826b059e 0x1abe0e882e48823) (w 0x8bc12286c398b2 0xa5415086848da7 0x1b3c57486d30f7f 0x16cc22289c509e2)))) (q (q (q (w 0x1cb4322828308c2 0x2ac0b680dd045e 0x16c15987bb1026 0x100c20080270f6e) (w 0x1cd2100c3e50402 0x1f7c30042838556 0x1b3e052885c8567 0x175c20784d3089d)) (q (w 0x210c19088e2889f 0x100417d844f004e 0xc861f2840307f6 0x113e2a285710a19) (w 0x1c8c0ae840105de 0xc8403e820107ca 0x10441658c9a80fb 0x1404b8739082e))) (q (q (w 0x1f22190c0b51832 0x198464082e503a2 0x24c45de85af046a 0x16c19080a90cda) (w 0x9c11f82010be6 0x12d425c86a910ba 0xbec63086750cae 0x105a208c3e50802)) (q (w 0x384478831d863a 0x2a426f893106ee 0x339427588f08cdb 0x17cc04b87390596) (w 0x9c11f8c19082e 0x25e1f2885d0802 0x25c0fc8ce511e1 0x9c11f8c19082e))))) (q (q (q (q (w 0x19b442e83e50802 0x217420080270822 0x8041f284b9096a 0x130425f88e2812f) (w 0x3c00c87588823 0xd841d244eb802a 0x1dbc1cb84b30ec2 0xe7c1d184c110d2)) (q (w 0x238c25f888c86c3 0x25c10083e506c2 0x1f417a82fb05fa 0x9621b0c3e50802) (w 0x19b60ae83a58c06 0xa4c369c83f0ea9 0x179c315899f0f6f 0x16c3d287970f32))) (q (q (w 0x269c305850a904b 0x9bc0ae8b3f0cda 0xa4c41f87628c17 0x182c404862b0ca2) (w 0x1f043b7484384de 0x57412c822d111b 0x209413788431042 0x100417780a50966)) (q (w 0xf9404b83610806 0x1c5a03ec07d0402 0x230a04bc70f0162 0x25c25088910526) (w 0x100c39786690e42 0xd8610083e500fa 0x195c33a816d0641 0xf9463086a906c6)))) (q (q (q (w 0x1d8a334c4b50972 0x16c085866905f6 0x100c20080270be6 0x19d610084bb07ca) (w 0x105c3d983151095 0x1c407083230776 0x1e34495893109be 0xd8c334816d0152)) (q (w 0x8042f9805b05f6 0x100c200802705de 0x12e41b083e500fa 0x1d243a14323896a) (w 0x1f433a83230f62 0x19a667286688647 0x9c2f9805b0216 0x8041f284030802))) (q (q (w 0x1a6c07086988ceb 0x2a426f893106ee 0xbbc2f983e50e6e 0x1d243344699804e) (w 0xc8c27886750d32 0x17cc02d84b9096a 0x100c20080270402 0x24aa191c3e500fa)) (q (w 0x202a334c7af088a 0x21a433ac445140e 0x18a4259839f0746 0x16cc27486748d33) (w 0x18a434c8a5908c2 0x5e233ac7c10966 0x198c1cf83a310d2 0x11842f28a59036e)))))) (q (q (q (q (q (w 0x21fa230c6790b66 0xa4c31486750436 0x248423084f7048a 0x42c10085f300b6) (w 0x19140b686cb053e 0x2ac200802701ba 0x8bc3e083e50806 0x1f043b183610646)) (q (w 0x1f42008669045e 0x86e191836107ca 0x1ec417d84110ead 0x1f04398429f87ca) (w 0x86c14f822f0162 0x1f42018401004e 0x1ea210dc32307ca 0x1d5c20882f1088a))) (q (q (w 0xf942018401004e 0x1f419187af06c2 0xc76070831c853f 0x324a191c8ad0e61) (w 0x18a44cf844f0526 0xa7c11787c10ed2 0xbbc10085e70436 0x2232100c3e50802)) (q (w 0x1f43de821b845e 0x49c37c407d8402 0x343ac42018e62 0x12ec5b4429f802e) (w 0x11f425d846f0eda 0x19821b0c07d08fe 0xb8410b821d0532 0x4ac37a82d105c6)))) (q (q (q (w 0x103c1fd8721021a 0x130423784b30bae 0x1c3c03e8459090e 0x1cb2086c72d0e22) (w 0x43603e810d0916 0x179c3148b790c25 0x224210ec07d08de 0x874388444f96f2)) (q (w 0x1f8a086c361021a 0xd2c5b48813088a 0x19dc2028321003e 0x1b0436286c70caa) (w 0x130c243837906fa 0x11bc02d83e514b2 0x4341b0807d08b2 0xc865ed8796843b))) (q (q (w 0x3e40288c0b0eb5 0xc843b4826f088a 0x175c20783fb0186 0x2594069832300b6) (w 0x1446054321873e 0x874190873088c3 0x1d8a10ec10d06c2 0x17443b288691a5a)) (q (w 0x18ac44882b90f9e 0xe7c1d187610eda 0x874245848914b2 0x1f422c846f0966) (w 0xaa4342421d86c2 0x121c3e882e114d6 0x8ac2a781ae8643 0xc84382806d0896))))) (q (q (q (q (w 0x5543e08167046a 0x1d04540881305a2 0x11bc2eb840f07f6 0x179602d879704de) (w 0x1c40ae85490359 0x7e417e87d71012 0x105c0b380af080a 0xb440aa84110e72)) (q (w 0x9bc06f85e50912 0x116402d83e50f2e 0x874086836100fa 0x195614c82e08bcb) (w 0x4b437b82d10642 0xd6a334c48b0252 0x7c623435b82ba 0x121c22c82f71166))) (q (q (w 0x1bfa33ac96500fa 0x8d419086751672 0x111416887c10822 0x19a41b080df07ca) (w 0x1794259846f090e 0x19a603e810d043a 0x11bc02d844f0f45 0xa9c41f444f80fa)) (q (w 0x7e463681750cc2 0x10411a80af080a 0x1f0439c8411082e 0x104624482d102aa) (w 0xc343f1860b0fb1 0x20dc00e84450696 0x16bc60480a5003e 0x1ce420284170082)))) (q (w 0xdf416881550f82 0xfec353837506f2 0x113c20880df07ca 0x13042f2866901be) (w 0x12cc1f2810d043a 0x4361b0807d08b2 0x21d8e2e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(8,14362542231),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,846777897163571333),(38,122608969900183),(45,66526292647977),(51,62871559003799854209179781),(62,4464589499631189811285),(63,4422080338314117699579800034803847),(64,7674638256168252801039),(70,7674552683927042113669),(75,810733705034899477),(78,3210102791484442050579),(98,689132662241525788),(107,9445881518900173889758),(110,47834259169287),(117,60480052314153),(118,9076870068535266418886),(119,14362534021),(126,10404369016175280226331),(127,52232104517700),(134,631404128393471001799563059252),(137,28413151353713248478396437),(144,37887460549781589250162963966414004372),(152,10773348927599370608644),(153,32988100616201),(154,9224493560170953719986),(155,262471398990122488992511533062),(168,10773132750418941878276),(169,10773348923201055662084),(170,5838782495),(177,810742502202318980),(178,1026915284316102788),(181,2150173131189928839054456491720748),(182,1842020082055028757),(188,10847144907794660253702),(193,9408879931166014644392),(194,126455515504774),(208,9445872501803636400285),(209,477438192128532521),(218,981897982156111924),(221,101167217795220),(227,71939646596761015184359593),(229,12819161141),(230,102266259734690),(235,77380587539282838314983444),(240,1153052362061512877),(244,77380661434359820010135652),(252,262470492369558262365773406226),(254,3557064724),(256,725163654659670032),(266,168797668292210776856673609252820346118150),(269,17046364213),(270,631395363681278795738046439476),(303,26391433519140),(304,2150175606767665305959456928055302),(320,391858250309730311),(321,756690507694317608),(322,17249050720),(328,9445881518899099820187),(335,10939842590),(345,563000534983155748),(351,1153060607593193645),(353,1139514621251829917),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(377,454917444944371785),(390,954875284611965060),(391,1026932878649892996),(392,1026937276696404133),(393,1026937276964839556),(398,47834259333127),(400,20771337604794015790831524967203725329),(401,725163659088871452),(403,1008859098928267334),(406,8781695141207319584934),(411,963883583378350214),(412,1035941177416278150),(413,1035945575462789254),(423,9445804950007443939504),(428,4612100397427566485544),(429,1040457421158785193),(430,12839492374438441771036),(433,1837526928123871308),(435,923326993851793540),(437,932334193106534532),(439,9408974512256620175567),(440,986377388634980484),(441,119860593524899),(448,47834259308563),(452,1153052362061488304),(462,56631426162767),(466,633902378470167534939766292628),(468,77380661366800326631866544),(469,68726725247029),(472,77078245480477032680317118),(481,68725986926609),(485,1639370194458026028),(493,110016861721360227189096492),(516,8560320698775009263765),(517,66801010733996155004666020),(527,1135030266232471708),(559,52232909922324),(560,617040983410466889),(561,1819512527802286124),(566,9408852908469007302810),(582,140203236565158),(591,1035947774888738918),(599,53332622778385),(600,6936791021115223023769),(610,32040039506532928642973726),(621,122609573044316),(629,119860593524766),(631,15436906723),(634,37782953708079925550268453),(649,88859700516782703827542022),(654,9408961004756541432034),(655,391853304319385607),(658,1071984270166769830),(660,140204444524728),(682,14647097629632178044934),(687,414377899861377029),(688,98531217785703672605704233),(689,454910297179234340),(690,1148545463832297670),(694,1639370194458083372),(695,1639378441399271468),(698,1044961022799421613),(703,9335097462319832473764),(704,1135037413527748780),(706,8043708269822064246824),(707,201218077605934),(732,1153061708313116883),(748,9187550532977523703905),(753,1130533264413204676),(762,563009333827764284),(763,4612240016713468903485),(764,633902377325933428378612457513),(769,9445881522747390468275),(784,1153061708313116862),(785,126450683011095),(796,213856219611140),(797,436895898602283028),(798,216055242866692),(799,218254266122244),(800,454914145604149268),(801,1751958533056086060),(802,222652312633348),(803,3318039),(804,224851335888900),(805,7748447747163028619411),(806,32039965697034234332618758),(808,633902378470167537138991014036),(810,8389115963),(811,3252501),(813,3318037),(814,247606748421128088847904817158),(816,32039854985043497118449708),(817,53881573171238),(818,3350811),(821,3252517),(822,5192928284427870871782033651474580),(824,3350821),(826,170161290184078609774083163911230452793349),(829,3350823),(830,1769972931565568044),(831,1751958535203831884),(832,1783483730447679532),(833,1769972933713313868),(834,1819512527466643500),(835,1842030525603495980),(837,307041168527758110209454997532),(838,3350845),(839,80273342496875),(841,3252549),(842,37782842987064940409438212),(843,129757876101316),(847,3252551),(848,77380550686333686760472748),(849,3318087),(850,851279847053607069),(851,307041169819187842248950251548),(852,1824016129241759820),(853,1783483732595425356),(854,756685010740740136),(855,4026900517),(856,16912310364),(857,32040076400018327283007504),(859,3318097),(860,9445881505696973373481),(862,77380550686333686760734924),(865,247606143699950348204742164486),(868,1026900988382969956),(870,1139514621721690274),(871,81919790997589),(872,1837536825943212090),(873,11274780712),(874,900800198816596040),(880,954843394345042004),(883,1134987379439861884),(884,139647775719556),(885,963850593599782998),(886,1035908187637710950),(887,83572682702980),(888,1008886589873487968),(889,810728206269186100),(908,54429382639636),(916,454914145604149284),(924,5838979091),(931,491567),(936,14026547294),(940,80273342496798),(948,756671263690891294),(954,5838905375),(955,486444289657053225),(962,454900949786730537),(967,262461424171356899302904479748),(975,15089819474207067652100),(979,1117012568181407864),(987,12684951592),(991,1819512527668027438),(992,5838880799),(993,41875387953297746459218692323755131028),(994,9445804950009323200717),(995,1148541615004549255),(996,250093509938992619872183500836),(997,8486403092793753395252),(998,1116972980930379896),(999,9445881522749001416890),(1007,67623992074276),(1016,9408979023552627589310),(1024,810739199237718068),(1031,463918595878076423),(1037,5192923330552204266951964253192354),(1047,1144039663100141637),(1049,1139548159779184797),(1055,491551),(1056,463922444504809545),(1058,6936804533563372576901),(1059,51682885672982),(1060,563009333223923780),(1062,56629546762262),(1063,463922444504735766),(1064,77380661420844622678540462),(1065,8254898198),(1066,51682885394454),(1067,4161183766),(1068,47832916992031),(1069,1153061709319864540),(1070,50583374045204),(1071,47834259308575),(1072,47834460635167),(1073,1148557009912430812),(1074,77380587633839737786450082),(1075,626472924070994128540024766648),(1076,60480052568134),(1077,1121512865716142152),(1078,84120693276744),(1079,8053751880),(1080,84120693375048),(1081,1117016412914647112),(1082,8053850184),(1083,51682885673030),(1084,1153061709319807196),(1085,9445723850024610988072),(1086,4026867729),(1087,1153061709319733436),(1088,833250051756556328),(1089,84119082664008),(1090,123705326469192),(1091,84119082680392),(1092,1648374095244804134),(1093,1139538264443338948),(1095,1153061709319864508),(1096,1148557008301686972),(1097,1153060606586618013),(1098,1112492474403037332),(1099,810732053619867700),(1100,16712130646),(1101,1153060608197492924),(1102,846777897163399315),(1103,959370087072440467),(1104,13422362687),(1105,9445872513898734067869),(1106,7896039713597162946600),(1107,110511187230806),(1108,84120693293128),(1109,1148557009912398008),(1110,725165861937872926),(1111,1044936279962443912),(1112,1153060607593250925),(1114,9335052421375286984858),(1115,1153060609606516829),(1116,46733808001044),(1117,9445872513899069612189),(1118,4026966036),(1119,123151745474583),(1120,1450044),(1121,1245244),(1122,1121512867863625780),(1123,8389042196),(1124,68725987065941),(1125,15033172031),(1126,14227767359),(1127,9076816018191502762162),(1128,68725651243059),(1129,45633759518740),(1130,8412697195593711812805),(1131,1245247),(1132,4095654615407280095278),(1133,64382089111547529435299997),(1134,32039670540121858879045636),(1135,9445881522749001547998),(1136,10201260055),(1137,2150173131189928879590152679817220),(1138,77380587633858430155210914),(1140,959382182504931349),(1141,109406776270916),(1142,310770916827136005),(1143,4026966052),(1144,262473514794756239832910438404),(1145,67627213692964),(1146,626467786025566783427505848452),(1147,828761849185075261),(1148,60480052248614),(1149,4161183782),(1150,3800484189480675614761),(1151,486444291267928132),(1152,130300517498972),(1153,95668787273862),(1154,109413085282471),(1155,9335160511064878760114),(1156,414377900465627165),(1158,123151745196070),(1159,122603935899733),(1160,8388861981),(1161,562997787881611284),(1163,101716705206406),(1164,1148555905367113890),(1165,8389042224),(1166,562996688168656916),(1167,139654688596052),(1168,454914145604223049),(1169,14026547292),(1171,70126147164337935236169813),(1172,9076816018191838306482),(1173,8412616116498780954676),(1174,563017029335531597),(1175,1450046),(1177,53332488560657),(1178,9408965512754617892927),(1179,68726725247027),(1180,544758000333941088814342766726),(1181,1148543810202173542),(1182,1143993476699529289),(1183,68725651431484),(1184,563000536661000252),(1185,17249017980),(1186,12819218605),(1187,436895897662758932),(1188,1139538264443338916),(1189,382843355278901268),(1190,828761849185280148),(1191,1139547611433074872),(1192,436895898602676292),(1193,76168082578372321199407124),(1194,16912449599),(1195,53332622876701),(1196,810701265616691252),(1197,14966071388),(1198,8389115933),(1199,108308070047826),(1200,8412562077158187901096),(1201,9445881522749001547966),(1203,3557081110),(1204,47833453740054),(1205,8560320698775009263749),(1206,47833453846550),(1207,14227767344),(1208,68727664902197),(1209,563000534983155732),(1210,1134975282328625239),(1211,136904701649080),(1212,7674606730971398152334),(1213,138546787311639),(1215,382838957232504861),(1216,562996686222671901),(1217,3557081119),(1218,68723033915428),(1219,454910296507842580),(1220,17046364183),(1221,68725987065885),(1222,67626274054214),(1223,463922444504735782),(1224,1153060609605869629),(1225,68915412937760300121620500),(1226,9076870067985174544455),(1227,6936804533563037032601),(1228,633901771609009859601386586180),(1229,633901771609009859605614600260),(1231,1153060609606852796),(1232,463918595878494230),(1233,9445881518900173889726),(1234,1022420481855627428),(1235,1022418282630906004),(1236,8781690634858913120422),(1237,9408911461862038323366),(1238,463918596079820822),(1239,9371909876326364667926),(1240,495452589698654246),(1241,1135011021691650204),(1242,563009332753956893),(1244,8301827554674377588872),(1245,66497856797758229383905413),(1246,56631627399206),(1247,463926292795432998),(1248,77380661402821425928437922),(1249,77380587570812985120686244),(1250,9298185943824139460677),(1251,1153060607526084765),(1252,3557023773),(1253,14831853662),(1254,7047444454062500708488),(1255,56826302738913760392159300),(1256,382843355748802580),(1257,9445881522749001416894),(1258,1139540462862303411),(1259,60480052568105),(1260,53332488708127),(1261,441403896880578610),(1263,53332421550148),(1264,9445881522747390746814),(1265,53332421550111),(1266,77078171589914098054824056),(1267,16643981375),(1268,1153060607593251003),(1269,56631426072617),(1270,463926292795433001),(1271,14362001471),(1272,1148557009912176828),(1273,62870636594536924620849285),(1274,27490542338055),(1275,139652608147660),(1276,121501739794452),(1277,68725986992208),(1279,8389484636),(1281,8389361723),(1282,68725651234845),(1284,4575283472122610548780),(1285,4575283472122610548785),(1286,90712461066248),(1288,32039854998555396720361488),(1290,1148557009711120606),(1291,4026900521),(1293,1148557008100319422),(1294,1139542110049312935),(1295,56629546958889),(1297,27491079413798),(1298,68725651152941),(1299,68726255484973),(1300,68726255427661),(1301,56631425687559),(1303,59380540940324),(1304,463926293332353097),(1305,56631426293839),(1306,9445881511203122577584),(1307,59380540940356),(1308,55531578957860),(1309,77380587498732848476881044),(1310,4575283473772683313201),(1311,37480722140567033904218156),(1312,68725584339004),(1313,1148544913942175945),(1314,56631627014151),(1315,990910129817288852),(1316,609138438975003856260318404644),(1317,1548350),(1318,77380587633793002971570244),(1320,68726255132717),(1321,4612140933121606918180),(1322,8389091359),(1323,22542538678277),(1324,32040076422541273222184990),(1325,1148555359436914878),(1326,140204712886460),(1328,8117535783463230546077),(1329,26391030702085),(1330,55531042119757),(1331,9408947493956987895931),(1334,7181475908),(1335,1139532216054038556),(1336,9445881522749001441487),(1337,140204712566957),(1339,68725181653069),(1340,32947139744651717431099436),(1341,1153049061915754605),(1343,1819512527466668073),(1344,1148557007965823133),(1345,981902380337037398),(1346,108306794856456),(1347,385065),(1348,491579),(1349,1024059),(1350,9408947493957323702462),(1352,454916894853079117),(1353,9335169515514481582200),(1354,1139540462862303419),(1355,454903699236519941),(1356,56631627382820),(1357,56631627472937),(1358,62871780364736985262334088),(1360,1153060608197230779),(1363,454892702778163205),(1365,1148554809681100897),(1366,4161232934),(1367,53332018831433),(1368,1139547608681193629),(1369,1148557009912430780),(1370,77078356174433575007592516),(1371,103366442524835),(1372,1130504673687797908),(1373,9076798001593969721415),(1374,9076798001593969074199),(1375,851249055224471620),(1376,55617265986633109827395657),(1377,959366236432547868),(1378,68726725247067),(1379,74357498236005667501834374),(1380,393247),(1381,56628070391844),(1382,1031423831812808851),(1383,66498484090639526938181777),(1384,1153061709319676109),(1386,53331616145476),(1387,8389001261),(1388,756658070088278056),(1389,4161134614),(1390,6913040431),(1391,563005485335814217),(1392,1067478469435760772),(1393,463914747386470468),(1394,32946918275626545650696196),(1395,136347831435293),(1396,6912622639),(1397,56628204453895),(1398,807170154874578020768418431015),(1399,215511728767022),(1400,9408902454662783434928),(1401,4026900497),(1402,53331683303455),(1403,130300517253180),(1404,4612140932572992053308),(1405,88255311515560969450618884),(1406,9408947490108965724358),(1407,5172623582532897679568312717508646),(1408,1139548160047980764),(1409,1153060609606852828),(1410,963885232645791878),(1411,454910296508121096),(1412,130298906689604),(1413,130299040931908),(1414,53332488675359),(1415,51682885672991),(1417,30225949719762040749342724),(1418,1153058409375654072),(1419,140204444541112),(1420,53332153073695),(1421,1062977070912282788),(1422,83722024154955344087973961),(1423,1139547611433050296),(1424,9335174023513095176360),(1425,1121526065091354820),(1426,1121527164602982497),(1427,4575283472122610548773),(1428,2150158270771006055183735801028612),(1429,454917444139032612),(1430,463926292661215268),(1431,9445881505702812721327),(1432,8389361709),(1433,68727664844845),(1434,4161085457),(1435,1153061707239112879),(1437,9335065933273747423377),(1438,9408884439714182586569),(1439,8449455562006065258644),(1440,1153061709118496990),(1441,8389115957),(1443,67076786634805),(1444,75321446023236),(1445,9445881514501254799550),(1446,1153061707440578750),(1447,9445872502353392214173),(1448,140204712624221),(1449,46732801359901),(1450,5704687645),(1451,8389042207),(1452,633901772494525641536488841348),(1453,56630687637535),(1454,8449437547608159887508),(1455,2751717393),(1456,968373436022988947),(1457,9445804952206936891567),(1458,1044962122512498852),(1459,7563957791726800871560),(1461,1148557008569802909),(1462,9445881511201511907504),(1463,1062977070777794597),(1464,9445795942808591663279),(1465,9150634525732254580777),(1466,9445881511201579065520),(1468,1548319),(1469,1139536614907412668),(1470,140204712960220),(1471,1148554810687815864),(1472,1148557009039925461),(1473,7859141737249454194841),(1474,1139547611433066680),(1476,51131451678741),(1477,55528894308372),(1478,9445881521099734106289),(1479,51682885287958),(1480,981901280825409620),(1481,815235655193903188),(1482,262474420013228281626552745988),(1483,8449455565305607004329),(1484,1040432680737775752),(1485,9408911461862038323398),(1486,1148545463832068262),(1487,71335183677961894102401192),(1488,584377824689863841435209760933),(1489,71335183677961894706446504),(1490,15053020599040051159118),(1491,1842018980395655174),(1492,563003285440069692),(1493,119860593524888),(1494,959366236768223379),(1495,51682885484566),(1497,41210611658986026705897795244264685713),(1498,418881499220639797),(1499,1153051262548844593),(1500,563000534983090213),(1501,563000534513369133),(1502,47834259144711),(1503,68725181546525),(1504,8301827550826086908040),(1505,1153061709319610556),(1506,9335097462319832539309),(1507,136351858229289),(1508,140204712976574),(1509,1153061708312076351),(1510,1148554810687422633),(1511,1067469673342738564),(1512,9261373532570748764310),(1516,140204444541154),(1518,75319298277412),(1519,954875284611965093),(1520,1153060607593250989),(1521,9445872504003465158832),(1522,454914145738465353),(1523,9408979023553500029150),(1524,56628204609558),(1525,1139547611432681641),(1526,1153060606586691772),(1527,995412079304810661),(1528,584377824689863859029543551173),(1529,17614319707706164455336195417526673414),(1531,4094124070),(1532,56628137549862),(1533,495452590436966473),(1534,495452590638293065),(1536,9408839397120100843670),(1539,5838782483),(1540,1918587496001439842308),(1543,14315123789751604518916),(1544,564567156693471053444235296900),(1545,139652338819167),(1546,13429788187545255379012),(1547,1148557009912447198),(1548,3209967671400791711748),(1549,9408852905719624155286),(1550,68727664771117),(1551,25994192743176142491533316),(1552,30830486416546749686530052),(1553,1022438075987951764),(1554,6510329933),(1555,2150175605558518084894544191930412),(1556,14295171158),(1557,16711852118),(1558,16710811732),(1559,30829305680793252013326340),(1560,1571814550109012044),(1561,32038674249289996760563716),(1562,2150158271677774314972787948003374),(1563,454896551270432809),(1564,8412679160296561352741),(1565,6789194545579271716903),(1566,9298059812248247607377),(1567,30224768984008543076139012),(1568,16712130662),(1569,1008926177124515936),(1570,9445872507302469804233),(1573,1139532215585317016),(1574,222108462841897),(1575,436896997912944708),(1576,60480052051990),(1577,633901773380077451713015414940),(1578,454892702778335252),(1579,1153060608667254963),(1580,247606143699950350403966746630),(1581,247613700556333164107648778244),(1582,454896551270432813),(1583,1918587497101152796676),(1584,14610298741271156154444),(1585,2150158272886700121074966288449540),(1587,9076870067985174806567),(1589,9076870068535266394247),(1591,41210611658986026595257867047414210710),(1592,56629010014249),(1593,56628070391816),(1594,51682885648403),(1596,68726724984891),(1597,3394583752918373408805),(1598,32039854985043497454092332),(1601,1842030525804879918),(1602,623978001639660807331530440857),(1603,25994783138088232987705348),(1604,309517049676330112222100930606),(1605,463922444504735785),(1606,68726725238869),(1607,56629009989673),(1608,1112492474403037348),(1611,7859159753297432559769),(1612,8389042212),(1614,495452590168531017),(1615,454917443333464069),(1616,454910297112125460),(1617,55617265986633110162939977),(1618,68723436593188),(1621,14942326625993236824068),(1622,68725584339012),(1623,563005484866117705),(1624,1643872141999194156),(1625,32038674262799146375233540),(1626,1819512527600959529),(1627,55528357437448),(1628,454917444138770437),(1629,463926292795170823),(1630,262460819450183666109136388100),(1632,68726724976693),(1635,262474118076930293647676858374),(1638,67627347927078),(1641,6510272543),(1642,2150175607069896729350563697115180),(1643,1787976882365546500),(1644,1783483730783223852),(1645,279256165802909733),(1646,6912925703),(1647,56631426015279),(1651,8389484597),(1652,29139474292756),(1654,55528894341140),(1655,83569192656981),(1656,4058770141607484596265),(1657,123705326370846),(1658,1008859099398070357),(1662,1148544912062988454),(1664,8389492795),(1666,17614096576441723279870478517683765254),(1669,3020234781),(1670,29140078370836),(1673,810699615812362292),(1674,140203236565190),(1675,16912310325),(1676,14610384314611744284750),(1681,1837536825943236669),(1683,46732801286149),(1688,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752831,get4 s2752831 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752831 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0433a82350641 0xe7c52c88e305a2 0x11f422c83e5082e 0x2962190c07d090e) (w 0x34c06f80f908c2 0x37c3ab43618642 0x11143d48321073f 0x1f423e87af043a)) (q (w 0x25643d74321821a 0x11143e54411821a 0x1d5c06f8b41082e 0xbdc202444f87ca) (w 0xc7422c88e30c9a 0x113a230c48907ca 0xc843dd862b0bce 0x434208821d0966))) (q (q (w 0x8762608760821b 0x22f416b82af02d5 0x5ae1b1816d10b2 0x11f4243845914b2) (w 0x732190c10d00fa 0xc82208c223044e 0x87603e847d043a 0x18fc39c80fd0139)) (q (w 0x5b412484050052 0x19941f280dd045e 0x2e9423d86ab01fb 0x12ec23f84590972) (w 0x1012190c07d021a 0x130c1be86cb174e 0x1aea227c45914b2 0x113c1ae86bf01fa)))) (q (q (q (w 0x3f61f280dd08b2 0x8bc5a9822f0f82 0x1f410e832106bb 0x199c0a9421d821a) (w 0xd1401d844e8643 0x5aa227c0ff0696 0x5ae24384590982 0x874269807d0e22)) (q (w 0x13d42fa44c3821a 0x3fc67984c28bcb 0x5ac52c82a5176a 0x134c03e8459090e) (w 0x16ca261c10d043a 0x18f436886730a26 0x101405980ab02da 0x105c16b82d506fa))) (q (q (w 0x37c42c86a704d6 0x16c26180fd0982 0x874269807d08b2 0x43411783e501ba) (w 0x16cc27b815281fb 0x192431c86d10cce 0xa6c08782ad013a 0x7f412384050052)) (q (w 0x8bc07e80b10916 0x16c1f2810d01ba 0x1dba04ec07d08b2 0xd843f240dd8982) (w 0x116413780c3088a 0x4a4243805b0f4a 0x2054245874f0e5e 0x3f604e807d08fa))))) (q (q (q (q (w 0x113c086c4450fc9 0x296445e839b07fe 0x3f43de816b054a 0x11f424388150e5e) (w 0x27403e845907ca 0x2742078c1281fb 0x5ae04e872e821f 0xb0425885c11065)) (q (w 0x1d3c230810c82db 0x5ac03e881502da 0x1e9407e883d021e 0x27406e809d00b6) (w 0x3741ae87bc81bb 0x1f404e80fd021e 0x27617a821480fb 0x16ca06ec57910b5))) (q (q (w 0x3f632484f71a46 0x2fca086c02918b6 0x27610a8317013a 0x18442d282070d99) (w 0x43e2bb83d3188a 0x27623e83e50139 0x22f4202810d03f9 0x2a9c07e410d845e)) (q (w 0x3f62028249048e 0x1d5a0b5c62901b9 0x11f406f897b1502 0x1f442384d908de) (w 0x11fc42380df0e62 0x2f22103c07d09b2 0x4320e5ccfd0396 0x27423e80d904c2)))) (q (q (q (w 0xf942098847007e 0x27603e84d9040e 0x1bba086c6cd0c25 0x81e38780bf019a) (w 0xd2a10ac07d19dd 0x2bc34a421d8776 0xf9420182ab012a 0xa6e0f8826684c3)) (q (w 0xfc20182610225 0x44e42383e50826 0x1d046378b0f1159 0x175c20783fb0f2e) (w 0x2e740ce89a684c3 0x1d9429c85891736 0x111418a875b0636 0x67606f80d301f2))) (q (q (w 0x1da40ce80c30e61 0x67624580df0646 0x37c0ce826f0ea9 0x104c069805b04c2) (w 0x44c245884707ca 0x1422089c847073e 0x1d8a0cec9a70a66 0x188a130c75b1242)) (q (w 0x98418d815d033a 0x9bc22283e50eb6 0x104c05282ef0eaa 0x211c06f84030802) (w 0x85402d83e519ea 0x1f4689807d013a 0xf642a785a2833b 0xc5c682813684c3)))))) (q (q (q (q (q (w 0x1cc43ad848908f2 0x179c45d83e5088a 0x384209897b0c56 0x33d442380df01b2) (w 0x27410a811307ca 0x1f4689819d00fa 0x17fc27c8c5a8227 0x16ac119802903f2)) (q (w 0xf94123824b080a 0x179436141379482 0x8bc1ac8245176a 0x7e61508c5c833b) (w 0xab604e807d19e9 0xc5e094812d0ded 0xa9409b80ab0339 0x4de01f805b07ca))) (q (q (w 0x2244293817d0585 0x1744250853309da 0x47c1478bc8833b 0x23ea1acc2c3039a) (w 0xd760bc86850596 0x7bc1618be106b1 0x6743b181f906ba 0x1284315822f0eca)) (q (w 0x674009829e833b 0xc544bd875b0636 0x2cc31e86730c8a 0x1d5422280ab007e) (w 0xc8c052805b026e 0xab41f2841301be 0x44c058807d108e 0x37c3988215013a)))) (q (q (q (w 0x44c03e88470162 0x67600a8584813b 0x3f401482a1187d 0x8bc06c81fd048e) (w 0x4dc04e8403080a 0x44c4238413007e 0x27603e805b07ca 0x211a07ec47f0e9d)) (q (w 0x1f604e807d1312 0x140204ec1f702f1 0xbdc63141138ace 0x1b3410281a6826f) (w 0xa7e0ae8b64842b 0x294058832301f1 0x18d41e784e4855b 0x15142b885e28647))) (q (q (w 0xde41a243599606 0xbd41ad881886bb 0x156c2ac8bfb1046 0xbbc02d807d0f3a) (w 0xd86222801086b7 0x101440c80a516b9 0x1114393437994da 0x1f743b384bb101a)) (q (w 0x16cc116837906b6 0x16c3ce855b0aba 0x113e03e87b507ca 0x1ed4227826f0e4d) (w 0x113e03e805b0f3a 0x14fc17e829f1031 0xd6c41187dd1842 0x104c1bc851705de))))) (q (q (q (q (w 0x3842d9822d04c6 0x15741f2884701b2 0x9bc2ad855906be 0x1e743da844f0e4e) (w 0x2d1a02dc05b00fa 0x16c2ad83e50aba 0x12ec3b5405b80fa 0x856129821480fb)) (q (w 0x100a131c4bb1191 0x14f458a429f88fa 0x5660ac857e86b7 0x209a1afc58d0a45) (w 0x1a8429c8379935a 0x16c31785910446 0x1a9415e844f89e2 0x11862f9805b0f0e))) (q (q (w 0x2d040cc804d0a49 0x162429c89190d42 0x13c43c3862f089e 0x1f8406989ad104e) (w 0x118412e815700b6 0x17cc20780110186 0x16c3f080d31076 0x12c2008c40f06c2)) (q (w 0x1f3406f823b08c2 0x3e4034805f0ed6 0x114402d80c30252 0x20ec20783fb0fc2) (w 0x1114395404d80b6 0x44026805b0333 0x13611181b08023 0x6ba1b0cb0d0ed5)))) (q (q (q (w 0xd82227c22302f6 0x1186408845188fa 0x21ca008c01100b6 0x1d2c245872b1582) (w 0xd8223cc01100b6 0x2044008874b0916 0xde2008c05b08f2 0x2c142d143799732)) (q (w 0x26b4413858d038e 0x8ec05d8259034a 0xde4034805f0f9a 0x103c36682b90446) (w 0x16820d2c7e10f0e 0x1b3430682230b26 0x98450e81ae838f 0x69411180710a9e))) (q (q (w 0x69631a87870d9a 0xafc0d288911075 0x1b3c32841a58c6a 0x71c42384b31076) (w 0x124424e87a7079e 0x16c3c381a508de 0x37c02d872b0c6a 0x16c3b588391022)) (q (w 0x69425d8846834b 0x4402d876b01be 0x59c4f3826c8023 0x1e1c35282230352) (w 0x6a402187cc834b 0x211420880bf0362 0x15140d28b9704ba 0x122c3a5815d0f0e))))))) (q (q (q (q (q (q (w 0x1daa05fc05b103a 0x71e14981a5907e 0x71c12e80a50805 0x20740ae83e5017e) (w 0x37c3b540bf80b6 0x4402d80bf04c3 0x15c42a28506817f 0x12742be8c5686f3)) (q (w 0x19b426584c70f4e 0x11e6315815d04b2 0x1f1c0d38215165d 0x183c366857d02f6) (w 0x18ac2f3815d1122 0x856237885c834f 0x31c3e6805f034e 0x1e1c41d8479014a))) (q (q (w 0x16c40e8acd1072 0x265a0d3c05b0e56 0x11fc1b044798582 0xd860ae84790e96) (w 0x20441b0805b0e55 0x16c41c881d034e 0xd862bf81cc834f 0x4600880bf034d)) (q (w 0x1b345cb89a506c1 0x2fe0d681b10406 0x1320d3c4470021 0x172c5e6404d8a9a) (w 0x1762244c81506c3 0x11f449044b18b1a 0x1f92244c3e50912 0x69c008848906c2)))) (q (q (q (w 0x6c402f86e8834f 0x12262a68bcd0822 0x130e034805f0dcd 0x20f227bc0251831) (w 0x69e00881a706c2 0x8ec24480690099 0x96435282b70b76 0x6ee06181bb04ba)) (q (w 0x12260ae83611041 0x6ee0d380110376 0x151c59f89a70f85 0x2f34410451382ba) (w 0x149e12c85130b76 0xa7c1f2891d0e81 0xf9429380a5088e 0x122400881a70376))) (q (q (w 0x9720ddc1a70022 0x204a14fc0c30d4a 0x144c05284470c76 0x6b4101829f0e9a) (w 0x57456684c30362 0x6ec3c4881f0a8e 0x112400883e5034e 0x16ec5f541a78022)) (q (w 0x13436641bb84b2 0x32442a680f3115e 0x69a026c1bb17d6 0x3102079c01117d6) (w 0x1f940088141165a 0x69c02680f30b96 0x2c343b1404d8022 0x2fac2e5882081e7))))) (q (q (q (q (w 0x1360d38011009a 0x2fe0ae88af017d 0x1a402f82ed11e9 0x151c0ae8acd017e) (w 0x69c00883fb009a 0x3282026c0110892 0xb044cd41a787ca 0x141c0188bce8377)) (q (w 0x16ec12c84898a12 0xd8439744c38b6e 0x732008c04d0022 0x95c12e823902ae) (w 0x144e586876e809b 0x16c3dc83610f79 0x293420040118022 0x61c440872a8a4f))) (q (q (w 0x14fe02d801104e2 0x16c0c388810e2d 0x184a008c53f0022 0x23aa29fc5e71496) (w 0x17445f3457f8776 0x132c3d345858b2a 0x179627683788bc7 0x2d020ddc0c30375)) (q (w 0x1194256460b8966 0x101412084fe8c47 0x18bc41d46658b66 0x1dd43b5466980b6) (w 0x19a631b86688cdb 0x19d602d866d0021 0xeaa33bc02913a1 0xa945d4824509f2)))) (q (q (q (w 0x20e233cc22f08fa 0x16c334881108a2 0x1a5623e851288a3 0x1f6a34cc62d102a) (w 0x1a622a8c53d0aa2 0x19a641e84510cd2 0x19a234cc2cb18f9 0x1d82228c4510c5a)) (q (w 0x80c0c246698eea 0x1a8658687108d37 0x1982353c7750ed9 0x15b235dc48708ee) (w 0x1dd438846bf9962 0x19d422380110d83 0x10145a482ac8d87 0x26b418d877501a6))) (q (q (w 0x1f5c405827505ea 0x19e400883e50e42 0x1c82156c6750022 0x19d415684490cf2) (w 0x2c5c40a42ad8022 0x19e4362c72104ea 0xab633a82ad0022 0x9d42ed85cb1029)) (q (w 0x1b1e40487210a8e 0x1d8a365c5470bb5 0x1a5413a86cf8a52 0x113423e8b0d0cea) (w 0xab4363840f07f6 0x1c4234ac4510cea 0x11f458686950892 0xab433a84510d8e)))))) (q (q (q (q (q (w 0x1a9c00842ad8d86 0x11243ec42ad855a 0x1a560bb8c3288a3 0x1daa353c6291075) (w 0x7c417146c38f82 0x124424e87a68d8f 0x118e16584628da3 0x1bde18d88610ed5)) (q (w 0x11bc25089090e95 0x19d431882ac8dff 0xd6c223880a8e0b 0x1f043ad474984ea) (w 0x1f0e2248769845e 0x149a3e3c8590e21 0xbd427486650bba 0x9d45e6452787ca))) (q (q (w 0x111c39746658b96 0x1b02412c8150fa3 0x1b2c40447498e92 0x1c442e58275088e) (w 0x21d418d852710c2 0x1d2602d8749104a 0x113413a835b0ec9 0xd6e26983fb067a)) (q (w 0x15442ed82750e21 0x8bc3e0835a8aa3 0xab433a87050e92 0x31042a8840f0022) (w 0x8bc33a87050f82 0x86c008435b8022 0x9d436587628aa3 0x113411787c10b96)))) (q (q (q (w 0xcf41ad85510a4e 0x44156874909a6 0xfec20787050cea 0x1c44224875a855b) (w 0x8bc33a87c1055a 0x4e41bc40118022 0xd6e070880e855b 0xde630b85670eed)) (q (w 0x149e1d783a709c9 0x13f2015c02b0235 0x1ec22a8c4e90292 0x37c4d746cb97ca) (w 0x1d262c585248e0b 0x24021831306ad 0xd5e07084148627 0x16922f2c15d0bc9))) (q (q (w 0x15c444d8c53070e 0x3c00a86d4901f 0x11bc0eb48338032 0x1d261958748906f) (w 0x210e22482771629 0x181c3d3832b1035 0x2922422c7870bd2 0x12643d3858b0656)) (q (w 0x224c2b388450c26 0x21142f184ac908b 0x223c3098465188a 0x179c5a085d10b12) (w 0x210c3dc883b0292 0xdcc0e645e387f6 0x17ac2ec858d0b16 0x15dc2bc85bd0bd2))))) (q (q (q (q (w 0x16242c589f6908b 0x2d0427088909097 0x1da43d448738bce 0x14dc3f045e38bc6) (w 0x210e421888d8a6a 0x22462bc81df0b39 0x2f2416488590ed5 0x210e42187b91076)) (q (w 0x5242f1829311dd 0x223442187a90fb2 0x178c31886a68bc7 0x210e101859c8bc7) (w 0x1cba42cc5670aa1 0x22b63f2888d8892 0x11243ec85510fb5 0x22ac55982770ace))) (q (q (w 0x216455948af915a 0x152c3ec87db0fca 0x9da2f1c5e3115e 0x152c4558859912e) (w 0x178c44bc7a90f7a 0x82e10588428bc7 0x210e13b88ab0e5d 0xa4c457c14911dd)) (q (w 0x1da2228c84308a2 0x225c2f184510a96 0x152e33687b888a3 0x7742d2445188a2) (w 0x2c8c5cf850706a2 0x2c8c5f8854109da 0x267a1a8c54109da 0x15c42da85b71746)))) (q (q (q (w 0x9da2f1c5410c62 0x11442f18b1f0f86 0x11442f18b1f10b2 0x2e7c0ee850688a3) (w 0x1146228854a83bb 0x1e3411787c10ea9 0x20aa228c4510a97 0x1d8a2f1c82111fa)) (q (w 0xf94650866d8eea 0x1f0e45b89208ed3 0x1762421c631108a 0x16f42f488931096) (w 0x210c44786110e9e 0x2c431883e50cda 0x11bc43f46118ed2 0x19b41f289210bc6))) (q (q (w 0x184630885e38c62 0x19b43b4c2f50f09 0x14d42f1466d8526 0x1ef22f1c66d0c22) (w 0xcf449587b1156a 0x19b6584859c8c23 0x224414381cd040a 0x2f642c48bc909ce)) (q (w 0x2682421c6310a6a 0x2cb423f899309ee 0x1ec41f287b30d96 0x13dc42187bc89ef) (w 0x1dcc3d8892b0c22 0x13de228833d0bc6 0x1f0a2f1c2930ed1 0xf9431888250bce)))))))) (q (q (q (q (q (q (q (w 0x184414987848c23 0x184622884f705ea 0x208431885cb03d1 0x7a627b86111012) (w 0x184623788b109f5 0x1b2e4bb844704ed 0x1ebc36589ed0f65 0x114427b81e90f62)) (q (w 0x141c5f68bde83d3 0x18c44cf85bd0a0a 0x1d9227bc5410ae2 0x139c28c46cb8eea) (w 0xf940b8895f0a0a 0xc6c2a0846f0ae2 0x15c459083510d96 0x105a365c3fb0c62))) (q (q (w 0xd4436587cb073e 0xfec0f485711642 0x18c4228833d07ca 0xc6c430875483d3) (w 0x7a42a543518f36 0x313c28f8bf283d3 0xe7e41682f507ca 0x18d417a85e306f1)) (q (w 0x1d2c1cf88110942 0xde61f28ca10162 0x78c0198b59101d 0x2e7c282850703ba) (w 0xce2b8852d09da 0x20441f2807d1081 0xde440e8033104e 0x1ee43d083fb067a)))) (q (q (q (w 0x7a4353845103d2 0xf9437f889a8067 0x77631a8379103a 0x207425088791075) (w 0x1e84019863506f2 0xe7e22881e90f72 0x274228fc52d1635 0xb140f189c305de)) (q (w 0x15c410a8b030bd6 0xa4c31a8379103a 0x1ee43a580b103ba 0x7a43d08033073e) (w 0xefc26e403388a2 0x78e32287be83bb 0x7a62be84a90c1d 0x3e210ac2310cc1))) (q (q (w 0x334c3ab42c5824e 0xe7e0a1824486f3 0x30021dfc0530329 0x14dc3a44451899a) (w 0x15f63158a708a97 0xab22f1c63517c5 0x75451f42ad827e 0x13655b804c8d97)) (q (w 0x2fe237fc54110cd 0x9bc328474982ea 0x1da6160889c8ca3 0xc3c1aa8353089d) (w 0x2adc11c81cd071a 0x24e400481e702ca 0x18542e3840d0a06 0x97425382570b82))))) (q (q (q (q (w 0x6821a9c2c1019e 0x17345c241a1969e 0xcac4fc881a86ab 0x250c55889c713ee) (w 0x1e2c2e683e50be6 0x1d3c16087e50a76 0x1f9422188150c76 0xc4c48b444f87ca)) (q (w 0xf341958b6d0a96 0x14d45a0844d09a2 0x11944f886270bce 0x189c2f38b410c26) (w 0x8141a78b9c8627 0x4fc18986cd0412 0x16245ec8bc9089a 0xfec13986270a6a))) (q (q (w 0x110c38d4313881e 0x113c1aa82730626 0x13b45ec88ac8627 0x9cc1aa43138626) (w 0x11321e6c72f069f 0x21ca226c40f07f6 0x1c4c39182f51086 0xd3c313833d089a)) (q (w 0x113e2768bd8889b 0xcc18983cd089a 0x2c7c2db86fe8627 0x1dbc2078704879b) (w 0xfec41588ad067a 0x11fc451870e889b 0x179c313885d08de 0xcc189844d10ea)))) (q (q (q (w 0x11fc451873a8a07 0x21c4224885d08de 0x113431385e70a06 0x205a281c0330626) (w 0x9cc29483e51942 0x9cc367453b8e4a 0xf9420b80df0e22 0x113429d81a70636)) (q (w 0x11365868754834f 0xcc18981a70a05 0xc4e3608716834f 0x222a0d3c011034d) (w 0x69c41d45038a86 0x69c587876a8a77 0x5c40aa876a8a97 0x152c2598b41104e))) (q (q (w 0x69c29d86290bce 0x14ec33a87a08a77 0x8b43e041a7834e 0x152e1088c3a8a77) (w 0x20845f281bb01f9 0xfec31883cd105e 0xcc40a87e504e6 0x6ee41d872f111a)) (q (w 0x172c46f858f09d5 0x211c25984bb0c4e 0x13ae31389c71562 0x1c443e084bb10a9) (w 0x160c4eb463b91c2 0x59400e8c188ceb 0x8fc085847909d6 0x2cb2275c27314e6)))))) (q (q (q (q (q (w 0x1cec3a28c19004a 0xae44b046cf8e86 0x1d8c23f8be48dff 0x8fc06f86cf0eb6) (w 0x13ac3e784b3108e 0x189c22485cb06aa 0x9cc29482730dfe 0x6ec01981a70c76)) (q (w 0x13ae669876a8377 0x119431041bb8376 0x43c2ce84ad040a 0x2dac58185710a86) (w 0x179c4cf86cd0b22 0xc6c193410f8c52 0x11241aa87d71016 0x20441f2872104e6))) (q (q (w 0x14720ddc0330376 0xc9e276852f0b2a 0x28ec2f581e70241 0x6ea090c9c70c2e) (w 0x8142d144ad8fa2 0x1384271851d91ca 0x2d045e485890a6a 0x138638985e70c66)) (q (w 0x1c9418d885f0e21 0x111c221871b09c2 0x12b60dd84ad07ca 0x228a08ec46b0239) (w 0x18d416084a10242 0x6ec0d380a50243 0x1304326446b8066 0x1dac06f8be5108e)))) (q (q (q (w 0x207441683e5063a 0x12b40d3846b0e96 0x1cac0dd84d310e2 0x81431041a7895a) (w 0x132c1e7858f0b42 0x2df444786d10d9a 0x6ec41d85710f0e 0x18d401984ad034e)) (q (w 0x132019c0110376 0xe1418641a78d9a 0x16442cd41bb869a 0x43c4cf83d90d9a) (w 0x43e2b885e70c52 0xd7a019c05b0065 0x2e8428f434d8b6a 0x27a40e6446b89da))) (q (q (w 0x16244d544ad8d9a 0x138609d813f0f16 0xd52271c7c10ec1 0x53c3c7435584ee) (w 0x2a122dacced0496 0x12745c84633862a 0x128c3d3464d8922 0x8140e646cf892a)) (q (w 0x1c165378612840b 0x1e3e2de813f11c9 0x1a123e1c7bf0b69 0xc3a3e5c297054e) (w 0x8c412347d1870a 0xa84357824a901f 0x9ac02084188d5f 0x64173481b81c2))))) (q (q (q (q (w 0xc2c1848373002a 0x64175840c8613 0xdcc00a800f11aa 0xd941b484d08617) (w 0x13463e0875c86d3 0x14fa412c4a30369 0x1254412453f8c52 0x210e1f58414904b)) (q (w 0x211631c8653016d 0x912423c3ed18e9 0x120c330484b8b62 0x2f406486f090b3) (w 0x32607089f4817b 0x2fa242ec43b0625 0x14b4235485f845e 0xf442d0446b8ae2))) (q (q (w 0x102c28548678e1a 0x1fe022807e8817 0x2512439cae10819 0x264461b4879837a) (w 0xc222a8c22f0aa2 0xd6658183590bd2 0x9ac43fc5b11341 0x334c3ad488b82e2)) (q (w 0x10341778776911b 0x184c30b85bf0ace 0x103405281d68c27 0x22462638b4083af) (w 0x174431085530a39 0x15f4265858f086e 0x1cba28ec3cf0936 0x126c5be88978876)))) (q (q (q (w 0x13ec2d784e2915b 0x138e065840d05de 0x1d84458c0df175d 0x2f245a084b30592) (w 0x22ce2f389ed1016 0x1f5a45bcb5b0ec1 0x1e5c40488b3087e 0x30443948b38e42)) (q (w 0x11b421b81070016 0x2e0428e8bab07e2 0x1c4c37f85e715a2 0x68421d827b0e5e) (w 0xfac420427b8936 0x21ce33487ae8a3b 0x138c5d784b30b71 0x12b42c8885b0ace))) (q (q (w 0x37c16880dd0efa 0x37640488730ec2 0x16bc11a87c905b9 0xe943e082930282) (w 0x2ebc25984bf0ca2 0x37c13781a703de 0x21cc065876105a2 0x37424a8c43072e)) (q (w 0x205456888090efa 0x12542518c4281bb 0x10445b881cc834f 0x15c42de85eb02b2) (w 0x30460841598a8a 0xfc423681070016 0x6406586ee820f 0x41c007830b002a))))))) (q (q (q (q (q (q (w 0x12b40e281a115a2 0x10dc44b849b057e 0x188416487c6820f 0x1c5c397858f0996) (w 0x163c2658850838b 0x70c0e4878b0bce 0x71621d81c48387 0x8341dc807f0675)) (q (w 0x132c3108323025e 0x164c1e7836d06ca 0x14e439782bf095a 0x12b411185930b46) (w 0x70c15f83cf081e 0x126c0e281a10876 0x5641ac407f886e 0x604199852a825f))) (q (q (w 0xdcc17541598b32 0x70e458875c8303 0x1f020e2c4cb0b09 0x12b216ec0df10fe) (w 0xa8c38242bf857e 0x179c3aa8c370526 0xc2e11787c10ec6 0xb84237829314b9)) (q (w 0x2f2425982c909b2 0xc8e2f387651682 0x184a199ccd30ec5 0xa4c151874f094e) (w 0x1e945c58c37014a 0x1f2c626433b845e 0xf0424184de86b3 0xd665438358874b)))) (q (q (q (w 0x161a185c30b0675 0x1d9436f89d71536 0xb2c10c8bc90cfa 0x7bc17082e50592) (w 0x1d9c52e82bf0526 0x1d9219dc7530ede 0x13642598b410bf2 0x1dbc2f3833b08de)) (q (w 0x334c3aa8cd30eae 0x2e52185c3330616 0xc2c459433394ae 0x212a185c30b102a) (w 0x304c4c788410316 0x20ac3f2831b068e 0x8442d0433b881e 0xee626e82e50776))) (q (q (w 0xbbc182833b10f5 0x17cc11f846b03ae 0x2c0c2df8b7d09e2 0x10320ebc89b0526) (w 0x219a129c9c304a6 0x164c1728211043e 0x1e2c15f82530612 0x13c42f9887b0f7a)) (q (w 0x17a42df8b7d0ae2 0xc1644d82931606 0xc1219dc7510b41 0xc6c07541d783ae) (w 0x1dba182c49f1066 0x160c2a183050b1e 0x8441dd85a10b4a 0xa4c58682e509be))))) (q (q (q (q (w 0x12542b8846b0eaa 0x11bc586823f0946 0x223c3b7430583ae 0x11bc5868571060a) (w 0xb241d4430583ae 0x163c17282e10422 0xa4c2b887bd036a 0xb845e583b88753)) (q (w 0x27dc1b986cd0b22 0x1b321dcc2930ae2 0x10462c9858f0f16 0xb9410889230b41) (w 0xea41dc841108d7 0x128c24a846f0ae2 0xea60eb83050526 0x166c1e085430fc9))) (q (q (w 0x137c25a83bb0cc2 0x11ac153829709b2 0x7340f78593106a 0x1ef4205839702be) (w 0x17043c5874f13ee 0x267c550888f0b7a 0x129c23785710752 0xc140eb84a3092a)) (q (w 0x20fc3b041d78616 0x15c444783058526 0x732185c1d70616 0xc2c40a43a9844a) (w 0x211c42241d783ae 0xee655b87728617 0x1d52205c0cb0819 0x30c4247441199a6)))) (q (q (q (w 0x120e02e80f888d7 0x18a4247ccd30edd 0x12b626981d7093f 0xfac5fd855911b1) (w 0x263c42081750b5a 0x334c191876e89c7 0x137461283bd09c6 0x138e21f875a8647)) (q (w 0x127c191858599a6 0x127e06c8cd68647 0x13a40ba82f311b1 0x2d043b289bf17fa) (w 0x1d8c3b385e70c52 0x12e4259840f1826 0x208a2ccc4bb096a 0xc8a2f5c55917fa))) (q (q (w 0x7ec57745998b32 0x2ff44df85f98d06 0x2edc17245eb8bd6 0x267c237829309be) (w 0x179c5be86290c27 0x151460986518ae2 0x166419184ad081e 0xd140118300895b)) (q (w 0xb2c33e45998692 0x19462a286508e0b 0x16662cc869318c1 0x21141c0c3ed0701) (w 0x18f2349c31b19ba 0x8c02c864f0702 0xc6c66e83450692 0xe0649a82e080b3)))))) (q (q (q (q (q (w 0xc8c25d84ad09c5 0x152405f43238c76 0x15c43098b7c817f 0xa140eb44ad8bce) (w 0x27b439141d78646 0x10ec38d87150e4a 0x10dc0eb44e383ae 0x138e0eb88ad09c6)) (q (w 0x161a2a4c1550ec1 0x372309c6450dc6 0xc8c14240dd8646 0xc8c271872101ba) (w 0x191424f8aea81bb 0x18f616584630d02 0x41a327c43b01b9 0x1c5c03fc63500fe))) (q (q (w 0x138c32787130d82 0x34437740dd81ba 0x126c0978b00820f 0xa14334812f855a) (w 0xa1619184e301ba 0x972097c635025d 0x574065826f060a 0x37414287210f5e)) (q (w 0x138c097832309c6 0x13c19b40dd81ba 0x1d82097c5210a46 0xc8c43942859592) (w 0x20fc11688f6855b 0x32c13787610f82 0xab40eb87210646 0xc4c21d83058646)))) (q (q (q (w 0x18d42eb827a8647 0x1fa13dc323060a 0x37413d853909c2 0x211203fc3050646) (w 0x1794156427b812a 0xab606e807f03ae 0x14b42b8820b0699 0x1b3431a84ed1602)) (q (w 0x217424d807f01ba 0xab424d8b7b055a 0xab421d871300fe 0x376237895a80ff) (w 0x1caa156c43903ad 0x1fc15683058876 0xa5412241d783ae 0x30bc339814f0cfa))) (q (q (w 0x9a407081f902f2 0xab611788fb0e72 0x2caa191c4690955 0x156428a434d8292) (w 0x11f430044e38ab6 0x156c2ac85168a2b 0x179617a8a6c8ab7 0x100a076c58b01d9)) (q (w 0x840c8464f91a6 0x1b8e0b48cbc8cd3 0x16b4209475184ce 0x14823e3c39d0736) (w 0x28da3e5c523120a 0x20fc3ae483385ea 0x214641f875e9097 0x216e3d580330f59))))) (q (q (q (q (w 0x217603f80330dc1 0x219e54180331721 0x2e6a439c5d317cd 0x2b5a43dc5950662) (w 0x13243f8487f8432 0x13c24647f18ba6 0xabc1cf48979a2a 0x5844d3896a855f)) (q (w 0x45c14482c6873f 0x22c62398362915b 0x322210bc2171421 0x6a459c9411406) (w 0x11f424286e114c2 0x14bc28448bb88de 0xcc03f87e891a7 0x238e555883c91ab))) (q (q (w 0xd361a685ad1941 0x239e26784cd0369 0x23ae3d6807f10b5 0x1a74331c6630cf9) (w 0x642192c32511ba 0x23d60a28a2f03aa 0x1b7c13582350cf9 0x16c19285871456)) (q (w 0xec04d8c86864b 0x337c639826d04ce 0x26a204dc1710e92 0x321247bc13f0276) (w 0x72409c813d037e 0x7261688752837f 0x2e4a47ec9830ea5 0x9cc12c81bf0066)))) (q (q (q (w 0x1dec09c8013027a 0x110437041bf886a 0x4c00680170066 0x443c286ac920b) (w 0x110436a877905ea 0x24143c482a50892 0x5c00680130de6 0x1e1c0df84350ef6)) (q (w 0x1124220830c837f 0x1424283838d001a 0x1dfc09f81390a82 0x263a0dfc787037e) (w 0x146c2c186210966 0x6fe0df87128f0f 0x1e2a482c5710a3d 0x13843c049098b12))) (q (q (w 0x24562e8878a9217 0xaac3b980c504b5 0x4e409e8293054a 0x18042ee8380818b) (w 0x1ba42e8885d0f12 0x1e040068013002e 0xfac22c84128703 0xd761be835c922f)) (q (w 0x1aa453f85390ee1 0x314170491d8f06 0x4c42e878900b6 0x1d4a491c00d002e) (w 0x247417242cd859a 0x245c1ae8923059a 0x14ac18a83af0702 0x4fc09d86e90ba2))))))))) (q (q (q (q (q (q (q (q (w 0x21743c480c50f02 0x16c00680170026 0x5c48586d5072e 0x14aa166c013001a) (w 0x1dec1668337122a 0x4c3c0813f0276 0x3421486e0859b 0x1df21c0c013002e)) (q (w 0x1324439490b885e 0x224c266837290e7 0xb8414986291682 0x23de47b83310bce) (w 0x23dc3c488c91215 0x21cc4ab877c91ef 0x23dc00d895d0f12 0x6e009800d002e))) (q (q (w 0x96a47bc5d51429 0xa4c15287730186 0x4f44ae82e10e66 0x12cc47b87890272) (w 0xe040e486e90036 0x4c0068781059a 0x6e3c08909002e 0x6c3c0853709c1)) (q (w 0xb3621f86e08037 0x4c006801700b6 0x4fc09c85068f03 0x6340d587708a0f) (w 0x167c1dd834900a2 0xb9409d81390422 0x16c062831b0ace 0x1e245fe89bf0b06)))) (q (q (q (w 0x3400b801310ba 0xe8c24f86aa8277 0x16a42ef89a10826 0x4ec51b85ff05f2) (w 0x1e0c2748bfd15be 0x1e2402d80c50636 0x3400b801310ba 0x2fec2fc85188277)) (q (w 0x169c2ef835d073a 0xbbc2ff8605068a 0x1dfc28385090ace 0x1e0c09f81390276) (w 0x1e2402d80c50636 0x3400b801310ba 0x7ec1d188d88277 0xd745fd85190826))) (q (q (w 0x18142d385a90bbe 0x1e2418d87830bfe 0x3400b801310ba 0x151409986ac85f3) (w 0x142c17783470276 0x4e406282f90ace 0xc6c02d877f027e 0x1b5442e87890036)) (q (w 0x3438981bf0f02 0x1aca099c0170026 0x104c02b891709aa 0x169c2d686ad0c02) (w 0x1f1c09985190a8a 0xbbc1a2834706f6 0x1dfc17c85670a16 0xc6c3c1813f0272))))) (q (q (q (q (w 0x21743c4805b018a 0x6c3c086d50276 0x4c0068017037e 0x245c2f541338e26) (w 0x16c062850f0c02 0x1e243e384e915be 0x3400b801310ba 0x177c2f5413f8636)) (q (w 0xc6c3e3813f0a1e 0x21743c484e915be 0x4fe00680170026 0x4e409e826f1705) (w 0x191463c868485f3 0x23bc05384f9029a 0x16d41a280230d26 0xe42a982f90de6))) (q (q (w 0x175c278813f0692 0x1b8418d813b0a1e 0x7ec02d80c50f06 0x1b540998bfd137e) (w 0x1e24389801b0f02 0x4c006801710ba 0xe7457140c5837e 0x4ee41f87528267)) (q (w 0x3400b83810dd5 0xa4c09d413f8026 0x4e409e825b05f3 0x3d41dc41398ee6) (w 0x3d6389813905f2 0x4e62f38629133d 0x6c356817111f9 0x4f600b8013001a)))) (q (q (q (w 0x8bc05580b3183d 0x224c314878a85f3 0xa9415187890e66 0x23f21aec8bd0526) (w 0x1e0c3df864502ee 0x5dc522826a8703 0x1a04335863f02a6 0x72416f43b98f06)) (q (w 0x74454483b88393 0xe04477813d030e 0x2ba41ae80ab0166 0x3d409f801b045e) (w 0x72438981bf018a 0xd7405580b30702 0x8bc09f801b15d2 0x3d438981bf018a))) (q (q (w 0x11442198338827b 0x15520e4c01306e6 0x7243c543398156 0x1d64168885701a6) (w 0x4f400d80f50a1e 0x3400b80c50dd6 0x4f60df87130026 0x278c26f83c10cc1)) (q (w 0x1d4c3c18687174a 0x4f41cb84330daa 0xa84217877d15d2 0x3d4117813b052a) (w 0x6c06286eb027e 0x4c0068017037e 0xfa4201400d8e26 0x5e57685168027)))))) (q (q (q (q (q (w 0x181200dc4731589 0x149c19b40c587fe 0x4ee2d6861081eb 0x103209ecb0d0eb1) (w 0x4fe23784851586 0xb8a0dfc05b0dc1 0x54a0e4ca7f08c6 0x8c412282470166)) (q (w 0x31c3754231852a 0xbd43f3435d8176 0xdce269843b110e 0x1baa1c0c48b1581) (w 0x30da1dcc05f00d2 0x11f441e440d91a2 0x1002283c0330827 0x120426f45278ac6))) (q (q (w 0xcc407645538782 0x24c1d6808a81db 0x1cbc21487f68117 0x76c0ea82e4875b) (w 0x1556214872e83b7 0x27e04f80a10235 0x201a050c4690211 0x118c56d4109891e)) (q (w 0x2b6a2b1c6a90cc2 0xe6c1e345b5859e 0x20522fcc4df09b2 0x1cbc403843b091e) (w 0xc021d6c7f7075a 0xbbc41b430186ee 0x234a247c4050806 0x169c2fb461189da)))) (q (q (q (w 0x1a4e3178a348bef 0x1ace23e8a7709bd 0x1c4e07380e50de5 0x1c5a06bc0d70a55) (w 0x10d438b47338882 0x1cce3dd873310b6 0x1d4e2e589a30bb1 0x28a04dc09b0649)) (q (w 0x1754076477f847a 0x1e062b9869681db 0x10ec3d6805b0f55 0x225c19b4783885e) (w 0x1b8c13547899a2a 0x1eb23c5c5b107d2 0x28ac575483786f2 0x234601388f090b7))) (q (q (w 0x1c5a469c5d31429 0x1ee447588f18866 0x234a47bc5f30e66 0x101247ec58f099e) (w 0x242609882f7004a 0x3b2485c2f112a1 0x1e0c3dc40ed8a5a 0x24562f987330f07)) (q (w 0x16443b988e51435 0x18a42f388eb11a6 0x1dce2f987330f72 0x1d5c2bb8b790c2d) (w 0x18a4475877311ce 0x17cc39987b90f7a 0x149c4ef8b268ee7 0x137c1cd83c111fe))))) (q (q (q (q (w 0x20943d5892b09b2 0x24543d7877308de 0x17cc3d888f70f52 0xca23b9c7170a4f) (w 0x20961a2834b0076 0x27ca473c3bd09ad 0x12dc330406580ca 0x23de41f875691d7)) (q (w 0x2b4248ac4290e2d 0x83c46f49178c52 0x83e2f3861f11ca 0x83a472c3bd15e9) (w 0xe3c186491d8c52 0xe643e3438f805a 0xa1c0ef82048f8f 0x81628785ea83bf))) (q (q (w 0xebe19b83af0761 0x1cf21d8c3f9119d 0xfd448343f98556 0x1c74019871e8bd7) (w 0x1e4c0198794919f 0x248e36e83ca920f 0x1eb440289810e7d 0x16c3d649258fce)) (q (w 0x200a495c7ab0f72 0x23fa498c7f30066 0x304083493585ea 0x7cc1bd8660820f) (w 0x280c17282e10c0a 0xe44b449399662 0x2fbc48249438076 0xc724a2c5710d2e)))) (q (q (q (w 0x11cc61349518b62 0x256661284d909ba 0x9aa4afcabb068d 0x1bca04ec269013a) (w 0x7542ff46f387ee 0x19324b0c2a905be 0x126c0d3464d8936 0x41e0658106834f)) (q (w 0xdca068c0d1073d 0x111c3c14373885e 0x43e2a1810e873f 0x85a129c2530c2d) (w 0x24e20dccc350372 0xf64349421793fe 0xacc2b38b6e8f07 0xa9417783ff0756))) (q (q (w 0x100c4ff88d09273 0xc0c3c048d18802 0x148c10187ca8607 0x17b444849658b3e) (w 0x2db45d548918c5e 0x80c29149698e5e 0x80e2e885bd1232 0x18024b5c1bd1365)) (q (w 0x1faa4bbc5df08b2 0x26063fd897d8066 0xe5603d857b0729 0x64227ec1d109f9) (w 0xc1c28449899446 0x9f413443078a62 0x6ec4b2427d84fe 0x1754290816102ba))))))) (q (q (q (q (q (q (w 0x14b434b851f09da 0xcc03f87ec8377 0x7dc0ff851a84ff 0xd2418083468a63) (w 0xd26223872c8603 0x1e224c7c137068d 0x5c44264991864e 0xb8c0e982e0909b)) (q (w 0x265e02d88389327 0x334c3b6499b8692 0x2419b8ac6933b 0x2ba431e4009861a) (w 0x20c42318c70861b 0x3640a386450286 0xf94117835b17d2 0x118a19bc7bb0f46))) (q (q (w 0x191447788310542 0x31c4124863d8166 0x1eec117835b0f46 0x5c4603833707ca) (w 0x2ac12443378f46 0x12cc47149a3845e 0x238e4cb899b1026 0x21dc18a8b9d1079)) (q (w 0x59c47189970a6a 0x18f413348779052 0x268c43b8249045e 0x238c11783e506ae) (w 0xd5e3dd83371052 0x162c1c684490011 0x2c94276851f0c22 0xd5c0a08149103e)))) (q (q (q (w 0x20a42e685350e5a 0xfec20787bb066e 0x1e8c4cb899b1026 0x9cc58b883c8013) (w 0x1cb441489970012 0x29406189528013 0x5c44bd8b8e866f 0x204c4ba80090f46)) (q (w 0x16243a940099336 0x4400443578c5a 0x184601b89428013 0x18f607380e50dcd) (w 0x20144ce843b1025 0x16c464747538852 0xddc0c184011052 0x136425984bd1422))) (q (q (w 0x201441889e309be 0x1e8c59a87e30012 0x21de21987e286ef 0x1d4c3fa8009100a) (w 0x36c54c817891c7 0x6dc13e8bf70282 0x1a3406182b504ba 0x11fc5d2874d0cf6)) (q (w 0x207c4e289cf15aa 0x1d4c3fa823f1062 0x5e6149833d030e 0xd420384bd026d) (w 0x1b9c1f4847f12ae 0x30c06383370e9a 0x5e45668b3f014a 0xb8c17081d30526))))) (q (q (q (q (w 0x1fd441882d113c6 0xe6c26241798ea6 0x11fc4ab83a509be 0x30c19b874d07ce) (w 0x1d4c3fa80091062 0x5e60bc876c836f 0x1ca42808ad51479 0xad619e881f138a)) (q (w 0x1b9c0b888971051 0x95c116823b04ce 0x9740a082b502c2 0x278c41f82e30526) (w 0x5e43d1876d05a2 0xad63a987f511c6 0x255c1d284bd0d51 0x6dc3a683e706b2))) (q (q (w 0x1e8c15a80c3066e 0x1fd441888e302f2 0x47a0bcc83d0ea6 0x11bc61e80c3024e) (w 0x255c26c84dd0e9a 0x1a2a08fc7530fea 0x16d4170827d03a6 0x5e20dbc2d105c6)) (q (w 0x2014217881304de 0x74e3a987f50012 0x100c1f383e9026d 0x1b8c0c942b5880e) (w 0x242405480af0686 0x19ac1f3845f13be 0x1b2c34086a9126a 0xd6414b83bd0426)))) (q (q (q (w 0x137c55782e31a16 0x20c44ab847f05c2 0x2fdc01e8c5e866f 0x86417b868b04fa) (w 0xb8c20084030426 0xd2a33dc4d505c2 0x1aac09b863f00aa 0x12dc25e80d501b6)) (q (w 0x20c433d876d036e 0x242c11f87a3066e 0x19ee3a987f503a6 0x3ec1dd80810249) (w 0xb8c08f84dd0422 0x2cd4385883f0526 0x257a040c1d30f46 0x23741f1813700aa))) (q (q (w 0x36c259867b097a 0x278c0408aaf01aa 0x174c418876d036e 0xcdc19e8009100a) (w 0x1fd40e987a3107a 0x5e407b823f0ea6 0x1c2c031808081f7 0x1db431e833d095e)) (q (w 0x1fd407d8009100a 0x12f435540818ea6 0x18fc4858081096e 0x740b785b1046e) (w 0x18f413682690eda 0x201441880fb01a6 0x1fd40e987a30012 0x204c3b682d10ea6)))))) (q (q (q (q (q (w 0x1fd4004880510ee 0x10bc402401d8ea6 0x1d4c3fa80818012 0xcdc1bb401d803a) (w 0x1c2c093874d08fe 0x1db441e82d1166a 0x1fd400e87a3047e 0x204a00ec1d30ea6)) (q (w 0x1d4c3fa801d0102 0x32841c188dc803b 0x2482040c2f5080e 0x3ee56f84870b5a) (w 0x47e0f583930b01 0x64a092c8c10b41 0x327c0a584e718ce 0x5e61318756826f))) (q (q (w 0xea20dbc96d04d1 0x111c38b41d38452 0xd941b684aa83d7 0x98e19f84de8453) (w 0x7ac3d781790e65 0x7ae24284de82f3 0x1eaa19bc3790f5d 0x10d43d6844102f2)) (q (w 0xd96343892282f3 0xdb6164892f0711 0x32320bcc1790e2d 0xdde36e83630ada) (w 0x4da1bcc055152d 0x4de1bc8055062a 0xde6264890f0f5d 0x1ef447e8b7d0a4d)))) (q (q (q (w 0x11bc46487bb0e2e 0x33342fe439389b2 0xb8c2b681f103ea 0x2cc433082d315ba) (w 0xea635486db14aa 0xaac10bc21709bd 0x7d428d4487890a 0x7d629882e303e2)) (q (w 0x190a28dc1791255 0xbfc01f869103ea 0x2543598b311626 0x1eac23e8a030f6a) (w 0x24b460e832483eb 0xb3c1d085110b56 0x3144136884d04d6 0x100c2008a5703ea))) (q (q (w 0x11f40bc87b90f6a 0x14620fac1710f56 0xf8c2d6826b157a 0x23d404d43e38b62) (w 0x275c54d89bd09d2 0x10040fa8a5705f6 0x1ecc0b883e30806 0x103c3da87a90306)) (q (w 0x1e341bc85d308fa 0x1ef40bc87b90f56 0x11f4131409b8a36 0x17f460e836482f3) (w 0x14642d785a715d2 0xf8c490840102f2 0x11f450187b502e2 0x240434b41798f56))))) (q (q (q (q (w 0x1f2c10486250bba 0x2004177852d09da 0x1eac49084010f62 0x7d63de87b30b12) (w 0x99c131c2cf0c85 0xbd41e586e30dae 0x15fc4b2436585ee 0x162429684ed1a2a)) (q (w 0xb3c56a86608797 0x28a409b86e304ce 0x159c1b283cb0f62 0xf9c1f485fd183a) (w 0x16240fa85b10b52 0xde404d81790f66 0x146c3da87bd0ba6 0x1e343d5847d1406))) (q (q (w 0xa4c4cf87728137 0x179c47e862911ee 0x146c04d87bb0f7a 0xa40cb409b8f5e) (w 0x16a446840238046 0x245441b41378bfa 0x1eba04dc7af0136 0x1eb421487ab0726)) (q (w 0x1dca0bcc717066e 0x1ef404d88fd0ca2 0x65e3d783370f5a 0x7d619b88f10f59) (w 0xecc04186f30841 0x5e425987bd0ba6 0x1c5c19b87ad0e26 0x1240f7808686cb)))) (q (q (q (w 0x6d422b84510cc2 0x24c389807906ca 0x49c115897900ca 0x1ea41e286fd00da) (w 0x137c1dd839b03ea 0x11f45018b310d66 0x1ed439b81970f76 0x5e43de809b0f5e)) (q (w 0x1eb438b84290f56 0xe6c2434065866e 0x1eec155897709be 0x19423f8179032e) (w 0x1eb438b84290f56 0x1c5c1cf87af066e 0x1e6021818480cb 0x21e3fc89570e7d))) (q (q (w 0x1682049c1691311 0x163c1e7862103be 0x124424e8a830996 0x1dec5808571133e) (w 0x2f243fe409b8bce 0x124424e8a8282f3 0x131c2658a82830b 0x13b42968574832f)) (q (w 0x7d64a880c8836b 0xcde4d2840904b9 0x2dc39c82cf19b1 0x54c337866b0cb6) (w 0x1fc4be4365804a 0xe4e66d88ee86f3 0x1fd21cfc4cf13c9 0x2b921d9c8050012)))))))) (q (q (q (q (q (q (q (w 0x181427c83c586fe 0x2cc2008bbb0566 0x11f428a89730b52 0x7dc34a43cb845e) (w 0x7de117885704d6 0x201c1f1c05b0fed 0x1cfc02d873c8807 0x2a0c02d8b908813)) (q (w 0x1ff402d87ec88a3 0x131e432806488af 0x1cf227cc01d0e59 0x1fa2288c47d090a) (w 0x9fc3fe451980b6 0x146e46a87f884ff 0x621bcc3790ff5 0x16ac4b843b18762))) (q (q (w 0xd261a488128a4f 0x14c615285270489 0x4d62f884670269 0x1a1a233c4a10c2d) (w 0x149c12344a18552 0x1cf4019873e8a4f 0x1606050811a8aff 0xe26292819f0711)) (q (w 0x162e2c583310a49 0x141e40a85070a25 0x2abc59886a90391 0x111c28341c99406) (w 0x46a283c8070e5e 0x10d4283411b8646 0x141e4bb84868647 0x210a191c3230e5d)))) (q (q (q (w 0xc8c48f45a7896a 0x1fdc220872e8be3 0xa9446143238646 0xab60f882ac8c4b) (w 0x1c742eb83131851 0x1912189c27504e2 0x7e423180e1004a 0x9ac6038245048e)) (q (w 0xc8a31ec22f11f6 0xc4e1898651962e 0xc4a337c4470e3d 0x1942008c66f0022) (w 0x44362431384ea 0xbe601e82f88023 0x42337c0330ebd 0x46189871f0c76))) (q (q (w 0x99a189c2710ca1 0xbe6117826905f2 0x235c1898b4300c9 0x13341c48baa8627) (w 0x162455588fd0836 0x1c844a786310646 0x1734189872d085a 0x4421a80110a7a)) (q (w 0x186c2598cee8023 0xc8c5ec85890b7a 0x173431b842d0e3e 0xc4e39084390e3a) (w 0x1d721c4c5951695 0x202220dc03303ae 0x8bc3cb8c371322 0x1941398b168a7b))))) (q (q (q (q (w 0x173229ec53d0b9b 0xcc1a4853d054a 0x112422087f90fd2 0xc8c0088313086a) (w 0x14f615283928693 0xc4e18984470691 0x1af21a4c9cf00c9 0x1c441b48b190776)) (q (w 0x134c31685891556 0x14d438f83130be6 0xc8a2e6c4f10646 0x173439184ed17b2) (w 0x19413986508b9b 0xd5c191462d9686 0xd5e29a83130592 0x1732328c8f312e1))) (q (q (w 0x1c722e6c3570c5a 0x1d42316c47d1856 0x2ccc01285b107d2 0x190449085f71406) (w 0xd5c17a87291752 0x18b400887150e4e 0xc4c2e6840f086a 0xd5c218871a86af)) (q (w 0x103c61685cd086a 0x10d439143578b9a 0x17341ab8323089e 0xcc0eb87ea86af) (w 0x10d4227881f0ff6 0x2eaa227c3570022 0x7344f88239026a 0x9dc5e286cd021a)))) (q (q (q (w 0x179c31388ab0b2e 0x13b42978b25064e 0x4422787230e5a 0xc8c1ab800d0626) (w 0x1e4417a8792821b 0x9de313820e826b 0x106a193c4a70e7d 0xecc008831319a6)) (q (w 0x106e1ab84350882 0x5245ec84e71655 0xecc4838323021a 0x30b400883570882) (w 0x106e21a841b0faa 0xecc20d834f00c9 0xd3e1ab84350882 0x11bc27384b1057d))) (q (q (w 0xc4c00688ff09f6 0x1c6c086871d05ea 0x1cb4318853500ca 0xf82086c357069e) (w 0x16f4112860f070e 0x17642cd859d0b16 0x14d4269858d0416 0x2acc191420b8c62)) (q (w 0x4342b3820b0d9a 0xc4c467800d00ca 0x4361ab834f0e5a 0x1cb4086823f06a9) (w 0x436008834f06ae 0x4408681d71855 0x461a783570e5a 0x1124396410d887a)))))) (q (q (q (q (q (w 0x233a105c01106ae 0x82c112c4490862 0x1e4a008c011021a 0x3c0c0410d9192) (w 0x82e14187a28303 0x1e8a141c2ab0e7d 0x133c46f43139192 0x12cc06b43238b2a)) (q (w 0x540c040d7862a 0x331a1a7c3b10303 0xa54663435583e2 0x8f611e83b086af) (w 0x1921d8cb570ebd 0x314123427184e2 0xb2c13140c58bea 0xcc489800884c7))) (q (q (w 0xd46008835087c3 0x18fc62c85690d55 0x177c05380ad177a 0x180445e86050b52) (w 0x29e11782b11776 0x29c30083991319 0x177448040ad8562 0x19220dc61b0b42)) (q (w 0xbc032413f827e 0x113e02d8792805f 0x1e52196c5370659 0x113c3d044b180b6) (w 0x1e0a227c443086e 0x33c032452f8a6e 0x16445b1861c819f 0x162e21a87148a6b)))) (q (q (q (w 0x162e2c584110f29 0x192226c47d0899 0xa944b940c38186 0x8ee11d80648b2b) (w 0x7cc3578215048d 0x136210ac2e105ca 0x7443ef45cd88e6 0xa840ed82e512e2)) (q (w 0x456245811483b7 0x19215ec2bd00c9 0x9cc032415782ae 0x95612a806484e7) (w 0x19212cc25900c9 0x32c032425784ae 0x96e12d80648197 0x19212ec25d00c9))) (q (q (w 0x2ec03240cd819a 0x30606080648177 0x192063c0c700c9 0x9bc032425184a2) (w 0x56e0ad806484df 0x192126c24d00c9 0xadc03242398472 0xae615c8064856f)) (q (w 0x1920aec15d00c9 0x584032415f82be 0x9e611f827882c3 0x1920b1c23f02c5) (w 0xb04032424f849e 0x176645180648583 0x1922fbc6a500c9 0x2534032462d9332))))) (q (q (q (q (w 0x1a2e36680648cf7 0x192346c9a500c9 0x236c0324695934e 0x1abe59f80648d4b) (w 0x19235ecb6100c9 0x2dac03246c59726 0x1bce5c180648d9b 0x192325c64b00c9)) (q (w 0x2b3403246fd975a 0x1c4e4e380648e17 0x19238bcac100c9 0x328c03241a18342) (w 0x180e30180648e67 0x19204bc23f012d 0x5b40324207840e 0x1cde44a806482db))) (q (q (w 0x19214fc29f00c9 0x11e403244c38986 0x1d3644e806488f3 0x1921a9c35300c9) (w 0x13403241218242 0x1d4e3b48064809b 0x19237fc6ff00c9 0x2fc032410f821e)) (q (w 0x94e1298064817f 0x19215fc2bf00c9 0x22ec03240d181a2 0x1da664b80648eaf) (w 0x192205c40b00c9 0x15d40324773913e 0x8fe11f89248aeb 0x192083c10700c9)))) (q (q (q (w 0x7403241bb8376 0x1e0e55c8064803b 0x1921c0c38100c9 0xd7403244f989f2) (w 0xcde19b806486bb 0x2a9a032c1b500c9 0x1fb20dac2fd1172 0xc1a17ec7f30022)) (q (w 0xb5c342430789da 0x191432f80e305aa 0x19dc12542d5800e 0xe1428642d78166) (w 0x20ca1c2c5730b4a 0x1214053465f8ace 0x12e405684d6814f 0x1214300855d014e))) (q (q (w 0x19bc3ae40a78562 0x17bc11c85c8815b 0x8e415b825a8563 0x128614c84a089af) (w 0xefe37183bf0c89 0x1b4424d88fd1261 0x19be22387f28abb 0x19de063826f04b9)) (q (w 0x186a27ec1d509f9 0x186e2e985ed099a 0x962004c0330011 0x216c16a45bb8b76) (w 0x16c41f4826b04ce 0x1e36204874a8da3 0x9aa2c0c5810245 0x1ca206dc16f01b6))))))) (q (q (q (q (q (w 0x20123d4c2f514a6 0xc9e15282a3064e 0x25c43d5c3830ad9 0x1aa23d6c2a50c02) (w 0x137c26c83c1096e 0x1ec64c1875e8f5f 0xa9439f84671009 0x652233c2930546)) (q (w 0x111c40147b3843e 0x1ee639987fa8f6b 0xc82332c6651005 0xb84477832184c6) (w 0x199440347bb8166 0x1ef661483cc8ccb 0x188a2a8c5510ff5 0x197c55988630582))) (q (q (w 0x77c2ce436986d2 0x25fc39f41df92c6 0x30b40ef85910586 0x267c2a085710526) (w 0x154431385e70ef6 0x201c44c85e70c4e 0x1e5440180110ffa 0x1fea2a8c22f0cca)) (q (w 0x20141528795115e 0x2ea232fc6650aa2 0x11f42ca82a51272 0x20142a08c2d0fbf) (w 0x197c3da87f90aa2 0xda460b45519006 0x201c2f384c70b22 0x1f543de87fb0dfe)))) (q (q (q (w 0x18c422084490fce 0x443fe877b100a 0x154413986650f6a 0x30b440143699006) (w 0x9cc29487b8898f 0x131c3da87f91006 0x22a4403855106d2 0xb04061825686d3)) (q (w 0x7ec0ff88fa898f 0x32c5bc86ae83f7 0x1c0c069848283ff 0x1bac1688b3504d2) (w 0x95c3b98161045a 0x1e5441f829304ba 0x1d7a241c0cb03fe 0xa4c42841ff83fe))) (q (q (w 0x49c5af87028aa3 0x201409c88068cbf 0x1544428865f0506 0x1d7c24181ff0f2a) (w 0x3e4096844a83ff 0x9a438180d300ba 0x8ec37582d116be 0x95c3ca8161045a)) (q (w 0x7fc19e86af04ba 0x612225c3690bae 0x18d444d8bc10106 0x2d7c17187030422) (w 0x152c171408385a2 0x95411682d104ce 0x112c1ae815d00be 0x1fe46098086830b))))) (q (q (w 0x1c0c02e80830272 0x20140c2879516be 0x112c061835d0506 0x20e14981ff0fce) (w 0x6163bd810f100d 0x3e404880470dd5 0x30c093874d00ce 0x1bc0c288050506)) (w 0x84410f870307ba 0x20c3ea829303fe 0x8f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,8322211925),(6,163),(7,119860593524869),(8,2040039),(9,50583239294995),(10,119860593524871),(11,98531513046213137300832328),(12,119860593524883),(13,68726725288027),(14,138548733771828),(17,37936372719621),(21,56825601668094157741260933),(23,846777896961876020),(25,16979255381),(35,38053492270606577362077131387013767199),(38,6936804529715081805876),(44,3800421136337113251856),(45,8120885333),(50,127008962355252),(60,126455515504777),(62,1116958684795887703),(63,139102516093015),(64,2211045120614873819911350741155844),(65,4645201693189279463150778751287327),(67,8265105201110352314453),(69,7637744768020833730696),(70,7674552683927042113669),(73,27490945146916),(75,702645110458195989),(77,77380661434350473959882838),(78,10847144909993683369990),(79,6936696433976968110220),(80,121508518387858),(83,4612122915423555747869),(86,139102583947294),(93,84122639949876),(94,8265100695865148883040),(95,76473007604735745788543028),(96,117107988783156),(97,86321931657268),(98,37782916814587378608283698),(99,84122639835188),(100,47832111587335),(101,117108257234996),(102,86321663090740),(103,117108525670452),(104,8560320691626237272116),(107,633902378211985201339386552391),(109,27490542411783),(110,14967087201),(117,60480052314153),(118,127008962699471),(119,14362534021),(121,1026875697132175447),(122,633893310308999296356407574662),(125,563005484463398985),(126,1144000073769394261),(127,52232104517700),(131,117107988676660),(132,17047404641),(134,7822176160716235194408),(135,77078356084374783311233076),(137,130298906443812),(138,4612068857383009550348),(141,41875225674209645930340890209701494924),(142,67405731997284298554245260),(143,138554371768461),(144,76472970819325192528101428),(146,1153052362329948220),(151,609138438975003871660595593416),(152,10773348927599370608644),(153,463924642991120452),(154,7822320299544079278120),(155,2535568625731484541778777489375304),(156,140204712960188),(157,77380587354569825738973252),(158,5387052824447534465111),(159,527425932572828993108897931316),(168,10773132750418941878276),(169,10773348923201055662084),(170,5838782495),(171,95119098552372),(172,9076838540037728886919),(173,92919806599220),(174,125905424130100),(175,125905692565556),(176,125905155432500),(177,774711505958502453),(178,1026915284316102788),(181,140204712886445),(182,9335065904132461371444),(188,9408979005958091751510),(192,981900731069595794),(193,9408879931166014644392),(203,9408852910117939150934),(204,136354542985336),(206,981897982156013608),(208,1153060607123234868),(209,477438192128532521),(210,16643981372),(211,1139532216055480416),(218,454910295165534213),(219,47833453936662),(220,262470492148165809933201653809),(221,71939794170730649237487668),(223,7822077086474584399959),(225,954814803888209982),(226,1148557008704381135),(227,16644546680),(228,2535563673064633035546706011824169),(229,9408979015304679571509),(230,102266259734690),(233,102266460979345),(235,139102516478039),(237,8389042221),(238,53332622827537),(239,5192928284428498133166724539195554),(240,1153052362061512877),(241,32038784961280735921094660),(244,9445872513899338244253),(245,68725986951197),(250,47833655091207),(251,262474420308416722501153996804),(252,55528894382125),(253,7449518127),(254,3557064724),(256,725163654659670032),(257,631425288912419899384035377314),(258,31133566502751391032377417),(259,684629065969598492),(261,1134999475543580712),(263,77380661434359819607441570),(266,32039854985043497252724756),(267,4612122918174818156604),(269,17046364213),(270,114903864606728),(274,139104932757705),(276,1135030266232471759),(280,88255274563521079140515880),(284,12550823988),(285,12013690932),(286,9076816011044274528403),(287,76170222797034074375888946),(294,101716839407668),(295,103916265316404),(296,101715899752500),(297,5192923327529778987907505672716340),(298,846777896962129972),(299,846777896961998900),(300,828760198978109492),(301,846774597487591476),(302,846777896022474804),(303,26391433519140),(304,136347495620631),(305,213862125658156),(311,101716168220724),(312,136901614182452),(313,136901614051380),(315,77078356174465468966076578),(316,136351858360373),(317,3099179117818564100100),(318,4094124054),(319,1139537163924217958),(320,391858250309730311),(321,963856090553565245),(322,15033172016),(328,9445881518899099820187),(333,34088216305711),(335,55617007907890002828402740),(342,2150187988283678240505017424740391),(343,562979093835259945),(344,9408947487359112798260),(345,563000534983155748),(346,32039928803546089866297350),(347,103916399468596),(348,139100906020916),(350,103915459944500),(351,9445872497402972487732),(352,139100905775156),(353,1139514621251829917),(354,55616380669045303128760456),(358,7416280248647569932372),(362,262469282558110257122470051844),(363,46733271146501),(366,56630687899679),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(377,454917444944371785),(380,3173222820734786846741),(382,116556286443604),(384,97926681115942210632744964),(385,127008962617545),(386,136354543083640),(387,1040457421494190213),(388,1031444175731146949),(389,28412966872730374338822148),(390,262474421378372918072592973828),(391,1026932878649892996),(392,1026937276696404133),(393,9297915671219635134504),(395,1013398437112283152),(398,47834259333127),(400,32040223852353383504846852),(401,77380661434359820211380431),(402,90553089785612788869611320291454324436398567070154756),(403,8154424768003639320629),(406,1071983719337238694),(409,262474420013228283276961161222),(411,70126147105804338179899444),(412,1787975784867209222),(413,9445804952204788637790),(420,56826302378620841930293300),(422,3726625148993387438100),(423,609134811680946110720869097650),(424,9187235201279215607848),(425,1139527816062410804),(426,262474118076943804446558969862),(427,2150187976193165593699170983927814),(428,222108462686237),(429,56630687973383),(431,9076843046387410395302),(432,140204444156073),(433,1837526928123871308),(434,2150183032292169968796332535808021),(435,923326993851793540),(436,117658012811350),(437,932334193106534532),(438,1153052362061488319),(439,9408974512256620175567),(440,986377388634980484),(441,1013394035576586309),(443,1010196854899893411803036221484),(444,1139536064412590180),(448,55615199843201665932361757),(450,9445777926760680521892),(452,9445881510652964102334),(455,116561655931021),(457,34088887427113),(458,8117504253867792375965),(462,56631426162767),(463,9408956492909435781240),(466,53331481927709),(468,309517050156008516231054852127),(469,68726725247029),(470,2080852),(471,631424986976031819071848169606),(472,117656133484597),(473,138552828133500),(476,7895967656007152246870),(479,8214638354832291268793422252752900),(481,68725986926609),(482,4021840607618468773892),(485,4612122914325319352373),(486,9335174023512558469304),(493,110016861721360227189096492),(496,47834460299284),(497,139652204798039),(508,954848891298807869),(513,139652339761273),(516,963886878959804444),(517,8117526774614708133940),(518,4612140932571314167849),(520,92365487005736),(521,1144052850327527509),(525,5192928282312582728862953171296348),(527,1135030266232471708),(550,6198669012051983769640),(551,1013420428351954984),(552,8043744303019680432249),(555,1035945576267456614),(559,52232909922324),(560,9150593935603999105109),(561,222108462866476),(563,77379960331966627763953717),(565,307041169708493863709275947036),(566,9408852908469007302810),(572,9334881253798960111668),(579,563003285775695901),(580,70126147164364328548991125),(582,140203236565158),(583,77380587539208613629698068),(591,218258896773124),(592,1842040974185308206),(598,9445881522748061950049),(599,53332622778385),(600,963862687354888232),(609,611612505554079163135789662260),(610,32040039506532928642973726),(611,9334881261495541506100),(616,116554071703602),(619,842263300809064500),(621,122609573044316),(624,15571148963),(625,7181492294),(629,136347495702615),(631,15436906723),(634,37782953708079925550268453),(635,9335174023512558469308),(636,16912449588),(638,55531914272813),(641,1139536614974365892),(643,4612122919823280144413),(648,954848891298914397),(649,139644487041111),(650,563017030140862524),(652,1008922872884494423),(653,1139533865389334624),(654,463922444773285961),(655,129757876101284),(658,1071984270166769830),(659,563009331076177940),(660,140204444524728),(663,1148544913673625776),(664,68726724927524),(666,77380661420849021664755887),(669,12013199391),(670,68723637919785),(671,140204712886334),(676,123151745474598),(681,68725986926665),(682,17047412949),(685,7181492262),(686,9408979024652139208824),(687,414377899861377029),(688,98531217785703672605704233),(689,32039854985043497118433302),(690,1148545463832297670),(694,1639370194458083372),(695,1639378441399271468),(698,1044961022799355956),(702,1148557009711014095),(703,1139528367697264668),(704,56826376431345253139759244),(706,959350839779713096),(707,201218077605934),(709,136900472741928),(714,68725651185684),(716,17614299425299583302709274226899624006),(723,53332421566486),(730,385046),(732,1153061708313116883),(733,1112490274037334068),(742,68725987065947),(748,9445872513898733871156),(753,1139538264174731440),(754,58830650777673),(757,9335160511064878801074),(760,17047691479),(762,563009333827764284),(763,851275997957562420),(764,12396648917279309365264),(769,9445881522747390451764),(773,1153061709118496863),(776,5838544903),(777,4095528490424430804996),(781,1153061708313092311),(784,1153061708313116862),(785,8265145769249046364316),(786,10201571381),(790,633901771609009806824627011636),(793,109414628007944),(796,213856219611140),(797,10201342039),(798,3911164655021572136998),(799,218254266122244),(800,454914145604149268),(801,1751958533056086060),(802,222652312633348),(803,3318039),(804,224851335888900),(805,7748326147773932134452),(806,1139534415615606868),(807,414377898989232148),(808,563009333827641380),(810,8389115963),(811,3252501),(813,3318037),(814,247606748421128088847904817158),(816,32039854985043497118449708),(817,118780872928278789386240038),(820,216195324652363781),(821,3252517),(822,77380034150447230279761988),(823,1013426474659545172),(824,3350821),(826,131398552559657),(827,6936736970222039244852),(828,563005485268770869),(829,828760199582089268),(830,1769972931565568044),(831,1751958535203831884),(832,1783483730447679532),(833,1769972933713313868),(834,1819512527466643500),(835,1842030525603495980),(837,1139514621251829812),(838,1022420481855488052),(839,80273342496875),(841,9408884439714115485872),(842,1022418281489924148),(843,129757876101316),(844,3911115110478942560300),(845,126455716831366),(847,3252551),(848,83569394024535),(849,3318087),(850,64382089098034530724585524),(851,141304224743544),(852,1824016129241759820),(853,1783483732595425356),(854,756685010740740136),(855,8449455555407921709108),(856,16912310364),(857,68725986992205),(859,3318097),(860,9445881505696973373481),(861,309517049787042102961060036652),(862,968358592548855860),(863,32947139744644019507281964),(864,10201260085),(865,136347495620658),(866,689132665597231156),(867,4161134631),(868,1026900988382969956),(869,4575283464424686755886),(870,1148557008569606196),(871,9335169515514951745656),(872,2150190463257025656665731691233284),(873,11274780712),(874,900800198816596040),(880,954843394345042004),(881,32038674240281149647765508),(883,1134987379439861884),(884,139647775719556),(885,963850593599782998),(886,1035908187637710950),(887,83572682702980),(888,1008886589873487968),(889,7859141735599247138868),(891,9150125549145910059081),(894,959351393092788276),(898,1769972931901112364),(901,1031417233669251124),(905,1153060607525888052),(907,55615199843205515028537396),(908,54429382639636),(916,454914145604149284),(921,55615199843208263807606836),(923,1112492474402766900),(924,5838979091),(931,491567),(932,6912614447),(936,262462028818752161754506215428),(937,1139511871331786804),(939,4361203381411245748106015319760948),(940,80273342496798),(948,7859159753297231028276),(953,959370087072161844),(954,5838905375),(955,486444289657053225),(959,7748474768760792842387),(960,127008962617540),(961,1130504672546816052),(962,454900949786730537),(963,633902376145341799963143225382),(964,9408879935014238273736),(965,262468981064588178354757353476),(966,1117010369560412188),(967,9445872501254350430382),(975,15089819474207067652100),(979,1117012568181407864),(980,4612140928723895951396),(981,1639370194458222636),(982,13429792702690895503404),(983,122407650382624576988848159),(984,117653515968550),(985,22542538645512),(986,1013427574171172950),(987,12684951592),(989,262473514610207721656259248149),(991,1819512527668027438),(992,5838880799),(993,122105418945713875579994118),(994,9445804950009323200717),(995,56630687965263),(996,250093509938992619872183500836),(997,74357719601440902301991080),(998,1116972980930379896),(999,9445881522749001416890),(1000,1026935627428962436),(1007,8560320643241886785589),(1016,1148557008301646014),(1031,32989308690452),(1037,51682885386247),(1042,98531217821736868141146180),(1047,1144039663100141637),(1049,486445391383535689),(1055,491551),(1056,463922444504809545),(1058,3099179116718851145732),(1059,6308945939),(1060,563009333223923780),(1061,14227767356),(1063,463922444504735766),(1064,14362001468),(1065,8254898198),(1066,51682885394454),(1067,4161183766),(1068,2150175606465544499997794957099037),(1069,56631425908743),(1070,9334710100518767632471),(1071,56628405936150),(1072,47834460635167),(1073,1148557009912430812),(1075,9335034403677772824780),(1076,60480052568134),(1077,1121512865716142152),(1078,84120693276744),(1079,8053751880),(1080,84120693375048),(1081,1148557009174143191),(1082,8053850184),(1084,1564845),(1085,9408884439714182652111),(1086,4026867729),(1087,8388976681),(1088,833250051756556328),(1089,84119082664008),(1090,123705326469192),(1091,84119082680392),(1092,1648374095244804134),(1093,463918595274252310),(1094,109957673050184),(1095,1153061709319864508),(1096,140203236532443),(1097,1153060606586618013),(1099,140203236565127),(1101,1153060608197492924),(1104,13422362687),(1106,7896039713597162946600),(1107,110511187230806),(1108,84120693293128),(1110,1135028614817218715),(1111,55529364168745),(1112,123315045764145496264917068),(1113,2535563671553401951530278143426606),(1114,9335052421375286984858),(1115,1008862947822985257),(1118,4026966036),(1119,123151745474583),(1121,1245244),(1122,1121512867863625780),(1123,8389042196),(1124,68725987065941),(1125,15033172031),(1126,14227767359),(1127,139102583947416),(1129,1148557009174118615),(1132,4095654615407280095278),(1135,9445881522749001547998),(1136,10201260055),(1138,53331616145439),(1139,436900847076106313),(1140,959382182504931349),(1141,2150175607069564678940141260472351),(1142,310770916827136005),(1143,4026966052),(1146,463926289976598566),(1148,60480052248614),(1149,4161183782),(1150,140204712845519),(1153,95668787273862),(1154,139103724937380),(1155,1139528367697362984),(1157,436895898602676297),(1158,123151745196070),(1160,8388861981),(1161,562997787881611284),(1163,140204712829133),(1164,1148555905367113890),(1165,8389042224),(1166,9408979023552426246306),(1168,454914145604223049),(1171,70126147164337935236169813),(1172,9076816018191838306482),(1174,563017029335531597),(1175,1450046),(1176,1139547059529613432),(1177,53332488560657),(1178,486444291267928137),(1179,68726725247027),(1181,1148543810202173542),(1182,1143993476699529289),(1183,68725651431484),(1184,563000536661000252),(1186,9335092958719869878472),(1187,436895897662758932),(1188,1139538264443338916),(1189,382843355278901268),(1191,1139547611433074872),(1194,16912449599),(1195,53332622876701),(1196,309517049934656585198603714604),(1197,14966071388),(1198,8389115933),(1200,68727664525357),(1203,3557081110),(1204,77379812726483350856269976),(1205,138551150108828),(1207,14227767344),(1208,68727664902197),(1209,563000534983155732),(1211,68725852823612),(1216,1139536064413335652),(1217,3557081119),(1218,68723033915428),(1219,454910296507842580),(1221,68725987065885),(1223,2150158272886700121075516044279814),(1225,507949),(1226,9076870067985174544455),(1231,1153060609606852796),(1232,463918595878494230),(1240,495452589698654246),(1242,563009332753956893),(1244,8301827554674377588872),(1245,66497856797758229383905413),(1246,56631627399206),(1248,77380661402821425928437922),(1252,3557023773),(1253,14831853662),(1254,7047444454062500708488),(1256,382843355748802580),(1257,9445881522749001416894),(1258,1139540462862303411),(1259,60480052568105),(1260,53332488708127),(1261,441403896880578610),(1263,53332421550148),(1264,9445881522747390746814),(1265,53332421550111),(1269,56631426072617),(1270,463926292795433001),(1271,14362001471),(1277,68725986992208),(1279,8389484636),(1281,8389361723),(1282,68725651234845),(1284,4575283472122610548780),(1285,4575283472122610548785),(1286,90712461066248),(1288,32039854998555396720361488),(1291,4026900521),(1293,1148557008100319422),(1295,56629546958889),(1298,68725651152941),(1299,68726255484973),(1300,68726255427661),(1304,463926293332353097),(1305,56631426293839),(1307,59380540940356),(1308,55531578957860),(1310,4575283473772683313201),(1313,1148544913942175945),(1315,990910129817288852),(1317,1548350),(1320,68726255132717),(1322,8389091359),(1323,22542538678277),(1325,1148555359436914878),(1326,140204712886460),(1329,26391030702085),(1330,55531042119757),(1331,9408947493956987895931),(1340,32947139744651717431099436),(1341,1153049061915754605),(1343,1819512527466668073),(1345,981902380337037398),(1347,385065),(1348,491579),(1349,1024059),(1350,9408947493957323702462),(1352,454916894853079117),(1353,9335169515514481582200),(1354,1139540462862303419),(1356,56631627382820),(1357,56631627472937),(1358,62871780364736985262334088),(1360,1153060608197230779),(1366,4161232934),(1367,53332018831433),(1375,851249055224471620),(1380,393247),(1381,56628070391844),(1383,66498484090639526938181777),(1386,53331616145476),(1387,8389001261),(1388,756658070088278056),(1390,6913040431),(1391,563005485335814217),(1392,1067478469435760772),(1395,136347831435293),(1396,6912622639),(1400,9408902454662783434928),(1401,4026900497),(1403,130300517253180),(1404,4612140932572992053308),(1405,88255311515560969450618884),(1406,9408947490108965724358),(1407,5172623582532897679568312717508646),(1408,1139548160047980764),(1409,1153060609606852828),(1411,454910296508121096),(1413,130299040931908),(1414,53332488675359),(1422,83722024154955344087973961),(1427,4575283472122610548773),(1428,2150158270771006055183735801028612),(1429,454917444139032612),(1432,8389361709),(1433,68727664844845),(1434,4161085457),(1435,1153061707239112879),(1437,9335065933273747423377),(1438,9408884439714182586569),(1440,1153061709118496990),(1441,8389115957),(1446,1153061707440578750),(1448,140204712624221),(1449,46732801359901),(1450,5704687645),(1451,8389042207),(1459,7563957791726800871560),(1465,9150634525732254580777),(1466,9445881511201579065520),(1469,1139536614907412668),(1470,140204712960220),(1471,1148554810687815864),(1476,51131451678741),(1477,55528894308372),(1478,9445881521099734106289),(1482,262474420013228281626552745988),(1485,9408911461862038323398),(1486,1148545463832068262),(1490,15053020599040051159118),(1491,1842018980395655174),(1492,563003285440069692),(1495,51682885484566),(1497,41210611658986026705897795244264685713),(1500,563000534983090213),(1501,563000534513369133),(1503,68725181546525),(1505,1153061709319610556),(1507,136351858229289),(1508,140204712976574),(1512,9261373532570748764310),(1518,75319298277412),(1519,954875284611965093),(1522,454914145738465353),(1531,4094124070),(1539,5838782483),(1540,1918587496001439842308),(1543,14315123789751604518916),(1546,13429788187545255379012),(1547,1148557009912447198),(1549,9408852905719624155286),(1553,1022438075987951764),(1554,6510329933),(1556,14295171158),(1557,16711852118),(1558,16710811732),(1559,30829305680793252013326340),(1563,454896551270432809),(1564,8412679160296561352741),(1569,1008926177124515936),(1570,9445872507302469804233),(1573,1139532215585317016),(1578,454892702778335252),(1584,14610298741271156154444),(1589,9076870068535266394247),(1592,56629010014249),(1593,56628070391816),(1597,3394583752918373408805),(1601,1842030525804879918),(1605,463922444504735785),(1606,68726725238869),(1612,8389042212),(1614,495452590168531017),(1615,454917443333464069),(1616,454910297112125460),(1618,68723436593188),(1621,14942326625993236824068),(1622,68725584339012),(1623,563005484866117705),(1625,32038674262799146375233540),(1626,1819512527600959529),(1627,55528357437448),(1628,454917444138770437),(1629,463926292795170823),(1632,68726724976693),(1635,262474118076930293647676858374),(1641,6510272543),(1642,2150175607069896729350563697115180),(1645,279256165802909733),(1646,6912925703),(1651,8389484597),(1652,29139474292756),(1656,4058770141607484596265),(1662,1148544912062988454),(1664,8389492795),(1670,29140078370836),(1674,140203236565190),(1675,16912310325),(1676,14610384314611744284750),(1683,46732801286149),(1688,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752831 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2012033c23b04ad 0xee405f80c30506 0x1be14986af0e16 0x1bc3ca80471591) (w 0x20fc3af80830faa 0x4e440240478ebe 0x1eaa037c2930506 0x6cc6528cc10292)) (q (w 0x136425c85068107 0x1e543cb820b0e6a 0x61623a8858817f 0x6061f983f10301) (w 0x6ce21b843f0e41 0x1c7a0ffc5b71519 0xd76212820b887e 0x6cc1dcc43f0c75))) (q (q (w 0x2bdc28641b386ba 0xf76152852686bb 0x2d3205fc0bf0f45 0x10ec38a43f18c5e) (w 0x11d601d86488897 0x104622584110f2d 0x104620884290f29 0x1c52225c4a5159d)) (q (w 0xe6c4c544118822 0x18042ef84df090e 0x172c13b4483890a 0x1e945be831284ef) (w 0x1c52189c4110f26 0xc4c283c797085e 0x16c1a887a08a4f 0x1e421a8c4110f26)))) (q (q (q (w 0x16c3d084431082 0x1e5c293879507ca 0xc4e20887930626 0x672086c4110219) (w 0x1624448862f0f8a 0x16c3ca80ed0a5a 0x443d084110f26 0x16c21787948a4f)) (q (w 0x1e5a2a5c4110f26 0x2df429387a3021a 0xc4e189879b0f4a 0x1e4c00884b10f41) (w 0xe6c1bb45518822 0x18062c487a48b6f 0x19262fe8a670f49 0x1f7c32485670375))) (q (q (w 0x180429187cb0412 0x175427683130966 0x10443c987a308fa 0x19245be87a48c93) (w 0x1e5c29387a48c93 0x123a293c52d0c92 0x123e0588b530b62 0x96a324c42b0f2d)) (q (w 0x12f43aa465f845a 0x1abe21987148ccb 0x1e7456c83a90989 0x10443c987a308fa) (w 0x1c2e1e089fa8dff 0x103c18987a30dfe 0x1abc3c885270f36 0x1e945be84110f26))))) (q (q (q (q (w 0xc4e28383130cca 0x12c620887930962 0x110c1a8c3510f21 0x1e842c587970f2a) (w 0x1c52189c3130962 0xa8c32744b1888e 0x1e842a587148a4f 0xf442b44b18962)) (q (w 0x2eec3dd403d91f6 0x152e1528595045e 0x54c33886dd0ad9 0x16a4159890b0756) (w 0x2cc15284f10a2a 0x16ac5dd456d8b2a 0x1e4c15285150ada 0x1e44189846f0822))) (q (q (w 0x1ab22b6c4b10f2e 0x4bc63584690d7a 0x142430084ab02c2 0x17cc114852d0f02) (w 0x1c5425884110626 0x46a114c4ed0ada 0x46e20f838f0716 0x46c11485d50aa1)) (q (w 0x49c06186d30526 0x1e442b689330df6 0x17cc20f879708de 0x1c5420884b10626) (w 0x12dc25e83a88237 0x1d541c5c70b0453 0x43423787930f3a 0xc4c08d879b0822)))) (q (q (q (w 0x43625887970f22 0x267c2b885350d15 0x1dc426f83bb0c52 0x12c43cb831308de) (w 0x1e542e987a30bce 0x10443c9810d0012 0x1e4c05885268237 0x23f40ce438f8822)) (q (w 0xe3c39a84990952 0x1e8c189846f0236 0x1e4c08680090f2a 0xce415a410d8822) (w 0x43608687a48237 0x4342088433120d 0x12dc53c8136871f 0x1e8c3598b310eaa))) (q (q (w 0x13c43ce839b071e 0x43419e831308de 0x11bc26c84110f26 0x11bc26f87150626) (w 0x113c08641378626 0x1e52189c1370f2e 0x4dc3cb83130856 0x8a4464410d821a)) (q (w 0x224c29a82c2826f 0x674189c3d30aee 0x5e2c38016871f 0x29941ce89e31421) (w 0x10443c9879d09be 0x4343cc879b09d2 0x18a42f3838e873b 0xe3e2e9877111fa)))))) (q (q (q (q (q (w 0x1e6c1ce83c30451 0x11f446484b30306 0x10443c987a5067a 0x5ac0e641838f3a) (w 0x186c45a81050b22 0x41624c83f5099a 0x60c3d18629071e 0x19243b887550f4a)) (q (w 0x60e05981b482d7 0x297444984990339 0x67647e86290f6e 0x199c33f80ff11cd) (w 0x1ca4154802502a2 0x19e45d48a29080e 0x277c0ce87a308fa 0x4343cc81350f3a))) (q (q (w 0x10443c9816b0f22 0x54663d872881ff 0x3fe28380ff0f49 0x101415283e71411) (w 0x24fc504416b93a2 0x28220cec3e707fa 0x100427a85b308ba 0x5ac1218241033a)) (q (w 0xca4583416b83b2 0x1a7457d80010042 0xf9c1b186830ce2 0x2c1a0cec5ad1656) (w 0x2d20dac34b0732 0x195c34f8329000a 0x22417242419a32 0x90400083288113)))) (q (q (q (w 0x20941e48089160e 0x3464341869f0d6a 0x113c3ca4001995a 0xd443ca408981fe) (w 0x1e5a044c08901fe 0x1e540048089089a 0x226208879301fe 0x2fc02d84470f41)) (q (w 0x242458033081e 0x22439a84110f26 0x12741a740bf8e2a 0x83c27782b11252) (w 0x21cc30185890f9e 0x3fe26485d30afa 0x277c0ec84871411 0x137c1de83c10e52))) (q (q (w 0x1e643c88135126a 0x10443c9847f021a 0x1e52044c0890e6a 0x1e5c04480bf0d5e) (w 0x213c40140898962 0x19bc46740bf8fc2 0x25c38e410d8066 0x1f742f28818812f)) (q (w 0x101c17a8722826b 0xac61df86848483 0x10e41a7c447119d 0x8ec0ad885c86a3) (w 0x9bc362825704ba 0xa5c663438f8066 0xb740aa85b5054e 0xd43ae80df107e))))) (q (q (q (q (w 0x4ec316438f871e 0xe3a09dc2f50692 0x15fc09d87e70fde 0x24c4467826f02da) (w 0x4ee1a881871302 0x10ec38f807f0e55 0x2b209dc3510276 0x18d409d416d907e)) (q (w 0xa4c03f816c8277 0x1fdc138836082db 0x10e43b543519262 0xcc149883f06a2) (w 0xa4c428813b02da 0x10e4182413b8276 0xc1621c880282db 0x5b60b6834f1261))) (q (q (w 0x2041a7c43b0fcd 0x2a2434040818ffe 0x90c21d87e70672 0x2a64099814f0102) (w 0x216c38f8373146e 0x8bc0fc84e915d2 0x5b43ff83790276 0xe40208b068103)) (q (w 0x30bc16786c68073 0x60c05587b10072 0x10608986148073 0x215c33982cf0e09) (w 0x8bc0028095013a 0x61c01c834e800b 0x18d423340398e3e 0x32842d684fb0ace)))) (q (q (q (w 0xe4123843b0fce 0x4ec117871f06e6 0xe6040816d06f2 0xc3413283ed1341) (w 0x1f04056408185c2 0x8bc0b6803900fe 0x75c18240398276 0x43204ec039119e)) (q (w 0xe404e87b503ae 0x19340e287f6813b 0x30c09040ad8066 0x2cec25981c2821b) (w 0x2b459a8701025a 0xde44f6827f119a 0xcc04e80390112 0x28e436582b0815b))) (q (q (w 0x1ddc04980ab052a 0x7e445781510306 0x2241178c39069a 0x2c1a049c2f50ffe) (w 0x19140c7878b007e 0xd643948921077e 0x2a415382970222 0xde43ff8851015e)) (q (w 0xfe04e80390112 0x2a616782cb0561 0x63c0da411385c6 0x5140898a3d0243) (w 0xf9c65c8b2b09f6 0x328420385ad07d2 0x24c086873f007e 0x2b43ff87e705ea))))))) (q (q (q (q (q (q (w 0xe404483790be6 0x1c7c01fc43b013a 0x24c0eb88ce8127 0x197201cc039007e) (w 0x56c0eb403f845e 0x24c33b81d68127 0x1d2c401876b1392 0x14ec12d40939262)) (q (w 0x564413409d9392 0x21b43e684190636 0x95c02687730b8a 0x2740b2826f0e6e) (w 0x12ec06f89c90196 0x129c3a5876b0126 0x23f440189310066 0x20442bc85710c1a))) (q (q (w 0xa342f5404d8aba 0x174c5a087cf09de 0x1e9c49886231436 0x15740268a930d9e) (w 0x15c41c886070c12 0x24e47287ae809b 0x2764ac88e511d5 0x7c23a40ad95be)) (q (w 0x3022086c34b068a 0xd2c1a2801f0076 0x44e4aa88fa8077 0x4441c847d05f9) (w 0xcc403413b8a1e 0xda438f40338fee 0x1f520a8c5d7028b 0x126c5be8039086e)))) (q (q (q (w 0x26c4034159900e 0xe43ea409b8c6a 0x2220b6c4450136 0x171412b41838362) (w 0x5760ae80888363 0x70e05d823b04b1 0x1f32033c0bb00cd 0x223a0e2c0e501ce)) (q (w 0x743148a5d009a 0x75e25988c9009b 0x1cc08a80af0f3d 0x74c3a5808f0556) (w 0xd8c1dd8709024e 0x20b455784df1266 0x11402480f908fa 0x95c2e382390842))) (q (q (w 0x722022c0e7006a 0x114440847d105a 0x3446484bd096e 0x1362022c04d0ba6) (w 0x1daa024caaf098a 0x10a43f981d7008a 0xda4454842f1022 0x1362e08256808b)) (q (w 0x222039c05b1075 0x6b4044405f80be 0x202c68a8814811f 0x52440483150636) (w 0x63c05488fa815f 0x45634883010316 0x2bc20b80d90c72 0x32440681470292))))) (q (q (q (q (w 0x4520d6c22f055e 0x6b41f68639015e 0xabc64c81470292 0x8bc406805b0192) (w 0x4561fe84f4815f 0x15220d6c2ad11f5 0xdb430e41c982ce 0xa360a4865083af)) (q (w 0x2a0a156c5771885 0x9ea158c4650722 0x215c01e827b804a 0x1dc04f85808603) (w 0x1c0204fc1c1057a 0xaf6381870900b6 0x2e9433086710461 0xb9a118c47108f6))) (q (q (w 0x25dc2e642e7801a 0x1fc22087a6860b 0xdc41b584290dd6 0x1bbc373800d06ce) (w 0xc342198866861b 0x341b5836706e2 0x153c044434d8dce 0xb841218404869f)) (q (w 0x1b6c2318501182a 0x2abc56a86a91412 0x8bc0fc82f513be 0xa4c5a889348487) (w 0x264c55786e91412 0x1d6416888e5107e 0xc3437086c90dce 0x13240cb43518de2)))) (q (q (q (w 0x89621e8224832f 0x22191c5d10645 0x6cc08743619192 0xdb62ab86be821f) (w 0x77a1b9c2e70ead 0x18ac07f41df8c52 0x7560ea8a7881ff 0x22213ac2750111)) (q (w 0x89c04443798a9a 0x55e0ab8088844f 0x2221c7c5470111 0x14cc04443998a8a) (w 0xea629c8088873b 0x222115c22b0111 0x67c04442238446 0x1b60368088833f))) (q (q (w 0x222038c0710111 0x184044406980d2 0x56e0ad808880c3 0x2220bdc17b0111) (w 0x5fc044417d82fa 0x1ae035808882ff 0x2220cdc19b0111 0x9c4044426f84de)) (q (w 0x6a60d4808884e3 0x2220d7c1af0111 0x61c48140898356 0x5960c381648357) (w 0x9e20b1c18702c5 0x10bc4334187830e 0x341b3836b06e2 0xd4213cc6e7061a)))))) (q (q (q (q (q (w 0xc3437082f513be 0x310c1a686d50d92 0xd9c1b5837104f2 0x32ca13cc6ef001a) (w 0x9b413380d5046a 0x14c3ac830d85a2 0x5c40c8819300aa 0x50428186d50d1e)) (q (w 0x1a5c37683990a16 0xbb417385710a0a 0x1ba213cc2790dce 0xba422a80e91836) (w 0xe2c464434d85d6 0xd342178c4308fa 0xdc41b3868f0eb2 0x1b54376827906d6))) (q (q (w 0x150c29685410dc2 0xd4623989d8869b 0xd361a684290ddd 0x13621c5c15d0a11) (w 0x137c1e083bf8452 0x1a3c3748d150dda 0x9e41b9875905d2 0x306c21780e886e7)) (q (w 0xdcc37886e901d3 0x58a1b9c2eb05d2 0x58e282850903ce 0xd3417382ed06e6) (w 0x10a43ef86e083cf 0xb9c1a6838b04f2 0x79c0748c4305da 0xd9c1b5837105d6)))) (q (q (q (w 0x3a637486ef05d2 0x345437686b3026d 0x1b84621847d0dd2 0x3a436a81b30856) (w 0xba413c868f0eb2 0x3a61b5837106ce 0x4de36a84330ddd 0x5aa0f3c3990a11)) (q (w 0x159c298416b8266 0xdce2e88afc869b 0xb3402d84330dd5 0xf261528278859b) (w 0x121431f8a050d01 0x53c0a6827b012a 0x1baa1f3c8ef117a 0x101e4d083fd8852))) (q (q (w 0x24fc208c4851089 0xf9c20344198132 0x23bc0a784190d1e 0x13a4117885b117a) (w 0x145a0a7c27907f6 0xf240a781fb02ea 0x13a437882cd0daa 0x10a409e86ea829f)) (q (w 0xb9c0a7813f027b 0x4fe378827905d6 0x53e15988e90495 0x79c28281410699) (w 0x9e417682e70732 0x4fc2b286ec82eb 0x1b2437482e905da 0x1bb20f3c4d302ea))))) (q (q (q (q (w 0x5d436484d3027e 0x4fc1d481e6827f 0x4fc21d86f0827f 0x1044378413f801a) (w 0x8cc21d80270502 0x1e14206824b0b62 0xfec13c8149186e 0xeac47483dc82eb)) (q (w 0x53c0a0850b0ace 0xa9417581750d92 0x9e417682e7001a 0x6aa09fc3fd027e) (w 0x11bc09e414f8412 0xbac21d840b0de2 0x4f6173813f001a 0x4da09fc3990715))) (q (q (w 0x4f437084510e2e 0xdac1b8836704f2 0x4fc364826f001a 0x114209bc2e705da) (w 0x4dc23e86f1085e 0xd9c13c813d0dc2 0x4de006836b06e2 0x4f40df842f0dd5)) (q (w 0x2d458e803a827f 0x2ea40a580990556 0x1ca465786411242 0x266514847d05ea) (w 0x1bc404c84330da9 0x1a3c0df86eb027e 0x4dc13c813d0dc2 0x3a402d86ea826f)))) (q (q (q (w 0x1b8400681370d92 0x340744137827a 0x4f4370805b0dd6 0x19e437840e98d92) (w 0x1b8413c80e9027e 0x2dfa074c137027a 0x9d437481378b96 0x4f607487cd06f2)) (q (w 0x14a42a0816304e5 0x11f45f286e90d92 0x1bac37886d50dc2 0x10d422384490882) (w 0x1f3417682e704f2 0x1482074c13d01d2 0xbb42c484e105d2 0x4f62e883a90dd2))) (q (q (w 0x85a074c0e90ddd 0x4fe26f839b12ee 0x136200dc01b0989 0x4f43744163827e) (w 0x4ae09589b8827b 0x148429581ab0751 0x5d65a085890b7a 0x6fe11382230399)) (q (w 0x159c30b86a71071 0x1ddc23782931072 0x204439487850cf2 0x54a0f3c14905ea) (w 0x190c07186670006 0x1efc14a82a10c8e 0x9a40bb82470492 0x38e117826705f2)))))))) (q (q (q (q (q (q (q (w 0x1c720fdc47d0755 0x54a10bc72d00fe 0x4043bf4249804a 0xa061c3861684f3) (w 0x5fe197817f0a49 0x16942d08675069d 0x78e06a81e2859b 0x31e063815b04b9)) (q (w 0xb9e0c1869b011d 0x202c3eb831b10c1 0xba622087e90022 0x1d82113c2270305) (w 0x99a174c44905d2 0x9bc0b482eb8cbe 0x84c12f42ed84ba 0x146212fc14102ae))) (q (q (w 0x5540b4826f0ed2 0x97c0e687610472 0x7bc3be82cf05da 0x1d0212fc2e91022) (w 0x32c06187e907c2 0xa4c3a342ed814a 0x197212fc2ed04be 0xb7c39c8ae9035a)) (q (w 0xb3c1178393007a 0x204c406825f054a 0xba4408840f0a36 0xa401381fc835b) (w 0x7f614e880e8053 0x32640a080f70111 0x103c28d881304de 0x20212fc2e91022)))) (q (q (q (w 0x2024405863d03f2 0xd3c1cc83a90fae 0x3264463802504be 0x203413782a5045e) (w 0x2044207851b1026 0xb743b0408185d2 0xd3c1d487d71016 0x1f442c8859e84bf)) (q (w 0xa2420581cd15c2 0x55c07880a3115a 0xfcc11d877302ba 0x50405e80e91932) (w 0x6a402f807100d2 0x1fa4040825f035e 0x146c409877d00b6 0x205420782e91022))) (q (q (w 0x84414240818392 0x2bc3eb40818102 0x146c4098081087e 0x1fa420782e91022) (w 0x28e174881100b6 0x1e05c80070cb1 0x2be6038a5703ea 0x20440a848d02ce)) (q (w 0x16c3f4843f0fae 0x2f617488110146 0x2f44058171015d 0x1fa4040843f0fae) (w 0x28c174881100b6 0x301c52b8612815f 0x32ec0b889d71536 0x2bc4048081035a))))) (q (q (q (q (w 0x9b465b8462817b 0x196c31c80e10c22 0x2e660380b90ca6 0x105c16481ff1329) (w 0xfb406c87390966 0x59c0b78007108e 0x1f5a003c5d10172 0x148c18a8537068e)) (q (w 0x59c27f84e70a56 0x52c52b8027003e 0x17442c48007003f 0x2bc40480bd1016) (w 0x205440680a300b6 0x1e17488110102 0xb2c3718c9f1105 0xfb413582691666))) (q (q (w 0x20342d885a90b5a 0x16c207851b1026 0x1912013c2e91022 0x9b42d78463193e) (w 0x59c0fa8c0704d6 0xdcc2958b330fae 0x20440685bd0bba 0x2044207851b1026)) (q (w 0x20542c485d105d2 0x33f464f87d68147 0x8d40b38b330dc6 0x9a413688530b5e) (w 0x28c52d82c90e72 0x105c20a83150966 0x20440a880d004e 0x2044207851b1026)))) (q (q (q (w 0x118c556402785d2 0x9a051c21914fe 0x20445b880b117e 0x64456b8130804f) (w 0x18e432286670146 0x10fc3eb81f5101a 0x204c603805b0fd2 0xba4408840f0a36)) (q (w 0xc6c68a880a815f 0x283428440b9862a 0x1234276852d02ce 0x5c447680ae817b) (w 0xd1c17780bd1016 0x10fc3eb80b90102 0xba4408805b0fd2 0x2e640a80271012))) (q (q (w 0x59c0b8848d1015 0x1f5c05c8055015e 0x1fa40138809087e 0x2054174881100b6) (w 0xe0c1b640278102 0xf744b981fd0292 0x9c152824b1a1a 0x204c0d68081000e)) (q (w 0x103c17488110a36 0x9e1bc894e800f 0xa02040c379026d 0x310c2bb859b03be) (w 0x1df45a08589099a 0x2be19185e70ba2 0x14d205cc4cd1885 0x2f0c307868b070e)))))) (q (q (q (q (q (w 0x13ba05ec5e70aee 0x17ac4f082871542 0x13345a086030f9e 0x179c3be80bd1886) (w 0x204c28d85d311fa 0xb24638880a81b3 0x146c26689e11682 0x123c40440e18bce)) (q (w 0x1fa40588ce90292 0x23f40708c43122e 0x22bc40441318a36 0x1d0444981e90526) (w 0x3640708c430262 0x204c28d88fd0bce 0x2be1d480ae81b3 0xf4c2b788330fad))) (q (q (w 0x22f429a83390db2 0x224c3f482930586 0x310c1ba89170aee 0x8bc42d81f9020a) (w 0x23f42f3877d0e82 0x2bc40584e90ba6 0x386409851b01b2 0x245c0d380b9041d)) (q (w 0x2e62e988fd0efa 0x11bc2f582ad0c1d 0x2d4c058822d0c9e 0x202427780e10546) (w 0x1fa42e988fd0bce 0x146c06c80af0172 0x164416140af9026 0x123c1cc81df0e82)))) (q (q (q (w 0x1df405785710272 0x2e43f480d90ba6 0x13ba057c8130a36 0x4cc59340b18272) (w 0x2e627488331532 0x3861a7858902fd 0x10c0e681570305 0x5f41af404382f6)) (q (w 0x5c447c41318752 0x5400c80e8826f 0x1274248800f801e 0x25242f18bde802b) (w 0xa2c2de81bf0a0a 0x15c4006889b1606 0x139c33640198732 0xea42c681310446))) (q (q (w 0x5be2b881ba8297 0x5ee1cc815d0a19 0x1cb20bfc3090ae6 0x6b61d981a7885e) (w 0x80a0e4c52d0f89 0x7862c4869303c2 0x160c06985b91835 0x1ae409b826d062a)) (q (w 0x6a20f4c4c902e2 0xf3c00740438086 0x14ac0258c1a83eb 0x16242dc85d102ea) (w 0x12e2648b410b7a 0x3c1ea857b0b41 0x1fe2025c04b0662 0xb4c04e4175800e))))) (q (q (q (q (w 0xffc08641fd94aa 0x11f42a5410d8156 0x28cc330424b8cf2 0x172415c80b084bf) (w 0x13341fa86030f9e 0x23f431480bd001e 0x2c62e9800d0bce 0x58a05cc9df0171)) (q (w 0x1d6a136c2a508fa 0x38a140c7db0452 0xa5440b866111ca 0x264c171824303e2) (w 0xb2409a88fb05c2 0x116423789d316fa 0x16c25789330966 0x38e55786290be6))) (q (q (w 0x1b40938b67001d 0x1d0c38381050456 0x17cc00681350486 0x12b2036c8fd0c52) (w 0x1b2142c6290732 0x174c5aa828501c6 0xa4c45082e080db 0x1cec082800f1126)) (q (w 0x18a400688fd00da 0x90c3fd406d96aa 0x17cc02d806d0faa 0x2e2036c285026a) (w 0x1f543fd8aaf05ea 0xa1403680b10ffa 0x1eea036c05b0be6 0x23bc45e82e503a2)))) (q (q (q (w 0xffc0a987188173 0x8c456a8a3305ee 0x38c049876c81c7 0xa543df86810cd6) (w 0x90c57480b90542 0x9b441887e31052 0x57414f40b9845e 0xb8c3a48745102e)) (q (w 0xddc34381ef059e 0x1ccc14040e384de 0xe6c09f82ab01c6 0x137c26c8a0313fe) (w 0x7423e86b31662 0x3403680b904de 0x2e638b87fa80db 0x1152071c0bd001d))) (q (q (w 0x1cb2036c06d0bae 0x94594413584da 0x54e22d89da827f 0x11ac1658b890f85) (w 0x7e40a986610d52 0x1b2c51b4153845e 0xb84171833f052a 0x274c2c182c910d2)) (q (w 0x137c26c84b311a6 0x28cc179885b02a6 0x1fbc14287eb09d2 0x2ba431485f30ba6) (w 0x1fb43e980b1045e 0x28c4330423180da 0xc14165832112b2 0xa945a181db0aa6))))))) (q (q (q (q (q (q (w 0x3264012822f15d2 0xa944254243918e 0x60c03480e884db 0xa7c26b82230086) (w 0x9bc0e183990186 0xfe40b1428182ba 0x13f423141638a22 0x1aa425082e505c2)) (q (w 0x2b43ae428586c6 0xa142398a031662 0x1fac2748add1466 0x1de42a981630502) (w 0x8c43fa826d0fde 0x2b603687d30fda 0x1f9c118ccd30eb9 0x1c7403680ad04db))) (q (q (w 0x18a4057406d80da 0x32ac0fb40ad9026 0xb8416584630642 0x2be64c82a503b6) (w 0x260c1688177007d 0x2ac15284f10ec2 0x5ac419403f918e 0x202417a8a2909d2)) (q (w 0xfe0568c99007e 0x2cc416782f106d9 0x28144ae89410c0a 0xa043a082ab0916) (w 0xa12056c77d09e2 0x32bc2748add0266 0x2b440482f51452 0x24443b040ad901a)))) (q (q (q (w 0x5ae3be82810e82 0xfc05880ad0039 0x1154405805b0ff2 0x175c03687e90fae) (w 0x1b61378046807f 0x2b6107857d0029 0x1324006862f035a 0x15dc00740b18ba6)) (q (w 0xfa0d6c10502ef 0x5b446740b18162 0xfc02d80b10766 0xe604d80388163) (w 0x2ac21780af0e49 0xa9416b8ce7117a 0xec2057c0b1007e 0x2be05880af00b6))) (q (q (w 0x3fc47e80150031 0xfc00684f90c5e 0x10bc01f4015815e 0x15ec03d81ec8033) (w 0x187c0ab85ed001e 0x132431783f11382 0xa4416c407b8ba6 0x124c30d846d0b22)) (q (w 0x174c264862f07ea 0x3c1e78b748163 0x18bc1cc815d070a 0x17ec09f824081ff) (w 0x13a441987a90266 0x1c8c17a8a29195e 0x2c407f413f8e4e 0x1c44168892f00f6))))) (q (q (q (q (w 0xaa4155870f027e 0xfc39288c30526 0x1c6c00c8015015e 0x87200ac00d0032) (w 0x1e0c57d85350042 0x30c335829f0b76 0x159c2048d190282 0xe0438b8a990266)) (q (w 0xecc17a84e91066 0x9bc036816d0ff6 0x16c3ff877b0c5e 0x5422b87d50e3e) (w 0x5601f805b015e 0x174c264862f0159 0xfc217871c8033 0xb743ae403f802a))) (q (q (w 0x1f4c3f6803f0fce 0xc4c0074015802a 0x179c31488fd020a 0x10cc00a403f8ba6) (w 0x1c3c01f813480f7 0x1c8400a8b55001a 0x1ee00a842b00f6 0xa8c3fa803f0e79)) (q (w 0x54425800d054a 0x16c428403f80f6 0x1a8c372801680f7 0x2b7451987bf1906) (w 0xecc09c87fb09d2 0xcf403d8293054a 0x1fe43ff87fd002a 0x5d4390401780b6)))) (q (q (q (w 0x5e01f801680f7 0x54056c4450e3d 0x5e01f801700b6 0xeaa057c7750eb9) (w 0x2bc3f340b18ad2 0xd9200bc03f002e 0xfe4638c9903b6 0x1334099c6030bd5)) (q (w 0x43c05e84ef001e 0x43e2e988fd0c52 0x13e209ac157044d 0x1c42087c00d021e) (w 0x1ac435984d90452 0x10cc39285f308fa 0x10cc390410f821e 0x5c00a810f027f))) (q (q (w 0x59c5fb87c8821f 0xb840c181af0282 0x2b2416889e30422 0x1fe456e8a330ebe) (w 0x1b43fd84e904de 0x1c402d87fd00b6 0x54087834f002e 0x5e02d810f0e3e)) (q (w 0x43e00b842b0029 0x175c3c682831369 0x5c08780ac83db 0xd7200bc01500b6) (w 0x1c72056c94105de 0x43e00b80150866 0x1fa20fbc1630fe9 0x43e087801704da)))))) (q (q (q (q (q (w 0x13e047804f05cd 0x1c7400a8445021d 0x13340074015802e 0x23e02d87f8802f) (w 0x7c401e899306ad 0x260c1688ac9107e 0x45608a8940821f 0x243210ec94516f9)) (q (w 0x59c1d481130fbe 0x89e00a821d091a 0x18a430d81d7001d 0x1db2114c5e711fa) (w 0x143c1148831021e 0x541d485890ba2 0xbd408a85f48483 0x339c12587d71012))) (q (q (w 0xa941178c99118e 0x89e11382410497 0xea42e882290225 0x1624113832d02ce) (w 0xf2c3904113802a 0x10cc19e8113054a 0x1e3c0974113844e 0x168c2ce83d10562)) (q (w 0x52c25787030456 0x87425987fb05ea 0x1f543148bc911be 0x174400483b30ff2) (w 0x4be00a83a90b12 0x23c12583a90fbd 0x52e0898015025e 0x15fc00784990a7d)))) (q (q (q (w 0xb240e58b550656 0xecc3148bc9188a 0x72e00a83a90b12 0x72c15283cb00f5) (w 0x44e089814b067a 0x78443d83d5001d 0x18bc2648b410b7a 0x11bc07a414b9122)) (q (w 0x18bc44b8d15015a 0xbd408a80c481eb 0x1c7c09480f50ff6 0xa9464c88c70282) (w 0x1f5401c823f0766 0x8bc006814b00b6 0x14bc0f08b8c818b 0x16242e880c507b2))) (q (q (w 0x541d481130c5e 0x165c63540c5801a 0x8e40ab813d039a 0x1d4c23c80c70362) (w 0x174416080c3098e 0x57449340f584de 0x186c007411389da 0x45647e8629017a)) (q (w 0x12240e6823904b1 0x13b4032815d0262 0x44a094c3a9001a 0x45427c4113873a) (w 0xa6a0e5c5d10b12 0x2cc40ea8685126e 0x2b2404988e50d66 0x1f643b182d113c6))))) (q (q (q (q (w 0x137a049c47d1406 0x278c56484bd0372 0x1ccc3ad81d59192 0x11f450180931452) (w 0x11f4358811304de 0x24e2e88589022a 0x67415583bd0075 0x24843208ba907d2)) (q (w 0x1c6c39182f501f6 0x103c287809308fa 0x45423e86b10226 0x1c4201dc5d10b12) (w 0x1c8c514847d03aa 0x280c01d833d0866 0x162408a81130d62 0x340e5847d0ba2))) (q (q (w 0x1c8201dc015018a 0x162408a881302d6 0x3400a85d1018a 0x5f42fb81b08127) (w 0xea42c48b9d1736 0x88c0be81ae81f7 0x40435e416b8752 0xa7c0e6815b027a)) (q (w 0x2c1c028813502d6 0x30c07d8315066a 0xea413783810e82 0x17442c481151026) (w 0x1f5c04988090e42 0xec0068015018a 0x25a201dc03b027e 0x21c10880f50e26)))) (q (q (q (w 0x2d0416484b305c6 0x18a45e4812f017a 0x3400483b30bce 0xea401d80c50ba2) (w 0x8f409e4093802a 0xc1c0988b3d039a 0x13b4032815d0606 0x38607083a90ba2)) (q (w 0x1c7a05cc0b90fa9 0x44c02d80b9114a 0x278c0dc40b988fa 0x296c164875f05c6) (w 0x136426f84b30736 0x17cc35887fb1452 0x246419e847d1406 0x9bc038813502d6))) (q (q (w 0x44c05c805b0e3e 0xea401d80c5001a 0x23c049847d002a 0x15f4071403b8076) (w 0x67c094408f8c5e 0x3424680ff01c2 0x75a049c8910ba2 0x3c1ea81e10c5e)) (q (w 0x18bc047809306de 0x342c483a91122 0xec06280150ba2 0xc0413186528077) (w 0x1405bc025016e 0xc0205cc14d000b 0x1fd44638c99119a 0x162411481f70216))))))))) (q (q (q (q (q (q (q (q (w 0xec3f485d10752 0x13443f340c5802a 0x31601d822f018a 0xea40a587750fcd) (w 0x3400a80c50eba 0x9e40e640c58076 0x55c09883f701ca 0x31c12e81b1027a)) (q (w 0x212a070c0c304de 0x3ec19a80e10526 0x1744062826f0186 0x1c7401d800d002a) (w 0xea40a587e902c6 0x3142c481150fea 0xec00680150ba2 0xec3f4826d01c3))) (q (q (w 0x784305885481c7 0x37c16883d504d2 0x23c1b7875d08a2 0x38c448862f0126) (w 0x3843f383a90ba2 0xec0068015018a 0xc545e8861e8077 0x217c35c82c901a6)) (q (w 0x4a047c5d318e2 0x178428a40938156 0x78c1c940c5853a 0x260c168816910ae) (w 0x96a070c22f01b6 0x263a066c0cd1376 0x36c0c680d50652 0x1a7c11a8bf704fa)))) (q (q (q (w 0x86455786ab0cc2 0x278c41f88e50426 0x298c2af40db9592 0x8dc1f485b281c7) (w 0x2a607180a881cb 0x65207ac5530139 0x3ee132849f0cd2 0x278c55788e50d51)) (q (w 0x315423d82fe81ff 0xfa40498233080a 0xeca001c0030156 0xf140fd40ab82f2) (w 0x16c3af41019776 0x13741d180ea8217 0x10145d283430682 0x1a441f480930006))) (q (q (w 0x98c3438b9505aa 0xdc2ad81910286 0xb2c639885f02e2 0xe1178d27059e) (w 0xc3b28bc90ed9 0x103c16882c90076 0x23f405e80168007 0x5e2e986291436)) (q (w 0xb24006800309f2 0xabc1bf836c8007 0x8bc33c81fb1752 0x98c6074037854a) (w 0x3ac1548bb881d7 0x31cc0b881910042 0x11f41ed8ba88043 0x13642db84de81d7))))) (q (q (q (q (w 0xb3c16586870d66 0x44e2f9847d0d62 0x59c3b2848d0ec5 0xaa430281d90322) (w 0x1ac416880210226 0xc01b85f308fa 0x8601d82cb059e 0x26f447a8cb90649)) (q (w 0x5c44eb8a9b09d2 0x8c07280b48227 0x277c2ef845f09e6 0x137c1cd86610036) (w 0x194c17282ab09b2 0xb3c16582d104c6 0x28a42f9847d0d62 0x11f42078021144e))) (q (q (w 0xb2c1678003006e 0xb4408540038076 0x25413540038006 0xc465401b846e) (w 0x20a404784f88007 0x1d0a011c4c90043 0x9540af8311072a 0x11bc215842f178e)) (q (w 0xdd42eb836d0bfa 0x275c3b2408f87aa 0xa4c15282ab011e 0x17b4007802305ca) (w 0x160c2c485c10bba 0x13244e086210c3e 0x18bc00685d30fe2 0xb3c3af803b07e2)))) (q (q (q (w 0x16c16482d10596 0x13244e040238006 0x73c4f7862f0ba6 0xb24001805b0046) (w 0x1b8a001c2e3001a 0x1ac447d80c50126 0x53a011c5f308fa 0x204a047c48d112e)) (q (w 0xaba049c0d90c52 0x4dc22b4095845e 0x2d601d85830b12 0x366521821d0fc5) (w 0x39649b892d06d9 0x37650d80dd16f9 0x137c2fc83bd06ed 0x1a1434386b70d66))) (q (q (w 0x4ca085c47d1406 0x2f408a800f0c32 0x13e431488fd002e 0x26604c85f8825f) (w 0xb2416880dd0ed9 0x1d9206ec03b18e2 0x349c06e882301c2 0x164434540dd8076)) (q (w 0x4ce2e98139022a 0x37600680dd09f2 0x3843b281a30ec5 0x208a09ec03b1a4e) (w 0x155c2ac881919e2 0x4bc01d8003027a 0x342e980dd09de 0x1c7c08c8bb281bb)))))) (q (q (q (q (q (w 0x22f439f80d3014a 0x175c5aa818710be 0x2cda069c29300b6 0x21c17084b30592) (w 0xa4c06986cd0d16 0x1c0c006813916fa 0x16c001803b043e 0x1b4433140d38c52)) (q (w 0x13a42c38cb90dbe 0x34c3fd8a9b13ae 0x1ff43ff83b302e2 0x84c10c809301ba) (w 0x34e02d803b0006 0x31401181f3006d 0x8e23e8a251a4e 0x42c35b8a290131))) (q (q (w 0x87c1098a0314fe 0x11f451285f30d62 0xc011c023006f 0x8d407240998076) (w 0x1aec062c5ab0b62 0x287c13383a1046a 0x5c440688cb026e 0x1aa206ec2190e92)) (q (w 0x28a454d8113195e 0x5c43a480a301ba 0x34c04c880d1016 0x1db2069c03b0006) (w 0x3645e4883101b6 0x34c287803b011e 0x15dc19d40d980b6 0x234c30d84b3001e)))) (q (q (q (w 0x1624108862911fa 0x38416d82f881b7 0x37669388af1716 0x36c418881f09f2) (w 0x16c069800301b2 0x272c2ec40d98076 0x2d0406e84b3010e 0x23c2f386291302)) (q (w 0x3643ff80ab0766 0x16c069850f0006 0x21e01d80930076 0x48445940938132) (w 0x84c17a8729195e 0x232c66d40999452 0x21c055cc99054a 0x296a06cc0930076))) (q (q (w 0x15cc00785ed099a 0x1624076808f0376 0x28c0da86a881bb 0x38617a8189031e) (w 0x6c13382d504d5 0x40da818d00a6 0x13fc4c385af003e 0x143c17a80e10f52)) (q (w 0x28a410c880d00b6 0x1f5a000c48b08ee 0x1744000801f827e 0x37440480030b12) (w 0x21c02d87f901b2 0x6049803b01a6 0x20240008099003d 0x20343fc80d901ba))))) (q (q (q (q (w 0xec02d80870126 0x29ea000c0d30006 0x13c419e883316e6 0x660068018803f) (w 0x132431780210002 0x69a010c03b0002 0x4010858910e6 0xb3417d8b0a8043)) (q (w 0x1f5429784570226 0x26c01c898107be 0x843ff83b3057a 0x8442eb821f0426) (w 0x4317805b0006 0x224402540218076 0xe60de862f0b12 0xb6c18c86bb15fd))) (q (q (w 0x7a435c82c90596 0x84c392872702e2 0x18bc26485d30432 0xc01d842f0042) (w 0x10ac38d404b8002 0x12e000842f0096 0x2f1c12a802f02c9 0x17fc27283170526)) (q (w 0x159c1c8848b12e2 0x3c1ea85a10836 0x2464104852b0662 0x14b42de85c10bba) (w 0x22445a080390c42 0x175c02585890296 0x843178211001a 0x174c001803b043e)))) (q (q (q (w 0xad2017c0010992 0xc7c18c80c50666 0x5c427286b908de 0xb4405a85a08073) (w 0xe40cb875f0ae6 0x18bc108801f0ff6 0x1ffc10c82130042 0x175c15e83df00b6)) (q (w 0x115c01d8003043e 0x4b4443802f0002 0x87c2eb82bd00b6 0x426980030076) (w 0xbc02d871f005e 0x198402881b4803f 0x34040958a2905ea 0x47c3fd81ed191a))) (q (q (w 0x16843ea852d0ace 0x7c2c4852f0d26 0x842f9862f0422 0x16c3ff82190426) (w 0x175c01782bd07be 0x4001803b043e 0x160c16481368003 0x2332001c8d31436)) (q (w 0x84c07a401f8002 0x1d74017cac90043 0x8d421989610fa6 0x1fbc00f82670b56) (w 0xec00187f502e2 0xe000871d0002 0x4541e3809d0fe9 0x1adc2c183a1046a))))))) (q (q (q (q (q (q (w 0x287c13384dd184a 0x84c10c80a3026e 0x2b241688983043e 0x3400184b30eba) (w 0x5c42e980010fde 0x43f687e90076 0xe00087e904da 0x1fac2cf85670519)) (q (w 0x3d43e98a430a6e 0xb941eb82d30422 0x295400781db05c2 0x1fbc3ae84cf099a) (w 0x21f438080030b12 0x401d87e9054a 0xe606d896e803f 0x296c36b85dd0f59))) (q (q (w 0x52466d82c904c6 0x7c64c82a5012a 0x1fa43f780390fea 0x9b401d80030002) (w 0x8200fc0010fd2 0x865648a5510fe 0x1fbc21987d30eba 0x1f9c08a871d0fea)) (q (w 0x7c00185d10b12 0x401d87e9001a 0x1aa425c81dc8007 0x118c34080fb0b4e) (w 0x2cd41e18299059e 0x7e43f821f10fa 0x43f482310005 0x5540f487e68007)))) (q (q (q (w 0x43ae817105a2 0xe601d80030c5e 0x59c42a80d7036d 0x1f9c0aa87c101be) (w 0x18bc168871d085e 0x1fb42c485d10006 0x43ae80010072 0x22440e4800e8003)) (q (w 0x3262001c5890c5e 0x3a01cc8c70602 0x23f448e803b892a 0x2025c5d3122e) (w 0x90c39640878852 0x345c043871b0e4a 0x24e000800d0096 0x29544c9874901e9))) (q (q (w 0x120a04cc2d11592 0x264388409b8556 0x402584f90e4e 0x24c214871b0e4a) (w 0x1c82049c001001a 0x24e00080930852 0x154c56e8a510139 0x1094049409994aa)) (q (w 0x43c38840938002 0x143c0258d17010e 0x1c8205ac00d0002 0x2d404940c5810e) (w 0x26c00288c6816b 0x4c448c40059932 0x342c48a5b03fe 0x3a420e827881a7))))) (q (q (q (q (w 0x56c0cd8b9d066a 0x73411c84d704ae 0xb8414984a103de 0xfbc2e980d30592) (w 0x34e00680cf0752 0x34c0f8815705d5 0xa4c0678363013a 0x23941a885531326)) (q (w 0x2b2441f8a550e1e 0x1c9c38d891105a2 0x421284290e22 0x2d4049804b09f2) (w 0x10a4390800d0002 0x74400240938002 0x163938c991236 0x27600683a90295))) (q (q (w 0x24e00084230125 0x402580870e59 0x5c449d40b5801a 0x2dc391801b02ce) (w 0x3264463809b115e 0x1c9c00083fb054a 0x2d40498087012a 0x204c0558092816b)) (q (w 0x34000804b016a 0x402584f88157 0x1c42025c00d0156 0x12c04387270042) (w 0x21c38d404b8126 0x31400084250096 0x1cb2025c0010846 0x3c0008429122e)))) (q (q (q (w 0x24e02584cf099a 0x1c8439382430009 0x132404983fb010e 0x2bc2002c0010096) (w 0x128417240878752 0x21c392809915ba 0xeec523822b071a 0x33c25286f506c6)) (q (w 0x12bc472835109ba 0x1c44391809b0e1e 0x24c1ba84b30e4e 0x3c002817f0852) (w 0x402584cf099a 0x12c21484c90e42 0xa9465a40058002 0x19fc35486d70106))) (q (q (w 0x3c48b83751a2e 0xef400084cf099a 0x1426c847309ba 0x20e049804b0966) (w 0x1c4400287270041 0x245c04184f90852 0x12c26784cd001e 0x12c26480c50002)) (q (w 0x10a4212871a800b 0x1fda002c0050002 0x7c447d404b81fa 0x8543df82d305c6) (w 0x20e00288350d52 0x137c23d8ba5021a 0x116425e8005106a 0x21e002876f09be)))))) (q (q (q (q (q (w 0x46c049c2d10079 0x1dbc41a84b70d56 0x1404383bd09aa 0x24c5d34087955e) (w 0x11c45d2876f0106 0x21c26e84d9077a 0x1441a87f7155e 0x21e00287e48107)) (q (w 0x5cc0c940838106 0x6b4431405380a6 0x1cbc006863111fa 0x71c4494093886a) (w 0x18a447e81050f4e 0x3423780931076 0x247448b839e8127 0x20ec04cc00d0ba6))) (q (q (w 0x11bc3a5847f0fe6 0x11fc38740ab8126 0x9dc2668176816b 0x2de00688fd10c6) (w 0x9c13a80b50fee 0x24c05585cf08de 0x30a2013c0ab084e 0x11f4049c7f3081e)) (q (w 0x176a055c0271072 0x103c61640b5871e 0x1cb2062c47d0156 0x9c05580c5086a) (w 0x285c0fe8b42804f 0x1dac41680ab854a 0x3163f984250fc2 0x1fbc3e980ab0eb9)))) (q (q (q (w 0x11f424080c5084e 0x12040628431004e 0x79a055c02708fa 0x20ea062c7e109a6) (w 0x20e4062881d16fa 0x2ac013846f0866 0x1cba013c0930e56 0x10d4396846f016e)) (q (w 0x1c82013c0ab004e 0x24e013842d086a 0x9c408842f0e56 0x104c3fb40278126) (w 0x129424b800e8127 0x23f436780988157 0x31600681cc8133 0x17da069c00d0585))) (q (q (w 0x3434540d7801a 0x36e00686a481b3 0x83a070c00d057d 0x3410140e5801a) (w 0x3d600681d281db 0xa0207dc00d03bd 0x3405e40fd801a 0x42e00681be817b)) (q (w 0x782021c00d0085 0x34082410d801a 0x44e0068114820b 0x4ca00bc00d002d) (w 0xa8c0d2400d801a 0x136c3e741158e96 0x15dc06982bb0a6a 0x18a408287a71126))))) (q (q (q (q (w 0x174c41c85e711fa 0x454013876b16ae 0x50c07540d39076 0x24cc38441058566) (w 0x10bc0698810822b 0x139c4f540d38e56 0x6a403c81828233 0xa4c04b864e80f3)) (q (w 0x23f405b84f71896 0x1cb208dc4270e3a 0x46e08d81218c4a 0x2dc62580970c81) (w 0x1c8c090871d11fa 0x1cbc213871b0236 0x34c21880d3004e 0x200a013c0d3086a))) (q (q (w 0x25e11780270d86 0x1fcc03ec07d06c1 0x250433c8100816f 0x11f42ca80b3054a) (w 0x406463800881a7 0x186035806101d1 0x1b7433c8bbb01d5 0xf94117835b174e)) (q (w 0x8bc069406b854a 0x3942c7803a81a7 0x39648b85cb182e 0x1f62075c1b30fc9) (w 0x3ae0758529087a 0x46e013821b0289 0x512090c4d50b31 0x1104096c0270d82)))) (q (q (q (w 0x9c0a280af012e 0x9a42d38698815f 0x12d425c8204825f 0x4de0d9871a8267) (w 0x40209ec4470e39 0x25c008872500d6 0x9c0a2800908fa 0x4403588168203)) (q (w 0x514004847d012e 0x14a42ca8679004e 0x11f404b82750236 0x40401381450012) (w 0x2484082406b815e 0xa942ca83390db2 0x11f41f2806b063a 0x2bc01381450012))) (q (q (w 0x1ec22386c080d7 0x9c0a2809700d6 0x112429487d880d7 0x2403580d28203) (w 0x1c0578027028a 0x9e0138145025a 0x9c04b84470259 0x20a2035c083004f)) (q (w 0x16c10b409784fe 0x20ac00287fc815f 0x1ffc002883481a7 0x14943198c22820b) (w 0x143b7411b8a46 0x1440a412d8ebe 0x7d20a1c7f9027f 0xc9c52e414987aa)))))))) (q (q (q (q (q (q (w 0x536002872e8297 0x1b04013814f8e3e 0x1204698834482ab 0x128c01d41638782) (w 0x1e2404783888077 0xc6c3c341698c5e 0x23bc12488bc82e7 0x208400287fa82ef)) (q (w 0x52e149814a82f3 0x1f520bfc0010065 0x1439f4087810e 0x43fb41878e9e) (w 0x63e24088b0831b 0x5b60ba816d1009 0x552086c10d1681 0x10ec0004191885e))) (q (q (w 0x5540138807032b 0x65e0c8815502ea 0x65e0cb8143004d 0x4361e784cb0219) (w 0x1c02d843b0319 0x65e013819702aa 0xe317810d0005 0x231c05c80a7007d)) (q (w 0x2e60cb8c99014e 0x1fc6698d170eda 0x9c1fd850f032e 0x43e087812c821b) (w 0x9c287810d020a 0x9440d830a821b 0x961178247048a 0x9c0cdc0010805)))) (q (q (q (w 0x20d4087419d821a 0x4340ce840f0002 0x2c2086c0270a1e 0x12d434386a9031e) (w 0x9416584630972 0xfc0fc82a50072 0x2e4053822f15d2 0xfec013807f1a2e)) (q (w 0xb940e881768073 0xd8c3358c8311de 0x2ba41e0813318c2 0xfe25a84b9045e) (w 0xdf409084e902a5 0xfc02c83451266 0x8bc5748cdd0972 0xf0446c403f8636))) (q (q (w 0x12bc1f580590f8e 0x2ba401f8841193a 0x345c01c80970fc6 0x1fc11783fb021a) (w 0xec401cc197004e 0x21440a58806807f 0x10fc01c803f100a 0x541f1403982aa)) (q (w 0xfe013810d0072 0xfc01c8015100d 0x55200ac027021a 0x252a01cc0150852) (w 0x22401480b30282 0x3543df834f0c8a 0xf4170821102ce 0xb44564898304d2))))) (q (q (q (q (w 0x2ba441a815500e2 0x54002882b045e 0x1fdc0968027021a 0x540418005081e) (w 0x50a014c0270072 0x5420780290322 0x4fc0134015804e 0x10a4219806a8053)) (q (w 0x55421781550052 0x1d7c03f876c8053 0x201a01cc029004e 0xc9c402802914ba) (w 0xb441c987c10526 0xe41178029002a 0xf6168812c8073 0xfe00a80270a7a))) (q (q (w 0xdec2b0837f0695 0x6240c584170756 0x259c20c818f025e 0x1a1c35184b910be) (w 0x118c012827b028e 0x261404d82cf0596 0x25429e82a5118e 0xfc00a822f0192)) (q (w 0x5601c8ce707f6 0xa4012c43b02e9 0x201a00ac01502aa 0xa400a80398002) (w 0x5400083e3004e 0x8445644015804e 0x1b340378850804f 0x10a400e807f100e)))) (q (q (q (w 0x1104275401d802a 0x10a400e802506d2 0x532012c72d003b 0x9403f871f003a) (w 0x109c41c4029803a 0x3441d403f8052 0xfc00a842700d7 0x134c229403f8052)) (q (w 0xfe01f801d0366 0xc241e785930249 0xa4c2df85e904a6 0x18d45bd8b0101c2) (w 0xfc408849b0ae2 0xa600a80291072 0x39407d83b50075 0x15c42a0813916fa))) (q (q (w 0x7439786270b96 0x2d200ec0250052 0x1c7a012c01504e2 0xb1a014c01500da) (w 0x541cc80fd0aea 0xfe1648a1e8077 0x1a5412e82390075 0x17cc0ae826f0de6)) (q (w 0xee00a80cb003a 0x21c08280210259 0x50a036c01d087e 0x1614036c06d0876) (w 0x12840b1406f8076 0x161c36f86e50d06 0x12e425a8a1f059e 0x322c18d855b1362)))))) (q (q (q (w 0x12840c7407182e2 0x167c2b385ff0bfa 0x6ac2ee80ed03de 0x16241cb83a7075e) (w 0x123444b808f0ba2 0x14b403287891a2a 0x1d943b78767002a 0x103c21f8cd300e2)) (q (w 0xec037801d00da 0x1bc21d800680df 0x5d201dc03b00da 0x10ec036c40f19a6) (w 0xee01d8c290ed6 0x1438f863b0e41 0x1be01d872b0e5e 0xc39282dd0e21))) (q (w 0x1438f81370732 0xec395806f0e5e 0xc6c01f81728107 0x5a4317872502e2) (w 0x1bc09b833d0e3e 0x1cac39780050106 0x30412c403b8076 0x1fc0150476))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,1148545463832322273),(2,17114521721),(3,123155570753623),(4,8322211925),(6,1148557008570081332),(7,14631420108),(8,2040039),(9,50583239294995),(10,53),(11,1148557007630352436),(12,140204712927447),(13,2550308883),(14,15369674876),(15,4612163453320041930769),(16,4612163453319102406687),(17,563003285439914025),(18,1153058410315161640),(19,1450015),(20,125908443381800),(21,56825601668094157741260933),(23,309517049934562001359152160799),(25,139654957023444),(27,4612122914323977084969),(28,117661972242518),(29,16644874453),(30,8120877119),(31,117110337732755),(32,76473782453557428969046052),(33,574460400068223070638363279400),(34,5172628524015820398903995317010484),(35,8449572657244570042420),(36,2150175606163313081137780237082654),(37,1144030864054427741),(38,1130506872912248884),(39,70126183936239890450153512),(41,463910896545333255),(44,3800421136337113251856),(45,8120885333),(47,84121834545192),(48,110510717607976),(50,127008962355252),(51,846777895284269108),(52,84121834528808),(53,9335169519913131769908),(54,123155570679839),(56,4612149942521160081449),(57,139654620438613),(60,70126183868681498664402984),(61,15034138720),(62,1116958684795822165),(63,139102516093015),(64,140204444155944),(67,109959283654728),(69,7637744768020833730696),(70,7674552683927042113669),(73,1144052858045079645),(76,9408979024651468054648),(77,8389402653),(78,1148544913673740328),(79,52291945363584463420923956),(80,121508518387858),(81,1819512526862622758),(84,2150163224646672750107789388750866),(85,121510330744989),(86,70126146885093315647807548),(87,83571206201431),(91,1117009263874285655),(93,84122639949876),(94,9445881522749001277492),(95,74961296923356459604623382),(97,86321931657268),(98,12483674284),(99,6936804518167793008680),(101,117108257234996),(102,66497856856305024539598900),(103,117108525670452),(104,8560320691626237272116),(105,126451958202454),(107,103915527053364),(108,139100905914420),(109,7859141735599918260276),(110,77077544427637190095700009),(113,3394583755666279964677),(116,9798992004),(117,1121513417552461896),(119,14362534021),(121,1026875697132175447),(122,12483698833),(126,1031410636598706216),(127,14942340134597256880159),(128,9408960975064424808520),(130,8121049174),(131,117107988676660),(132,17047404641),(133,12483698728),(137,9408979023553499947060),(138,9150233644883486933065),(140,124801482539049),(141,40878588658345834001378909359690031112),(142,67405731997284298554245260),(143,138554371768461),(148,609136323244053498928696819752),(149,8301827553025110147208),(150,8120877086),(152,1108012517094187048),(153,31133566534280987074461769),(154,8560118007649551155240),(157,9298199461219823001693),(158,136904298889300),(161,123153423269974),(162,14362280022),(164,15101280465),(167,10201538646),(168,16711860310),(171,95118829191208),(172,1139534415145902166),(173,90718635196456),(174,125905154768936),(175,125905692565556),(176,125905155432500),(178,1026915284114505769),(181,1040432680737505320),(182,963854441219096662),(183,76473339781261803480842292),(188,125352446558294),(189,1062975419294580776),(190,127005338427432),(191,139102583947385),(192,117112150016204),(193,8560118009300698333224),(194,262472608211071983405937033245),(195,85770027843612),(198,14228070484),(199,15053106172381042024526),(202,140202833289337),(204,136354542985336),(205,14363033721),(208,1153060607123234868),(215,8560118009300832550952),(216,1022420481855356980),(225,828752501658509364),(226,9150553418602596302968),(245,68725986951197),(256,725163654659670032),(258,31133566502751391032377417),(259,684629065969598492),(261,117662040006742),(273,11879702568),(274,16980582601),(277,11879456808),(284,12550823988),(285,12013690932),(294,101716839407668),(295,103916265316404),(296,101715899752500),(298,846777896962129972),(300,828760198978109492),(301,846774597487591476),(302,846777896022474804),(303,2150190463257431507549504087113772),(304,136347495620631),(311,101715093651496),(312,136901613223976),(313,136901614051380),(316,7748474770410060284051),(347,103916399468596),(348,139100906020916),(350,1117010369560313872),(352,139100905775156),(354,55616380669045303128760456),(366,56630687899679),(371,70126183868674899044253736),(373,6936714443421701799974),(382,116556286443604),(390,32038342185375374189314052),(391,1026932878649892996),(411,70126147105804338179899444),(420,56826302378620841930293300),(423,15638011944),(424,68725987041311),(425,1139527816062410804),(426,262474118076943804446558969862),(428,222108462686237),(455,136904835899432),(460,15638241320),(466,53331481927709),(468,15638257704),(470,2080852),(473,138552828133500),(476,117111478034519),(479,37782843036624882242256927),(481,68725986926609),(486,9335174023512558469304),(497,139652204798039),(513,139652339761273),(517,8117526774614708133940),(549,64382863906313925882445969),(560,9150593935603999105109),(572,9334881253798960111668),(580,70126147164364328548991125),(592,1842040974185308206),(609,611612505554079163135789662260),(619,842263300809064500),(625,7181492294),(629,136347495702615),(631,15436906723),(636,16912449588),(648,954848891298914397),(649,139644487041111),(654,463922444773285961),(655,129757876101284),(660,140204444524728),(682,17047412949),(685,7181492262),(689,32039854985043497118433302),(706,959350839779713096),(757,9335160511064878801074),(760,17047691479),(769,9445881522747390451764),(797,10201342039),(802,222652312633348),(805,7748326147773932134452),(810,8389115963),(816,32039854985043497118449708),(829,828760199582089268),(830,1769972931565568044),(838,1022420481855488052),(842,1022418281489924148),(848,83569394024535),(891,9150125549145910059081),(894,959351393092788276),(921,55615199843208263807606836),(932,6912614447),(936,262462028818752161754506215428),(937,1139511871331786804),(953,959370087072161844),(966,1117010369560412188),(985,22542538645512),(992,5838880799),(1047,1144039663100141637),(1055,491551),(1060,563009333223923780),(1065,8254898198),(1077,1121512865716142152),(1079,8053751880),(1080,84120693375048),(1082,8053850184),(1084,1564845),(1090,123705326469192),(1092,1648374095244804134),(1093,463918595274252310),(1094,109957673050184),(1096,140203236532443),(1107,110511187230806),(1121,1245244),(1122,1121512867863625780),(1127,139102583947416),(1136,10201260055),(1138,53331616145439),(1141,2150175607069564678940141260472351),(1150,140204712845519),(1154,139103724937380),(1161,562997787881611284),(1168,454914145604223049),(1176,1139547059529613432),(1177,53332488560657),(1182,1143993476699529289),(1186,9335092958719869878472),(1187,436895897662758932),(1188,1139538264443338916),(1195,53332622876701),(1197,14966071388),(1205,138551150108828),(1225,507949),(1232,463918595878494230),(1254,7047444454062500708488),(1258,1139540462862303411),(1263,53332421550148),(1265,53332421550111),(1270,463926292795433001),(1281,8389361723),(1284,4575283472122610548780),(1285,4575283472122610548785),(1300,68726255427661),(1305,56631426293839),(1307,59380540940356),(1317,1548350),(1325,1148555359436914878),(1326,140204712886460),(1347,385065),(1349,1024059),(1352,454916894853079117),(1354,1139540462862303419),(1358,62871780364736985262334088),(1367,53332018831433),(1375,851249055224471620),(1380,393247),(1381,56628070391844),(1390,6913040431),(1391,563005485335814217),(1395,136347831435293),(1401,4026900497),(1404,4612140932572992053308),(1414,53332488675359),(1432,8389361709),(1433,68727664844845),(1434,4161085457),(1459,7563957791726800871560),(1495,51682885484566),(1503,68725181546525),(1518,75319298277412),(1522,454914145738465353),(1556,14295171158),(1557,16711852118),(1558,16710811732),(1589,9076870068535266394247),(1641,6510272543),(1642,2150175607069896729350563697115180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752831 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x10a037cc2b0075 0x5406b82b70446 0x8ac49e81ea8107 0x20c3a7896b00f2) (w 0x13c404080eb102a 0xcdc008801d0be6 0x57401f80e90872 0xec138838f01a2)) (q (w 0x2384445401d802a 0x1104437872500f3 0x4403785d707f6 0x1cba00ec01d0076) (w 0x9bc01dc72b0002 0x81a037c015003a 0x3a405d871d128e 0x29401882230086))) (q (q (w 0x1a5417780d90572 0x15c44a4817b0d1a 0x541cc815d003a 0x170c4ad84208063) (w 0x42c11c82590912 0x17c0738183009e 0x57426181290a22 0x7407e84330732)) (q (w 0x1a41734043802a 0x4a4021804f81d2 0x740e184330986 0x1cbc00a839902ba) (w 0xa4037803109f2 0x8ac08a4043802a 0x4a4027805f0306 0x11f40e184330fc2)))) (q (q (q (w 0x42e987f30e56 0x1bc01884f90086 0xa40ae801d0732 0x2b240964031802a) (w 0x7427c87f7006e 0xc441d8037802a 0x1be00e87f68087 0x30c16089d504b5)) (q (w 0x5400e846f0096 0x8b401e82668107 0x5406182c104b6 0xcfc08c850a807b) (w 0x3fc02489df05de 0x255c1ac84df0736 0x15c4041803d0e9e 0xf60438171106a))) (q (q (w 0x64c02a830d0259 0xf40a08acb00a6 0x126043883502e2 0x93c041ca950189) (w 0x5bc48280650b1a 0x542b8801d128a 0x1bc02480d280cb 0x10c41d843300ca)) (q (w 0x15c3d940438062 0x5406182ea8093 0x43b582d11496 0x2b9c3a54057803a) (w 0x74000805700cb 0x3c1e88a9c8113 0x3d406280f716ce 0x192c13c81270206))))) (q (q (q (q (w 0x3a4032801507ee 0x94412781c5008a 0x1c24044815f02c2 0x5c421987e10092) (w 0x3427c80dd104e 0xc400e80430002 0x401b4043802a 0xf43fb4037803a)) (q (w 0x147c069801d0002 0xb14386403d8ae2 0x30c3a980e901ce 0x6c0094089802a) (w 0x21c02980550c8a 0x28c02880890096 0x2b2c2ad8193043e 0x34c00087f702e2))) (q (q (w 0x163406c80828027 0x584009894502de 0x15c401e814102be 0x54219801d006e) (w 0x7145ee80f88027 0x15c093814102c2 0x124384883b0186 0x5c403280150fc2)) (q (w 0x13e441d80dd104e 0xc402180130866 0x1aa00dc015003a 0x10c009801b002a) (w 0xe440140138062 0xec00e80130037 0x41f14013803a 0x7405b8013003a)))) (q (q (q (w 0x89427c40138026 0x23141e64031802a 0x5401884f9003a 0x5400685f08063) (w 0xc4004814509f2 0xc600a80130bae 0x1c7446281010fed 0x5419e801d09e2)) (q (w 0xe62248012806f 0xe421886a10289 0x4c01b847d0bae 0x14a403740378062) (w 0x144a01cc01504e6 0xc401c847d0a52 0x4c1398435008e 0xa640174039802a))) (q (q (w 0x1c4438d87270552 0x9c438882d105c2 0x4c01c872f0a52 0x4e00a80370062) (w 0x4f2017c00902a1 0x6343f94031803a 0x743f48031006f 0x5412a40318026)) (q (w 0xf600a82588073 0x972021c01504b5 0x540674047802a 0x12e00a823a8093) (w 0x8e2029c0150499 0x541274055802a 0x19600a82c080af 0x19ea035c01501ad)))))) (q (q (q (q (q (w 0x541a4406f802a 0x22600a80da8107 0x682047c0150df9 0x543994095802a) (w 0x29e00a8602812f 0x11e2058c0150985 0x5420540b3802a 0x2de00a8772816b)) (q (w 0x13e205cc015020d 0x541a940bb802a 0x30e00a80c28183 0x135a064c0150195) (w 0x5413840cb802a 0x34600a815c819f 0x19a06ac01504dd 0x5404f4067802a))) (q (q (w 0x35e00a81b0813f 0x56a026c0150099 0x5402240d9802a 0x36e00a8156808b) (w 0x3f206ec0150385 0x5405e40e1802a 0x31e00a80c6817b 0x5a072c0150269)) (q (w 0x540064017802a 0x39e00a8112801b 0x205200ac0150199 0x240b6800d085e) (w 0x6439740098026 0x740048721119e 0x2601880bb0026 0x3443a0848b0159)))) (q (q (q (w 0xa4489878c801b 0x2940068447085e 0x15401c803d0526 0x13c02f81830216) (w 0x7406a80e101ba 0xe64068850f0026 0x66216803a801b 0x3400e80130e42)) (q (w 0x2c2014c0310012 0x18dc06780250886 0xa438f805b0e56 0x3441cc800d0e42) (w 0x240188013003a 0x50c21a88108013 0x36009807b000e 0x111c43882611115))) (q (q (w 0x740cd81450026 0x36004800d085e 0x34390801d0031 0x1e443a40198026) (w 0x3400c871f00b6 0x2601880130012 0x44006c1431021 0x4c4058721000e)) (q (w 0x100c21780138012 0x1ca00cc01d0002 0x111c413852d0006 0x24018842f028a) (w 0x1cba00cc0190026 0x64392852d0006 0x312001c0130012 0x111c3f0400980aa))))) (q (q (q (q (w 0x12c07440138e36 0xecc01789308033 0x1c84003800c803b 0xecc0bf801c800f) (w 0xa603081ae804b 0x1340a0846f0081 0x30c03280b30106 0xe623d8a908063)) (q (w 0x2e407480d9008d 0x240444041816e 0x261d4816b01ca 0x1caa025c06f02c9) (w 0xac0b2404d815e 0x13e21181588057 0x156211843b0e3d 0x592030c43b0e21))) (q (q (w 0x48c00a804303ca 0x10a00ac0030092 0xf2015c0030056 0x1c9201ec0030096) (w 0x444202404393da 0x35439540498802 0x10ec404404b819e 0x5e4410800119a6)) (q (w 0xc40e87630006 0x12a032c0030e46 0xa2037c0d5029e 0x23940c24029869e) (w 0x59c01480871266 0x1a2436f82211112 0x2b2456e82110cfa 0xa4c14b82a7016e)))) (q (q (q (w 0xa60828187107e 0x1ce0a280991075 0x50a014c0290259 0x3040398029009e) (w 0x2fa014c06500de 0x37c00384bb087e 0x13403f876b0876 0xa605d8029081e)) (q (w 0x82a026c555100d 0x20ba026c04d000a 0x278c5048a370866 0x1c01c8a331326) (w 0x9401d84e9085e 0xdc16880650002 0x43b780030052 0x29c2f540398052))) (q (q (w 0x23f405e8619001e 0x174c07380170c52 0x20ec28784ef002f 0xdc01280390006) (w 0x4b2012c0bb0052 0xdc23e8a29077e 0x1940828025009a 0x264c3a4825e8053)) (q (w 0xb4456483510caa 0xa40438adf025a 0x194082802509d2 0xe6217801a8053) (w 0x53c01481430876 0xa4453872a8053 0x30a404b8036809b 0x194012804d0fc2))))))) (q (q (q (q (q (q (w 0x32026c02900de 0x1cac401804d085e 0x128457940298052 0x136239818f0cc2) (w 0x13426c8b3119a9 0x2a2c56e8a330786 0x10dc003404d89d2 0xdc039c3b9009f)) (q (w 0x1a03cc02900b6 0x1e438d843b111a 0x1e6014805b006e 0xef410281330a39) (w 0x13a456f804d00b2 0x1a026c31b09c6 0x1e416e804d00c2 0xa402d8037004a))) (q (q (w 0x334c014404d80ca 0x13c02cc04d0ed6 0x1342308024809f 0x1114014804f006e) (w 0xda012c04d0e56 0x164003843b0dee 0x943f0872b0052 0xd41aa4025809a)) (q (w 0x19c2d880e904ce 0x264c14982970092 0xa6168883f1592 0x20fc0148293018d) (w 0x20bc0188187025a 0x9441a83ad0866 0x53c03788071042 0x10bc0a140298006)))) (q (q (q (w 0xdc2198087012e 0x53c014883d0852 0xc03788071042 0xa402d83ac8053) (w 0x10406b8c6a8053 0x20fc14983a90b12 0x1c7c06485d100de 0x34c0968001000a)) (q (w 0x2018c029004a 0xd6014803100e6 0x5f408b811b0eb5 0x3a403580f1011e) (w 0x144034805f0082 0x3541d485890012 0x1d942e880010192 0xc46698035004a))) (q (q (w 0xc466987310052 0x2421d80068013 0x158a004c0290002 0x130425f8b3315be) (w 0x2ebc42985af046a 0x2ec06f82d10f82 0x4393872300fe 0x1c6c020c7110006)) (q (w 0xd401480310012 0x1c0ca88c28013 0x2ec00482ab0136 0xa4000803100fe) (w 0xfdc13c80c48013 0x71407480db0262 0x114063804701ae 0x12c401883b0ba2))))) (q (q (q (q (w 0xbd455f872b0186 0x207421482fd0276 0x20e439584330fc2 0x1c2e8858901ce) (w 0x209c41d8803013a 0xbf2014c003004a 0xaac2428c2915f2 0x39c41c80290e96)) (q (w 0x10cc2c480070fc2 0x209c2e8881d013a 0x1cac401883b004a 0x2427580090006) (w 0x1dac01385a28053 0x162431788910292 0x20ec01288270752 0x2600480291022))) (q (q (w 0x110401980930a25 0x111c40a8435028a 0x20439780090bae 0x1fda004c009019e) (w 0x9639787e5087e 0x1f52013c6290129 0x21ac38e4029887e 0x10943f04031806e)) (q (w 0x16140148033800a 0x18ec38f40298062 0x9401880330052 0x175c4374025800e) (w 0xa64428025804a 0x9401484370e35 0x2a1c00440258062 0x205421481088053)))) (q (q (q (w 0x23ac26c40318e5e 0x1cfc2378297074a 0x2ec149802714ba 0x20fc4c988e50052) (w 0x1ffc3af82d10042 0x296a013c009000a 0x17b4187802d023a 0x2ac0078181016a)) (q (w 0x312007c0030192 0x22c0488077010a 0x3d45b3800f07a2 0x17401f80e88053) (w 0x2d2016c0f700c6 0xc3c1e880ab0302 0x273410680750122 0xb45b3802905b2))) (q (q (w 0xc06480cb01ea 0xedc1e8808c805b 0x112c0b28a5b001e 0xa402b81c10bde) (w 0xc00480c901f2 0x17400c803c801f 0x6600480f700c6 0x594147800b0141)) (q (w 0x15c43c802b002a 0x32407c800f00a6 0x592005c0030012 0x6400580ef013e) (w 0x7c10086f9005a 0x1cc43b387650192 0x1466980710e22 0x1fc05d809b067a)))))) (q (q (q (q (q (w 0x242eb8007004e 0x1601880250006 0x11043b5806d1851 0x109c6698144800f) (w 0x1c39087110e56 0x27b46164005800a 0x63417e87eb006e 0x9400280030012)) (q (w 0x1e09e8036800b 0x2e02a843b0081 0x1c8c39580110085 0x1c02a800b0876) (w 0x240028025075a 0x1e1fd80058006 0x1402005c4330e5d 0x2abc0518a0b0312))) (q (q (w 0x2407f8ac911ca 0x277c41a812d000a 0x1f94410882f00b6 0x3e00180050016) (w 0x16c41f480a90ea1 0x24840718a030ad6 0x2423e80231092 0x1f94417800f000a)) (q (w 0xc41a88210016 0x16c00d800d000a 0x2e00380051076 0x1441d805b0071) (w 0x1c01d800b000e 0x1f84219872a8017 0x200c003800b0002 0x1f4003800b0002)))) (q (q (q (w 0x1400580011022 0x84004400d800e 0x5c00ac839001f 0x2c000882d09de) (w 0x5200fc0070006 0x20b400f858901ce 0x1c00585d30002 0x1c00580010ed6)) (q (w 0x1c00580011006 0x3400580011022 0x4408807d000e 0x3600380050016) (w 0x1c00081990fc1 0x1caa00ac00b001a 0x2c000800d085e 0x64095401f800e))) (q (q (w 0xaf410885a1023e 0x18bc4988b3505c6 0x22440a485890186 0xb4406f89a1104e) (w 0xc000801b07ca 0x540028009000e 0x1dac006800b003e 0x1cac003800b0002)) (q (w 0x36003800b0002 0x740068bbf0f19 0x207400a82f5003e 0x1c002800b0002) (w 0x1e2f880018006 0x1c9c05d800f0e21 0x10c421a871b0e42 0x400884ef002e))))) (q (q (q (w 0x42168003000e 0x51431d807a800f 0x422480070bae 0x175c07981448017) (w 0x4003802f08fa 0x1d6a006c003000a 0x11f4586800d17ca 0xbc2eb814500f6)) (q (w 0x140058001000e 0x40038150800b 0x42238722800f 0x2001c003000a) (w 0x22005c0050886 0x2c009400993da 0xc00480050bae 0x1c92001c001000e))) (w 0x440018005088e 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h16 h27 h28 h32 h33 h44 h52 h56 h58 h59 h63 h64 h79 h91 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4128,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z300,(R u21 Z1456 21),Z2343,Z3521⟩,⟨Z650,(R Z1737 u33 33),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3907⟩,⟨Z981,(R u37 Z1912 37),Z2804,Z4004⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4147 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1205 u56 56),Z2222,Z3261⟩,⟨(R u65 Z443 65),(R u32 Z1511 32),Z2371,Z3647⟩,⟨Z722,Z1782,Z2641,(R Z3931 u12 12)⟩,⟨Z1026,(R u37 Z1970 37),(R u120 Z2909 120),Z4031⟩⟩,⟨⟨(R u1 Z104 1),Z1296,(R u108 Z2265 108),Z3322⟩,⟨Z495,Z1545,Z2400,Z3752⟩,⟨Z883,Z1822,(R u120 Z2684 120),Z3952⟩,⟨(R u85 Z1062 85),Z2022,(R u121 Z2941 121),Z4082⟩⟩,⟨⟨Z177,(R u27 Z1353 27),(R u37 Z2290 37),Z3428⟩,⟨(R u27 Z532 27),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u108 Z2462 108),Z3823⟩,⟨Z929,(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),(R Z3972 u79 79)⟩,⟨(R u85 Z1106 85),Z2059,(R u57 Z3112 57),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u108 Z2158 108),Z3198⟩,⟨Z372,(R u85 Z1481 85),Z2347,Z3546⟩,⟨(R (R Z670 u69 69) u79 79),Z1755,(R Z2591 u122 122),Z3915⟩,⟨Z990,(R u101 Z1934 101),(R u120 Z2837 120),Z4014⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1224 120),(R u108 Z2253 108),(R u120 Z3292 120)⟩,⟨Z466,(R u32 Z1515 32),Z2375,Z3663⟩,⟨Z816,(R Z1791 u33 33),Z2645,(R Z3935 u12 12)⟩,⟨Z1037,(R u101 Z1986 101),(R u57 Z2924 57),Z4038⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2269 108),Z3327⟩,⟨Z500,Z1553,Z2414,Z3756⟩,⟨Z898,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689,Z3956⟩,⟨(R u85 Z1069 85),(R Z2035 u56 56),(R (R u121 Z2945 121) u122 122),Z4090⟩⟩,⟨⟨Z181,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3489⟩,⟨(R (R Z559 u79 79) u91 91),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3866⟩,⟨(R u27 Z941 27),(R u101 Z1891 101),Z2770,(R Z3976 u79 79)⟩,⟨(R u85 Z1111 85),(R u57 Z2074 57),(R u121 Z3137 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2188,(R Z3206 u122 122)⟩,⟨Z404,(R u85 Z1493 85),Z2358,Z3632⟩,⟨Z690,Z1762,Z2606,(R (R Z3919 u12 12) u79 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u120 Z2841 120),Z4022⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4158,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1242 57),(R u108 Z2257 108),(R u120 Z3301 120)⟩,⟨Z478,Z1519,Z2381,Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,Z2676,(R Z3940 u79 79)⟩,⟨Z1041,(R u101 Z1996 101),(R u57 Z2928 57),Z4042⟩⟩,⟨⟨Z141,Z1328,(R u108 Z2273 108),Z3353⟩,⟨Z505,(R u32 (R u27 Z1559 27) 32),(R Z2430 u79 79),Z3769⟩,⟨Z904,(R u108 Z1855 108),Z2693,(R Z3961 u79 79)⟩,⟨(R u21 Z1077 21),(R u120 Z2047 120),(R u121 Z3036 121),(R Z4102 u63 63)⟩⟩,⟨⟨Z187,Z1435,Z2330,Z3496⟩,⟨(R u108 Z600 108),Z1723,Z2541,Z3871⟩,⟨(R u27 Z945 27),(R u101 Z1898 101),(R u120 Z2790 120),Z3982⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z3150 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1193 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3257⟩,⟨(R u1 Z415 1),(R u32 Z1504 32),Z2365,Z3641⟩,⟨Z713,Z1771,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3927 u12 12)⟩,⟨Z1016,(R u37 Z1959 37),Z2851,Z4026⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4165,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1268 121),(R u108 Z2261 108),Z3317⟩,⟨(R Z483 u12 12),Z1533,Z2387,Z3742⟩,⟨(R u85 (R u65 Z862 65) 85),Z1814,(R u120 Z2680 120),Z3948⟩,⟨(R u21 Z1052 21),Z2009,(R u121 Z2937 121),Z4047⟩⟩,⟨⟨(R Z162 u12 12),(R Z1338 u122 122),(R u37 Z2278 37),Z3417⟩,⟨(R u27 Z528 27),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3813⟩,⟨Z922,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37),(R Z3968 u79 79)⟩,⟨(R u21 Z1083 21),(R u120 Z2054 120),(R u108 Z3097 108),Z4106⟩⟩,⟨⟨Z288,(R (R Z1442 u91 91) u96 96),Z2336,Z3505⟩,⟨Z612,Z1728,Z2560,(R Z3897 u79 79)⟩,⟨Z959,(R u37 Z1907 37),(R u120 Z2794 120),Z3996⟩,⟨(R u21 Z1141 21),(R u121 Z2109 121),Z3168,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4130,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨Z333,(R u21 Z1461 21),Z2344,Z3522⟩,⟨Z651,Z1750,Z2586,Z3908⟩,⟨(R Z983 u91 91),(R u37 Z1913 37),Z2806,Z4007⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u120 Z1215 120),(R u108 Z2250 108),Z3262⟩,⟨Z455,(R u32 Z1512 32),Z2372,Z3649⟩,⟨Z723,Z1785,Z2642,(R Z3932 u12 12)⟩,⟨Z1030,(R u37 Z1972 37),(R u120 Z2910 120),Z4032⟩⟩,⟨⟨(R u65 Z117 65),Z1305,(R u108 Z2266 108),Z3323⟩,⟨Z497,Z1546,(R Z2406 u63 63),Z3753⟩,⟨Z894,Z1831,(R u120 Z2685 120),Z3953⟩,⟨(R u85 Z1065 85),Z2026,(R u121 Z2942 121),Z4084⟩⟩,⟨⟨Z178,(R u27 Z1355 27),(R Z2299 u173 173),Z3445⟩,⟨(R Z534 u12 12),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u108 Z2466 108),Z3824⟩,⟨Z930,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 (R u85 Z2745 85) 101),(R Z3973 u79 79)⟩,⟨(R u85 Z1107 85),Z2064,(R u57 Z3124 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),Z2161,Z3199⟩,⟨Z400,(R u85 Z1482 85),Z2348,Z3602⟩,⟨Z671,Z1758,(R Z2592 u122 122),Z3916⟩,⟨Z992,(R u101 Z1936 101),(R u120 Z2838 120),(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4153 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1227 120),(R u108 Z2254 108),Z3293⟩,⟨Z469,(R u32 Z1516 32),Z2376,Z3665⟩,⟨Z818,Z1797,Z2646,(R Z3937 u12 12)⟩,⟨Z1038,(R u101 Z1987 101),(R u57 Z2925 57),Z4039⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2270 108),Z3328⟩,⟨Z501,(R u32 (R u27 Z1554 27) 32),Z2416,Z3757⟩,⟨Z899,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2690 120),Z3958⟩,⟨(R u85 Z1073 85),Z2042,(R u121 Z3026 121),Z4093⟩⟩,⟨⟨Z183,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3491⟩,⟨(R (R Z561 u79 79) u91 91),(R u101 (R u65 Z1703 65) 101),(R Z2511 u33 33),Z3867⟩,⟨Z942,(R u101 Z1894 101),Z2771,(R Z3978 u79 79)⟩,⟨(R u85 Z1112 85),(R u57 Z2076 57),(R u121 Z3138 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1187 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨Z405,Z1500,Z2359,Z3635⟩,⟨(R (R Z695 u16 16) u142 142),Z1763,Z2610,(R Z3921 u12 12)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u120 Z2842 120),Z4023⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4159,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1245 57),(R u108 Z2258 108),Z3302⟩,⟨Z479,Z1520,Z2382,Z3689⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,Z2677,Z3942⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4043⟩⟩,⟨⟨Z151,Z1331,(R u108 Z2274 108),Z3412⟩,⟨Z512,(R u32 Z1561 32),Z2435,Z3773⟩,⟨Z906,(R u108 Z1858 108),Z2697,(R Z3962 u79 79)⟩,⟨(R u21 Z1078 21),(R u120 Z2049 120),(R u121 Z3037 121),Z4103⟩⟩,⟨⟨Z247,Z1436,Z2332,Z3500⟩,⟨(R u108 Z606 108),Z1724,Z2547,Z3872⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120),Z3984⟩,⟨(R u21 Z1131 21),(R u121 Z2100 121),Z3158,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4143,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1194,(R u108 Z2201 108),Z3258⟩,⟨(R u1 Z420 1),Z1506,Z2367,Z3642⟩,⟨Z718,Z1773,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3928 u12 12)⟩,⟨Z1017,(R u37 Z1960 37),(R u120 Z2906 120),Z4027⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4166 u63 63),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1271 121),(R u108 Z2262 108),Z3318⟩,⟨Z488,Z1536,Z2389,Z3745⟩,⟨(R u85 (R u65 Z868 65) 85),Z1815,Z2681,Z3949⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R u121 Z2938 121),Z4048⟩⟩,⟨⟨(R Z163 u12 12),(R Z1339 u122 122),(R u37 Z2281 37),Z3418⟩,⟨(R u27 Z529 27),(R u32 Z1608 32),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3816⟩,⟨Z923,(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37),(R Z3969 u79 79)⟩,⟨(R u21 Z1085 21),Z2055,(R Z3100 u122 122),Z4107⟩⟩,⟨⟨Z293,(R (R Z1445 u91 91) u96 96),Z2340,Z3506⟩,⟨Z618,Z1729,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3900⟩,⟨Z968,(R u37 Z1908 37),(R u120 Z2795 120),Z3998⟩,⟨(R u21 Z1142 21),Z2117,Z3178,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4131,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z336,(R u21 Z1462 21),Z2345,Z3524⟩,⟨Z654,Z1752,(R Z2588 u122 122),Z3909⟩,⟨(R Z988 u91 91),(R u101 Z1932 101),(R (R Z2827 u56 56) u63 63),Z4008⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4149,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u120 Z1218 120),(R u108 Z2251 108),Z3263⟩,⟨Z459,(R u32 Z1513 32),Z2373,Z3651⟩,⟨(R (R Z748 u16 16) u143 143),(R Z1787 u33 33),Z2643,(R Z3933 u12 12)⟩,⟨Z1031,(R u37 Z1973 37),(R u120 Z2911 120),(R Z4033 u63 63)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2267 108),Z3325⟩,⟨Z498,(R Z1547 u96 96),(R Z2408 u63 63),Z3754⟩,⟨Z896,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2686 120),Z3954⟩,⟨(R u85 Z1066 85),Z2029,(R u121 Z2943 121),Z4086⟩⟩,⟨⟨Z179,(R u27 Z1358 27),(R u101 Z2304 101),Z3449⟩,⟨Z542,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2485,Z3825⟩,⟨Z932,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),(R Z3974 u79 79)⟩,⟨(R u85 Z1108 85),(R u57 Z2067 57),(R Z3129 u63 63),(R Z4113 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4135,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1169 85),(R Z2168 u122 122),Z3204⟩,⟨Z401,(R u85 Z1484 85),Z2353,Z3604⟩,⟨Z677,Z1760,(R Z2593 u122 122),(R Z3917 u63 63)⟩,⟨Z995,(R u101 Z1937 101),(R u120 Z2839 120),Z4017⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4156,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,(R u108 Z2255 108),(R u120 Z3295 120)⟩,⟨Z476,Z1517,Z2377,Z3666⟩,⟨Z821,Z1799,(R u120 Z2674 120),(R Z3938 u12 12)⟩,⟨Z1039,(R u101 Z1988 101),(R u57 Z2926 57),Z4040⟩⟩,⟨⟨(R u65 Z129 65),Z1316,(R u108 Z2271 108),Z3351⟩,⟨Z502,(R u32 Z1556 32),Z2420,Z3765⟩,⟨Z901,Z1845,(R u120 Z2691 120),Z3959⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2043 120),(R u121 Z3027 121),Z4098⟩⟩,⟨⟨Z184,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2325,Z3493⟩,⟨(R (R Z563 u79 79) u91 91),(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3868⟩,⟨Z943,(R u101 Z1895 101),(R Z2776 u56 56),(R Z3979 u79 79)⟩,⟨Z1128,(R u57 Z2080 57),(R u121 Z3143 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4140 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1188,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨(R u1 Z408 1),(R u32 Z1501 32),Z2361,Z3637⟩,⟨(R (R Z697 u16 16) u142 142),Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3922 u12 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1957,Z2849,Z4024⟩⟩,⟨⟨⟨Z88,(R Z4160 u63 63),Z88,Z88⟩,(R u57 (R u27 Z1248 27) 57),(R u108 Z2259 108),(R u120 Z3304 120)⟩,⟨(R Z480 u12 12),Z1525,Z2383,Z3690⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R u120 Z2678 120),Z3943⟩,⟨(R u21 Z1048 21),(R u101 Z1998 101),(R u121 Z2935 121),Z4044⟩⟩,⟨⟨Z157,(R Z1336 u122 122),(R u108 Z2275 108),Z3413⟩,⟨(R u27 Z524 27),(R u27 Z1565 27),Z2437,Z3774⟩,⟨Z908,(R u108 Z1859 108),Z2700,(R Z3963 u79 79)⟩,⟨(R u21 Z1080 21),(R u120 Z2051 120),(R u121 Z3039 121),Z4104⟩⟩,⟨⟨Z284,Z1440,Z2333,Z3501⟩,⟨(R u108 Z607 108),Z1726,Z2548,(R Z3895 u12 12)⟩,⟨(R u27 Z954 27),Z1905,(R u120 Z2792 120),Z3992⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),Z3166,Z4122⟩⟩⟩,⟨⟨⟨⟨Z35,Z4145,Z35,Z35⟩,(R u32 Z1196 32),(R u108 Z2205 108),Z3259⟩,⟨(R Z429 u137 137),Z1507,Z2369,Z3644⟩,⟨Z719,Z1774,Z2630,(R Z3929 u12 12)⟩,⟨Z1018,(R u37 Z1961 37),(R u120 Z2907 120),Z4028⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4167 u63 63),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1280 121),(R u108 Z2263 108),Z3319⟩,⟨Z489,Z1543,Z2391,Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,Z2682,Z3950⟩,⟨(R u85 Z1060 85),Z2016,(R u121 Z2939 121),(R Z4049 u63 63)⟩⟩,⟨⟨Z172,(R Z1340 u122 122),(R u37 Z2284 37),Z3420⟩,⟨Z530,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3817⟩,⟨Z924,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),(R Z3970 u79 79)⟩,⟨(R u85 Z1103 85),(R u120 Z2056 120),Z3105,Z4108⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1449 21),Z2341,Z3517⟩,⟨(R Z642 u5 5),Z1732,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3901⟩,⟨Z969,(R u37 Z1910 37),Z2796,Z4000⟩,⟨(R u21 Z1143 21),Z2124,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z4132 u63 63),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3192⟩,⟨(R (R Z352 u69 69) u79 79),(R u85 Z1475 85),Z2346,Z3525⟩,⟨(R (R Z665 u69 69) u79 79),Z1754,(R Z2589 u122 122),Z3910⟩,⟨Z989,(R u101 Z1933 101),(R (R Z2830 u56 56) u63 63),Z4012⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4151,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1221 120),(R u108 Z2252 108),Z3291⟩,⟨Z465,(R u32 Z1514 32),Z2374,Z3661⟩,⟨Z814,(R Z1788 u33 33),Z2644,(R Z3934 u12 12)⟩,⟨Z1036,(R u101 Z1985 101),(R u57 Z2923 57),Z4037⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 Z2268 108),Z3326⟩,⟨Z499,(R Z1550 u96 96),Z2411,Z3755⟩,⟨Z897,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2688,Z3955⟩,⟨(R u85 Z1068 85),(R Z2034 u56 56),(R u121 Z2944 121),Z4088⟩⟩,⟨⟨Z180,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3488⟩,⟨Z547,(R u101 (R u65 Z1692 65) 101),Z2488,Z3854⟩,⟨Z936,(R u101 Z1890 101),Z2753,(R Z3975 u79 79)⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R u121 Z3132 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1170 85),Z2170,(R Z3205 u122 122)⟩,⟨Z402,(R u85 Z1487 85),Z2354,Z3613⟩,⟨Z681,Z1761,Z2594,(R Z3918 u12 12)⟩,⟨Z1001,(R u101 Z1938 101),(R u120 Z2840 120),Z4021⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4157,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2256 108),(R u120 Z3298 120)⟩,⟨Z477,Z1518,Z2378,Z3668⟩,⟨(R (R Z824 u79 79) u96 96),Z1801,Z2675,(R (R Z3939 u12 12) u63 63)⟩,⟨Z1040,(R u101 Z1995 101),(R u57 Z2927 57),Z4041⟩⟩,⟨⟨(R u65 Z130 65),Z1325,(R u108 Z2272 108),Z3352⟩,⟨Z504,(R u32 (R u27 Z1558 27) 32),Z2425,Z3767⟩,⟨Z903,(R u108 Z1849 108),(R u120 Z2692 120),(R Z3960 u63 63)⟩,⟨Z1076,(R u120 Z2045 120),(R u121 Z3028 121),Z4100⟩⟩,⟨⟨Z185,Z1434,Z2329,Z3495⟩,⟨(R (R Z564 u79 79) u91 91),Z1712,Z2537,Z3870⟩,⟨(R u27 Z944 27),(R u101 Z1896 101),(R Z2777 u56 56),(R (R Z3980 u63 63) u79 79)⟩,⟨Z1129,(R u121 Z2093 121),(R u121 Z3144 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1190 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨(R u1 Z414 1),(R u32 Z1503 32),Z2362,Z3639⟩,⟨Z707,Z1770,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3923 u12 12)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1958,Z2850,Z4025⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4161 u63 63),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 (R u27 Z1251 27) 57),(R u108 Z2260 108),(R u120 Z3307 120)⟩,⟨(R Z481 u12 12),Z1532,Z2386,Z3694⟩,⟨(R u21 (R u1 Z849 1) 21),Z1813,(R u120 Z2679 120),Z3944⟩,⟨(R u21 Z1050 21),(R u101 Z1999 101),(R u121 Z2936 121),Z4045⟩⟩,⟨⟨Z160,(R Z1337 u122 122),Z2276,Z3415⟩,⟨Z525,(R u27 Z1570 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩,⟨Z920,Z1867,(R u37 (R u21 Z2710 21) 37),(R Z3964 u79 79)⟩,⟨(R u21 Z1081 21),(R u120 Z2053 120),Z3052,Z4105⟩⟩,⟨⟨Z287,(R (R Z1441 u91 91) u96 96),Z2335,Z3503⟩,⟨(R u108 Z611 108),Z1727,Z2551,Z3896⟩,⟨(R u27 Z956 27),(R u37 Z1906 37),(R u120 Z2793 120),Z3994⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),Z3167,(R Z4123 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1199 32),Z2214,Z3260⟩,⟨(R u65 Z434 65),Z1510,Z2370,Z3645⟩,⟨Z720,Z1775,Z2639,(R Z3930 u12 12)⟩,⟨Z1020,(R u37 Z1969 37),(R u120 Z2908 120),Z4029⟩⟩,⟨⟨(R u1 Z103 1),Z1288,(R u108 Z2264 108),Z3321⟩,⟨Z491,Z1544,Z2395,Z3749⟩,⟨(R u85 (R u65 Z875 65) 85),Z1819,Z2683,Z3951⟩,⟨(R u85 Z1061 85),Z2020,(R u121 Z2940 121),Z4080⟩⟩,⟨⟨Z175,(R u27 Z1352 27),(R u37 Z2287 37),Z3427⟩,⟨(R u27 Z531 27),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3820⟩,⟨Z927,(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101),(R Z3971 u79 79)⟩,⟨(R u85 Z1104 85),(R u120 Z2057 120),(R u57 Z3111 57),Z4109⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1452 21),Z2342,Z3519⟩,⟨(R Z644 u5 5),(R Z1735 u33 33),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3906⟩,⟨Z972,(R u37 Z1911 37),Z2797,Z4002⟩,⟨(R u21 Z1144 21),Z2135,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
