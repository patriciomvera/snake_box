import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2733157 : Store4 := (node (node (node (node (node (lf 57349) (lf 828762948696850582) (lf 1612349146651181094) (lf 3539301)) (node (lf 85771907383428) (lf 1144019321196298414) (lf 1071986469257216176) (lf 117659824472116)) (node (lf 1026919682362613892) (lf 14966972615) (lf 141304358985967) (lf 1026919682362613892)) (node (lf 4228243495) (lf 139103053766813) (lf 3375413) (lf 4228243495))) (node (node (lf 13221798021) (lf 12685107355) (lf 15638257833) (lf 3482023)) (node (lf 18790662152) (lf 5839052807) (lf 1728691) (lf 2064508)) (node (lf 127005875314855) (lf 1728595) (lf 1157564759124410592) (lf 127005875314855)) (node (lf 3288670225) (lf 123710025195735) (lf 3350935) (lf 3288670225))) (node (node (lf 73735) (lf 8389107741) (lf 15906480301) (lf 3441021)) (node (lf 8117414155484147122316) (lf 745549) (lf 8523849851) (lf 8117414155484147122316)) (node (lf 101716168335525) (lf 119311441649815) (lf 3326231) (lf 101716168335525)) (node (lf 12282405043) (lf 1843297) (lf 3162443) (lf 12282405043))) (node (node (lf 44533509398537) (lf 1564735) (lf 140203773452495) (lf 123154966773776)) (node (lf 29139809902597) (lf 15906513101) (lf 1711436586065559612) (lf 29139809902597)) (node (lf 7315267629) (lf 16846151899) (lf 3424553) (lf 7315267629)) (node (lf 828761849185206420) (lf 15504023779) (lf 3277149) (lf 828761849185206420)))) (node (node (node (lf 1204359) (lf 136901614297269) (lf 128108608413863) (lf 3457383)) (node (lf 3691175943) (lf 175926021685296) (lf 1007715) (lf 139650057355316)) (node (lf 30239321546759) (lf 8781650092566125265038) (lf 1153061708313116862) (lf 30239321546759)) (node (lf 7449600047) (lf 139103053652125) (lf 3506485) (lf 7449600047))) (node (node (lf 4764803079) (lf 12550824091) (lf 136904835899561) (lf 3375481)) (node (lf 10537361555) (lf 127007486173319) (lf 3080313) (lf 139652339056726)) (node (lf 819750800968704134) (lf 14698602707) (lf 3260675) (lf 819750800968704134)) (node (lf 97318390276241) (lf 140202833862871) (lf 3473729) (lf 97318390276241))) (node (node (lf 2751537157) (lf 103916399665309) (lf 1957999) (lf 3359103)) (node (lf 14966595727) (lf 1794255) (lf 8523833403) (lf 14966595727)) (node (lf 8560118005452542083208) (lf 999917328870719638) (lf 3473689) (lf 8560118005452542083208)) (node (lf 12282388627) (lf 193520556818512) (lf 3293515) (lf 12282388627))) (node (node (lf 7674638256168252850312) (lf 8523341879) (lf 16040960233) (lf 100066027552796)) (node (lf 55528894275589) (lf 15906611405) (lf 1153060609606910172) (lf 55528894275589)) (node (lf 11879686309) (lf 1810525) (lf 3162411) (lf 11879686309)) (node (lf 30239992635415) (lf 59930162274341) (lf 3318163) (lf 30239992635415)))) (node (node (node (lf 4630585349) (lf 136351858475188) (lf 1071984270166999206) (lf 3244397)) (node (lf 12282159251) (lf 6778560517) (lf 811059) (lf 136351656640566)) (node (lf 56628540137479) (lf 6510223377) (lf 141304359002337) (lf 56628540137479)) (node (lf 12819226791) (lf 53332690034775) (lf 3424567) (lf 12819226791))) (node (node (lf 11208302727) (lf 4094124085) (lf 68726792429613) (lf 3473785)) (node (lf 14698111123) (lf 5436399685) (lf 141303956185273) (lf 136354743648356)) (node (lf 26940786663461) (lf 1761367) (lf 3416479) (lf 26940786663461)) (node (lf 797232803100295312) (lf 17114603743) (lf 3227973) (lf 797232803100295312))) (node (node (lf 92918464454789) (lf 139100905971885) (lf 1648378493358686254) (lf 3473791)) (node (lf 10805813393) (lf 6241787981) (lf 17114816731) (lf 10805813393)) (node (lf 163831125229612) (lf 16644833497) (lf 3227941) (lf 163831125229612)) (node (lf 1387141674136125476) (lf 123709890961569) (lf 3162451) (lf 1387141674136125476))) (node (node (lf 10134659219) (lf 11732696719070832541742) (lf 16040927409) (lf 139648446742556)) (node (lf 99517145063557) (lf 7449747535) (lf 1153060608667254972) (lf 99517145063557)) (node (lf 11611185293) (lf 68725987057741) (lf 3309867) (lf 11611185293)) (node (lf 1396149973036613654) (lf 1603340847750348836) (lf 3490145) (lf 1396149973036613654)))) (node (node (node (lf 11074117765) (lf 8254890043) (lf 15638257893) (lf 3244399)) (node (lf 14429642887) (lf 1630279) (lf 2056403) (lf 1835104)) (node (lf 100617059377319) (lf 15101206733) (lf 17249050873) (lf 100617059377319)) (node (lf 8781505959783715618958) (lf 69825498701903) (lf 3359035) (lf 8781505959783715618958))) (node (node (lf 13355901063) (lf 4094074909) (lf 15906676941) (lf 3219847)) (node (lf 6936696433977169445004) (lf 1477224662940811272) (lf 140754200232120) (lf 139654620758136)) (node (lf 1333091880732508196) (lf 1540278906820018198) (lf 3514795) (lf 1333091880732508196)) (node (lf 3557187603) (lf 140202699579599) (lf 3424585) (lf 3557187603))) (node (node (lf 9731956871) (lf 1135011022429913260) (lf 16040911023) (lf 92368640737296)) (node (lf 1351717) (lf 7315497029) (lf 2072701) (lf 1351717)) (node (lf 12483674284) (lf 6376087635) (lf 3309863) (lf 12483674284)) (node (lf 103916265447589) (lf 9445746397716005126304) (lf 3473751) (lf 103916265447589))) (node (node (lf 14161240211) (lf 12819292335) (lf 17248919761) (lf 125355600674856)) (node (lf 125906229502117) (lf 7449862223) (lf 1720444884832075870) (lf 125906229502117)) (node (lf 1433647) (lf 12839366271999406604316) (lf 3211569) (lf 1433647)) (node (lf 101717107859607) (lf 1062977070777794724) (lf 3391845) (lf 101717107859607))))) (node (node (node (node (lf 141838207991812) (lf 855785096552431766) (lf 1612345298024710182) (lf 3359079)) (node (lf 1237015) (lf 175926021685296) (lf 1153052362329948336) (lf 123157382692916)) (node (lf 1368103) (lf 16040714439) (lf 1153061709118554334) (lf 1368103)) (node (lf 3154436111) (lf 139103322218701) (lf 3391797) (lf 3154436111))) (node (node (lf 1105927) (lf 16845873339) (lf 136904835915945) (lf 3359091)) (node (lf 18790662152) (lf 56630687948871) (lf 137454121795762) (lf 2080894)) (node (lf 127004935774343) (lf 6107619411) (lf 3195139) (lf 127004935774343)) (node (lf 11215841098488869093392) (lf 140202833862875) (lf 3375425) (lf 11215841098488869093392))) (node (node (lf 1140924421) (lf 68723570810925) (lf 139104127590573) (lf 3473789)) (node (lf 8117414157133615890572) (lf 181425459019852) (lf 8389615707) (lf 8117414157133615890572)) (node (lf 101716705222823) (lf 999917878962176198) (lf 3375385) (lf 101716705222823)) (node (lf 12550840499) (lf 53332690051153) (lf 3195211) (lf 12550840499))) (node (node (lf 6493974569610265067656) (lf 4228341815) (lf 140203773452463) (lf 138548129792016)) (node (lf 55528894308389) (lf 14832738501) (lf 1711436585126035516) (lf 55528894308389)) (node (lf 4094009381) (lf 14698569883) (lf 3457321) (lf 4094009381)) (node (lf 846776247694688404) (lf 15436906723) (lf 3342685) (lf 846776247694688404)))) (node (node (node (lf 9798992004) (lf 136901614297257) (lf 127008828350631) (lf 3506535)) (node (lf 5838659591) (lf 21475344432) (lf 1007699) (lf 1490998)) (node (lf 56628540153895) (lf 1712209) (lf 1148555359906676926) (lf 56628540153895)) (node (lf 91277957943850287122137102) (lf 1008927827197264028) (lf 3522869) (lf 91277957943850287122137102))) (node (node (lf 2617434119) (lf 16845856923) (lf 16712016041) (lf 3408249)) (node (lf 12550643867) (lf 127008023044231) (lf 3080313) (lf 126458870415456)) (node (lf 1035923583082487942) (lf 14430134419) (lf 3293443) (lf 1035923583082487942)) (node (lf 11879686313) (lf 15101321431) (lf 3506497) (lf 11879686313))) (node (node (lf 2751602697) (lf 139100906021045) (lf 69826438291535) (lf 3383707)) (node (lf 999903581619568782) (lf 14631420108) (lf 17114833147) (lf 999903581619568782)) (node (lf 8560118009301034123400) (lf 136904298930391) (lf 3490073) (lf 8560118009301034123400)) (node (lf 12550824083) (lf 193520556802128) (lf 3342667) (lf 12550824083))) (node (node (lf 7674638256168252833928) (lf 8523341871) (lf 17248936173) (lf 1277980)) (node (lf 10773348923201055662084) (lf 14832738445) (lf 1153060609606910140) (lf 10773348923201055662084)) (node (lf 12685025453) (lf 68725987057755) (lf 3195179) (lf 12685025453)) (node (lf 1396149973036711974) (lf 1603340847750594628) (lf 3375457) (lf 1396149973036711974)))) (node (node (node (lf 9592613182895642705925) (lf 1531963) (lf 1044962122311188646) (lf 3309933)) (node (lf 14429642899) (lf 1459221259950268420) (lf 679987) (lf 138550679928886)) (node (lf 10846928735012546469894) (lf 12396644407632502292496) (lf 17249067257) (lf 10846928735012546469894)) (node (lf 11745419407) (lf 69825498701915) (lf 3473719) (lf 11745419407))) (node (node (lf 13355786375) (lf 4094124061) (lf 1639370194458083372) (lf 3506553)) (node (lf 14698373275) (lf 4765294601) (lf 141303956054201) (lf 139653278580836)) (node (lf 26940786663433) (lf 52232641470535) (lf 3449251) (lf 26940786663433)) (node (lf 1466419) (lf 140202699612375) (lf 3227975) (lf 1466419))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 1648386740299874350) (lf 3506559)) (node (lf 15100813469) (lf 7315529805) (lf 17114816699) (lf 15100813469)) (node (lf 1433773) (lf 6376104027) (lf 3309861) (lf 1433773)) (node (lf 169328817643570) (lf 123709622460577) (lf 3342675) (lf 169328817643570))) (node (node (lf 10403094675) (lf 12819325111) (lf 17248936145) (lf 1376296)) (node (lf 125906229469349) (lf 6375989319) (lf 2089087) (lf 125906229469349)) (node (lf 15906218149) (lf 53332555702301) (lf 3326251) (lf 15906218149)) (node (lf 101717107957927) (lf 1062977070778040516) (lf 3514795) (lf 101717107957927)))) (node (node (node (lf 13221601413) (lf 4228341811) (lf 136904835916005) (lf 3285391)) (node (lf 14429905047) (lf 5839118407) (lf 2056371) (lf 1867876)) (node (lf 96218610196615) (lf 14027432081) (lf 141304224751841) (lf 96218610196615)) (node (lf 1450033) (lf 69825364451415) (lf 3391803) (lf 1450033))) (node (node (lf 13356032135) (lf 8389107765) (lf 15906676909) (lf 3375485)) (node (lf 8117288054694580748428) (lf 180324605132808) (lf 136904768684216) (lf 139654889193596)) (node (lf 1333088032240467976) (lf 1540282755446259734) (lf 3547567) (lf 1333088032240467976)) (node (lf 3959873587) (lf 14967038159) (lf 3457353) (lf 3959873587))) (node (node (lf 11745239183) (lf 1135011022429913244) (lf 17114718415) (lf 98965710602256)) (node (lf 29140078370853) (lf 7315628109) (lf 68726792364093) (lf 29140078370853)) (node (lf 1417261) (lf 14967087323) (lf 3326247) (lf 1417261)) (node (lf 101716973625493) (lf 9445746397715736690848) (lf 3490135) (lf 101716973625493))) (node (node (lf 7748434236364146507923) (lf 140200551833775) (lf 17248919729) (lf 136350717116456)) (node (lf 125906229436549) (lf 7449731087) (lf 1720444884832075838) (lf 125906229436549)) (node (lf 3288719399) (lf 12839492372788972978204) (lf 3309873) (lf 3288719399)) (node (lf 105015642841255) (lf 1892455) (lf 3424613) (lf 105015642841255))))) (node (node (node (node (lf 1106053) (lf 855784546461073558) (lf 1612349146650951718) (lf 3408231)) (node (lf 3691175955) (lf 175926021685296) (lf 1153052362061512880) (lf 126455917625396)) (node (lf 30239724216359) (lf 13893165199) (lf 1153061709118554302) (lf 30239724216359)) (node (lf 7449468967) (lf 123709890863261) (lf 3424565) (lf 7449468967))) (node (node (lf 1543577607) (lf 12819325083) (lf 16712016101) (lf 3391859)) (node (lf 2293768) (lf 12027736550504854511622) (lf 2039929) (lf 123159664394326)) (node (lf 127005875364007) (lf 5839151123) (lf 3227907) (lf 127005875364007)) (node (lf 11879702697) (lf 15101321435) (lf 3408193) (lf 11879702697))) (node (node (lf 2751537157) (lf 68723570810909) (lf 139104127393965) (lf 3506557)) (node (lf 14966595739) (lf 1695949) (lf 8389615675) (lf 14966595739)) (node (lf 8560118009301034123428) (lf 999917878962176150) (lf 3408153) (lf 8560118009301034123428)) (node (lf 12148170899) (lf 1585320401457348688) (lf 3244363) (lf 12148170899))) (node (node (lf 7674638247921714299016) (lf 8523341883) (lf 131407143362735) (lf 139647641436176)) (node (lf 55528088969221) (lf 15906480325) (lf 141304224522429) (lf 55528088969221)) (node (lf 7315234853) (lf 16846119067) (lf 3506473) (lf 7315234853)) (node (lf 846777897163456660) (lf 1876069) (lf 3211615) (lf 846777897163456660)))) (node (node (node (lf 1089541) (lf 136901614280873) (lf 131407143297191) (lf 3539303)) (node (lf 5838921751) (lf 21475328048) (lf 1007667) (lf 117659958689846)) (node (lf 56627600613383) (lf 6510223439) (lf 141304359002361) (lf 56627600613383)) (node (lf 11879702695) (lf 1135028616763637916) (lf 3359031) (lf 11879702695))) (node (node (lf 4764917767) (lf 9224227824150620029082) (lf 1941613) (lf 3424633)) (node (lf 14698127515) (lf 117661570228358) (lf 3080313) (lf 136354475212896)) (node (lf 1035927981531652230) (lf 14698569875) (lf 3326211) (lf 1035927981531652230)) (node (lf 11879686289) (lf 140202833862863) (lf 3522881) (lf 11879686289))) (node (node (lf 139273) (lf 139100906021021) (lf 69826438291503) (lf 3408255)) (node (lf 999903581619536014) (lf 1679437) (lf 16980599003) (lf 999903581619536014)) (node (lf 8560118009301034107016) (lf 15034163414) (lf 3522841) (lf 8560118009301034107016)) (node (lf 837769598330101906) (lf 123710025212121) (lf 3359055) (lf 837769598330101906))) (node (node (lf 1812127763) (lf 69823216705591) (lf 16040960209) (lf 117658213859356)) (node (lf 99517413531813) (lf 5436465223) (lf 1153060609606779068) (lf 99517413531813)) (node (lf 15906250925) (lf 53332555816989) (lf 3244331) (lf 15906250925)) (node (lf 1396149973036711958) (lf 1603340847750594596) (lf 3408225) (lf 1396149973036711958)))) (node (node (node (lf 11074084997) (lf 4228358203) (lf 1071984270166769830) (lf 3342701)) (node (lf 118209782145171) (lf 125907840311429) (lf 1666398938913718322) (lf 139650191573046)) (node (lf 10847144907794660253702) (lf 15101206735) (lf 141304358969569) (lf 10847144907794660253702)) (node (lf 16040452263) (lf 53332690001999) (lf 3506487) (lf 16040452263))) (node (node (lf 13355835527) (lf 8389107771) (lf 1639378441399271468) (lf 3539321)) (node (lf 1286173) (lf 5436399625) (lf 140754200363224) (lf 136354877866086)) (node (lf 26940786647049) (lf 1540282755446358086) (lf 3457285) (lf 26940786647049)) (node (lf 3691421747) (lf 14967070935) (lf 3375433) (lf 3691421747))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 17114718439) (lf 3539327)) (node (lf 15100813457) (lf 5436448781) (lf 16846119099) (lf 15100813457)) (node (lf 1532077) (lf 6241869907) (lf 3211559) (lf 1532077)) (node (lf 169328347856932) (lf 9445746397716005191888) (lf 3359063) (lf 169328347856932))) (node (node (lf 14161191059) (lf 140200551866551) (lf 17248936113) (lf 117659019165736)) (node (lf 125905424130181) (lf 7449731143) (lf 69827243663423) (lf 125905424130181)) (node (lf 15906349229) (lf 68725987057693) (lf 3457327) (lf 15906349229)) (node (lf 105015777091751) (lf 1062977070778040484) (lf 3539297) (lf 105015777091751)))) (node (node (node (lf 11074183301) (lf 94905178124558541550665754) (lf 128108608659625) (lf 3309935)) (node (lf 118209782145159) (lf 6912860231) (lf 1859795) (lf 1884262)) (node (lf 127005338443943) (lf 15101206673) (lf 17249050849) (lf 127005338443943)) (node (lf 3288719401) (lf 69825364418639) (lf 3277117) (lf 3288719401))) (node (node (lf 1122313) (lf 4094009373) (lf 16980484301) (lf 3391869)) (node (lf 8117414157133615939732) (lf 180325276237832) (lf 1153058409375531192) (lf 8117414157133615939732)) (node (lf 1333091880732508168) (lf 119311441748167) (lf 3383707) (lf 1333091880732508168)) (node (lf 3691405331) (lf 17114587351) (lf 3490121) (lf 3691405331))) (node (node (lf 13892722831) (lf 1135011022429847708) (lf 17114718383) (lf 100065222246416)) (node (lf 24741763391493) (lf 14027432133) (lf 1711436586065690716) (lf 24741763391493)) (node (lf 3288703013) (lf 14832853203) (lf 3375401) (lf 3288703013)) (node (lf 846777897163571364) (lf 1859683) (lf 3539287) (lf 846777897163571364))) (node (node (lf 99516339626131) (lf 17114325175) (lf 1153052362330144976) (lf 139649252048936)) (node (lf 810742502202318980) (lf 100949364644900102929432590) (lf 1720444884831944766) (lf 810742502202318980)) (node (lf 4228259887) (lf 139103322218715) (lf 3326257) (lf 4228259887)) (node (lf 855785096552530086) (lf 61029808136231) (lf 3457381) (lf 855785096552530086))))) (node (node (node (node (lf 1204357) (lf 101717107974313) (lf 131407277777095) (lf 3424615)) (node (lf 5838659603) (lf 21475344444) (lf 1153051262549885104) (lf 136351522422836)) (node (lf 56628003282983) (lf 16040845519) (lf 1153061709118423230) (lf 56628003282983)) (node (lf 4228243471) (lf 139103322218653) (lf 3473717) (lf 4228243471))) (node (node (lf 2617319431) (lf 16845889723) (lf 15638241449) (lf 3252619)) (node (lf 1270064574820999186) (lf 127008023109831) (lf 3080313) (lf 138552827412566)) (node (lf 127005875298439) (lf 1522266157846519826) (lf 3252619) (lf 127005875298439)) (node (lf 11879702673) (lf 123710025162959) (lf 3440961) (lf 11879702673))) (node (node (lf 73733) (lf 95509714816837451367415836) (lf 1135037413527748780) (lf 3539325)) (node (lf 10805764239) (lf 1794253) (lf 8523833435) (lf 10805764239)) (node (lf 8560081976655523119240) (lf 999917878962077846) (lf 3424537) (lf 8560081976655523119240)) (node (lf 12550856883) (lf 193520556818524) (lf 3260747) (lf 12550856883))) (node (node (lf 7674638256168252850316) (lf 4228309039) (lf 1144045712428351662) (lf 98966515908636)) (node (lf 55528894341157) (lf 13758931085) (lf 139104127525053) (lf 55528894341157)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3522857) (lf 7315365933)) (node (lf 1499191) (lf 55531981545509) (lf 3277151) (lf 1499191)))) (node (node (node (lf 2483101701) (lf 101717040857256) (lf 1071984270166999238) (lf 3178861)) (node (lf 10256777044238822162438) (lf 6778626117) (lf 811091) (lf 123157516910646)) (node (lf 56628540203047) (lf 6510223437) (lf 17249067261) (lf 56628540203047)) (node (lf 12819243183) (lf 1826911) (lf 3408183) (lf 12819243183))) (node (node (lf 10134560903) (lf 1548349) (lf 68726792429645) (lf 3449251)) (node (lf 12550627475) (lf 126457663250566) (lf 3080313) (lf 139653010145376)) (node (lf 1384489) (lf 119861130453138) (lf 3350935) (lf 1384489)) (node (lf 11879653521) (lf 15101321423) (lf 3547567) (lf 11879653521))) (node (node (lf 335881) (lf 103915996946589) (lf 69826438094895) (lf 3441023)) (node (lf 999903581216882830) (lf 5436448837) (lf 16980598971) (lf 999903581216882830)) (node (lf 385069) (lf 16644776150) (lf 3326235) (lf 385069)) (node (lf 1482805) (lf 123709890961617) (lf 3178833) (lf 1482805))) (node (node (lf 5570224147) (lf 69823216672815) (lf 16040960177) (lf 123155772080156)) (node (lf 125905692598437) (lf 6376005711) (lf 1139548160517701820) (lf 125905692598437)) (node (lf 12684992677) (lf 68725718605853) (lf 3260715) (lf 12684992677)) (node (lf 1396146124410372118) (lf 1603336999258325028) (lf 3440993) (lf 1396146124410372118)))) (node (node (node (lf 13221568645) (lf 4094124083) (lf 1071983720075411622) (lf 3211631)) (node (lf 12282159239) (lf 13691822212) (lf 2056419) (lf 1753174)) (node (lf 10847144912193109417990) (lf 14027448465) (lf 17249067233) (lf 10847144912193109417990)) (node (lf 16040583343) (lf 69825498701911) (lf 3522871) (lf 16040583343))) (node (node (lf 11208417415) (lf 4094074925) (lf 16980484325) (lf 3187075)) (node (lf 103914386137229) (lf 180325276237892) (lf 140754200363192) (lf 139653412798566)) (node (lf 10920688686960707141640) (lf 1540282755446358038) (lf 3482023) (lf 10920688686960707141640)) (node (lf 3959857203) (lf 17114587355) (lf 3408201) (lf 3959857203))) (node (node (lf 95118293049477) (lf 851282596235411612) (lf 16040911055) (lf 85771570872336)) (node (lf 123705863938193) (lf 6241755205) (lf 1144052860663316666) (lf 123705863938193)) (node (lf 1532079) (lf 8255152219) (lf 3227943) (lf 1532079)) (node (lf 169328817643556) (lf 9445746397716005191840) (lf 3424599) (lf 169328817643556))) (node (node (lf 14161207443) (lf 17114325179) (lf 15906709713) (lf 123156577386536)) (node (lf 99517413499013) (lf 5302181903) (lf 69826438225983) (lf 99517413499013)) (node (lf 8707709976289488437388) (lf 68725718491165) (lf 3178801) (lf 8707709976289488437388)) (node (lf 105015777091735) (lf 1044961022799544484) (lf 3375461) (lf 105015777091735)))) (node (node (node (lf 13221666949) (lf 12819341499) (lf 16712016103) (lf 3342703)) (node (lf 2293782) (lf 6912925767) (lf 1859763) (lf 2031736)) (node (lf 100616656707719) (lf 1008921229322190992) (lf 17249018081) (lf 100616656707719)) (node (lf 3288703017) (lf 12913153249393756520526) (lf 3277119) (lf 3288703017))) (node (node (lf 2751537159) (lf 8389107757) (lf 16980484269) (lf 3416479)) (node (lf 8117414157133615939724) (lf 180325276221448) (lf 2056315) (lf 8117414157133615939724)) (node (lf 1333091880732491784) (lf 122610110881991) (lf 3277079) (lf 1333091880732491784)) (node (lf 11289668611578937106450) (lf 17114587343) (lf 3539273) (lf 11289668611578937106450))) (node (node (lf 11745222791) (lf 1135011022027194524) (lf 16040714415) (lf 1179664)) (node (lf 55528357437477) (lf 14832771277) (lf 1711436586065690684) (lf 55528357437477)) (node (lf 4094042157) (lf 14967070931) (lf 3408169) (lf 4094042157)) (node (lf 846777897163571348) (lf 6913040483) (lf 3178845) (lf 846777897163571348))) (node (node (lf 99516339626117) (lf 17114325167) (lf 1153052362330144944) (lf 1474612)) (node (lf 1026915284316102788) (lf 14027448519) (lf 1720444884026638398) (lf 1026915284316102788)) (node (lf 7449485359) (lf 123709890977949) (lf 3227955) (lf 7449485359)) (node (lf 855785096552530070) (lf 1612349146651181126) (lf 3506533) (lf 855785096552530070))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcd235ec29f0669 0x17ba35fc2a3072a 0x792360c5470c5e 0x1b0e03f80f7049e) (w 0x792362c1c103fd 0x13f2363c07f01e2 0x122c27e46c98982 0x17e631f85f88d97)) (q (w 0x150c29e85d50675 0x6d40e946cd8146 0x1b4632585d48d9f 0x150c369c64b0b19) (w 0x1b5e31f863c8dab 0x1b6e26e86d98bda 0x1b762178371078e 0x1b7e17382e30181))) (q (q (w 0x1b8601f80450005 0x27a371c49f0821 0x126428146e5811a 0x1ba636885428dcf) (w 0x1bae27e848d03d9 0x14cc29c864f0b2a 0xcda376c5d70bb6 0x132c27446ef8926)) (q (w 0x1bce32586488de3 0x1bd6249823903a5 0x1a6a378c50d0de1 0xffa37bc6a1086e) (w 0x192c31446f987be 0x169237dc4ab0c92 0x18e42e146fd8c7e 0x1c0632585ea8dff)))) (q (q (q (w 0x1c161e487038c92 0x188e29e86230929 0x12d2383c27f02b1 0x18bc2c247098a1a) (w 0x182431085d88b0b 0x1c2e13e81fe8bb3 0x17c2380c7010ba9 0x1c3e2d5870d8be6)) (q (w 0xa0c388c6fd0b05 0x1c4e24584f88507 0x18fc2f64715866a 0x1c5e26584ea8bdb) (w 0x168a38cc26909f9 0x1b4c2d1471b8c96 0x1c7e14581eb0e3b 0x60e0c3818303d5))) (q (q (w 0x13c20c3c1b503a9 0x14e43194721886e 0x17222f8c5f10956 0x54416185710bd2) (w 0x1c960e281de8e47 0xbde17b82fb0e29 0xda417dc22f09d9 0x54429785728e2b)) (q (w 0x160c31f862a8ae7 0x61c394c4ab0e4f 0x1cb636583348e57 0x13b2397c49107dd) (w 0x14bc2a0473184a6 0x1cce31f85828a83 0xe2439ac43d09e1 0x16262f985888e6f))))) (q (q (q (q (w 0x192239cc27502b1 0x83425b471b8e36 0x1cf621684f08e77 0x1cfe2d3862f0c59) (w 0x1d0e14587418952 0x13f23a2c64b0c05 0x13341b34747898e 0x1d2e1c183d48e93)) (q (w 0x5423a6c3810595 0x6ac24345718ae2 0x1b2c19b474f887e 0x1c7638e82868ea3) (w 0x1d4e29e858d03dd 0x19022c2c5850c81 0x161427047558c5e 0x1d660cd828c8eaf))) (q (q (w 0x7aa3adc3f50d35 0x1c740f5475d84d2 0x1bf431e471d84d2 0x169a3afc2870dfb) (w 0x128a3b0c5610c5e 0x1d5c0e8476389aa 0x33a3abc24506ea 0x1bfc30b476583ea)) (q (w 0x1da622887678586 0x176c396476b84d6 0x165429985390c9e 0x9a41cb81eb0b22) (w 0x175e31785d68a73 0x124c38c83350c9e 0x14e61cb8539091a 0x17bc2dcc62f0b71)))) (q (q (q (w 0xf243b6c2bd0e5b 0x1dc626585028edf 0x1646327862f0b21 0x14923b9c4fd03d6) (w 0x1dd6001856d0c4e 0x15823bbc25102b1 0x92c3bb47798c5e 0x1dde11584d68497)) (q (w 0x1dee0e284a300f6 0xf2c36cc6d909c1 0x1dfe0da81d08efb 0xcd23c0c1c103c1) (w 0x9a438f4783872e 0x2b41c083668e3f 0x1e1e134828a8f0b 0x7aa3c4c49103d5))) (q (q (w 0x9540ac478b836a 0xe243a6424d849a 0x1d3607183ee8713 0x1ea296c52f0a59) (w 0x11ec0a6452f838a 0x1e3610680f307ea 0x77c139816f02b1 0x1e3e0e086c503c2)) (q (w 0x128a3c8c07d0015 0x17cc2ed4793838e 0x1c923cac5950bb7 0x1e5e005872580fa) (w 0x38c09c46c78d8e 0x1e6e0e381588f33 0x175429e85eb078d 0x130426e479d866a)))))) (q (q (q (q (q (w 0x1e86134878a8f3f 0x5623d1c4cd0945 0x133426782cb088a 0xe2412684f109da) (w 0x1e9e1a684b48f4b 0xf2c2f6c5ed0b05 0x1c3e38782868f53 0x8ec36747ab878e)) (q (w 0x12d419f834c8f5b 0x1ec620483c10f5f 0xa1a3d9c75f09c1 0x1ed60e987118e22) (w 0x11fc17f84410595 0xcc41a647b7890a 0x5640a187b68f73 0x134c0c884b70252))) (q (q (w 0x1ec4281850909a2 0x1ec620684090076 0x142236cc6d9078d 0x1ebe1e081f50f5e) (w 0x5b6242816d08f9 0x10243d887af096d 0xcfc28147af881a 0x1eee19f84b48f63)) (q (w 0x34403447bd8a12 0x1f0618082ac8f7f 0x1f0e0c681430251 0x5623e0c7c10a11) (w 0x1bf426f47c589a6 0x1f2611d828d0f8f 0x10b409482090d02 0x121423e819b0286)))) (q (q (q (w 0x6d411d871c8d03 0x1a0626086808f97 0xbfc340818d0909 0x103401d86a9055a) (w 0x1e540f746818812 0x2340da833b0f2b 0x12123e7c3970f9b 0x1f4e15687d185fe)) (q (w 0x1f5601d8129031a 0x1f5e055816d02b1 0x199c11d87590909 0x17ac1e383750fae) (w 0x1ddc25146678b46 0x14f42ea83350642 0xbfc18080cf0cce 0x136414c82ad0592))) (q (q (w 0x7cc10482ad060a 0x1f5409281f503f2 0x1a04205803b072e 0x1512190c409081a) (w 0x90405284e30dae 0x10b4055867106ea 0x5b423e818d02b2 0x17cc2de4667890a)) (q (w 0x1a0615e85650b7b 0x63409481f90ec9 0xc0402784850cce 0x19f4156830505fe) (w 0x1024206803b0642 0xc840a187d28643 0xc86204840d0076 0x83434587cb0cfd))))) (q (q (q (q (w 0x1c72333c1030242 0x19ac25182410366 0x33406780d106ca 0x11fc17082cb063e) (w 0x64c0c8818d090a 0x40c1e081290d16 0x364071875a819b 0x1694298858303a2)) (q (w 0x8ec3e4828d085a 0x1d662a280a486cb 0x10b426f863d0a62 0x14ec2a6476588fe) (w 0x1d923bbc0a50a9b 0x2923b2c23b0982 0x169c29987d58a8e 0x66c3ecc28d0faf))) (q (q (w 0x82433f823b0eca 0x1034204803b019a 0x199c339804f0816 0xcf419f83410d46) (w 0x102425a8321054e 0x1a0409d40cd8f5e 0x102406684b68643 0x149c2928002819b)) (q (w 0x121417084468ccf 0x13c052444788fe 0x1d9602787588d03 0x7c23d7c2dd052d) (w 0x843d747db8106 0x1f7e1fa84810fbb 0xb2c3f0c3290ec5 0x1f8e21d843902b2)))) (q (q (q (w 0xaea3efc7df07e5 0x15cc30f47e5809e 0xc2c21684808fcf 0x1fae041809e8fd3) (w 0xc30b86390a45 0x2241cc87ed88a2 0x1fbe0f8871909f6 0x4943cdc79b03fd)) (q (w 0x1fc40fd87e28fe3 0x7720fdc43b024a 0x14ec2b347f18382 0x1fce29d85968acf) (w 0x162a3fac11d02b1 0x1dd40a8458b8a76 0x1fde21684dc8eeb 0x1e023fcc0f90fe1))) (q (q (w 0x15b40a847fb8412 0x17162e282c28ffb 0x1ffe127824902b1 0x1ec626587b10969) (w 0x56409484cf0f25 0x12140b6818d0286 0x14dc2a480a49003 0x10dc1fa45378b76)) (q (w 0x160c31f85449007 0x16de2fc85b6900b 0x77a403c5f90abd 0x12cc1a24809803a) (w 0xf241b4838f09da 0x1286250849b0796 0x15242ddc6210b75 0x1d7424687189017))))))) (q (q (q (q (q (q (w 0x14f4406c58d0c92 0x1fc2407c3c90bd6 0x169c14548118412 0x2056055822c9027) (w 0x1966027804d0cb1 0x294360c6c10795 0x206610486c4902f 0x17d240dc44307e9)) (q (w 0x8bc2cb84a10a76 0x128c0d9871d0eba 0x13c2250c2cb099a 0x200416f87b702d6) (w 0xb2c0ac84450076 0x12da222c4cd099e 0x146425a453b8a32 0x200624684fc8b2f))) (q (q (w 0x1b54051481d8eba 0x1dea410c1f1103f 0x2c19580b100e6 0x6443f780cf001a) (w 0x123427981790326 0x7c4041875d037a 0x1b1a006c2690206 0x743c84073841a)) (q (w 0x8243ff881103be 0xd3425d40b18382 0x158a3bdc2090d8f 0x1fbe2a485638c42) (w 0xcea3cac7950671 0x162c0ea48238106 0x20c1308818904b 0x2c609280b0904f)))) (q (q (q (w 0x151a414c0890145 0x20ae2d385478c5e 0x1282416c4cb0a09 0x121423f843d0616) (w 0xd0419e86a30d16 0xec08187d1055a 0x12d425b840b081a 0x634092882d0812)) (q (w 0x1f9a250c40d0322 0x13f40c4845104ca 0x20140ea47d189f2 0x8e4335482f814a) (w 0x6d43d286a30e3a 0xa9c3d8868b0cfe 0x48410681430fa6 0x12dc206803b0206))) (q (q (w 0x128a0a1c4a10812 0xd34153833d088a 0x102c20684090782 0x50c01d812903e6) (w 0x102425b84b50942 0x11160da81ee8287 0x1b2a190c0e30641 0x19243c1833b104e)) (q (w 0x17ac32583970baa 0x50e28c81428943 0x1e9619c849303dd 0xf1a3d8c04f0145) (w 0x14e41cb868b0942 0x12861ba85130d46 0xd0440c82610f65 0x130420482090976))))) (q (q (q (q (w 0x1eca3e9c6a10d46 0x13043e9868b04d2 0x128434b85130d46 0xdd406681030532) (w 0x12860a186a10482 0x1ca3e9c5130d45 0x32039c11d0ffe 0x1634324880d071e)) (q (w 0x150c052400d8206 0x13c006853d0b1b 0x144c35185390d2e 0x102c08183fb0532) (w 0x4a40a186a1019a 0x2c434580730ce6 0x3601d84a10cd6 0x1f4a039c0d90eb5))) (q (q (w 0x8ec26f40b18f9e 0x14cc37087d48943 0xf2429385ef0a4a 0x1f440a882f10ada) (w 0x9941358365033e 0x13041fd86c909f2 0x1fa21b2c5130d46 0xa341e484df0336)) (q (w 0x14962d185eb0c76 0xcd4249832506c9 0x149429e85d50c92 0x1a8c11d84c1072e) (w 0x1a2c09086730a26 0x102408182990162 0x3433f840b081a 0x2c60a186a1019a)))) (q (q (q (w 0x1f7c18583210d35 0x4ea190c2990902 0x7cc3f1436581c6 0x20c1b2869b03f6) (w 0x14c42a2855f0146 0x40c21684df0c7a 0x1a8c260823b009e 0x4da0fdc1250a26)) (q (w 0x14cc2b0836500e6 0xc840cd828d0b4e 0x8ec3e5868b03f6 0x40c02785130d46) (w 0x19fc205840d0812 0x50c35080cd001a 0x1ce0588697054e 0x1a2c28987cb0d45))) (q (q (w 0x33403986730242 0x50c08186a10cfe 0x1234270400d801a 0x14c42c1863d03a6) (w 0x152c2c481d280e7 0x202c05140b1813e 0x4de0278364819b 0x17d20a1c2770a15)) (q (w 0x192c2ae41fb8eee 0x102e38881d08643 0x8a611582290945 0x8ae16186ff0bc9) (w 0x50a110c22104b1 0x684146414389a6 0x96c0aa825e84b3 0x97e260871884b7)))))) (q (q (q (q (q (w 0x644269c7bd0f81 0x1f12292c03b0252 0x140a293c4d10f6e 0x149408e85270762) (w 0xec20684090f86 0x1a943e686828a63 0x140c1c785310d1e 0x1f0c14c81030a4e)) (q (w 0x149408e873b0076 0x14c6204840d001a 0x14c41de85270a05 0xec3e18525023a) (w 0x134a292c40d0812 0x102401d852503ea 0x1a8c20484b7081a 0x103610484b68813))) (q (q (w 0x1024006851f0d5d 0xa32204c4090a26 0x12441f644d38482 0xd32293c1d50a4b) (w 0x13c09e4531854e 0xce424783fe8a67 0x14f6317864e8a73 0x158620f851f096d)) (q (w 0x15b620d83e10825 0x160e26f87550bf5 0x16260e088091021 0x175619483a10685) (w 0x141a2f2c0950015 0xec10045ef8762 0x16dc15d463d8072 0x112c22687228b6f)))) (q (q (q (w 0x1a3e24784028c93 0x17ea370c3e10821 0x14f430345fb8c5e 0x182631086088a7b) (w 0xf6a37fc3ab07b5 0x180a388c315074e 0xa6420b43218642 0x20c10046038892)) (q (w 0x18842fe47198206 0x1d6e09281fc8bfb 0x1384316c7550c59 0x1ef62608755894e) (w 0x13aa3e0c6fb0d91 0xcc20947cb886e 0x1f3e24b85048f9b 0xa3e9c49f03c1))) (q (q (w 0xea41a3452d8a5a 0x9ee13d87388fab 0x78212ec15704b9 0x64410041e181f6) (w 0x13fa39cc1c10d8a 0x1ce40ac47df8e36 0xf7c20047e3899e 0x20261d483448fd3)) (q (w 0x202e08182610405 0x16b2406c2230945 0xf7c20145ad8b5e 0x1e3a413c29f0b5f) (w 0x1304270478f8e72 0x2400280809063 0x20d601b81fc9067 0x103a303c62f0c0d))))) (q (q (q (q (w 0x130427d462f87c2 0x141c22e87c4906f 0x50c38388398a12 0x9dc283483b88aa) (w 0x162241ec7c502b2 0xe7417b45898412 0x14ae295800285ef 0xa291c5230005)) (q (w 0x14d400940038a52 0x14a62b481508027 0x54229ac56b02a1 0x15d40c541518ade) (w 0x6fe2bf81be8317 0x8722b4c5990439 0x1704161421d8b36 0x15be2e182c28ad7))) (q (q (w 0xb0a2bac5c70585 0x172c161457f8b92 0xbf62e682fc8587 0xc9a2ccc5d3064d) (w 0x189424a43278ba2 0x15a63258568892b 0x87217ec64b05f9 0x18fc24a421d8c7e)) (q (w 0x4e3108012892b 0x152a0c5c6210315 0x18dc294454b8be6 0x15ae31b856a8a53) (w 0x148a193c637064d 0x18e429a45238c72 0x15be31c856e8a6b 0x155a2a8c6270aa1)))) (q (q (q (w 0x189c2d845578c4e 0x16c631385b28b37 0xa0dfc627037d 0x186c0a840038c36) (w 0x15d630d857482a3 0x15fa295c5e90a55 0x16842a7457f8bd2 0x156e2d0855a8a9f)) (q (w 0x1e322bec5a10af9 0x38c29345a18852 0x16ce3a0828c8a4f 0x17060dc81b70ee9) (w 0x104a292c52503a1 0x1fcc0f645c38242 0x1c9c0e945c78caa 0x172e0da85c98952))) (q (q (w 0x1736255873f050d 0xcec19282a10ccd 0xef43b845d1866e 0x17a600e81dc8ba7) (w 0x17ce083810d0ee9 0x199a30dc4cb0a0d 0xe4c3a34621810a 0x13d627a84948c4b)) (q (w 0x7c2036c06d014d 0x42c3f441338266 0xc29f808e8c4f 0x14fe0e188148007) (w 0x7ac07281bb0ee9 0xca43c246378276 0x1ea31cc4cd076a 0x71431fc32b0126)))))))) (q (q (q (q (q (q (q (w 0x27a054c07d0152 0xfc29641c5810a 0x714052864b808a 0x1c9e38183c6838b) (w 0x14b40dd808503d9 0x37c08481050ae6 0x1cfe09f813d01ca 0x1d0604281bd03d9)) (q (w 0x192e3a0864b0e7d 0x186a39fc393078d 0xf9c24a4747877a 0x28c09f813d03d2) (w 0xf9e24981ec83d3 0x167224ac4cf09d9 0x1cfa123c24702a2 0x159c325459d86da))) (q (q (w 0xba4276473f8fe6 0x1e1624681ea85d3 0x28a310c0890c41 0x1bcc2a141338266) (w 0x1bae37986ea8f1b 0x20fe2fa85eb0fe6 0x4f2420c4c509c1 0x2742f24843820a)) (q (w 0x5f40bf84fa908b 0x212613e861a908f 0x5f40bd8785108d 0x10d60b084348f0b) (w 0xb0a425c50f0ee1 0x153434045418a82 0x213e2578635109b 0x6fe10d81bf0ff9)))) (q (q (q (w 0xb0a10dc4910805 0x57c271457d8afa 0x210611a884090a3 0x1fa2429c02d0805) (w 0x29242ac17f02f6 0xbe41ff4857808a 0x4d405242f385e6 0x214e0158852826b)) (q (w 0x28c42cc54d0c69 0x1154242485b895a 0x217e1ef83ea90bb 0x1852430c30d0b89) (w 0x10d621a88638ae6 0x219613284c909f9 0x12ba433c2db07d5 0x1154284485990b2))) (q (q (w 0xf2417884f890d3 0x994143486b8732 0x21be18682bc90db 0x20a2438c0210015) (w 0x5844284829807e 0x2943f7813e90a3 0x21ce2de86328fdf 0x81243ac4550829)) (q (w 0x1ddc31a48778136 0xe6427e4879895e 0x21f626484fa90f7 0x1c5a43fc45b0ee1) (w 0x220e1288881887e 0x221602e831700cd 0xc5c22b82a70611 0x10ca184c3bb00ba))))) (q (q (q (q (w 0x1142443c57f0c26 0x10b424348898c3e 0x21b611a886c9117 0x22360ce819f0ae1) (w 0x223e22c81250821 0x1cb61e4872d057d 0x13f2448c5ad10d9 0x17d2449c5a30de6)) (q (w 0x167c138484d909a 0x167e42683c684e3 0x213642086fd10d9 0x225614587610279) (w 0x1a7a44bc537057d 0x99c44a4899909e 0x2140534895820a 0x169c2b485470146))) (q (q (w 0x98c0dd82870b46 0x1cfa053c235098a 0x153c2df80a7111a 0xf0c2bf82c3057e) (w 0xdc41ba82690732 0x1952053c04f06d6 0x11400945698eee 0x199c16782d501ca)) (q (w 0x1c343a088290796 0x190c32287f30a9a 0x1c8c21784dd0c8e 0x4e0ce819f0ffa) (w 0x1374325842f0585 0x169c36986d70ef2 0x4c14585a30b4a 0x9a426083990726)))) (q (q (q (w 0x125c2854013909a 0x190e2d6828685ab 0xa1a325c76d0795 0x8f42b8476d8fae) (w 0xa34132826b109b 0xa1a3ebc7d70516 0x7ec1e448939126 0x1ddc32a84fc83f7)) (q (w 0x177c3eb837a8eef 0x1f5e027856b0afe 0xa1a44dc8650e45 0x71244ec5470b4e) (w 0x226c16186550a9a 0x13fa0e2c19f033a 0x1f7c145489f8de6 0x2286295888c8fbf))) (q (q (w 0x168c375c6d30dd5 0xc8409e48a38516 0x229e14882ba914b 0x2241a486670532) (w 0x4ea454c083010a 0xf7c08583ef100e 0x1ac0638064900f 0x22ae14c8346818f)) (q (w 0x153441448ad8106 0x1d7e3af8830915f 0x20f2393c7270d91 0x220c30d8771032e) (w 0x1b5636a87409107 0x21b414587411141 0x1b2432a85ad0fe6 0x162407f48b184d2)))))) (q (q (q (q (q (w 0x105207fc2090fe2 0x8bc40848b388b2 0x169c09d828701b2 0x2942a485470ac6) (w 0x804081881904c2 0x1a2c04d81c10412 0x1b62408c899009e 0x125c20848b58982)) (q (w 0x107c28984550a06 0x16f445480a2916f 0x189c306860b0a9a 0x12640ad869d0ffa) (w 0x141c41c844908aa 0x98413182670a12 0x140c24b840e8c4f 0x22dc22a800d1153))) (q (q (w 0x183245bc513083e 0x1fa40f588b98fe6 0x140c25184490366 0x15942a586809177) (w 0x22f613f88388d03 0x3640f1824f0ffe 0x1eca45fc6810276 0x18da3d9c3750482)) (q (w 0x150c01186d30e82 0x6740cf80a50016 0x1a0445f813d00fe 0x1ecc33580a90cd6) (w 0x1a8445d849b097e 0x8e08586271106 0x1d04414819d0c6d 0x1fcc2a685670516)))) (q (q (q (w 0x20f4306815b0b5a 0x1b9c224845d0fd2 0x1a741f1810b0046 0x1a6c2898627116e) (w 0x189e3e382868047 0x1f1e1cc83930afd 0x13f445888af0ca9 0x8d444687c71053)) (q (w 0x4f409d83e90c4e 0x1304148828f0d02 0x29c009413d84d2 0x130409e87770027) (w 0x16443a040a784d2 0xb0c228852d09f6 0x1f1c1cc83930c3a 0x9a4148828f1162))) (q (q (w 0x136c1e346818982 0x17e4386828707e2 0x193432980e50b5a 0x4c27e88b10caa) (w 0x29c08281090d02 0x20a2053c4c104d2 0x4f4403801301ca 0x9a426080a70216)) (q (w 0x1cfc09a813a8027 0x2252053c54d0ace 0xe4c2e24135833a 0x22340f4413d8732) (w 0x124c0dd854d0ace 0x18943b986550c9a 0x203c18685c5098e 0xa3c310852b027a))))) (q (q (q (q (w 0x208404480850522 0xc3c44b41e984d2 0xa92340c1e907e3 0x3942df82bb100e) (w 0xb0c2d88621014e 0xe641c98681027a 0x7a413488210112 0xfbc06f8636814f)) (q (w 0x12443f985670bf2 0x13f43b986550c9a 0x1c7c0af87228c6f 0x123426484c70e3a) (w 0x203c186830f0c6e 0x21404481e9014e 0x29e09a82691042 0x188433386d50145))) (q (q (w 0xbd4186876e83d3 0x15a431284ff0b8a 0xa4414781e9027a 0x21f444641e984d2) (w 0x16fc2da873f0de6 0x16c422882a50fca 0x1f1c09e82c30c3a 0xfc41c9839904d2)) (q (w 0x4240f4810b026a 0x167412342a5814e 0x194c109870d0e46 0x112422c84ff02b2) (w 0x66c2438485087e 0x84e143828b02be 0x18941e381c50fad 0x168c2d586f30e1a)))) (q (q (q (w 0xc2c186830f0426 0x107c0f482a50e5a 0x29c08581090d3a 0x4c3508519026a) (w 0x1a6c01186a304d2 0x20440278899039e 0x29e1de86a28047 0x1bcc40e413584d2)) (q (w 0x4d4053858d0da6 0x1eec43a41c5871e 0x1a8c34e8513083e 0x1bcc22484fe854b) (w 0x84c19f85a3082a 0xc2c186830f096a 0x107c350872d0a32 0x73c34e801303d2))) (q (q (w 0x40c0828109054a 0x22640e2810b026a 0x2044027869b071e 0x94c39b40138046) (w 0x229420140238a32 0x1c2a09ac3df0216 0x143438b41c58136 0x7160e081c483d3)) (q (w 0x104a109c375078d 0x7b2152c349093a 0xa321f8c5a30da6 0x9a437545b18dfa) (w 0x103c0ca81288b6b 0x151c40945bf8826 0x18de13488a28c3b 0x7a22f4c5e903bd))))))) (q (q (q (q (q (q (w 0x1c341e341e985d2 0x1b56195800a8d03 0x1bae1e3870309f1 0x7ea37ec4c109f1) (w 0x16c03341fb809e 0x9fc282405b834e 0x4c34b470b88ba 0x1c7e13c875a8027)) (q (w 0xf2a39fc23f0b65 0x2154145475b8be2 0xa3c21783ea8ee7 0xbce17983c88eef) (w 0x7aa3ddc03d028d 0x7ba3ebc267021e 0xbb41ff48078222 0x114a179c2f305e2))) (q (q (w 0x904335480f8c2e 0x204e1ba866a9023 0x68c40ec04d0149 0x21561d983429053) (w 0x103c204c4090821 0xc0c157489589e6 0xf22203c407112f 0x9a414348a38622)) (q (w 0x22be28e84e8914b 0x140a458c43709d1 0xc43e64407880e 0x22ee21c83f88f9b) (w 0x1c061e38701066d 0x1c0245fc41f0975 0x1a3c35e48c18916 0x10ec07c83f48d1f)))) (q (q (q (w 0x231620f84b69187 0x36207800d0821 0xfd2463c629094d 0x109425b48c987c2) (w 0xfca466c5131197 0x15b2467c41b07c2 0x20d440c48d1824e 0x146446548358382)) (q (w 0x235601b812a91a7 0x235e20d83e10019 0x14b246cc41b096d 0x174446dc0870116) (w 0xbf246ec5c50586 0x176420142f785ee 0x1b443a2853885fb 0x14f629e84fa8a73))) (q (q (w 0x7822ecc24f0ff1 0x25c10047f980fe 0x23861ef83ec91bf 0x214611f88510519) (w 0x238e26086fb09f5 0x18a2472c08d0671 0x239e0f684ab0da6 0x1bb2474c3e10945)) (q (w 0x1422475c39704d2 0xc741ec48ed88ba 0x140a478c51d11df 0xeb428448f388aa) (w 0x5cc07e48f588b6 0x116c1df850882e7 0x1c2e265870a877f 0x186a374c6e9013d))))) (q (q (q (q (w 0x17f41f748f78a1a 0xfc414345878b0e 0x23e620f84b48bfb 0x12d247dc26909f5) (w 0x1de429948fd8836 0x12d23bcc28b0b4e 0x3541ed48ff8a2a 0xd0c01c83449203)) (q (w 0xd2c28f84b49207 0x241613481ec896b 0x7641fa4907836a 0x242e02680a29213) (w 0x240a473c48d11cd 0x63c241490d8932 0x24461f083f6921f 0x74a3a4c3a10e91))) (q (q (w 0x2344834913848a 0x24061d88900922b 0x12ea48bc3291205 0x1c1427f49198846) (w 0xc6c02a806a9237 0x1c2e287870a80ab 0xd12441c50f1105 0x5cc1f9491d8652)) (q (w 0x9f4102417387ee 0x10dc28784e8923f 0x61422949218996 0x249628984b69247) (w 0x802493c03b055d 0x107c29d49298242 0x21fe1d6887e9257 0xa1a496c17101f9)))) (q (q (q (w 0x9dc29f492f8476 0xd1415586d48a7f 0x69423f46d5868e 0x24c6278824d08b2) (w 0x24ce08e81a50295 0x24d616d83530585 0x5bc49bc02101f9 0x13a424b83f507e6)) (q (w 0x24e628c84370e42 0xffc20181850225 0xdf419487489277 0x24f613d882c8e93) (w 0x1b4c04686ef03d9 0x87c0ac493f8da2 0x250627684e902ea 0x21522e0c5c103a5))) (q (q (w 0xe5c3a848558652 0x216404f475184d2 0x1ba6374833690b3 0x250e1ba82410db1) (w 0x173244ec89d013d 0xf443c49458482 0x1b8609286e0928f 0xa5a389c713066d)) (q (w 0x3e440d494981f6 0x1d1e13087469297 0xada416c4551059 0x107c25a42d985b2) (w 0x9a42c884fa929b 0x253e17282968b23 0x2546260839709f1 0xf2a4a9c439052d)))))) (q (q (q (q (q (w 0x47445949558622 0x255e04183489167 0x10444acc3030559 0x257622a889492b7) (w 0x1cf24afc20b0975 0xd344af473d845e 0x1ca639481d092c3 0xdea4b1c397078d)) (q (w 0x122c3c1496585a2 0x23124b3c86b05da 0x107c4ae49698a26 0x1bfe18e86fe92bb) (w 0x121a4b5c021052d 0x11fa4b6c43d0632 0x82441a496f8336 0x20b6287882c906b))) (q (q (w 0x22ca499c4211265 0x132c0f448b38842 0x24c6210893083d3 0x24e20f4c50d03d1) (w 0xb9c05f4939884a 0xf7c3a640bf85c6 0x20960da88248e9b 0x209430082b307dd)) (q (w 0xf7c08584030276 0x209607481d48567 0x23ba4b8c5110ee1 0x82c25b48ef8a2e) (w 0x13341c0873092e7 0x1cc6215853a8703 0x13c24bac3e30945 0x82425c497785ca)))) (q (q (q (w 0x25ee171896a92f3 0x21c19c497d87ea 0x25ca4bfc29f064a 0x161c0ea49738856) (w 0x85410b81ea8b0f 0x5f43c4840083d7 0xa7c1ff421782fe 0x2824c0c3df0f13)) (q (w 0x9442784983811a 0x21c19b4985887e 0xce614f8338930f 0x128a4c4c3290691) (w 0xdd433145018a02 0x118c28546578cae 0x263628687709317 0x263e18c838507b1))) (q (q (w 0x9a40da83f10509 0x131c1cd84f887e3 0x239e47384fa9323 0x264e1cd839d0e45) (w 0x21224cac1b703a5 0xb441e349978a22 0xc2c24349998792 0xc34391499b8336)) (q (w 0x267e214895e933b 0x2686391828f07d5 0x25ca4d1c5190d41 0x15d42f049a58a32) (w 0x1fb22f0c9650aeb 0x1af43c182f50542 0x1fb6233848085eb 0x44a321c6430ca9))))) (q (q (q (q (w 0x2232089c7fd0aae 0x2596143828d04c6 0x30606080c50185 0x752062c2e312ed) (w 0x540a2497781c6 0x16dc1f540158296 0x15ac2ef837887d7 0x54c0ab825686f3)) (q (w 0x95e0a8827082af 0x104a138c2070fe1 0x11422b5c1230556 0x2340f645b782fe) (w 0xcc15645df836a 0x26a620c8410934f 0x7fa4d5c10b0f15 0x105246ac1fd11aa))) (q (q (w 0xa6441149ad8532 0x7c14b4823840a 0xfd449b83f2935f 0xe5c0468636926f) (w 0x26c61f388e48c6f 0x1b4431a87f3011a 0xd2c15649b38c52 0x18d42a686e4936b)) (q (w 0x59c1f649b7894e 0x8dc2b949b982c6 0x1b2c35e49bb8462 0x17ca4dec6d10de6) (w 0x1d724dfc1b70372 0x18d43f9810b0436 0x1c8a10dc6290e8a 0x8124e0c235047e)))) (q (q (q (w 0x1a3a4e1c2610106 0x8ec2d9468f853e 0x271e13e85ee938b 0x1a3e36887450d1d) (w 0x13fa4e4c4c109bd 0x9a447586ef0b8e 0x15624e5c397011a 0x19222acc93b0a56)) (q (w 0x123c3c4493b86d6 0x175c30386bd8d7a 0x181e1cb89510c9e 0x97c37686ef0b8d) (w 0x7422e3c269011a 0x1d8409f478981c6 0x27360718761851a 0xaf24e7c22f03a5))) (q (q (w 0x13e2439c4ab10e6 0xc4a4e8c3990896 0xe6c19a4313903a 0xa4e9c29f0646) (w 0x17cc20149d58372 0x37c0cf813e8be7 0xafc16b83ca93af 0x219c1e549d9861e)) (q (w 0x15e2433c30f051e 0x68c02380410a46 0x21f6132887c93b7 0x199a4eec1850ae5) (w 0x1372084c7fd0212 0xab24efc4c306a6 0x9a42e649e18072 0xa401387a493c7))))))))) (q (q (q (q (q (q (q (q (w 0x14d42aa47a5811a 0x279e130828693cb 0x15c24f4c9e50229 0x7c24f5c26b04ca) (w 0x122420049ed8206 0x26761b5899c93df 0xdc44f8c30f0795 0xa14098878a93e7)) (q (w 0x6040c484008263 0x27d600b82968803 0xfe01f808b0141 0x186a4cbc3b1132d) (w 0xd5c31149f78a22 0x1ee03e807a86af 0x20b2477c3b111dd 0x10c426f49f984fa))) (q (q (w 0x4fc0bd811693f7 0x131426f49fd8276 0x8dc07381d6898b 0x27ee11f89fa93ff) (w 0x188a262c2350989 0x49c20946238432 0x15562aa89fc9403 0x280e06d823703ad)) (q (w 0x26a200cc0191259 0xfca496c3e108aa 0x188a4d4c3e10832 0x99c2b846238376) (w 0x281e21d83f4940b 0x23b2504c42701de 0x12340e848ed84fe 0x244620e89109417)))) (q (q (q (w 0x283611882370ae1 0x1c8a4c5c27f1315 0x8d42e64a0f846e 0x244607989109423) (w 0x562138c0f304e1 0x13c2139c27904e6 0x39c0e8416f82de 0x25c0054a13846e)) (q (w 0xb4415b4a158122 0x13ec2db8284942f 0x286e18a83d89433 0x211c1424a1d8a3a) (w 0x74c0b180ea943f 0x256c20940eb83aa 0x10a425d495b8846 0x288e28f89729443))) (q (q (w 0x289621581a50029 0x5640d589a70295 0x1b8c2e181970606 0x71c24f82030846) (w 0x108c25b49a78402 0x264e0dd8992944f 0x14fa514c4590821 0x239229fc1590f8a)) (q (w 0xebc50e42fd85fa 0x28ae1718296875f 0x118e21184631129 0xfd229fc7ff0a7d) (w 0x28b61fb8895929e 0xfdc1fa801f129d 0x253e13586c8803f 0x7940e180ed02b1))))) (q (q (q (q (w 0xb2a517c7ff03be 0x28a518c37f070a 0x35c478461d8c3a 0x26340cb894081af) (w 0x132c2f748f191ee 0x118e231883c931b 0xe2a45ec8bd1079 0x1fd4514435b86b6)) (q (w 0xe0c16547f582b2 0x9ac50f4a3386fa 0x269e09089a6943f 0x256a51ac6ef03a5) (w 0x279c0ff495b8242 0x14f629e87e893cf 0xa5a431c8630865 0x9e41024a378632))) (q (q (w 0x256e04b895a9473 0x1ab2513c20b144d 0x99c3ba46ad8a3a 0x98c502477584c6) (w 0x28ee2218716940b 0x127c0e38a2902b1 0x269a51ec273040a 0x82c25c49a78416)) (q (w 0x1c5638a81d2947f 0xa5a51fc34d147d 0xbfc1ec4a41800a 0xc1c30d43018602) (w 0x16fa521c4cb0a0a 0x1c41004a4592b2 0x40c2b64a478256 0x162c0eb4a498532)))) (q (q (q (w 0x75c39e85269497 0x92c51d883c8e7b 0x104a13fc61b04fe 0x1824159483d806e) (w 0xace07185930ac6 0x5622c9c80503ad 0x5ac23f4a3b887e 0x63423f4a4d887e)) (q (w 0xace15989aa949f 0x93412a845d1279 0x26ae22f847c927b 0x20020cac195149d) (w 0x5a424348018e36 0xf844be88ce949f 0x293c1fa497d884a 0x5a41fa4a4f926e))) (q (q (w 0x6dc2f94169926e 0x99432445f38372 0x1c1a528c4fd09f2 0x223c0ac427784ee) (w 0x294e24b84cf0e0f 0xfcc1fa80c512d5 0x10dc28c87cb092e 0x106446440c5884a)) (q (w 0x29562958a0c9193 0x1f6251cc1251471 0x5bc40d47d9809e 0x20043da416f8886) (w 0x1e41b1832e8887 0x71c3c9822d00f3 0x20061d9898886c7 0x25b2288c51110fd)))))) (q (q (q (q (q (w 0x354477481b8a3a 0x220e1de888290ff 0x24f221ac1610869 0x43c10b48ef8a1e) (w 0x237e09388de842f 0x23e249ec63d11a1 0x1a024b6c331069a 0x245234681871e)) (q (w 0x77c07f808102a6 0x2060e082090b12 0x13b427884cf1475 0xa5c1fc40ff849a) (w 0x1a1649586848b13 0x100a4c4c49b0409 0xba438b48b99172 0x1c5e3a9854285d3))) (q (q (w 0x1e52221c443050d 0xbf604682fd0922 0x9fa025c04b0c39 0x146447c427f8a1a) (w 0x10fc52684ea8c3b 0x143c416845504f6 0x2cc1b344eb8996 0x81413084fe8167)) (q (w 0x104c20a849f0892 0x1e0c19b82990106 0x1d4e1cb86d10de6 0x1256125849502b1) (w 0x10d251dc49709d9 0x75c29389d90462 0x1ccc2fc85bb0bea 0x15142a4854d033a)))) (q (q (q (w 0x13c07180a50fde 0x19f43598689148f 0x1ace3d3869e8cfb 0x1b2c27c886b0ed5) (w 0xf0419886b28ed7 0x75424687d08d67 0x150c0cf87330de6 0x29418687ef0a8a)) (q (w 0x1ac402781fb01c6 0x1acc28c86870cf6 0xfec26c867d072e 0x222c29344eb89d6) (w 0x197c39985f9063a 0x2940cd81a10a8a 0x1a64071804f0fde 0x149e34d867f0ce6))) (q (q (w 0x19ee02780e3105d 0x13ac29385190d59 0x1ccc2fc873c89d7 0x107c34f452781c6) (w 0x83c49544eb89d6 0x1ba2275c4eb0d22 0x170233ec325010e 0x1a464ff81d701d2)) (q (w 0x24e2013c027022d 0x1a7c275843712fa 0x13ae4fc86a2822f 0x45e339884f022d) (w 0x27f2356c26b0e85 0x108c4b046b381c2 0x562374c3310d3e 0x1ba408b418f831e))))) (q (q (q (q (w 0x146c51346e98d16 0x45c374868b0d3e 0x21ac1358a0e8dd3 0x122c19186cb03a6) (w 0x1d4c43289990926 0x1bcc31a858b072e 0x12ac319870d0c52 0x6cc38a83c68e7b)) (q (w 0x132c424891f071e 0x27c041873d0d46 0x18cc2a6858b0e1a 0x19fc34c84ab0c6a) (w 0x27c4e182868e2b 0x1c523f7c1d30366 0x66c3dd47158242 0x75c06c828d014a))) (q (q (w 0x1a6439e84ea8f77 0x8e43f744eb8242 0x122c191876a8e7b 0x12ac31486f30ea6) (w 0x1a241cb85f11332 0xfec28784eb0d06 0x45c37487150242 0x1054371882289d7)) (q (w 0x1b2c27c82610892 0x1b441cb87530916 0x133416545f18de6 0x34c39b84ed075e) (w 0x19aa341c66b070e 0x14743414689870e 0x153439e87bb045e 0x12ac31a858b0b5a)))) (q (q (q (w 0xc7432d46838242 0x48451e874f103a 0x18d42a687eb0a3a 0x45c37486830956) (w 0x283434844eb89d6 0x1a0e119884c8cb7 0x45e2758421022d 0x3a441282910e5d)) (q (w 0x45e08b868a81d3 0x98420b849f03f9 0x1c4c36582990892 0x1b4437983370676) (w 0x11244d689b2882f 0x23437988e70956 0x13ae04686d313da 0x27a2374c9b7022d))) (q (q (w 0x6043d28163042a 0x177c0f789830d9e 0x1fcc2a6858b0da2 0x1cac25586350c52) (w 0x45a10ac08d036a 0x1b4c48347138dca 0x45c04687130a86 0x1a8c28d898c8e27)) (q (w 0x1b4c2ef82610d3e 0x1c56046809f0a86 0x1cbe130882d0d71 0x1b942a186d30bbe) (w 0x1cf608b86e90e26 0xedc16589cf03d1 0x1abc28688f71486 0xa8416b82b883d3))))))) (q (q (q (q (q (q (w 0x155c18781150796 0xe441ca87fd0e46 0x75c0ae828c8573 0xae42e8474f846e) (w 0x155c08a80010f4a 0xfec3a7808d0ffa 0x98c0da808d03de 0x6d40f485df04ce)) (q (w 0x17d439e85df04c2 0x1b4c36885bb0b56 0x15242a5854d0e66 0x4bc37285450a86) (w 0x45c37487130e2a 0x241c39740018cfe 0x27c2a186d30bbe 0x79c107892b011a))) (q (q (w 0x7a63748001022e 0x79c1fd820f0d09 0x40f486e90d0e 0xa442c34001822e) (w 0x7a60718524822f 0x17c215cc12501fd 0x80a292c4210242 0xa8436645878072)) (q (w 0x9ac17a42a18082 0x237419189910c4a 0x155217ac397061a 0x20c40545238a46) (w 0x174616782ba8aab 0x1d42150c08b0541 0x99444645df811a 0x1cda2f8c28d050e)))) (q (q (q (w 0xc8c19b468591de 0x167443043378736 0xcd22cec9990792 0x9e44c446038c06) (w 0x1b2c30184fe84f3 0x1a1e2b988888c07 0x1b3a141c2830f11 0x2c2365c09f100a)) (q (w 0x28d2058c1b5011a 0x15142a187330da2 0x5ac24146e9813e 0x124c3c14713887e) (w 0x162c36887890e2b 0x1f2a397c6010bee 0xc841b2473d892e 0x164c0524321904e))) (q (q (w 0x28a3a8c2390b27 0x33415e47538a8a 0x7bc24788b8819b 0x150c04f41ef8f2a) (w 0xbf424981ee891f 0xbf61d188f283df 0xfba3b5c10b104d 0x209a072c0e50522)) (q (w 0x1b443a2833b0e32 0x2340f743ef853e 0x1d420f7c10b053e 0x125c484471981c6) (w 0x22c446987211272 0x26c23c1c425086e 0x105436986d10532 0x208405181030a86))))) (q (q (q (q (w 0x261424a4795811a 0xb2c1d188f0892b 0x144451988af087a 0xe3c19d43a38996) (w 0x1eee22489808f4b 0xf2a3f5c68312c9 0xa2a3f7c30f06e6 0x1fac133880b833a)) (q (w 0x12602489d68fd7 0x1f92405c26b1015 0x69c0ac47e5853e 0x15d62ba837a834f) (w 0x1bcc36889670791 0x20b618683c89047 0x20be11e819f0519 0x114627c818908a1))) (q (q (w 0xf1a424c10708a5 0x2122426c39106da 0x14b41ff84030c3e 0x203a199c3250666) (w 0x2604413856f030a 0xffe4cd85b2830b 0xaf415b80110525 0xb8416e83f28023)) (q (w 0xade11789e28527 0x261a170c047114d 0x25fc2ac4325864a 0x13dc19d4403853e) (w 0x18a44d986d10a72 0x13aa2acc08d095e 0x13aa407c2690842 0xb9427744eb84d2)))) (q (q (q (w 0x1b443a284029093 0x68c29485768807 0x222626c8a4690c3 0x1b4437980e505e9) (w 0x9c11b89e485eb 0x4fc3cc828d04ca 0x202c2b380e30516 0x131c44d40278b5a)) (q (w 0x6dc20547998fa2 0x222e0cf888d13d6 0x1e62446c1cf0001 0xa6c2d686f31016) (w 0x1dbc2fa85eb051e 0x17ae1cb83c90e5a 0x12a2396c34b11fd 0x26c40447998c5a))) (q (q (w 0x22e638d84fa914f 0xd22317c4570c5d 0x41408448dd855e 0xd0431e82ac820b) (w 0x1044209820108ae 0x9bc087853c8213 0x103c01d81288a7b 0x11dc2cb41298822)) (q (w 0x1a7c266837d09d2 0x21e223bc37d07aa 0x35423b865f009a 0x275223bc37d07ae) (w 0x17240128047036a 0x11da2cbc85910f2 0x249a477c4a5069e 0x70412582051472)))))) (q (q (q (q (q (w 0xd242cb867f09da 0x1a8c134868b0136 0x173419882610c36 0xb24477832905f6) (w 0x29217dc37d099a 0x65c140437d804a 0x1336026865e8503 0x5c61fa8171126d)) (q (w 0x103a477c3a108ed 0x1d82230c461054e 0x27da3b0c19f047e 0x106c20748f18752) (w 0xdac16148f787c2 0x1bee37d878491ff 0x23e237fc0d50dfd 0xe9417d49098a3e))) (q (q (w 0x2226444869a85f7 0x1a642158673084a 0x258620d83f69273 0x1a8a4b2c7b30cd5) (w 0x3944df4967919a 0x16042fb89d70f12 0xcca2c0c3df0aba 0xce417c8493022e)) (q (w 0x1b443a285390676 0x38c190810d0b02 0x8ec4b98673009e 0x1a8414f83df09e6) (w 0x45e34d85150746 0x1ddc19c83590309 0xbbc2fc86d10e8a 0x28c06685450a86)))) (q (q (q (w 0xcce14f83df0d9a 0x9f41d888ed11a9 0x19fc0e0820912e6 0x45e1fd8515022e) (w 0x82c339804f0641 0x126c081867f03fe 0x9f42f789891032 0x145434d81170106)) (q (w 0x9f41d88868822f 0x45e08b869d0a2a 0x25b21acc42312bd 0x19ca1d1c69d0a26) (w 0x141229cc331147e 0x16044c487450f76 0x1a84199823b0106 0x40c13e87a71272))) (q (q (w 0x19fc29c804f0642 0xd341d1851312f2 0xcc434d84f3022e 0x160439782f4822f) (w 0x21c3b7830f07be 0xe5c14f804f0d9a 0x8ec44486a085eb 0x20c40c867f05ea)) (q (w 0xe5c34d804f0d9a 0xbd608b86a3053e 0xc82199c42b12bd 0x1a6c40c867f05ea) (w 0x13c1cb86cd0106 0x1a8c1998673053e 0xcc41e0834d022e 0x9844de858c85eb))))) (q (q (q (q (w 0xccc339804f05ea 0xcc41e0834d072e 0x9a17ac1170d46 0x1f442bf86551116) (w 0x38c3b085eb061a 0xdac36e81e7009e 0xe5c260823b0db2 0x1a740e780010d42)) (q (w 0x19fc10488be804f 0x1a8c1ac8673004e 0xcc41e0834d0d3a 0x9e08b869b05ea) (w 0x1c6433f82090ac1 0x17a43cb42f5809e 0x20d40fe81250ffe 0x1bf2199c1c10412))) (q (q (w 0x11f41ec8449071e 0x34c12c865f063a 0x7a4418842d06d2 0x17e436b86f30b52) (w 0x157c2ae85630e66 0x17ec0f443598476 0x128432386410b16 0x197c18e8487085a)) (q (w 0xd6409f819b0342 0x147c11d84c101c6 0x19fc00086a1083e 0x1c9446f800a83d3) (w 0x1c7c13987ff0d86 0x7a40e082090666 0x45c35182f50cd6 0x1a6c0138699009e)))) (q (q (q (w 0x112c4e982c283d3 0x25fc4c0828f0a5a 0x1b443a2874d01ca 0xf7c2af855d0bf2) (w 0xbd64bf8a54851f 0x26fc2c586d10f12 0x238414886010bee 0x38c14f83df07d6)) (q (w 0x13c1908107021a 0x160407282f48667 0x182c3a285f90bb6 0x120c22489810c0a) (w 0x197c18e8333085a 0x275c09f819b0342 0x434083851f051e 0xf7c02780e30642))) (q (q (w 0x244361800a820f 0x7f41008273012e 0xc7402d410d8382 0x1fec3f880b70ffe) (w 0x4ec0d080d90cbe 0x40c069804f0a66 0x18342b38209021a 0x8240868103104e)) (q (w 0x260427b828680b7 0x152c3a283ef0b56 0x20411780a50a86 0x19fc0e0820900b6) (w 0x13c0f4869d020e 0x45c351869b025e 0x1a6202dc0270d32 0x16c33980271446)))))))) (q (q (q (q (q (q (q (w 0x540d58272804f 0xb1416e87ec80b7 0x1b4437a83388103 0x27c2a285430e66) (w 0x41e11d8728816f 0x5ca086c0130ce9 0x58409c4117884a 0x18d42b380df11c2)) (q (w 0x232209cc62b0bf2 0xd4c19a413b886e 0xb5c50b413f8646 0x7a616d837882e7) (w 0x25c2115c22b073d 0x143c3e5428f8752 0xabc40042f58996 0x126422d88dc8643))) (q (q (w 0xaba199c5070a12 0x98449742ff85fe 0xd6604d891e8673 0x1d52180c3010559) (w 0x216a1bcc5c9091a 0x240a1d1c04f011a 0xb8c42443a18742 0x10043b943eb892e)) (q (w 0x10420143ef87be 0xa9c3174401808e 0x109421c83f28807 0x14e611d840a89ef) (w 0x10408887170145 0x158e41e85be8abf 0x19603280c900d5 0x3260b381610b65)))) (q (q (q (w 0x59e020808910b5 0x30a083c1b5020d 0xf5205dc0bb0442 0x2582061c3150a3e) (w 0x102447b422187c2 0x6d43da440987c2 0x21722c6c2690b03 0x126445345a98a2e)) (q (w 0x172628a89c70696 0x1f6a2f5c3971169 0xa642ae83470da6 0x157638685fe868f) (w 0x20722f7c54d1039 0x24a22fbc3110d82 0x24c00545fb8136 0xb2a04cc6d50132))) (q (q (w 0xeac1eb460b8632 0x1bd63e7800c8d83 0x41203cc0790451 0xec18041058376) (w 0x106c1f088f70822 0x104401d87c28e2f 0x245c157403b881e 0x104333471f90aa)) (q (w 0x10c0524725808e 0x1afe35f87228e53 0x13b2397c853100d 0x212a276c4ef08d6) (w 0x100a1dcc45b0772 0x114427e44038832 0xe6418683c488a3 0xf8420e856a89df))))) (q (q (q (q (w 0x72404a8200883b 0x2be057863e8ad7 0x19a2cec13d0b39 0x65c3b8405980b2) (w 0x19e26585071282 0x6e00d82e7052d 0x63a173c3971045 0x1caa0b5c21f02d6)) (q (w 0x1d8a0c7c0a5001e 0x7e4297432d865a 0x812297c1c103be 0x65e09286e1032e) (w 0x241f089590825 0x7d40ef463f8656 0x28b20efc1c1043e 0xf841b186c503b2))) (q (q (w 0x1dc1958499000e 0x77c31f841080ef 0x1d61f0807500ee 0x81418180950559) (w 0x89c00484130822 0xf840e080750946 0x77e0ed801e80ef 0x1dc29780710d8a)) (q (w 0x128c1148223044e 0x1d60e083e100ea 0xfd40ba801f03c5 0x4940ac807781f2) (w 0xc0e03a81c107c2 0x8040ac81db140d 0x1d40e08071032e 0x78a038c3e10606)))) (q (q (q (w 0x5d607c83f502ea 0x5d40ac8091032d 0x7041f0807500e2 0x3ec00f81e080e3) (w 0x564197880c80eb 0x7c21d82c903c6 0x1407d83f5055a 0x13b451583f282eb)) (q (w 0x65c125843714a6 0x49c20984110072 0x2c1f0894b0382 0x254434c41e180e2) (w 0x1a7c25586290de6 0x104a181c6a30d2e 0x4943708465055a 0x3ec00f81e30496))) (q (q (w 0x7041f081e1000a 0x2a0f0c3030d42 0x103c370812702ea 0x1c40e083e10822) (w 0x1da156c45502eb 0xf5203bc1c107c2 0xa5c1f9846b08da 0xcbc1af835d058e)) (q (w 0xd3c0f082270946 0x18f401c8209040a 0x7041f081270826 0x2c0ba844900e2) (w 0x1dc156815900e2 0xd7c1ae83d48073 0x11ac23684a30596 0x7841a7822308ae)))))) (q (q (q (q (q (w 0x7c104829503c6 0x3ec03a83f707ea 0xf840ac82ad0072 0x1dc0ba84490382) (w 0x65c4f08412803f 0xf8400f812508ca 0x280200fc1750382 0x115c16540398556)) (q (w 0x2a03ac00b052a 0x1f8403a83f701f6 0x103c092807702b2 0xe403881c10826) (w 0x1c1a03ac3e1003e 0xfdc14a82cb0fc2 0x70403b800b01f6 0xa9c1f0803900e2))) (q (q (w 0x1e8a00fc01f00ea 0x106400f40718652 0xbe41a98768803f 0xa1427e84fb02fe) (w 0x18a437986350b5a 0x20c426084a105b6 0x1d631586d70476 0x138c0be82d30e45)) (q (w 0x2144420828d050e 0x215c01f866680ef 0x26a44bd813a824b 0xb6c3b3413b886e) (w 0x13043de84df1432 0x16b426084e106a6 0x1bcc31586d70c6a 0x1f0417c84a90c52)))) (q (q (q (w 0x106c204417591c6 0x16bc49186f8832f 0xf1c4ce83c883c3 0x1bec3f342059332) (w 0x58426f42ad8b6e 0xb62142c23f050a 0x1b5c0b9879f05a6 0x129c31985bd0c56)) (q (w 0x2ae05580ca82e7 0x35a057c1cb015d 0x143c44040cb870e 0xb1e20c862e81af) (w 0x20216cc3290741 0x684025408185ca 0xb4616885e08097 0x1002172c0890abd))) (q (q (w 0x6340944303809e 0xbf21afc4810822 0x20e217ec51709a2 0x63420843a184f6) (w 0x22520c6c4970f8a 0x10061f0891101e6 0x138212ec15304b9 0xfb2204c4c306a6)) (q (w 0xaa4163446582ba 0xaa61f084f70596 0x1206134864311f5 0x3ec07987af06bd) (w 0x10644d488c907c2 0x130e21284b486bf 0x32a271c20d1231 0x34c36040cb8756))))) (q (q (q (q (w 0xbbc37e44ed870e 0x28240ac44fd85e2 0x1012297c49f038e 0xf6a0c0c1810312) (w 0xd9a0c4c3d705be 0x4c21b3c0ad06fe 0x422098c7f30b5a 0x17d417341098242)) (q (w 0x1bd21ebc5430a9a 0x141a1edc51308aa 0xcea1dbc4d1076e 0x1b444de868f0aaa) (w 0xcee463829f072e 0x21622aac1c10401 0x16b43f5852b010a 0x12bc31a854d10ae))) (q (q (w 0x21e402181a28abf 0x1a0c294852b0aee 0x16b43f987870df6 0x8cc11e8089010a) (w 0x10e4f188590c6a 0x63c52a4233895e 0x2242af8232847b 0x187c2db423390b2)) (q (w 0x21f443d81150ab6 0x456123821903d6 0x238c11a887b0559 0x1bcc31a87f30982) (w 0x57c13484af0c52 0x57c31486f3022a 0x1bec42c8089047a 0x1fcc3a085ad0f0e)))) (q (q (q (w 0x12bc31a854d04d2 0x253a08ac23313c6 0x277430f41eb872e 0x1c942e882bc8433) (w 0x114c30b86190ade 0xab614d886e847b 0x171a15ec4c111f5 0x1b444d84453872e)) (q (w 0x195447d455b8da6 0x69e0d681a68abf 0x19520d6c4b1080d 0x101e44d87231122) (w 0x8fc0cf85b113f5 0x15be38d880a8963 0x16c6405871b03d5 0x168c2d5870d05cd))) (q (q (w 0x37606e87608b6f 0x1dba2e8c95b134d 0xa6e203830d0536 0xe461c883230f39) (w 0x5da156c5370559 0x1dc1e544078036 0x5ec0bf84048a6f 0x18a43a281810e86)) (q (w 0xb4c26e4181895e 0x14a2169c371078a 0xdac3b443c584ce 0x86c45681f0880b) (w 0x18d43f982690216 0x137626087568437 0x230a1d6c3ad1435 0x87220cc3e10832))))))) (q (q (q (q (q (q (w 0x87626481bb04da 0x17f2136c51d0e95 0x132647583970dde 0x4c62c581310efd) (w 0x5a2082c1bd0209 0x11540cb416988de 0x244c40280a4837b 0xd9e1d2836688df)) (q (w 0x113408782170315 0x1882087c26f0306 0x1fcc1f34183831e 0x85e1d483a08317) (w 0x80a137c7991391 0x75a1d0c031005e 0x59612189c902ca 0x24ea1d2c9990ae9))) (q (q (w 0x16140eb43e786e2 0x4ec3c145858942 0x178601d84848277 0x178230bc021146d) (w 0x1c540e8461f87a6 0x1954327858b0bae 0xc340fd41d192a2 0x202c50685f083f7)) (q (w 0x82c29781088be3 0x4261f0841b111e 0x984093858711a1 0x6cc0e4853910e2) (w 0x49e06c801f0cfe 0x7fc13088b9125d 0x49c49e800b0122 0xfd401086a30982)))) (q (q (q (w 0x112423584b307e6 0x106c1f0800d12ba 0x121a093c01f0cfe 0x4240b483f50fba) (w 0x106c1f0800d003e 0xcb619682ca8967 0x56416587e10699 0xf04259843b0872)) (q (w 0xf840068457111e 0x1a5a259c1270836 0x128431d86f312a2 0xb2c0ac84c10fc2) (w 0x13dc216843b0d46 0x257422484b3119e 0xf840068457111e 0x12ce00f867f0836))) (q (q (w 0x137403180d10cd9 0xe43e6803503a2 0x36435182dd063e 0xfd4243817110e2) (w 0x15b421d829907e6 0x7240e381f302b2 0x49c46c84b30366 0x223c4ae84490782)) (q (w 0x4240b4823b08ae 0x19fc20d83e1001a 0x221a01ac6a1003e 0x1c3426f83c905da) (w 0x194c1b583710dae 0xe5c0e885eb0c9a 0x164a031c4c112a2 0x36433a8127809e))))) (q (q (q (q (w 0xd8426b416987ea 0x72419588e9068a 0x5a401c884510e2 0x5540ad86a300c6) (w 0xfd449b80d90042 0x267c47e846b07e6 0x2574350823b006a 0x112400f867f07ca)) (q (w 0xd620d83e1001a 0x18e28c89a50275 0x267a01ac68b006a 0x13042c241098212) (w 0x146c1a588ee82d3 0x6ce14a82ca82e3 0x5a20e4c48d0941 0x5a633f86af0476))) (q (q (w 0x2ac1658305058d 0x13541b140ab86fe 0x2ac12d838d03a3 0x7c1f083d1079a) (w 0x7ce06980ba8157 0x19cc14ac04f0ea1 0x9cc05581f30cd6 0x740ac81690696)) (q (w 0x10b421d80d90032 0x233c110811709ee 0x223c4ae801f0cfe 0x18c35083e10836) (w 0xfd430b8a4e8033 0xf4c2368716803b 0x2ae28f834b079e 0x104c16581f503a1)))) (q (q (q (w 0x1c5c180825b060e 0x106c1f080bb07b2 0x96a05dc005003e 0x66c3e4411781a6) (w 0x13540d98457090a 0x7c33f841b097e 0xb244da856c82d3 0x23a4116832f03ea)) (q (w 0x18c05d811702d2 0x26bc216801b0ac2 0xa5c0028007038e 0x56403c80ab0872) (w 0x7c28f801d0876 0xf841a5841b111e 0x13541ae88e88157 0x1e4c11180b88177))) (q (q (w 0xf4405d832f071a 0x71c00380790156 0x10e40ac89af052e 0x147c00d801d0876) (w 0x106c447801f0696 0x6434c806307c2 0x1a62003c0630d42 0x1a2c00380199212)) (q (w 0x1e3458109006a 0x127c2e183410ba1 0x48410581fd0406 0x189a00ec42312be) (w 0xc9409240358982 0x2ae0e7820e80c7 0x74a05cc23f0ae5 0x1ccc0eb40bb8392)))))) (q (q (q (q (q (w 0x23044a1410981c6 0x1b741b5829a822f 0xe5c26085eb0b62 0x4260848758824b) (w 0x4c33f4169809e 0x7402d8a148393 0x9c34b405b934e 0x257422a87ce83a3)) (q (w 0x12d400381d083e7 0x7d6345841f0d32 0x99434885ed0409 0xa8411d844304d6) (w 0x1b74202422d872e 0x25440f582e7078e 0x18ec37984c1072e 0x8b44fd86450e1a))) (q (q (w 0xa6e513868a845b 0xb1e10289d90f8d 0x127c20a83411471 0xae407f888f08b2) (w 0xd2434085648573 0x127408181f906ca 0x115c153800d082a 0x19ac15c83690712)) (q (w 0x1a6c339804f0e32 0xa6c47c81f50d42 0x1a2c206867f118a 0xf041a68007083e) (w 0x19ca0fcc8f903ea 0x1c11d869b02d2 0x103433f81f90536 0x25420fcc41f0d16)))) (q (q (q (w 0x15fc3b485f10e36 0xdc41b581fb0b62 0x130433f823b0db2 0x8b433c41fb872e) (w 0x115c1538414845b 0x11d400a800a8537 0x7d420f800d0072 0x1a2c105856b03f2)) (q (w 0x5a200ac5fb093e 0x4c33f869b0476 0xe633981f5000e 0x484105841f00b5) (w 0x82c09080150d16 0x7e200ac0390d16 0x5600a80399346 0xce202dc4c10459))) (q (q (w 0x7d4292801d0b46 0x16c01c80150d16 0xe400383fb03f6 0x1e0fa8015039e) (w 0xcc4003877b0cfd 0x7d41e0841f002a 0x1fc3c840078d16 0x1c6c36440158cd6)) (q (w 0x1c351401d925e 0x2522003c1f90a26 0xfcc1fa80790dbe 0x116423581590ffe) (w 0x4ea01cc3e11186 0x474514405b8a32 0x16820faca3b02d3 0x1cec2008911002e))))) (q (q (q (q (w 0xfd20fcc41b07c2 0x435041fb88d6 0x151439987ad039e 0x8b6003808d013e) (w 0x8b433f820d12d1 0x8ec2c0422d8d46 0xae61de8098854f 0x79c2f083cf0e2d)) (q (w 0x236420d83e1000e 0x4140f842ed91fa 0xa0c219410583da 0x1da4309814f033a) (w 0xd4c16d82f90afe 0x53e26f825f09f6 0x20c20cec9b91341 0x4c43238655029e))) (q (q (w 0x4c611d81b50982 0xec0948153088d 0x1a8c13481308077 0x4c600383fb12ba) (w 0x98413483db0d45 0x19e2868066829f 0x130433682410901 0xc0615584148507)) (q (w 0x882086c10d0d49 0x1a62182c0fb0366 0x19fc350810d08a6 0xc7e0098672860f) (w 0x242418383310d32 0x144c35184e30c3a 0xc1e003867f11f2 0x11ac46480fb0131)))) (q (q (q (w 0xcbe1c788f911ae 0x20c063804b0cc1 0x11e423d801b002e 0xc141fa8221123a) (w 0x100c1f0809901f6 0xcbc1348677071e 0x1c271841f1212 0x26647c85130d46)) (q (w 0x2c32b87cd00c9 0x4ca032c0af0182 0xf1c03286d50106 0x6843f9854d0e1a) (w 0x13fc3ef86550ca6 0xa5c171801b04d2 0x76c0ec81590ce6 0x11ac46788c901f6))) (q (q (w 0x112423a845908e6 0x187404c801911ae 0x1a8c271841f0976 0xf8400388f90a26) (w 0x76c01c40198832 0x112423582831192 0x1c25d845311ae 0x107c47c85130d46)) (q (w 0x19fc18380190d42 0x6648486990c3a 0x175c0f88a4911c9 0x23ec32a864f0fe6) (w 0xe6003808d04d2 0x23ec01c818b0ca9 0xe6003808d04d2 0x1960698a310179)))))))))) (q (q (q (q (w 0x1e403280390505 0x112422b845902b2 0x1a8c2608419000e 0xd342b081df12ba) (w 0x19fc1f0841b0032 0x79c30f82ec8073 0x147c20d83e1000e 0xfd44a9822080cb)) (q (w 0x291401c800503b2 0x83409d86a100ca 0x1c0f385610a3e 0xd3420d83e10cfe) (w 0x2b433740398032 0x10e431382cb0482 0x64c067835f085a 0xcfc26082690322))) (q (q (w 0x104409485310682 0x1c0f388f7032e 0x19fc0fc841b07c2 0x23ea032c0190696) (w 0x257435184c10ad2 0x1c35080650892 0x7e433b804f07c2 0x16c00c834b0cfe)) (q (w 0xe633f803903f2 0x1274032c9571041 0x1e620a840f0206 0x26600c834b0d31) (w 0x1582056c34d0031 0x7cc35140af841a 0x2f6003826104d2 0x1c34b808d0ea5)))) (q (w 0x11242af40c1809e 0x257401d87f30d46 0x124424483dd03da 0x2f420f800703ce) (w 0x1a8c32a82bc8077 0x41422484550fe6 0x1c216843108fa 0x63c0bd083e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139103724535895),(1,3173083187703512612868),(3,16711999542),(6,9187550532977523703905),(8,12102523333613684621382),(9,1026920227353051177),(10,99515802632220),(12,136904701575220),(13,1613965),(14,572025878461530165),(15,127008962437301),(17,1139547608681193629),(19,136904499978327),(26,572025879401054268),(28,1121523316176977972),(29,5192920855578783153884196567277590),(31,153937466695687),(33,13909417055253822767133),(36,1333121018059104261),(37,34087612104721),(42,7563957791726800871560),(44,7674638256168252833927),(45,1139547610426417320),(49,14648255179535881527337),(50,549710364954037386146134409224),(51,1148557009912316124),(54,1270064574820999191),(56,1139534965237276850),(57,1878069770264739893),(58,13909417057456000319541),(59,940931148534558578333876600892),(60,4827787959670983382843336576917512),(61,63475284052849770200481939),(64,76775349870719781284741294),(76,1121523315237453876),(83,14967038078),(84,118209647976595),(85,101717040758837),(86,1121523315842400308),(87,1121523315909238953),(88,47832782790709),(89,9224371956933029675195),(91,463918593931976726),(92,1842040971165384750),(93,14020912673431214325813),(94,140754200354879),(95,7564052382712339865754),(96,1873634349687685161),(97,9187491980684071469263),(98,139104932896956),(99,42540346757099784103500002829881491460),(100,8121065517),(101,1139534415212552337),(102,43985162911752),(107,140204712624301),(110,562974695184465925),(114,1603336999258103813),(116,1603450798913003525),(117,93098061459254595981475844),(127,1153060607593136285),(130,93694038664121072536961028),(131,563016477566214180),(132,454896551270359048),(134,8412724221587978780758),(135,1052357243690982082456530075695),(137,17531416839961858464342022),(138,4686017986358740967464),(139,37782510954696409708994582),(146,2576175535202539494375867891916808),(147,32988905938980),(152,9187519004474482270249),(154,31133566412661804285370376),(155,1333121018595975206),(156,13909308957866978517030),(158,1783495277937418316),(159,1540282205959020614),(161,140203706269883),(167,9187523510821009743927),(168,220455974060076),(171,103915929854108),(178,14020912674531866746925),(179,8120623111),(180,1044962122311000233),(181,12819341489),(182,1153052362061512877),(183,77380587552798587014054061),(184,1139547610023682263),(185,572025880273592390),(186,4686036011202946515004),(192,66527366266927),(193,14647975868945192624151),(194,886403153092134329877170602060),(195,169328482099236),(196,9445746397715736666272),(198,77078282337941882249027756),(199,1261074419808641029),(202,1153051262549614759),(206,7220805244477473225539284913045550),(211,12483698833),(214,631424987086797864001653383302),(217,1031444175261311109),(222,1148554809681158270),(223,19042574141505591390339090),(226,1148536114828992693),(228,1026874047126208553),(232,136904500232375),(240,110629920931005530200719430),(244,4021822604766240948252),(245,14093884498192760496175),(247,56630687752233),(250,633901773232535028717703258281),(253,9482702941756369682596),(258,106390084249006639556182060),(265,1585335794821480477),(266,4464571480832150511656),(267,9445881507353757933740),(268,1652882090032988199),(269,933473892974127122781447839785),(270,15385156547615750807578),(276,124258908332187),(277,3542202753600629358668),(278,1121523312150691927),(281,69827108986909),(286,812126751030109872368464019474),(291,37478951172067865758367772),(293,139100905971886),(294,139100905914525),(299,4648863265240792809516),(300,175925887311889),(301,138551150149788),(302,138551150108828),(303,1720444885033271351),(310,9335065933273479381197),(311,572025880273846332),(312,1031427681043259561),(313,12819292332),(315,17114325164),(316,1130504123529347222),(317,140200551833772),(319,9408979025202163466421),(320,1144045709810942134),(322,14020966716627682312237),(327,1148557009174143191),(329,1044961022799651021),(330,29139809894429),(333,1044962121573064870),(336,6308945927),(338,70126220933327874010955926),(339,68723637936181),(340,9187519006129992007815),(342,53332153065480),(345,3800484176835083935785),(347,103912372641847),(348,1148544913069760644),(353,224306412503116),(355,67299307506918905231849586149434949640),(360,4575211414528773963804),(361,114860939934234693262360653),(362,1148548762098712766),(364,1013430327178879111),(368,180326685523973),(370,56628540227591),(371,15238595941778422685775),(372,9445881522749269713084),(377,13209454080476299665487),(378,140204712960188),(379,68629144009654251201440942259461283910),(381,1153060607929049209),(382,140203236532443),(383,126457864577158),(384,8781695141207319298183),(385,15237474529527617470473),(386,75264155698216895199486085),(388,127008023109777),(393,12397473078210477015116),(399,1026920232117870678),(400,77077507489113046001041542),(402,188022797295635),(403,1751949738842415122),(406,8338856175002692501651),(409,633902377621617324592161013894),(411,1540300897656692758),(413,55617339782627599774916695),(419,735403486688466248008510922790),(427,15237452008780970213426),(428,1148536114761842854),(429,1008928926910218396),(435,1126023616599310493),(444,563016480049299509),(446,18790670343),(448,1153060607526084765),(452,139103053660317),(456,436899747497435206),(464,855785096552194183),(465,66526292402217),(466,871547267936407506831356313628),(470,9445881507354093674656),(471,1139534415548506272),(475,140754602909886),(476,140204712845519),(479,140754602811582),(482,1751934893556162604),(491,1265581320789745743),(493,9408961001457939103841),(499,314474553005990655443782287404),(501,1139535514053419196),(503,1612464595372122159),(504,4685743240939995267094),(511,9445795942802819522620),(513,127008962699471),(515,8707750515283405938852),(516,1711436584253612092),(517,279256165802983460),(523,8377207150223629689048501349703702),(524,127008962420909),(526,1040457422433755271),(538,4575283464424686755886),(546,1396146124611698710),(552,115465919361883271307444302),(560,9408884439714182652111),(561,633902378322634137839231926441),(562,13134568224772871036973),(567,562979093835128840),(571,9445872500154973249752),(583,3375126),(586,1153060607593193646),(592,1711436586065690677),(600,563017030408970281),(602,136904768757975),(609,136904567431383),(610,208915598770235),(612,38386973832962032418611222),(614,1179657),(617,175930249445405),(629,124830151204862004552196151),(630,9445872500154570563741),(631,1585336894333091919),(634,126035202667773253900558386),(635,1121522216464916676),(638,1720444885033164879),(640,9482775003198496850098),(648,140204712927439),(657,6003845798770920023015486570676228),(659,126039962567322489535766569),(660,213858904293420),(661,222652312633348),(662,224851335888900),(664,1040454673789214919),(665,162730942472230),(666,216057927548972),(667,7708187255893969360901993266790460),(669,139104932921528),(670,38387896273771052065546287),(671,1148517422460141725),(672,153387912511564),(675,3449113),(677,3514649),(678,3547417),(679,3350811),(680,3252517),(682,828762948898177174),(683,3252519),(684,4686017986907825815607),(685,15237402456538739040278),(686,2924897),(688,136904701649080),(689,70126220951332925597876375),(691,3547433),(693,968375087236694163),(694,1121523316177813670),(695,210564999929897),(696,222105241501740),(697,224854020571180),(698,4575211414528572620828),(702,167681563672652),(703,222657145061452),(704,34088887443509),(705,1607853794636169276),(708,8707908163812231250052),(709,3547445),(710,69823015346229),(712,1400689311288770615),(713,32988905897992),(715,66526225334325),(716,1837518131762454546),(717,3252549),(718,14611406643272297840669),(719,53332622934057),(724,9408884439714115485872),(726,3547457),(727,1612345298226036774),(729,8120664112),(730,1860056471401062422),(731,1445725305884565583),(732,3449161),(733,3481929),(734,3514697),(735,70126220951332925597876358),(736,93089501958331363569483780),(738,217709342736460),(739,572025878461734967),(740,1148554809278390455),(741,66524480462901),(742,8120680508),(745,1153061709319880919),(746,1013430327178879174),(748,8449437548707872874653),(749,3514711),(751,14094852773212156780599),(754,968374535333134468),(756,846777897163571333),(757,4686035998008136097852),(759,3547153),(760,1819630179841384489),(761,7261357683376656163557300047781892),(763,6510313489),(764,3416421),(766,279256165937201174),(769,7748727289405614060789395989651518),(771,4686036005155699957847),(772,3481959),(773,123709689569486),(781,1153061709319749822),(782,139104932913368),(784,218256749289476),(785,15237452002731642806327),(786,1720444883154198590),(787,563017030878871612),(790,3121529),(795,572010484828921904),(796,139102919516317),(804,38387490413869084560539692),(805,436899746759098376),(812,11275468809),(813,14906356375771442167814),(819,218254266122244),(829,55528894382121),(830,6308945939),(834,9445881522746249633949),(835,4095636594410358423596),(836,139103322218524),(840,11363649245956354195462),(854,69827108929583),(857,6004321182253595136336352428212229),(862,13209409048328652177495),(863,56826586148181901351099326660969087020),(865,828761848849604741),(866,855785096552554646),(867,1121523865598214328),(868,1720444885033271358),(869,32989040254998),(870,423386198426435592),(871,169328817659957),(872,3383639),(873,3383607),(875,3416445),(876,4612235510914550038588),(877,1589839396126687324),(881,1071984270166614182),(882,18791194679),(883,1153061708313116883),(884,423386197755600918),(885,4686022494356415168604),(886,12655038443398636167190),(888,1148557009912430812),(889,3383679),(891,15905816676),(892,1612349146651205702),(893,11437553349376742924335),(895,1153045214162247825),(896,3579091739247999860758),(897,3137889),(898,210562987049040),(900,1148557009912398040),(901,17114833071),(902,3514721),(903,23689936956),(904,9445746394417134690464),(905,9445872507300859060397),(910,571990141716283430),(911,77077507502626044578029774),(912,1153060608197492924),(913,3320765255823988736044),(914,26642366473),(915,4686035998008270356542),(916,18790621189),(918,1148554809748234455),(919,108210298300759652438523911),(920,139104932528297),(921,3416373),(922,1153060607593390268),(923,1153060606586618013),(924,828762948898250902),(925,1153058409375244457),(926,1153060608197550268),(927,68727597301805),(928,170428463505427),(929,8120680496),(930,3383655),(931,1153061709319692351),(932,1139534415481462938),(935,175942530408493),(941,66526963794000),(942,1396185707164614694),(943,572025878327312444),(946,3407913),(948,4095636601008770613294),(949,13208332683068834242601),(950,4161241096),(951,436900846270726152),(954,2324537475457372700676),(955,1603350193599430733),(956,34088082022438),(958,4612235510914415722556),(960,828762948898160788),(962,14094708658021262041135),(963,175930383720496),(965,1396149973036736550),(966,3137817),(967,828762948898046100),(970,71939646596699983966560264),(973,7010591510958058078358),(975,1711437685778645084),(976,1396185707164639270),(978,1540353673946251286),(980,169881056804944),(981,436900847075967036),(982,169333179736117),(984,18790817814),(985,563017030140674077),(986,34088887427122),(987,77380034150470326601253037),(988,15034163287),(990,572025880273715260),(991,7674638254518985408648),(992,572025880273731646),(995,1824027674583752780),(1001,1022418282630906004),(1002,9408852906269715513494),(1003,1396172513025081391),(1004,4026925097),(1007,572017632124321840),(1008,1017933926738911410),(1009,76473819184913246393303190),(1010,1477237308465381417),(1012,1612349146651205670),(1015,193520556679197),(1016,846777897297813668),(1017,3547447),(1018,8560329705972452130985),(1019,1711498158918287452),(1020,8449437547608159789189),(1021,1121496924677243028),(1022,217707194990636),(1023,103915996954781),(1025,1139538264443338916),(1026,2531609),(1028,9408852906269715611798),(1029,175930383654953),(1031,124830114032150680236122167),(1032,10470006845),(1033,85770296369245),(1034,9224227824150620029085),(1035,53332488617992),(1036,1121500773102297238),(1037,1139538264174731440),(1038,2293777),(1039,20871036936),(1040,279253416017051656),(1042,1387164214124494853),(1044,11216881431652193370152),(1045,2629913),(1046,193520556818511),(1047,175924880678941),(1048,1711437685778513980),(1049,10470203527),(1051,1720444885033402430),(1053,1153061707843354796),(1055,13023973324872827199510),(1056,208915598639163),(1057,10920720216006993453064),(1059,1720444884831576111),(1061,140204713033950),(1062,1585320401255981085),(1063,991273),(1064,1711543788650594349),(1067,18790817797),(1068,991254),(1069,8120352776),(1071,1603340847884836932),(1072,2140043014223769698320),(1073,4021840609816753848364),(1074,210015244501051),(1075,13135667103081949831245),(1077,14094897809210108289103),(1078,175930384293947),(1081,66525822763016),(1082,1148545463832068262),(1083,968378385771675814),(1084,991240),(1087,140202833838225),(1089,140204712845493),(1090,932341890627543180),(1091,4021840617514677665836),(1094,139103723774005),(1097,572024229194088508),(1099,131407076188294),(1100,2031657),(1101,945824576877196547209141010476),(1102,4161241110),(1103,1860056472475123774),(1104,2140043011473245519876),(1105,193520556818449),(1106,175930383761463),(1108,77380661366798129219485894),(1109,999917878961684551),(1111,1139548160517742812),(1112,1153060609606852828),(1113,127006881996969),(1115,1148554809681100897),(1117,1044961021390258340),(1118,140754602934444),(1121,1044961022799421613),(1123,3375225),(1124,129757876101284),(1125,140754200338616),(1126,140204444524728),(1129,139104932896952),(1131,1121527164602982497),(1132,1153058409308528824),(1133,224855966539780),(1137,572025880273862718),(1139,115457101791187840623108118),(1140,1126026915805282482),(1142,140754602934447),(1144,1148557008301646014),(1145,1153061709118496990),(1146,1153061707440578750),(1149,1720444884832075831),(1150,1153058409308528856),(1151,15053106167432971141196),(1152,9445881507353825247377),(1154,1396185707164614678),(1155,1396185707164639254),(1157,18790662161),(1158,1130525566757953671),(1159,9445804952206936891567),(1162,1396185709312139317),(1165,4685968444013859700798),(1168,140204712960220),(1170,140204444549304),(1171,126457663250599),(1173,139104932913336),(1174,140203236565158),(1175,175930249560117),(1176,77380587570814084632092829),(1177,1040432680737775752),(1178,1837528577726980174),(1183,1860038328989499447),(1185,563017030140936221),(1186,68727597416477),(1187,1122425),(1190,136904701649111),(1191,1720444885033271343),(1194,193520556802065),(1198,140204444541154),(1201,1585336894333091927),(1202,702630269534609470),(1203,136904567095422),(1204,140204444541112),(1205,13691822245),(1207,1153052362330144817),(1210,1126026365982359730),(1211,1387164214124494889),(1212,1153058408301519029),(1215,188023401275411),(1220,1130507972356915350),(1221,1148555359436914863),(1222,1153061709319774398),(1223,9445746397714998100125),(1224,1720444884026613847),(1225,314465485176778209904411656236),(1226,169328817692725),(1227,140204712927415),(1228,193520556818509),(1233,17249017980),(1237,9445795942808659026095),(1239,13691822229),(1241,1697904892972613687),(1243,8120885303),(1245,224854221955118),(1247,31131795439656287464644612),(1248,4612091385279905505326),(1250,68727597342768),(1251,1153061709118447799),(1253,572017632325853239),(1254,3726512548007251353608),(1256,14093884496543895789647),(1257,1540300898462031959),(1260,1585447395251560456),(1261,14811038588914363713847305),(1263,1711436585126060123),(1267,11806744970122809753660),(1268,30829748429675369062522886),(1269,222109872152620),(1271,1612356293946564646),(1272,193520556802125),(1273,193522435891277),(1274,13691822217),(1281,169328347815977),(1282,222105577119788),(1284,125909249401001),(1285,1387176309222187044),(1288,68727597416507),(1289,1387164214124494893),(1294,9335065933273747808416),(1295,14094753694022032130095),(1296,1121522215793655977),(1298,9187307307257403064453),(1300,1044962122311000230),(1303,6789217066326523355284),(1305,139103322218702),(1310,8560329682332012560534),(1312,13691822215),(1317,238048294379556),(1320,945824577910272770929064509484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733157,get4 s2733157 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733157 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb406f881f0209 0x136401d80e5018e 0xc74027869b025e 0x147c05e804b0cbe) (w 0x125201dc007011a 0x1e5422b84591466 0x147c05e803b0d42 0x1a5c33f841f0ac2)) (q (w 0x17e434c804f000e 0x2bc339403b8182 0xe404c86990076 0x1ee400c40398cfe) (w 0x13e201dc0390782 0x34432c80a50f1a 0xd2425f80bf071e 0x1ffc22484a30452))) (q (q (w 0x1f8420182cb0552 0x19fc20c81590386 0xaac2b188d708b2 0xe41e08019069a) (w 0xf8420f800703ce 0x12c24c88148097 0x10640ac81c30ffe 0xe446b84590cfe)) (q (w 0x2c114807a8097 0x12c2df833d0682 0x5640e187e1060a 0xf8420f800703ce) (w 0xd34201867f0832 0x235c22c83c10032 0xe433f831f0072 0x107c1ed403b8076)))) (q (q (q (w 0xee01c803b0d46 0xcc1a680a90015 0x4744598933144a 0x19fc10683c10032) (w 0xc02019c0390076 0x12e211800b0246 0xa942a1838f113d 0x52c01e802f014a)) (q (w 0xbe00581230556 0xd34025844908ea 0xcc517807f00fa 0x83439d83c10032) (w 0x1a8c00382690cfe 0xe401d842307b6 0x1f4025834c8067 0xf0400c867f00fe))) (q (q (w 0x2a4025403b8072 0xec3e980f1069a 0xe41e08019001a 0x3633f820d0846) (w 0x1fc03e802f0699 0x112422c8475145e 0x6428986a3001a 0x83401982610782)) (q (w 0xe4211867f0e76 0x23449f848e801b 0xbc1de810c805f 0xcc13083c10cfe) (w 0x13cc0de8007001a 0xbe01c88b7071e 0x29201dc3290699 0x13dc05f80d10cb2))))) (q (q (q (q (w 0xf84474803b0596 0x3401c83c10032 0x89c10f867f0386 0x153418f8033044a) (w 0x115c14088fb0caa 0x1c0f3867f0892 0x130401c8033001a 0xc7a017c02f0d46)) (q (w 0x3433f802f11ae 0x1e2017c6a10072 0x115c18483bb0cb2 0xe041a682cb0a62) (w 0x19fc01785190046 0x98401c83c10032 0xcc0068007083e 0xe41e080190f72))) (q (q (w 0x662a186e4801b 0x8e01c83c10159 0x16b4017c811050d 0x9a426088fb0caa) (w 0x6f435140338d42 0x112400680070066 0x4c02d803911ae 0xe433f80230662)) (q (w 0x13043d940138ce6 0x8e4d1866b04d2 0x3400389690d46 0x19fc39d820d0072) (w 0x1602006c0130846 0x434b40138472 0x83a000c00d039e 0x24ac28c80ff03ea)))) (q (q (q (w 0x73c00381e7083e 0xc2432f4033801a 0xcc1b4838912aa 0x1c74009822f0cd6) (w 0x9a41a58699036a 0x43d085950e1a 0xb2a019c00d000e 0x24c401cc43d0c72)) (q (w 0x9a4009866b0712 0x73c00381e7041e 0xa6c28c892b001a 0x420f80330206) (w 0x29440288248027 0x29c45b4033808e 0xd2c34c80130d46 0xcb2000c61d0002))) (q (q (w 0x1a8a009c7f50396 0x1644483403b8a02 0x3d40fd404b8982 0x600086a080b7) (w 0x56413481cb0075 0xfd406c80ef0816 0x6d4005832b08d6 0x5a420e8007001a)) (q (w 0x16c01dc3e10836 0x1e620d83e111fa 0x257405e80350d45 0x3d41fa842d00b6) (w 0x106c1f0800d0476 0x10e4009403591ae 0x106c1f084031412 0x1a8a009c41d0016)))))) (q (q (q (q (q (w 0x15b4134833f08c6 0x36407781410816 0xec46c801307ea 0x1c0da8079006a) (w 0xf84000800d0476 0x19ca009c8d70836 0x341f080130262 0x6d433d40138002)) (q (w 0xee0a78006806b 0x16e00682a7000d 0x19cc02d84230075 0x34003869b006a) (w 0x1a62009c0010026 0x4e34b8013129a 0x83a01dc23b0b19 0x79c2798969045a))) (q (q (w 0x16e003800d039e 0x1da425082db1061 0xe6c1ce817f0dae 0x24542e3804b0b1e) (w 0x1304046823b07e2 0x1a8c003800d07f6 0x4c02d80130002 0x1e106867e8003)) (q (w 0x2ca006c2630789 0x19fa009c329076a 0x12e11786cf1106 0x1fda02dc7f30f15) (w 0x1e62818483097e 0x165a03dc5e90cfd 0x102403b40998472 0x2b61d380c280ef)))) (q (q (q (w 0x1412057c31904d9 0x22f2059c45d121e 0xdac1c840bd877a 0x3061ca882c817f) (w 0x124c0db817d0d7d 0x1d3c1b5892f051a 0x1cc36885ab03a6 0x15142a1854b0e66)) (q (w 0x206433f40c78476 0x31c1b88072819f 0xecc38f40c78a8a 0x144c1df40df8592) (w 0x3d613e83b681cb 0x282a07dc29f0ab1 0x32414684a102ba 0x93c33f40c9846e))) (q (q (w 0x3de07b867e820b 0x732076c0ed0cfd 0x77433f410d839e 0x4a6361867e8247) (w 0x19fa098c6c50cfd 0x78c33f41338412 0x5060f2867e8277 0x19fa03fc07f0cfd)) (q (w 0x3c433f407d80fa 0x53e103867e81e3 0x19fa0b4c1c10cfd 0x92433f418b8386) (w 0x3ce079867e8323 0x84207cc0f90cfd 0x73c07e4193839e 0x4060e7810081fb))))) (q (q (q (q (w 0x19fa0cbc1cf04b5 0x94c33f41b783b2 0x706128867e837b 0x19fa0e1c7f10cfd) (w 0x1ffc33f41cb8f1e 0x7663fd867e839b 0x19fa0edc24b0cfd 0x1f4c33f41dd8e72)) (q (w 0x2a6054867e83bf 0x19fa0e2c1c50cfd 0x1fe433f41e38bb2 0x7ce3c0867e83cb) (w 0x19fa0abc1cf02ad 0x14fc33f41cf8fc6 0x7e6138867e83eb 0x19fa0fdc27f0cfd))) (q (q (w 0x230c33f420792f2 0x7e00f867e8413 0x19fa106c5550cfd 0x106433f4015802a) (w 0x846000869c841f 0xb741fc421f8d3e 0xfda110c439090e 0x8d405c41df83be)) (q (w 0x1b442a380628173 0x27aa031c5a30b4e 0x17140318287105e 0xdcc1b683970afe) (w 0xfc33e866680c7 0x202c42b82650ffa 0x16dc1eb8287105e 0x226a031c39700c6)))) (q (q (q (w 0x122c4a142279332 0x1ccc36b80ba8453 0x14ac17084328177 0x15c44ef860f045b) (w 0x6ec0b986490a52 0x7c40f683fd0222 0x18ac36b88e3089a 0x1fcc3a086330b7a)) (q (w 0x18a437986c90c6a 0x185411641118956 0x277c11a80b90ae2 0x5ce0b9822b0812) (w 0x10cc1488313057d 0x1c941cf82c113be 0x173c30785e70a56 0x14a40a885710ffa))) (q (q (w 0x5cc1fe875d0376 0x112c07d81110112 0x16f42a688e3089a 0x13042d682850c66) (w 0x1fcc3a0862b0dae 0x18a437986c90c6a 0x44613483c10956 0x1ef4137840903d1)) (q (w 0x546254862b0dae 0x1a5a0b9c0d3131d 0x203c34e41ed8746 0x18a40f6867301f6) (w 0x119207dc6970956 0xecc281422b82c2 0xdac443422d89a2 0x138426f89d106e2))))))) (q (q (q (q (q (q (w 0x25bc3a142498982 0x44447d85210892 0x13cc21384a504d2 0x18a437984c109b2) (w 0xf9c34c424b8956 0x44447d84c5047e 0x130426f86290de6 0x12ac31586d70f3e)) (q (w 0x92e125842d049f 0x1f041c783510435 0x3ec25281110952 0x1e1442140fb84d2) (w 0x159c3798687009e 0xbe411f82350fe6 0x238c0ba86350c52 0x19cc07d84a90f82))) (q (q (w 0x1e143a1417584d2 0x18a437987f30d0e 0x130431586d7050a 0xbc05a8151046a) (w 0xbe425486350b5a 0x1f04097811511c6 0x19ca0a8c17504d2 0x3ee0a880fb0496)) (q (w 0x8fc324842f049d 0x1f042e68a110726 0x3ec34c869b11c6 0x3ee13481510222) (w 0x922088c7290345 0x168c2d286f30dae 0x128416d843282a3 0xb1a0bac23b09c2)))) (q (q (q (w 0x190432285b90e1a 0x21b42b9861502ea 0x36c0a8880b0be2 0x8ec260804f024e) (w 0x5464358722824f 0x5d621d80f907f1 0x86e27289ab03b5 0x4ea11fc51711e9)) (q (w 0x54207bc10501ee 0xdc41b5816110da 0x20c42508a1f0b66 0x18d42d684c10476) (w 0x18cc38686290de6 0xdac1e341058956 0xca41b341518726 0xb64157424989a2))) (q (q (w 0x27ba125c34b0baa 0x92a127c84702f6 0x1da125c0010592 0x35a03bc2ef0476) (w 0x35e38580bd049a 0x62126c3830e69 0x1a8a00cc08d0ab6 0x641308269131a)) (q (w 0x1c3984019853e 0x1534372869684a3 0x1a7c129c4ad0c6a 0x146c00c425184a2) (w 0x6634f821f0d2e 0xebc39b82fb0595 0x19ac34480d30a3a 0x642e5822f0472))))) (q (q (q (q (w 0x7bc10f425184a2 0x7b400c425b8d2e 0x17c200cc2510ce6 0xbda0f6c8570a56) (w 0x1b4427e844b073a 0x7e433942518de6 0x9b611a899483f3 0x1d7203cc36900f1)) (q (w 0x204c350426f8206 0xb2c0d988ba84e3 0x9fe469869a8367 0x234a022c0450b25) (w 0x16720dbc0c5036e 0x27c3f780470c42 0xa062a5870d014a 0xa0e16282c90715))) (q (q (w 0x14da148c34d0e11 0x18ac36b86350b5a 0x19ca152c6330e1a 0x3cc339414d829a) (w 0xaa6510867281e7 0x15ca0a4c1490ce5 0xa1c1468265033e 0x1702155c80b1376)) (q (w 0x162c143874f02fa 0x16cc31a80250b5a 0x8e4255887910b2 0xaf61ba877c804b) (w 0xba2126c51d0499 0x54444d42bf8996 0x1354009415190d6 0xb0628b83ac8027)))) (q (q (q (w 0x14f210bc517042d 0x9a426442c5889a 0x93e0bf824e858f 0x287a05dc23b0175) (w 0x139c10d42c98982 0x94615182508437 0x19ca151c161110d 0x6a433942d98856)) (q (w 0x6ae0d586728353 0x19ca076c0ed0ce5 0x109c33942dd8852 0xba6210867285c3) (w 0x19ca105c20b0ce5 0x69433941af835e 0x1460288672834b 0x19ca078c0f10ce5))) (q (q (w 0x464339414f829e 0x46e08d86728233 0x19ca08ec11d0ce5 0x3bc33941218242) (w 0x47e08f867281df 0x19ca003c0070ce5 0x52c3394145828a 0x51e0a386728297)) (q (w 0x3f2095c12f0255 0x4bc08040fd825e 0x6c609781b08203 0x31a055c12f0155) (w 0x3cc1fb40c78476 0xbb61888872825f 0x416255862d0209 0xa5217bc23b06f1)))))) (q (q (q (q (q (w 0x8ec348429581c6 0xa9217cc92f02fa 0xbbc31586d70812 0xbbe319870d0796) (w 0x197c28b831d1201 0xbee1a786a30d32 0xc0609082e9028d 0x51e0d580ef028d)) (q (w 0x21e431a800f1495 0x3e11c84ab004a 0x9624d807f01ed 0x3de0d581a502b1) (w 0xb2a182c50f0d09 0x147c0c487110496 0xd2c05641898696 0xc1e1d58696815b))) (q (q (w 0x180a184c88d0d39 0x80c1008261093e 0x1b4409084170106 0x9b429a43138de6) (w 0x26fc0158522863b 0x25dc07480a10372 0x17e42c5854d01c6 0x159c09b804f0c56)) (q (w 0x6e40ea402b8c6a 0xa401680a081c7 0xb608c81588053 0x7ca074c2d91249) (w 0xba40a5413781e6 0xb6c431414b8242 0x7ce16c853a83ab 0xc7e0fe816b0289)))) (q (q (q (w 0xca6135844d106d 0x160c21880e707d9 0x2ca073c2430862 0xafc27481db05be) (w 0x532059c4cb087a 0x46c018815901da 0x90e07681448063 0x476174811d1451)) (q (w 0xfcc401881b12d5 0x22c4111849701ee 0x88e17084370e42 0x119c38981b10905) (w 0x86c39e88028363 0x3f210dc2e101e6 0x6ac24340218042 0xfe207ec2e10876))) (q (q (w 0x78215fc2e101e6 0x7862d786f90432 0x11542d4816d0319 0xc6018814482db) (w 0x63618c84410905 0x8320e1c0ed0385 0x2760a7811f013a 0x7060a781c10385)) (q (w 0xb0a0e1c14f0389 0x225c1a141c59376 0x141c2848499121a 0x8bc1ff875a8433) (w 0x248421b82f506d2 0xb2a17ac50f05c2 0x143c1dc80df0166 0x9dc235850a865b))))) (q (q (q (q (w 0xafc0ba8497017a 0x4be17083bd025e 0x196a0bac35506ad 0xcbe0da81750afe) (w 0xac4118843510bd 0x98437c85cd0516 0xe3c425861b0892 0x1cbc197875b078e)) (q (w 0x1a6c1ef82f310ce 0x16b428784d905ea 0x1d1431585f90b16 0x1f5c319870d0c52) (w 0x12bc31a87f3036a 0x204417783c68563 0xcbe319870d1026 0x16cc143822b1409))) (q (q (w 0x16b4161857f0172 0x129c31585f90c6a 0x61409f83908457 0x30434d83df10ce) (w 0x17e414f84f305ea 0x18a43a286d10c56 0x4fe25786330e1a 0xac433583050d15)) (q (w 0xee419682cb001e 0xbb2158c0df0d3a 0x1341c780831156 0x18d42a688a31216) (w 0xbb625786330e1a 0x5f40d1831d0af1 0x16b449789c50192 0x18ac36b86350b16)))) (q (q (q (w 0x16400542f5895e 0x221416581b30636 0xb84079812f0036 0xad443c401b835e) (w 0x21043ad885103c2 0xfbc179822b06d6 0x34400d869b07be 0xbd40e1868b0152)) (q (w 0x27cc19782ed0cbe 0x13cc06f82b10d42 0x18d42d684a506a2 0x18a43a2862b0dae) (w 0x1a7425786330e1a 0xa941e180108037 0x8f405c859b0d7a 0x2fc0c282c30b8a))) (q (q (w 0x304350818113e6 0x1a5c14f897f027e 0x1d142de870d0036 0x12bc31486330da2) (w 0x5da008c4f30d3a 0x4434c401b832e 0x16605782ca8023 0xee421f8a3309e1)) (q (w 0x8943a440af8a2e 0x2bc22e82cb02b2 0x23c414783b9049a 0x8fc1db82ca815f) (w 0x17416540c18a2e 0x116c03c82c081bf 0x5cc12482cb062a 0x1e61d4851701a6)))))))) (q (q (q (q (q (q (q (w 0x271c199811f1311 0xea428b827d0136 0x2ba09fc0110d16 0x15dc414404b8096) (w 0xbc2698267001a 0x56c0d580790cd6 0x1b5c02586a1017a 0x18ac2d6854d0b16)) (q (w 0x145c09f84af0c6a 0x207417d400d8022 0x3425386350a9a 0x441e084f3094a) (w 0x4621d8588801b 0x18d42a6818310b1 0x17c0cc402f8956 0x2c22e81a50236))) (q (q (w 0x3b407881f504ee 0xbe01787fc8097 0xd6202fc50f0ba5 0x182a03cc1210dc6) (w 0x23cc24b816d08c2 0x2be17e85170752 0x143c059822d0595 0x62c09140b38772)) (q (w 0x14c0d4806a8237 0x125c4c5405381a2 0x115403c406b823a 0x1a8203cc00d05d2) (w 0x18d42c5805f0f5a 0x115403c868b0956 0x22c3d2405f801a 0xa1c13082f905aa)))) (q (q (q (w 0x8ec2d6858b0da2 0x1a8431a8629138a 0x2234255869b0532 0x48449688750822) (w 0x1a5c00682e908aa 0x854345407980be 0xfec02f869700f2 0x3dc3db405f801a)) (q (w 0xec40a1883b1152 0x145c17e82e908aa 0x11e4028805280f3 0xbb447981770cbe) (w 0x12c0128057039a 0xae403580f702b2 0xd4405381430152 0x13cc255832f094a))) (q (q (w 0x1a8417480af0d32 0x3402f84550166 0x9ec07b8242804b 0x53c09081fd04ea) (w 0x94a025c2e902d2 0x17c025868b004a 0x62c3f0400d801a 0x36427800c804b)) (q (w 0x145c288847700b1 0x67c39f404b8752 0x13602689da80a3 0xbba029c2a309bd) (w 0x1c34120821306ea 0xdc1a440578c66 0x3c3344037924e 0x17e310844480b3))))) (q (q (q (q (w 0x1a2035c26d04ad 0x6bc3df406981be 0xf4266805d062e 0x18e416689d90596) (w 0x17605a86a10aea 0x2be00681050d45 0x1a6068805500d1 0x197c0d780b3928e)) (q (w 0x18e43ad830b0622 0xe4c05786a100ba 0x18cc38685bd0732 0x17600686a3095e) (w 0x41435086390165 0xf24185800d0d46 0x6bc25786330e1a 0x1c3402e88a30cbe))) (q (q (w 0x19aa02ec4af0c66 0x17602e83310132 0x15403483170595 0x213c02e4055835e) (w 0xc3c15582c280d3 0x71c01640998726 0xb60ff820302b6 0x1bc2033c3bd00cd)) (q (w 0x1d3a01cc3b90072 0x152057c5ad0b16 0x197402ac03d01a2 0x16a059c81d014a) (w 0x13fc3ef865502f6 0x16e1348399089e 0xe64186844b1235 0x23c2a3837c81a3)))) (q (q (q (w 0xa1c44e81b90b4e 0x23e06885410f6a 0x1d04509804d13b1 0x16f4386828b0fae) (w 0x17fc2d687f30b16 0x1360da885f0c02 0x178c1e489bb0e1d 0xdec1cc830d00b6)) (q (w 0x218202dc2690aea 0xa2c45182370462 0x194c2d6870d050e 0x37e1c986250caa) (w 0x117c23f804d0ded 0xb5c16d86390596 0x9a406f805b059a 0x1a2c01c821f0d46))) (q (q (w 0x3fc1058179034a 0xda428c81f305b2 0xe634f80b509b2 0x1a8c45282810b55) (w 0x1a2c335823900ce 0xe41b481f30416 0xb7425b40398d3e 0x16e10580e8809b)) (q (w 0x1a6c06680330c41 0x121c18d8293099a 0x125c186829d0882 0x141c39187fd0596) (w 0x99c13180e5076e 0x56c0da851304c2 0x29c05e81ab054e 0xdc416c805b0d16)))))) (q (q (q (q (q (w 0x87c351851306d6 0x1c0c10240df8d3e 0x4640ac815b14a2 0x9ac0ff8203038e) (w 0x130400e826104ca 0x98401689ea803b 0x743e3808f005b 0xec345820b0136)) (q (w 0xdac1b8823b0662 0x7634f80df043e 0x10ec077840707f1 0x9cc3cd403b8356) (w 0xe400e86a0811f 0x126401b8988803b 0x26c07285070666 0xde289800104fa))) (q (q (w 0x2ac01a88cd0d35 0x1a8c05380370d16 0xd40848126806b 0x1a7c11d821f009e) (w 0x15340f64035803a 0x841f940398b5a 0x10dc45884971006 0x146429387648043)) (q (w 0x7401a869f0d42 0x2ac13f40df86d2 0x65404d827881cb 0x1a6c37b84251162) (w 0x1a8428c80ff01ca 0xda400e80350d3e 0x5bc0ac40df81be 0x22c40ab8497099e)))) (q (q (q (w 0x146434d80c5084a 0xa5433540e58d42 0x7406f836901ca 0x8200ec69f006a) (w 0xda010c519084a 0xde0558035877a 0x37e16c84b50d31 0x2332072c24b0c15)) (q (w 0xc1c1ea4037806e 0x147c12582cb0632 0x1a641a58331015a 0x119c0d3818c81ff) (w 0x55c0d884cf02b2 0x10f418c824d115e 0x19c00080ad0596 0x392056c1710a36))) (q (q (w 0x14541d483d50186 0xda407f40c38696 0xb2a00ec69f003a 0xeac0698173143a) (w 0xacc34540d38a3a 0x80a072c21f0d36 0x274207fc08f0232 0x712082c30d0e0a)) (q (w 0xf2c277817b061e 0x1e8431282870f0e 0x1b4c37985ab0bea 0x9a42a1854b0a9a) (w 0x4f438689f08213 0xa1c3d586210b56 0xf2a091c2690bfa 0x16ac2fa83c700ee))))) (q (q (q (q (w 0x15142a5854d0dae 0x49e28e822280ef 0x4fe4e8870309dd 0x27d204cc82b0131) (w 0x3bc0a683f90102 0x2060a981ab0876 0x9a409180470ed9 0x1a82091c1b50d46)) (q (w 0x48c11780c50476 0x7cc105868a8287 0x26c07f41538286 0x1a4c105808104e6) (w 0xb207fc4250002 0x1b6404d830f0f8e 0x1a2c260820b0efa 0x3fc11d86a30ebe))) (q (q (w 0x130c34c814302a6 0x167c04c80a481ff 0x13c40b830d009e 0x1a6407f86a30133) (w 0x15432f40ff8986 0x19ac31c85f7014a 0x1a2c09182390212 0x15635181f30416)) (q (w 0x9ac18783930e45 0x1df436c80e704ca 0x8ec260875f027e 0x84434d86a107be) (w 0x37c07f80550d46 0x15400e809880ab 0x37e351869f003a 0x197a073c4ed0cd5)))) (q (q (q (w 0x28cc0d0871101aa 0x2d411c80ad139a 0x1a641a5869b01ce 0x146402a80ff009e) (w 0x147c37f865e815b 0x16b412c86990696 0x1a8411d88310c8e 0x15406f86a3015a)) (q (w 0x74a02ac01d0d3e 0x3f4117830b0f52 0x1a2c05e81b50076 0xb6428988cd0416) (w 0x2404983208077 0xb7c1c58071021a 0x5540d5843f090e 0x82c1dc80bd01ae))) (q (q (w 0xf0428981f300ce 0x2600083e305b2 0x1b2c3da80850ee9 0x1a84019823b036a) (w 0xce0da82e50d36 0x1a2c019815b0179 0x2434e805b0067 0x2628980010076)) (q (w 0x1d1c0724037806e 0xdc004869f0a26 0xd434f801d00aa 0xca004c69f00aa) (w 0xdc004869d006a 0x1a7c02a85130002 0x130c34c4009803a 0xb643968698803b))))))) (q (q (q (q (q (q (w 0xe14175801a8067 0x11c400282cb0202 0x1b9c0d6846908b6 0x7dc40487d50932) (w 0x12e402580ab042e 0x30c1d4872d0432 0xcc34c834b0496 0x144c0008009003a)) (q (w 0x17ca004c69f00aa 0x124407080db0e8a 0x207423785930a86 0x29200dc245009e) (w 0x1ba446d8047018e 0x17ac08283710586 0x7611d84c1072e 0x1772019c2d10b3d))) (q (q (w 0x21c01989d30072 0xe5c15086cd0ede 0xce02782ad053e 0x1ec406683c300ed) (w 0x5842b94035809e 0xca4436828d126a 0x1bcc2d5883109be 0x15142a1854b0dae)) (q (w 0x5cc06040378982 0x137a01cc51704fa 0xee260883103d2 0x16ac3a7869103a9) (w 0x152c39980730176 0x99411d80a50a8a 0x8ec150889304d6 0x994450404b8982)))) (q (q (q (w 0x16e0908a3c80ab 0xfe2033c6870dd5 0x3bc21d812d1482 0x42038c2e1028e) (w 0xec401c40118442 0x11607080448073 0x2c2039c3a5078d 0xc3c32540778476)) (q (w 0x1b5c01d408586e2 0x24e1cc81048077 0x13da055c0090d2d 0x21fc24b838d05c6) (w 0x147c4e380f50072 0x2c610584b6815b 0x176c32a85df0d31 0x2ac48a85950fe6))) (q (q (w 0x22c424b88028183 0x1a8414886a28187 0x30416c8009018f 0x1dc05540c18d3e) (w 0x62060c68b0182 0x1dc35040d78012 0x1a2c05580c101ae 0x1a7c16c80b100ef)) (q (w 0xa7c05f801c8163 0xb6400486c6803b 0x1dc10580b10a3e 0x7bc34540778d3e) (w 0x2ac03b821f0163 0x8e403180988183 0x8612a802080c7 0x7600e80630065))))) (q (q (q (q (w 0x1f942f882cf0afd 0x15242a585bb0b56 0xa7c02780cd0146 0x1db2019c39d0736) (w 0x8e43ec804500aa 0xec2d24055809e 0x21c04581ed00aa 0xe6c1ce8033006e)) (q (w 0x13c025823b003a 0x400e869c8067 0x7603b80ab0d3e 0x1a7c33586890041) (w 0x21c04580548043 0x1dc0628021016e 0x744000869d0156 0x1a6434f80c10012))) (q (q (w 0xcc350401d803a 0x1a7c000869d003a 0x1b3200ec0770156 0xb0a010c04f006a) (w 0x11415688db010a 0x13c11d80bf0042 0x74421280c68043 0x30434f80090042)) (q (w 0xa7c03b83c1003a 0x197a010c0ab043e 0x2b4350866b0036 0xa7c03b89970072) (w 0x7435180ab043e 0x1a7c060800903a2 0x17a004c0210d32 0x6e0b387fd13d2)))) (q (q (q (w 0x170200ec84f0011 0x15340528041008e 0x1acc33340218b16 0x16400440338aae) (w 0x3e0078008806b 0x184201bc3a30011 0xb6c21980870066 0x280c05d80a10056)) (q (w 0x1534315803f05ee 0x12ac31a858b0ace 0xae01b804f0012 0xce00481150d55) (w 0x51201bc1150cc1 0x17bc01b81af04de 0x162c3f9818701b2 0x6d400484af0c6a))) (q (q (w 0x1294019819305d2 0x17434b40338012 0x2ca01bc0090d32 0x18d42a680350c72) (w 0x12bc019868d0d26 0x6435340338012 0xb2c00980f6806b 0x40c14d81451466)) (q (w 0xba40da824d0eba 0x364367822f0fe6 0x12bc31a858b030e 0x6bc0a240138012) (w 0x20743ae86630206 0x15340c380d90026 0x1fcc17481b50b16 0x4e00484af0c6a)))))) (q (q (q (q (q (w 0x4a01cc63901a5 0x129401a869d0326 0x4e34580330012 0x1aa2019c00d0d6d) (w 0x2400686af00d2 0x11600686948077 0x12e33280cb0ce1 0x3435d881d001e)) (q (w 0xd62a68009006a 0x18d4009803b008a 0x16a009c009095e 0x38c06c83010356) (w 0x10402380830006 0x15340528859007a 0x2425786350b16 0x4c34e82e903ce))) (q (q (w 0x15600686ba8027 0x213c00983090d41 0x63c00d40138012 0x6e2a687f30012) (w 0x16630c813d08a1 0x1c9434880290575 0x1ff443181b907d2 0x15340b281d303ae)) (q (w 0xb2431985bd0b16 0x18a437986350b5a 0x1b5c26084a105b6 0x8ec3de84ab0c56) (w 0x12ac03a82650012 0x6a014c0130012 0x16b4497826304ce 0x41c2d9863502ba)))) (q (q (q (w 0x6e11d80090956 0xcc01b80790d45 0xce014801d0012 0x16cc064817d00d5) (w 0x162c2d6801b125e 0x18ac36b823b0c6a 0xa400980090956 0x4e00980330056)) (q (w 0x1b3c0b18231005d 0x18c40da810f030e 0x18a43a2858b0fe6 0x6e00484a70c6a) (w 0xf7c3f484f50e85 0x15442bc80eb0346 0x243fe85350226 0x2412786ac8053))) (q (q (w 0x6e403780288057 0x18ac01080030462 0x27c00d881d0b16 0x10431a80af0a9a) (w 0x1bcc0158879008e 0x2425386290e8a 0xf0401d40038026 0x265c02586a88037)) (q (w 0x6c34c8035008a 0x129c31a854d103a 0xc004800f00aa 0x18d42a6881d05ea) (w 0x3aa001c009094e 0x14ac24883df0aa6 0x21e404580470606 0x162c2a686e5013e))))) (q (q (q (q (w 0x18a4368897f0c6a 0x4c0018009094e 0x9cc43b4003803a 0x3e00686a28013) (w 0x92009c37111fd 0x1c154401b8006 0x1c026401d8006 0x27cc4e040218006)) (q (w 0x17d41948625050e 0x152c2a686f30b56 0x9626080930a86 0xa6134804f014a) (w 0xe82015c2611289 0x53c0a2814902d6 0x27aa017c003023e 0x236c05c889301ba))) (q (q (w 0x1b34226857f0586 0x181c04980bf010a 0x130414f804f072e 0x3415b86a28067) (w 0x4ec1f589ae806b 0x200c15f849f006a 0x1a8c07d86a10dee 0xb84079800d07ca)) (q (w 0x1a7c427868b0006 0xabc1348064806b 0xa5c0fd80050d46 0xa0c171835b0d2e) (w 0x42c0f7804f093a 0x1c40180c307f2 0x31446981b7037a 0x87c37b89a30d42)))) (q (q (q (w 0x129400083c107ca 0x46a01bc003084a 0x77a01dc0030322 0x534005807f002e) (w 0x2a401d80f70062 0x1a2a018c00301e6 0x259201bc035006e 0x1304134834d0062)) (q (w 0x1c07486a3003a 0x7600184250782 0x121c1a4800505fd 0x20840cd80830022) (w 0x127428382610ef2 0x3e421d8209092e 0x1a8c0538513017a 0x13c08580290d2e))) (q (q (w 0x410f801d03de 0xdc0018425094a 0x4a2002c68b006a 0xc098401d8006) (w 0xc600181408053 0x33a01ac00302d1 0xc0e540378006 0x10600181d88077)) (q (w 0x772022c00303b5 0xc05440478006 0x13600181be8097 0x72202ac003048d) (w 0xc03d405b8006 0x17e00181e280bb 0x73a031c00303c9 0xc10340658006))))))))) (q (q (q (q (q (q (w 0x7e001801e80d3 0x52035c0030419 0xc10740158006 0x1d6001807c80df) (w 0x1fa03bc0030265 0xc00340798006 0x1ee00180f2800f 0x53a03ec00301e1)) (q (w 0xc076407f8006 0x21e00181f8810b 0x702045c003026d 0xc09740938006) (w 0x27e001821a8133 0x82001c0030139 0x1434c40218a3e 0x28cc18a809e800b))) (q (q (w 0x14350851d024e 0x10e400d82ca813b 0x100c08e88c902b2 0x1a7a00dc3e100de) (w 0x27400284c301f6 0x88400b807080df 0x26447681ab0022 0xea4170807b017a)) (q (w 0x1bc00786b90a2e 0x4600284c307f6 0x5e03d801b0d69 0x5c00680fb0d45) (w 0x14261809d0022 0x4603c800a801b 0x1400684c31131 0x1a7a00bc253001b)))) (q (q (q (w 0x1600280170042 0x1200dc1ef0d2d 0x1a2c006801704b6 0x153c0368904800b) (w 0xb0c0dd8235043a 0x3c34f400d8e46 0x11408c831e802f 0x1ec01a86a105c2)) (q (w 0x1b6002808700fe 0x18d404185ad13cd 0x8bc01a84ab10b2 0x1be002807f010e) (w 0x2334040809b011d 0x97400f806f0d3e 0xb840178015016a 0x21c03f808b00f6))) (q (q (w 0x14a037c4d9000a 0x18ac31486d704a2 0x12ac2d9837706de 0xf9400784c10f7a) (w 0x1400f869d0d2e 0x1c04041803680a7 0xe5c393822904c2 0x233434c86a31026)) (q (w 0x1a5c029869f0042 0xbc00a80b500de 0x1fc045807b05c2 0x1b40028087045e) (w 0x234a017c84f0043 0x14017869f00ee 0xbc34f40538d42 0xdc1308024805f))))) (q (q (q (q (w 0x1a8c34c809b014a 0x7c34e88cd0986 0x8403b804f00a6 0x9ca012c005005e) (w 0x4ac002883300be 0xdc01d806b008e 0x1403b896680a7 0x8400f805280bf)) (q (w 0x1a5a00fc00500ee 0x21341134021804a 0x96379839705ce 0x18c3358813022d) (w 0x24434c800b072e 0x268c28f8083012e 0xd402f88cb003e 0x1401780770042))) (q (q (w 0x15dc088852c800b 0x1402d83270b32 0x188c1ef8114803f 0x2240af8055003e) (w 0xa1c3a086fb0c4a 0x1fcc2a686f310b2 0x18d431480430b5a 0x9a407d84ab0e86)) (q (w 0x16c34d869f0d16 0x5200fc699000a 0x8bc01886a100ae 0x98414380850126) (w 0x11c0ff85ad011e 0x12ac03f80030c6a 0x1401a809b00b6 0x1a6434b801f0d3e)))) (q (q (q (w 0xa2c03080a2802b 0x20fc2d185430792 0x9ca00fc2690b6a 0x12c0ff800b003a) (w 0xc03f80350136 0x4603a8010803b 0x863bb855d13e5 0xbe21786db13e5)) (q (w 0x672018c0050d35 0xdac2fc823509b6 0x1c9c3268893058a 0x9a41ef80d10982) (w 0x129410f86a104be 0x1792021c0150062 0x44020803b00fa 0x1a2a008c0070006))) (q (q (w 0xee00a80110086 0x169421886d30019 0x2e414386270b46 0x130401082c50586) (w 0x1a8434d826907be 0x1405a84a5043e 0x5401d83930732 0x1a5c00a80110d16)) (q (w 0x1c25b8023001b 0x19aa008c01505b2 0x56c0d140219286 0x1bcc13982890652) (w 0xdc016857b0b5a 0x1f1c18886470c76 0xbc15e88310136 0x87c345866b1022)))))) (q (q (q (q (q (w 0x1c2608021094a 0x444d182710062 0x5416c8007096e 0x7cc34c8697001a) (w 0x1402d8015000e 0xbc42be400d8d32 0xf240d18999066e 0x57c0bf883f0dda)) (q (w 0x272c13482c7003e 0x3404683970c6e 0x5603f833a8023 0x5434e8313118d) (w 0x1a7c1cb868b00fe 0x1a2a00ac00d0022 0x14006833103a2 0x132008c0150022))) (q (q (w 0x5d419a83fd0272 0xe5c19186251322 0xf7c31486f30da2 0x1a1c0248666802b) (w 0x131c4c8801500b2 0x20bc4058024802b 0x266400a8072803f 0xc944b1880b05ce)) (q (w 0x219400f89b7007e 0x159c36886f30e1a 0x18a431985ad0a9a 0x1a6c34f84a90c6a) (w 0x140068011072e 0x7ac0288150802b 0x1c3416986290de6 0x18ac36b84c10c66)))) (q (q (q (w 0x7e00683970956 0x19a010c56f129d 0xab411a80b90026 0x840278033024a) (w 0xe5c00f86b10962 0x44002800d0982 0x7440584013802a 0x142528331043e)) (q (w 0x1a640098011001a 0x1c16c84bc801b 0x4e1c380388023 0x19aa00ac3470269) (w 0x3411986a10026 0x4844ba401381f6 0xcac04a856b00ca 0xc049805d0016))) (q (q (w 0xe002803500fe 0xc00481190089 0x1a8434580350126 0x19aa001c84f0026) (w 0x26c00e80290056 0x4c001868b00fe 0x52a001c697109e 0x216c3a1803d0336)) (q (w 0x7f413082010106 0x2601a807f0242 0x197c0d080150a65 0x624085804f01aa) (w 0xeac34f821f0696 0x4e034868a8017 0x2a00ac0030d3d 0x147c008800d04d2))))) (q (q (q (q (w 0xc400680150696 0x147c00940118006 0x34008869f0696 0x13aa001c6970006) (w 0x26cc1fe869d05d2 0x23413488e703e2 0x1bcc31a87f30d16 0xc0c43c40118c52)) (q (w 0x12ac31483df03ce 0x2434e80310006 0x1a7c00184ab0022 0x12da004c69f109e) (w 0x2428f82d9000e 0x643454011801a 0x1ddc4c9825e8027 0x1b5c32882850eba))) (q (q (w 0x18242d687f30bf2 0x42c162860d0c0a 0xc10f83df0ed6 0x5613480310982) (w 0x52009c0130d41 0x240098011094a 0x1a2c00680030662 0x340138008801b)) (q (w 0x5c001c0050006 0x3600186a28013 0x1e004800701d2 0x1400381ef00b5) (w 0x26001800f043e 0x1a2c0e8833100b5 0x1400b86990012 0x2a004c003000e)))) (q (q (w 0xd2c1d4821904c2 0x1a6c345801b0002 0x145c00b800f043e 0x140038009001a) (w 0x17240e840018006 0x240068001002e 0x3000a 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h28 h32 h33 h36 h42 h44 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2733157 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1391 u123 123),(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨(R (R Z507 u76 76) u106 106),(R Z1601 u96 96),(R u120 Z2908 120),Z4040⟩,⟨(R Z933 u81 81),(R u101 Z1995 101),Z3239,(R Z933 u81 81)⟩,⟨(R u21 Z1140 21),Z2365,Z3563,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1481 85),(R u120 Z2680 120),Z3830⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u36 Z1774 36),(R u121 Z2944 121),(R (R Z4122 u42 42) u106 106)⟩,⟨Z971,Z2064,(R Z3313 u96 96),Z971⟩,⟨(R u32 Z1199 32),Z2409,Z3613,(R u32 Z1199 32)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u32 Z1516 32),(R u120 Z2795 120),Z3876⟩,⟨Z722,(R u37 Z1875 37),(R u57 Z3106 57),Z722⟩,⟨Z1017,Z2205,Z3430,Z1017⟩,⟨(R u121 Z1265 121),Z2435,Z3661,(R u121 Z1265 121)⟩⟩,⟨⟨Z372,Z1553,Z2849,Z3909⟩,⟨Z897,(R u101 Z1934 101),(R (R Z3181 u58 58) u64 64),Z897⟩,⟨(R u21 Z1080 21),(R u101 Z2316 101),Z3510,(R u21 Z1080 21)⟩,⟨(R Z1338 u122 122),(R u121 Z2516 121),Z3746,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1424,Z2630,Z3789⟩,⟨(R u12 Z520 12),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u57 Z2923 57),Z4049⟩,⟨Z944,Z2009,(R Z3262 u123 123),Z944⟩,⟨(R u21 Z1144 21),Z2375,Z3569,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1490 85),Z2688,Z3858⟩,⟨(R u79 Z645 79),Z1810,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4132⟩,⟨(R Z983 u81 81),(R u121 Z2102 121),Z3323,(R Z983 u81 81)⟩,⟨Z1220,Z2414,Z3617,Z1220⟩⟩,⟨⟨(R u36 Z157 36),Z1532,Z2806,Z3880⟩,⟨(R u79 Z759 79),(R u101 Z1895 101),(R u57 Z3118 57),(R u79 Z759 79)⟩,⟨Z1039,(R Z2222 u123 123),Z3436,Z1039⟩,⟨(R u121 Z1277 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3668,(R u121 Z1277 121)⟩⟩,⟨⟨Z404,(R u32 Z1560 32),(R u120 Z2886 120),Z3945⟩,⟨Z903,(R u101 Z1939 101),(R Z3205 u122 122),Z903⟩,⟨(R u85 Z1103 85),Z2329,Z3517,(R u85 Z1103 85)⟩,⟨Z1355,Z2560,Z3756,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1443 u76 76) u96 96),(R Z2642 u123 123),Z3813⟩,⟨(R u79 Z550 79),(R u36 Z1728 36),(R u57 Z2927 57),Z4062⟩,⟨Z956,(R u36 Z2029 36),Z3293,Z956⟩,⟨(R u85 Z1166 85),Z2383,Z3575,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1501 32),Z2771,Z3862⟩,⟨(R u79 Z657 79),(R u36 Z1819 36),Z3096,Z4145⟩,⟨Z990,Z2170,Z3331,Z990⟩,⟨(R Z1229 u96 96),(R u79 Z2418 79),Z3635,(R Z1229 u96 96)⟩⟩,⟨⟨Z179,Z1544,(R (R Z2829 u53 53) u56 56),Z3884⟩,⟨(R u79 Z805 79),(R u37 Z1907 37),(R u121 Z3143 121),(R u79 Z805 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3491,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2474,Z3697,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1579 u15 15),(R u120 Z2892 120),Z3960⟩,⟨Z923,(R u37 Z1961 37),(R Z3210 u122 122),Z923⟩,⟨(R u85 Z1108 85),Z2343,Z3524,(R u85 Z1108 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3762,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1456 21),(R u120 Z2674 120),Z3821⟩,⟨(R u79 Z556 79),Z1765,(R u121 Z2940 121),(R (R Z4115 u42 42) u106 106)⟩,⟨Z967,(R u120 Z2051 120),(R u120 Z3301 120),Z967⟩,⟨Z1180,Z2390,Z3589,Z1180⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1512 32),(R u120 Z2791 120),Z3868⟩,⟨Z718,(R (R u36 Z1840 36) u44 44),(R (R Z3101 u122 122) u123 123),Z4166⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2194 u44 44) u59 59),Z3337,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u57 Z1245 57),Z2425,Z3654,(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1548 u96 96),(R u120 Z2839 120),Z3900⟩,⟨Z883,(R u37 Z1911 37),Z3158,Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2287 37),Z3505,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1325,Z2485,Z3721,Z1325⟩⟩,⟨⟨(R u65 Z450 65),(R u79 Z1596 79),(R u120 Z2899 120),Z4026⟩,⟨Z927,(R u37 Z1972 37),(R (R Z3232 u59 59) u64 64),Z927⟩,⟨Z1129,(R Z2351 u42 42),Z3546,Z1129⟩,⟨Z1375,(R Z2593 u122 122),Z3776,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1392 u123 123),(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨Z512,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u120 Z2909 120),Z4041⟩,⟨Z936,(R u101 Z1996 101),(R Z3258 u123 123),Z936⟩,⟨(R u21 Z1141 21),Z2369,Z3564,(R u21 Z1141 21)⟩⟩,⟨⟨Z88,(R u85 Z1482 85),Z2682,Z3833⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1782,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4123 u42 42) u106 106)⟩,⟨Z972,(R u57 Z2076 57),Z3319,Z972⟩,⟨(R Z1205 u56 56),Z2411,Z3614,(R Z1205 u56 56)⟩⟩,⟨⟨(R u12 Z152 12),Z1518,Z2797,Z3877⟩,⟨Z723,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3111 57),Z723⟩,⟨Z1020,(R Z2217 u123 123),Z3432,Z1020⟩,⟨(R u121 Z1268 121),Z2437,Z3663,(R u121 Z1268 121)⟩⟩,⟨⟨Z400,(R u32 Z1554 32),Z2850,Z3916⟩,⟨Z898,(R u101 Z1936 101),(R (R Z3184 u58 58) u64 64),Z898⟩,⟨(R u21 Z1081 21),(R u101 Z2320 101),Z3512,(R u21 Z1081 21)⟩,⟨(R Z1339 u122 122),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3749,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1429,Z2636,Z3791⟩,⟨(R u12 Z521 12),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u57 Z2924 57),(R (R Z4054 u42 42) u106 106)⟩,⟨Z945,Z2011,(R Z3263 u123 123),Z945⟩,⟨Z1154,(R Z2377 u106 106),Z3570,Z1154⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1493 85),(R u120 Z2691 120),Z3859⟩,⟨(R u79 Z647 79),Z1811,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4134⟩,⟨(R Z985 u81 81),(R u121 Z2106 121),Z3325,(R Z985 u81 81)⟩,⟨(R u120 Z1221 120),(R u79 Z2415 79),Z3618,(R u120 Z1221 120)⟩⟩,⟨⟨(R u12 Z158 12),Z1533,Z2823,Z3881⟩,⟨(R u79 Z774 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3132 121),(R u79 Z774 79)⟩,⟨Z1040,Z2255,Z3437,Z1040⟩,⟨(R u121 Z1280 121),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3670,(R u121 Z1280 121)⟩⟩,⟨⟨Z405,(R u32 Z1562 32),(R u120 Z2887 120),(R (R Z3950 u42 42) u106 106)⟩,⟨(R Z906 u17 17),(R u101 Z1940 101),(R Z3206 u122 122),(R Z906 u17 17)⟩,⟨(R u85 Z1104 85),Z2332,Z3519,(R u85 Z1104 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z3758,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),Z1447,(R Z2644 u123 123),Z3816⟩,⟨(R u79 Z551 79),(R (R Z1737 u33 33) u42 42),(R u57 Z2928 57),Z4063⟩,⟨(R Z957 u17 17),(R Z2035 u56 56),(R u120 Z3295 120),(R Z957 u17 17)⟩,⟨(R u85 Z1167 85),Z2385,Z3577,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1503 32),(R (R Z2776 u53 53) u56 56),Z3863⟩,⟨(R u79 Z660 79),(R u36 Z1822 36),Z3097,Z4147⟩,⟨Z995,Z2181,Z3333,Z995⟩,⟨Z1235,Z2420,Z3645,Z1235⟩⟩,⟨⟨Z287,Z1545,(R (R Z2830 u53 53) u56 56),Z3885⟩,⟨(R u79 Z807 79),(R u37 Z1908 37),(R u121 Z3144 121),(R u79 Z807 79)⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z3495,(R u85 Z1060 85)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),Z2479,Z3706,(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z437 65),(R u79 Z1591 79),(R u120 Z2893 120),(R (R Z4023 u42 42) u106 106)⟩,⟨Z924,(R u37 Z1969 37),Z3211,Z924⟩,⟨(R u85 Z1109 85),Z2344,Z3525,(R u85 Z1109 85)⟩,⟨Z1369,(R Z2588 u122 122),Z3763,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u21 Z1458 21),Z2675,Z3823⟩,⟨(R u79 Z557 79),(R u36 Z1770 36),(R u121 Z2941 121),(R (R Z4116 u42 42) u106 106)⟩,⟨Z968,(R u120 Z2053 120),Z3302,Z968⟩,⟨Z1182,Z2394,Z3591,Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1513 32),(R u120 Z2792 120),Z3873⟩,⟨Z719,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3102 u122 122) u123 123),Z4167⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3339,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 Z1248 57),(R u79 Z2426 79),Z3656,(R u57 Z1248 57)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1549 u96 96),(R u120 Z2840 120),Z3901⟩,⟨Z894,(R u37 Z1913 37),Z3178,Z894⟩,⟨Z1076,(R u101 Z2304 101),Z3506,Z1076⟩,⟨Z1328,Z2486,Z3722,Z1328⟩⟩,⟨⟨Z455,Z1597,(R u120 Z2900 120),Z4031⟩,⟨Z929,(R u37 Z1974 37),(R (R Z3233 u59 59) u64 64),Z929⟩,⟨(R u21 Z1130 21),(R Z2354 u42 42),Z3550,(R u21 Z1130 21)⟩,⟨Z1378,Z2594,Z3778,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1393 u123 123),(R (R Z2619 u52 52) u59 59),Z3786⟩,⟨(R u12 Z515 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 Z2910 120),Z4043⟩,⟨Z941,(R u101 Z1997 101),(R Z3259 u123 123),Z941⟩,⟨(R u21 Z1142 21),Z2370,Z3566,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1487 85),(R u120 Z2684 120),Z3835⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R Z1791 u33 33),Z3052,Z4124⟩,⟨Z980,(R u57 Z2080 57),Z3321,Z980⟩,⟨(R u120 Z1215 120),(R u79 Z2412 79),Z3615,(R u120 Z1215 120)⟩⟩,⟨⟨(R u12 Z155 12),Z1519,Z2799,Z3878⟩,⟨(R u79 Z754 79),(R u101 Z1889 101),(R u57 Z3112 57),(R u79 Z754 79)⟩,⟨Z1037,(R Z2219 u123 123),Z3433,Z1037⟩,⟨(R u121 Z1271 121),(R (R Z2456 u44 44) u64 64),Z3665,(R u121 Z1271 121)⟩⟩,⟨⟨Z402,(R u32 Z1557 32),Z2851,Z3917⟩,⟨Z899,(R u101 Z1937 101),Z3200,Z899⟩,⟨(R u21 Z1083 21),(R u101 Z2322 101),Z3514,(R u21 Z1083 21)⟩,⟨(R Z1340 u122 122),Z2541,Z3752,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1435,Z2639,Z3792⟩,⟨(R u12 Z522 12),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u57 Z2925 57),Z4055⟩,⟨Z946,(R u36 Z2016 36),Z3291,Z946⟩,⟨(R u85 Z1156 85),(R Z2380 u106 106),Z3572,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1496,Z2753,Z3860⟩,⟨(R u79 Z648 79),(R (R Z1813 u97 97) u100 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4138⟩,⟨(R Z988 u81 81),(R u121 Z2109 121),Z3327,(R Z988 u81 81)⟩,⟨(R u120 Z1224 120),Z2416,Z3619,(R u120 Z1224 120)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1536,Z2824,Z3882⟩,⟨(R u79 Z775 79),Z1905,(R u121 Z3137 121),(R u79 Z775 79)⟩,⟨Z1041,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3439,Z1041⟩,⟨(R Z1282 u81 81),Z2462,Z3680,(R Z1282 u81 81)⟩⟩,⟨⟨(R u1 Z417 1),Z1566,(R u120 Z2888 120),Z3951⟩,⟨Z920,(R u37 Z1959 37),(R Z3207 u122 122),Z920⟩,⟨(R u85 Z1106 85),Z2333,Z3521,(R u85 Z1106 85)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3759,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1449 21),(R Z2645 u123 123),Z3817⟩,⟨Z554,Z1757,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4064⟩,⟨(R Z959 u17 17),(R u120 Z2045 120),Z3296,(R Z959 u17 17)⟩,⟨(R u85 Z1168 85),Z2387,Z3578,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1504 32),(R (R Z2777 u53 53) u56 56),Z3864⟩,⟨Z671,(R u36 Z1825 36),(R (R Z3099 u122 122) u123 123),Z4151⟩,⟨Z1001,(R (R Z2191 u44 44) u59 59),Z3334,Z1001⟩,⟨(R u57 Z1239 57),(R u79 Z2421 79),Z3652,(R u57 Z1239 57)⟩⟩,⟨⟨Z288,Z1546,(R u120 Z2837 120),Z3886⟩,⟨(R u79 Z812 79),(R u37 Z1909 37),(R u121 Z3150 121),(R u79 Z812 79)⟩,⟨(R u85 Z1062 85),(R u37 Z2281 37),Z3500,(R u85 Z1062 85)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z2482,Z3716,(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z441 65),Z1592,(R u120 Z2894 120),Z4024⟩,⟨Z925,(R u37 Z1970 37),Z3226,Z925⟩,⟨(R u85 Z1111 85),Z2345,Z3540,(R u85 Z1111 85)⟩,⟨Z1372,(R Z2589 u122 122),Z3764,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1470,Z2677,Z3824⟩,⟨Z558,(R u36 Z1771 36),(R u121 Z2942 121),(R (R Z4117 u42 42) u106 106)⟩,⟨Z969,(R u120 Z2057 120),(R u120 Z3304 120),Z969⟩,⟨(R u32 Z1187 32),Z2399,Z3602,(R u32 Z1187 32)⟩⟩,⟨⟨Z141,(R u32 Z1514 32),(R u120 Z2793 120),Z3874⟩,⟨Z720,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3104 u122 122),Z720⟩,⟨(R (R Z1014 u28 28) u52 52),Z2198,Z3341,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u57 Z1251 57),(R u79 Z2427 79),Z3658,(R u57 Z1251 57)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1550 u96 96),(R u120 Z2841 120),Z3902⟩,⟨Z895,(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64),Z895⟩,⟨(R u21 Z1077 21),(R u101 Z2307 101),Z3508,(R u21 Z1077 21)⟩,⟨(R Z1336 u122 122),Z2488,Z3724,(R Z1336 u122 122)⟩⟩,⟨⟨Z491,(R u79 Z1598 79),(R u120 Z2906 120),Z4033⟩,⟨(R Z930 u81 81),Z1983,(R (R Z3234 u59 59) u64 64),(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),Z2358,Z3551,(R u21 Z1131 21)⟩,⟨(R Z1389 u123 123),Z2613,Z3780,(R Z1389 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1422,Z2626,Z3787⟩,⟨(R u12 Z516 12),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u120 Z2911 120),Z4047⟩,⟨Z943,(R u101 Z1998 101),(R Z3260 u123 123),Z943⟩,⟨(R u21 Z1143 21),Z2371,Z3568,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1488 85),(R u120 Z2686 120),Z3854⟩,⟨(R (R Z640 u5 5) u15 15),Z1808,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4131⟩,⟨Z982,(R (R Z2086 u33 33) u42 42),Z3322,Z982⟩,⟨(R u120 Z1218 120),Z2413,Z3616,(R u120 Z1218 120)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1525,(R Z2804 u117 117),Z3879⟩,⟨(R u79 Z755 79),(R u101 Z1891 101),(R u57 Z3117 57),(R u79 Z755 79)⟩,⟨Z1038,(R Z2221 u123 123),Z3434,Z1038⟩,⟨(R u121 Z1274 121),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3666,(R u121 Z1274 121)⟩⟩,⟨⟨Z403,(R u32 Z1558 32),(R Z2858 u117 117),Z3944⟩,⟨Z901,(R u101 Z1938 101),Z3204,Z901⟩,⟨(R u21 Z1085 21),Z2325,Z3515,(R u21 Z1085 21)⟩,⟨Z1341,Z2551,Z3754,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1441 u76 76) u96 96),(R Z2641 u123 123),Z3810⟩,⟨(R Z538 u15 15),(R u36 Z1724 36),(R u57 Z2926 57),Z4056⟩,⟨Z954,(R u36 Z2022 36),(R u120 Z3292 120),Z954⟩,⟨(R u85 Z1157 85),Z2382,Z3574,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1500,Z2770,Z3861⟩,⟨(R u79 Z656 79),(R (R Z1814 u97 97) u100 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4140⟩,⟨Z989,(R (R Z2112 u97 97) u106 106),Z3328,Z989⟩,⟨(R u120 Z1227 120),(R u79 Z2417 79),Z3620,(R u120 Z1227 120)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1543,Z2826,Z3883⟩,⟨(R u79 Z776 79),(R u37 Z1906 37),(R u121 Z3138 121),(R u79 Z776 79)⟩,⟨(R u21 Z1044 21),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3449,(R u21 Z1044 21)⟩,⟨Z1288,Z2472,Z3689,Z1288⟩⟩,⟨⟨(R u1 Z421 1),Z1571,(R u120 Z2889 120),Z3952⟩,⟨Z922,(R u37 Z1960 37),(R Z3209 u122 122),Z922⟩,⟨(R u85 Z1107 85),Z2339,Z3522,(R u85 Z1107 85)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3760,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1452 21),(R Z2646 u123 123),Z3820⟩,⟨(R u79 Z555 79),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u121 Z2939 121),(R (R Z4114 u42 42) u106 106)⟩,⟨(R Z962 u17 17),(R u120 Z2047 120),(R u120 Z3298 120),(R Z962 u17 17)⟩,⟨(R u85 Z1170 85),Z2388,Z3579,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1511 32),(R u120 Z2790 120),Z3866⟩,⟨Z714,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z3100 u122 122) u123 123),Z4153⟩,⟨(R Z1010 u28 28),(R (R Z2193 u44 44) u59 59),Z3335,(R Z1010 u28 28)⟩,⟨(R u57 Z1242 57),(R u79 Z2424 79),Z3653,(R u57 Z1242 57)⟩⟩,⟨⟨Z290,(R Z1547 u96 96),(R u120 Z2838 120),Z3896⟩,⟨Z818,(R u37 Z1910 37),(R Z3155 u117 117),Z818⟩,⟨(R u85 Z1066 85),(R u37 Z2284 37),Z3501,(R u85 Z1066 85)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),Z2484,Z3719,(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z447 65),(R u79 Z1595 79),(R u120 Z2897 120),Z4025⟩,⟨Z926,(R u37 Z1971 37),Z3231,Z926⟩,⟨Z1128,Z2349,Z3545,Z1128⟩,⟨Z1373,(R Z2591 u122 122),Z3775,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u85 Z1475 85),(R u120 Z2678 120),Z3825⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u36 Z1773 36),(R u121 Z2943 121),(R (R Z4121 u42 42) u106 106)⟩,⟨Z970,(R Z2059 u100 100),(R u120 Z3307 120),Z970⟩,⟨(R u32 Z1193 32),(R Z2404 u15 15),Z3610,(R u32 Z1193 32)⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1515 32),(R u120 Z2794 120),Z3875⟩,⟨Z721,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3105,Z721⟩,⟨(R (R Z1015 u28 28) u52 52),Z2201,Z3427,(R (R Z1015 u28 28) u52 52)⟩,⟨(R Z1256 u17 17),(R u79 Z2428 79),Z3660,(R Z1256 u17 17)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1552 u96 96),(R u120 Z2842 120),(R (R Z3907 u42 42) u106 106)⟩,⟨Z896,(R u101 Z1933 101),(R (R Z3180 u58 58) u64 64),Z896⟩,⟨(R u21 Z1078 21),(R u101 Z2313 101),Z3509,(R u21 Z1078 21)⟩,⟨(R Z1337 u122 122),(R u57 Z2490 57),Z3742,(R Z1337 u122 122)⟩⟩,⟨⟨Z502,(R u79 Z1599 79),(R u120 Z2907 120),(R (R Z4039 u42 42) u106 106)⟩,⟨(R Z932 u81 81),(R u101 Z1985 101),(R (R Z3236 u59 59) u64 64),(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),Z2359,Z3557,(R u21 Z1133 21)⟩,⟨(R Z1390 u123 123),(R (R Z2615 u52 52) u59 59),Z3782,(R Z1390 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
