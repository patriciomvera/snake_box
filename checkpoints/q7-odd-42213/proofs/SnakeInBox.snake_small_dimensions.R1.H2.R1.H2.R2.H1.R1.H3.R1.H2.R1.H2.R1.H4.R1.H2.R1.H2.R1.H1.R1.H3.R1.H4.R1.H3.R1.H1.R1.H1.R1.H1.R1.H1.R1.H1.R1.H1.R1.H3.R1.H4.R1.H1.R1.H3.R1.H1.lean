import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2748063 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 7315234829) (lf 16846135515) (lf 3473729)) (node (lf 95118293082253) (lf 12416508055) (lf 123710025212121) (lf 3391859)) (node (lf 117108257235077) (lf 5839052807) (lf 7449927759) (lf 117108257235077)) (node (lf 8117414157133615890572) (lf 663629) (lf 140754267521246) (lf 8117414157133615890572))) (node (node (lf 10000375941) (lf 11879702671) (lf 68725987057741) (lf 3244363)) (node (lf 10035389090457605734408) (lf 12819341499) (lf 9445746396616225063072) (lf 98966515908636)) (node (lf 5838659591) (lf 180325276221448) (lf 202317387923504) (lf 5838659591)) (node (lf 55528894341157) (lf 6107619411) (lf 3416479) (lf 55528894341157))) (node (node (lf 11208302727) (lf 401425) (lf 123709890928797) (lf 3539287)) (node (lf 12013723795) (lf 1135011022429913260) (lf 1044961022799544484) (lf 12013723795)) (node (lf 88520954929301) (lf 14832771277) (lf 8389615707) (lf 88520954929301)) (node (lf 56628003282983) (lf 117112149942421) (lf 3424537) (lf 56628003282983))) (node (node (lf 2751668233) (lf 169328347856916) (lf 123710025195735) (lf 3457381)) (node (lf 46732801155093) (lf 6778691653) (lf 15638249700) (lf 46732801155093)) (node (lf 6107144219) (lf 100949364644900102929432590) (lf 141304224653501) (lf 6107144219)) (node (lf 1333091880732491784) (lf 999917878962176150) (lf 3457321) (lf 1333091880732491784)))) (node (node (node (lf 9798992004) (lf 15906250925) (lf 14698569883) (lf 3178821)) (node (lf 112711552966797) (lf 104465954128038) (lf 141302345490641) (lf 3187075)) (node (lf 117110136348821) (lf 12027736550504854511622) (lf 16040911055) (lf 117110136348821)) (node (lf 1288081174635397134) (lf 663569) (lf 137454927200446) (lf 1288081174635397134))) (node (node (lf 13221666949) (lf 16040452263) (lf 68725718556701) (lf 3359055)) (node (lf 6493974569610265067656) (lf 16845889723) (lf 15504023779) (lf 1474612)) (node (lf 118207768879239) (lf 1794253) (lf 811091) (lf 118207768879239)) (node (lf 99517413531813) (lf 14295916691) (lf 3383707) (lf 99517413531813))) (node (node (lf 13355901063) (lf 97318323159184) (lf 139103053717709) (lf 3318163)) (node (lf 7748434236364146507923) (lf 516143) (lf 61029808136231) (lf 7748434236364146507923)) (node (lf 119309428007061) (lf 15906480325) (lf 16980598971) (lf 119309428007061)) (node (lf 127005338443943) (lf 972894631594852500) (lf 3391773) (lf 127005338443943))) (node (node (lf 92919001325703) (lf 103916265447589) (lf 15101321423) (lf 3408231)) (node (lf 83418980732527781374738436) (lf 11953940565911115702276) (lf 8389501029) (lf 83418980732527781374738436)) (node (lf 119859250946194) (lf 14027448463) (lf 1153060609606779068) (lf 119859250946194)) (node (lf 8560118005452542083208) (lf 123709622509781) (lf 3244331) (lf 8560118005452542083208)))) (node (node (node (lf 4630585349) (lf 15906349229) (lf 53332555817045) (lf 3227975)) (node (lf 3154255887) (lf 104465551376534) (lf 123709890961569) (lf 3416479)) (node (lf 7822230220957683957892) (lf 126458200178887) (lf 131407076245678) (lf 7822230220957683957892)) (node (lf 123705863905425) (lf 123159329751244) (lf 3187075) (lf 123705863905425))) (node (node (lf 1543577607) (lf 1450033) (lf 123709890978005) (lf 3473749)) (node (lf 7674638256168252850312) (lf 103916399665309) (lf 1603340847750594628) (lf 1835104)) (node (lf 963853893275631750) (lf 5436448837) (lf 2056419) (lf 963853893275631750)) (node (lf 125906229469349) (lf 981902380739747986) (lf 3293453) (lf 125906229469349))) (node (node (lf 22541666164743) (lf 1482931) (lf 1826911) (lf 3473761)) (node (lf 46730922074131) (lf 21475344432) (lf 1612349146650951718) (lf 46730922074131)) (node (lf 6789122479188201341064) (lf 8707854109071898083468) (lf 68727732019293) (lf 6789122479188201341064)) (node (lf 11745419399) (lf 1540282755446358086) (lf 3359007) (lf 11745419399))) (node (node (lf 92919001391241) (lf 828761849185206420) (lf 1843297) (lf 3309935)) (node (lf 117108257235091) (lf 125908377182341) (lf 13429788191944442740780) (lf 117108257235091)) (node (lf 1279072873654419468) (lf 14966972559) (lf 17249034431) (lf 1279072873654419468)) (node (lf 1433773) (lf 123159866687700) (lf 3391797) (lf 1433773)))) (node (node (node (lf 4630683653) (lf 4228259887) (lf 68725718605853) (lf 3457353)) (node (lf 113809185431687) (lf 101716906541208) (lf 9445746397716005191888) (lf 3539325)) (node (lf 1677910023) (lf 180325276237892) (lf 202317522370640) (lf 1677910023)) (node (lf 29140078370853) (lf 1728595) (lf 3260675) (lf 29140078370853))) (node (node (lf 4764917767) (lf 3288703017) (lf 121510733455517) (lf 3408215)) (node (lf 10134659219) (lf 139100905971885) (lf 128108474179749) (lf 10134659219)) (node (lf 153933305790484) (lf 5167947789) (lf 1859763) (lf 153933305790484)) (node (lf 810742502202318980) (lf 1531274456545771540) (lf 3178773) (lf 810742502202318980))) (node (node (lf 22541666164741) (lf 1466515) (lf 6510338135) (lf 3342691)) (node (lf 29139004497941) (lf 2621488) (lf 1044962122311188646) (lf 29139004497941)) (node (lf 7969822190145161576584) (lf 5436465167) (lf 1711436586065690716) (lf 7969822190145161576584)) (node (lf 1384489) (lf 122610110881991) (lf 3211559) (lf 1384489))) (node (node (lf 42333143932933) (lf 12416606375) (lf 193520556818524) (lf 3457393)) (node (lf 86321931657349) (lf 1630279) (lf 139104127393965) (lf 86321931657349)) (node (lf 121506840682645) (lf 6510223439) (lf 16846282975) (lf 121506840682645)) (node (lf 1417261) (lf 1794139) (lf 3522869) (lf 1417261))))) (node (node (node (node (lf 1106053) (lf 11879686309) (lf 14832853147) (lf 3506497)) (node (lf 112710479126669) (lf 12819259543) (lf 141302345490653) (lf 3506547)) (node (lf 117110136316053) (lf 6912794631) (lf 7449927727) (lf 117110136316053)) (node (lf 4228079639) (lf 6510223437) (lf 140754267521214) (lf 4228079639))) (node (node (lf 11074117765) (lf 16040468655) (lf 53332555702301) (lf 3260747)) (node (lf 88520417992841) (lf 12685107379) (lf 1859683) (lf 1277980)) (node (lf 10268893331) (lf 647245) (lf 1007715) (lf 10268893331)) (node (lf 55528894275589) (lf 5839151123) (lf 3449251) (lf 55528894275589))) (node (node (lf 13355786375) (lf 97318524493969) (lf 139103322218701) (lf 3178845)) (node (lf 14161207443) (lf 1135011022429847708) (lf 1062975421309026468) (lf 14161207443)) (node (lf 119307280507029) (lf 15906513101) (lf 8389615675) (lf 119307280507029)) (node (lf 56627600613383) (lf 121510599237829) (lf 3473689) (lf 56627600613383))) (node (node (lf 79790579942186610048679940) (lf 1387137825643986964) (lf 15101321435) (lf 3506533)) (node (lf 29139004465157) (lf 5704818693) (lf 15638249640) (lf 29139004465157)) (node (lf 120407060603027) (lf 14027448519) (lf 139104127525053) (lf 120407060603027)) (node (lf 128104447402121) (lf 972895731106496662) (lf 3506473) (lf 128104447402121)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 16846119067) (lf 3227973)) (node (lf 918828891648401540) (lf 104465954128022) (lf 141302345490593) (lf 3219847)) (node (lf 117110136283269) (lf 127008023109831) (lf 16040911023) (lf 117110136283269)) (node (lf 88521223381137) (lf 6510223377) (lf 17249050849) (lf 88521223381137))) (node (node (lf 13221798021) (lf 16040583343) (lf 105180088500219139439820828) (lf 3375445)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 15436906723) (lf 138550545711156)) (node (lf 14429659287) (lf 1794255) (lf 811059) (lf 14429659287)) (node (lf 95119098552453) (lf 14698602707) (lf 3490055) (lf 95119098552453))) (node (node (lf 13356032135) (lf 1466419) (lf 121510330736797) (lf 3375457)) (node (lf 1220629) (lf 1564859) (lf 1612349146651181126) (lf 1220629)) (node (lf 119307817394313) (lf 13758931085) (lf 2056411) (lf 119307817394313)) (node (lf 11342766215) (lf 990909030104334484) (lf 3440925) (lf 11342766215))) (node (node (lf 84122371432581) (lf 103916265447573) (lf 14967070935) (lf 3457383)) (node (lf 83418980840616371454885892) (lf 125908377247941) (lf 7315693645) (lf 83418980840616371454885892)) (node (lf 1286173) (lf 14966972615) (lf 1139548160517701820) (lf 1286173)) (node (lf 8560118009301034123400) (lf 119311441764505) (lf 3309867) (lf 8560118009301034123400)))) (node (node (node (lf 2483134469) (lf 15906218125) (lf 68725987057755) (lf 3375433)) (node (lf 5301739535) (lf 12416622761) (lf 141302345441489) (lf 3441021)) (node (lf 1237015) (lf 117661570228358) (lf 7449976913) (lf 1237015)) (node (lf 123156108116112) (lf 114912791199888) (lf 3195139) (lf 123156108116112))) (node (node (lf 2617319431) (lf 3288719401) (lf 139103322218715) (lf 3490133)) (node (lf 7674638256168252833928) (lf 139100906021045) (lf 1603340847750594596) (lf 1867876)) (node (lf 1253401) (lf 6241787981) (lf 2056403) (lf 1253401)) (node (lf 125905424130181) (lf 1744981) (lf 3457297) (lf 125905424130181))) (node (node (lf 1677795335) (lf 12550840499) (lf 53332690034775) (lf 3490145)) (node (lf 29139004465171) (lf 2621502) (lf 131407277777095) (lf 29139004465171)) (node (lf 7969714099905612644488) (lf 1695823) (lf 1711436586065690716) (lf 7969714099905612644488)) (node (lf 15503581351) (lf 1540282755446358038) (lf 3178789) (lf 15503581351))) (node (node (lf 756688309946753158) (lf 846776247694688404) (lf 53332690051153) (lf 3375473)) (node (lf 99516339626131) (lf 125358554316997) (lf 139104127590605) (lf 99516339626131)) (node (lf 88521223397525) (lf 16040714383) (lf 17248936159) (lf 88521223397525)) (node (lf 1532077) (lf 119311374647448) (lf 3424565) (lf 1532077)))) (node (node (node (lf 4630814725) (lf 3288719375) (lf 53332555767885) (lf 3490121)) (node (lf 113261375783055) (lf 1531963) (lf 8302034753247350751392) (lf 3383707)) (node (lf 5838675991) (lf 1477224662940811272) (lf 202317522370608) (lf 5838675991)) (node (lf 55528357437477) (lf 5839167571) (lf 3293443) (lf 55528357437477))) (node (node (lf 79187223900077411688054791) (lf 401453) (lf 139103053766813) (lf 3424599)) (node (lf 10403094675) (lf 139100905971869) (lf 130307497435301) (lf 10403094675)) (node (lf 1261021641035644936) (lf 7315628109) (lf 1728691) (lf 1261021641035644936)) (node (lf 1026915284316102788) (lf 1531270608053633044) (lf 3277077) (lf 1026915284316102788))) (node (node (lf 1677795333) (lf 1482805) (lf 6510338127) (lf 3375461)) (node (lf 46731190542357) (lf 1613893) (lf 1071984270166769830) (lf 46731190542357)) (node (lf 7969822190145161560200) (lf 6375989319) (lf 208915598770268) (lf 7969822190145161560200)) (node (lf 22542605918217) (lf 122610110881943) (lf 3309863) (lf 22542605918217))) (node (node (lf 9887797121270329483268) (lf 12416606359) (lf 1585320401457348688) (lf 3482023)) (node (lf 99516339658901) (lf 5839118407) (lf 130307430383788) (lf 99516339658901)) (node (lf 6936696433977169445004) (lf 663631) (lf 16846282943) (lf 6936696433977169445004)) (node (lf 3288703013) (lf 6376104027) (lf 3375425) (lf 3288703013))))) (node (node (node (node (lf 1204357) (lf 12685025453) (lf 14967070931) (lf 3522881)) (node (lf 95118293049477) (lf 12013854871) (lf 123710025179345) (lf 3252619)) (node (lf 99516339626117) (lf 56630687948871) (lf 7449731119) (lf 99516339626117)) (node (lf 6375563287) (lf 794705) (lf 140754267390142) (lf 6375563287))) (node (node (lf 13221601413) (lf 12819226791) (lf 68725987057693) (lf 3293515)) (node (lf 114909770817679) (lf 12685107355) (lf 6913040483) (lf 1376296)) (node (lf 118207768879251) (lf 181425459019852) (lf 1007699) (lf 118207768879251)) (node (lf 10773348923201055662084) (lf 14430150867) (lf 3514795) (lf 10773348923201055662084))) (node (node (lf 11208351879) (lf 97318390276241) (lf 123709890863261) (lf 3277149)) (node (lf 12013756563) (lf 1564735) (lf 1062977070777794724) (lf 12013756563)) (node (lf 119307280507017) (lf 14027432077) (lf 2072827) (lf 119307280507017)) (node (lf 1324083581899038726) (lf 990910679573217476) (lf 3490073) (lf 1324083581899038726))) (node (node (lf 84122371432583) (lf 1387137825643986964) (lf 123710025162959) (lf 3539301)) (node (lf 46732801187861) (lf 6778560517) (lf 15638233256) (lf 46732801187861)) (node (lf 102265051635858) (lf 14966989007) (lf 1153060609606910172) (lf 102265051635858)) (node (lf 6789194545579406164104) (lf 999917878962077846) (lf 3522857) (lf 6789194545579406164104)))) (node (node (node (lf 872488965) (lf 11611185293) (lf 9224371956933029675162) (lf 3293509)) (node (lf 1171471) (lf 101167016493206) (lf 123709890961617) (lf 3375485)) (node (lf 6641530511650192507012) (lf 127007486173319) (lf 131407143362735) (lf 6641530511650192507012)) (node (lf 123705863938201) (lf 123709085573265) (lf 17249042656) (lf 123705863938201))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 105181121531399715726917660) (lf 3391829)) (node (lf 7674638247921714299016) (lf 16845856923) (lf 1876069) (lf 1736788)) (node (lf 14429642899) (lf 14631420108) (lf 679987) (lf 14429642899)) (node (lf 125905692598437) (lf 14430134419) (lf 3211529) (lf 125905692598437))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 139103053717661) (lf 3408225)) (node (lf 15944596496403) (lf 1564847) (lf 1612349146651181094) (lf 15944596496403)) (node (lf 119309428072601) (lf 15906611405) (lf 2056379) (lf 119309428072601)) (node (lf 15503532199) (lf 990910679573102740) (lf 3490077) (lf 15503532199))) (node (node (lf 92918464454789) (lf 846777897163571364) (lf 14967038159) (lf 3309933)) (node (lf 86321931657363) (lf 117111747289221) (lf 8389501005) (lf 86321931657363)) (node (lf 1279038238836817932) (lf 16040714439) (lf 1153060608667254972) (lf 1279038238836817932)) (node (lf 8560118009301034107016) (lf 123709622509721) (lf 3326251) (lf 8560118009301034107016)))) (node (node (node (lf 4630618117) (lf 8707709976289488437388) (lf 53332555816989) (lf 3408201)) (node (lf 3154239495) (lf 12416622745) (lf 123709622460577) (lf 3473789)) (node (lf 1677910035) (lf 126457663250566) (lf 7449976881) (lf 1677910035)) (node (lf 123156108083344) (lf 123159329751184) (lf 3227907) (lf 123156108083344))) (node (node (lf 4764803079) (lf 401455) (lf 123709890977949) (lf 3539285)) (node (lf 1543675923) (lf 139100906021021) (lf 1603336999258325028) (lf 1884262)) (node (lf 1261021641035644936) (lf 6241755205) (lf 2056371) (lf 1261021641035644936)) (node (lf 125906229502117) (lf 51132995510293) (lf 3358995) (lf 125906229502117))) (node (node (lf 2751537159) (lf 12148170899) (lf 6510338139) (lf 3514795)) (node (lf 46732801122323) (lf 21475344432) (lf 128108608413863) (lf 46732801122323)) (node (lf 7969822190145161576596) (lf 5436465223) (lf 208915598884972) (lf 7969822190145161576596)) (node (lf 15503515783) (lf 1540278906820018198) (lf 3227941) (lf 15503515783))) (node (node (lf 756688309946753156) (lf 846777897163456660) (lf 1585320401457348688) (lf 3408241)) (node (lf 117108525670547) (lf 116561924366468) (lf 139104127590573) (lf 117108525670547)) (node (lf 103914654638235) (lf 8781650092566125265038) (lf 17248936127) (lf 103914654638235)) (node (lf 1532079) (lf 123159866687640) (lf 3473717) (lf 1532079)))) (node (node (node (lf 10000343173) (lf 7449468967) (lf 68725987057749) (lf 3539273)) (node (lf 113261375774854) (lf 4228341811) (lf 9445746397716005191840) (lf 1179664)) (node (lf 47830433718279) (lf 180324605132808) (lf 1657385143260282928) (lf 47830433718279)) (node (lf 29139809902597) (lf 6107603027) (lf 3326211) (lf 29139809902597))) (node (node (lf 9597689991) (lf 3288670225) (lf 123709890928845) (lf 3473751)) (node (lf 14161191059) (lf 139100905906333) (lf 1062977070778040516) (lf 14161191059)) (node (lf 153933305790472) (lf 7315496973) (lf 137454121795762) (lf 153933305790472)) (node (lf 1368103) (lf 12544200348022960848916) (lf 3375385) (lf 1368103))) (node (node (lf 1677860873) (lf 29140480991253) (lf 6376087639) (lf 3391845)) (node (lf 29138736029701) (lf 5704884293) (lf 1071983720075411622) (lf 29138736029701)) (node (lf 1946378259) (lf 7449731143) (lf 139105067180253) (lf 1946378259)) (node (lf 1333088032240467976) (lf 122609976533143) (lf 3375401) (lf 1333088032240467976))) (node (node (lf 86321394720901) (lf 12819308711) (lf 193520556818512) (lf 3506545)) (node (lf 117108525703317) (lf 6912860231) (lf 138554371571884) (lf 117108525703317)) (node (lf 8117288054694580748428) (lf 6510223439) (lf 16846151871) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 14967087323) (lf 3408193) (lf 7315267629))))) (node (node (node (node (lf 1204359) (lf 11879686285) (lf 14967070875) (lf 3547567)) (node (lf 112710479093893) (lf 12819161239) (lf 141302345490649) (lf 3449251)) (node (lf 117108525670533) (lf 56630687883271) (lf 1648378493358686254) (lf 117108525670533)) (node (lf 6375858199) (lf 6510223377) (lf 140753462083774) (lf 6375858199))) (node (node (lf 11074183301) (lf 11745419407) (lf 68725718556749) (lf 3342667)) (node (lf 97317584773257) (lf 16845873339) (lf 194620404039779) (lf 123157382692916)) (node (lf 10268893319) (lf 1695949) (lf 1007667) (lf 10268893319)) (node (lf 10773348927599370608644) (lf 14698586323) (lf 3547567) (lf 10773348927599370608644))) (node (node (lf 13355835527) (lf 97318457376912) (lf 139103322218653) (lf 3342685)) (node (lf 14161240211) (lf 516155) (lf 1892455) (lf 14161240211)) (node (lf 119307280490633) (lf 14832738501) (lf 16980599003) (lf 119307280490633)) (node (lf 11745435815) (lf 990910679573217428) (lf 3522841) (lf 11745435815))) (node (node (lf 92918464454791) (lf 169328347742228) (lf 15101321431) (lf 3359079)) (node (lf 46732801122309) (lf 55531042021381) (lf 1941613) (lf 46732801122309)) (node (lf 119859250954395) (lf 16040730831) (lf 1153060609606910140) (lf 119859250954395)) (node (lf 8560081976655523119240) (lf 999917328870719638) (lf 3162411) (lf 8560081976655523119240)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 1810525) (lf 3342661)) (node (lf 1140973575) (lf 104465954029718) (lf 141302345474265) (lf 3391869)) (node (lf 7822122132367603810436) (lf 127008023044231) (lf 16040714415) (lf 7822122132367603810436)) (node (lf 123705863938193) (lf 123709085556881) (lf 3162371) (lf 123705863938193))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 105181121517887267174711324) (lf 3424597)) (node (lf 7674638256168252850316) (lf 9224227824150620029082) (lf 59930162274341) (lf 1753174)) (node (lf 14429642887) (lf 1679437) (lf 1666398938913718322) (lf 14429642887)) (node (lf 99517145063557) (lf 14698569875) (lf 3244301) (lf 99517145063557))) (node (node (lf 1122313) (lf 3557187603) (lf 139103053652125) (lf 3440993)) (node (lf 29138736029715) (lf 21475344432) (lf 1612345298024710182) (lf 29138736029715)) (node (lf 119309428007049) (lf 15906480269) (lf 2072701) (lf 119309428007049)) (node (lf 127004935774343) (lf 1761367) (lf 3522845) (lf 127004935774343))) (node (node (lf 92919001325701) (lf 846777897163571348) (lf 1008928926708973774) (lf 3285391)) (node (lf 99516071190675) (lf 125907840311429) (lf 8389500973) (lf 99516071190675)) (node (lf 1279072873654468628) (lf 16040845519) (lf 17249034479) (lf 1279072873654468628)) (node (lf 163831125229612) (lf 123709622493337) (lf 3375413) (lf 163831125229612)))) (node (node (node (lf 2483200005) (lf 1433647) (lf 68725718605909) (lf 3424585)) (node (lf 96216999387271) (lf 12416524441) (lf 141302345441441) (lf 3506557)) (node (lf 47830433718291) (lf 126458200121478) (lf 7315529777) (lf 47830433718291)) (node (lf 1351717) (lf 123159329734800) (lf 3252619) (lf 1351717))) (node (node (lf 2617434119) (lf 3288703017) (lf 139103053766869) (lf 3359063)) (node (lf 82814444134824463330082835) (lf 103915996946589) (lf 1603340847750348836) (lf 2064508)) (node (lf 1261021641035644936) (lf 7315497029) (lf 1859795) (lf 1261021641035644936)) (node (lf 125906229436549) (lf 1531274456545771588) (lf 3490067) (lf 125906229436549))) (node (node (lf 1140924421) (lf 1532083) (lf 53332690001999) (lf 3539297)) (node (lf 15944596496389) (lf 21475344432) (lf 1071984270166999206) (lf 15944596496389)) (node (lf 7969822186296669536392) (lf 6376005711) (lf 208915598884956) (lf 7969822186296669536392)) (node (lf 1035923583082487942) (lf 1540282755446259734) (lf 3309861) (lf 1035923583082487942))) (node (node (lf 1155085) (lf 12819308723) (lf 1585320401457348688) (lf 3441009)) (node (lf 117110136283283) (lf 125358017388676) (lf 130307497500845) (lf 117110136283283)) (node (lf 103914654638229) (lf 1712209) (lf 17248805055) (lf 103914654638229)) (node (lf 12483674284) (lf 123159866671256) (lf 3506485) (lf 12483674284)))) (node (node (node (lf 13221568645) (lf 12819243183) (lf 53332555767837) (lf 3162443)) (node (lf 10035389090457605750792) (lf 4228341787) (lf 9445746397716005126304) (lf 1245208)) (node (lf 5838659603) (lf 180325276237832) (lf 202317522141232) (lf 5838659603)) (node (lf 55528894308389) (lf 5704933395) (lf 3350935) (lf 55528894308389))) (node (node (lf 10134560903) (lf 401449) (lf 139103322218709) (lf 3490135)) (node (lf 10403111059) (lf 851282596235411612) (lf 1062977070778040484) (lf 10403111059)) (node (lf 153933305774088) (lf 14027432133) (lf 2056315) (lf 153933305774088)) (node (lf 25841275035655) (lf 1531274456545656852) (lf 3408153) (lf 25841275035655))) (node (node (lf 2751602697) (lf 169328347856932) (lf 6376054863) (lf 3424613)) (node (lf 46730922074117) (lf 6778626117) (lf 128108608659625) (lf 46730922074117)) (node (lf 3959660571) (lf 7449862223) (lf 139105067180221) (lf 3959660571)) (node (lf 1333091880732508168) (lf 999917878962176198) (lf 3424553) (lf 1333091880732508168))) (node (node (lf 95117487743109) (lf 12819308695) (lf 193520556802128) (lf 3539313)) (node (lf 99516071190661) (lf 6912925767) (lf 1957999) (lf 99516071190661)) (node (lf 8117414157133615939724) (lf 6510223437) (lf 16040845503) (lf 8117414157133615939724)) (node (lf 7315234853) (lf 14832853203) (lf 3440961) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193a35cc2ff07a1 0xa2a35dc5c10d0e 0xe6c1e946bd84a2 0x82c106817a8d7f) (w 0x154c29283b68d83 0x1976348865c8d87 0x18dc1eb46c58cea 0x16a609e85bd0b52)) (q (w 0xf7a045c34b0115 0x1a6c31b46c788da 0x1a3a309c6130d93 0x1b3632686cb8d22) (w 0x1602367c53909ad 0x2ec0b246d18a66 0xa940b440bb82e6 0x16f20b9c17d0302))) (q (q (w 0x1b561e986d38d92 0xf1a36bc52d07a5 0x159236cc5650a66 0xe6c1dc46db8a8a) (w 0x1b7e06c82608dbb 0x1a442e446e18a5a 0x18dc34d862a8b93 0x1b9634885fc8dc7)) (q (w 0x192a373c5450ad1 0x1b8c1dd46e98d36 0x1bb634385f28dd7 0x1bbe335867b0c79) (w 0x1934378c6910c59 0x1ba637486368de7 0x1954329447788ee 0x11f437bc6030deb)))) (q (q (q (w 0x1b942f846f985aa 0x1bf6343862e8df7 0x1a5c2ab46ff8b96 0x1c0e2a285668e03) (w 0x99a382c58b0dcd 0x1c1e16785ff0dda 0x1c2620784e70ad5 0x18922e6c5a50b99)) (q (w 0x7bc19285eb0c92 0x7bc2cf85ec8e17 0x1c3615d85688bdb 0xf1a387c2c505ad) (w 0x1bdc16b4711889a 0x1c5610181f68e27 0x17da38bc6910be1 0x1c6e31987198caa))) (q (q (w 0x18c238ec3bb04c6 0xeec38fc6610cf6 0x1bcc23f4721896a 0x1c9615d826e8e47) (w 0xb62393c2cb03ed 0x1c8c1df47298df6 0x1cb632a86328e57 0xa32333c69b0ccd)) (q (w 0x151c206472f8a76 0x1cce29683ba8e63 0x1c122f5c5eb03dd 0x111c3864735887e) (w 0xebc0b1840c8e1b 0xebe128872482c7 0x984392c6ed0d25 0x1ce634386928e6f))))) (q (q (q (q (w 0x99c39dc7250aad 0x1cfe274855a8e7b 0x155a3a0c23f05b1 0x1b943474743881e) (w 0xb623a3c2d30e8b 0x3e40ad47498482 0x155c2d386988e97 0x1d3e29682608e9b)) (q (w 0x185a31dc6870c75 0x1d4e32787518d0e 0x16023aac47d063e 0x185c18f47578a8a) (w 0x1a142ca47598b46 0x1d7600085e90eb7 0x12f4260820f09f9 0x1d8615c81f68ebf))) (q (q (w 0xf2a2efc6870bbd 0xacc3b04763881e 0x43ad86208ec3 0x1bd423e475b864a) (w 0x1d9e36685568ecb 0x148c259476988fe 0x1db612882708ed7 0xc6431686910c29)) (q (w 0xad415e81f68edf 0x1dce113809c8ee3 0x16723bac19f0969 0x954064459d8b3e) (w 0x1dde12b853c8b3f 0x18fa3bcc6c90d19 0x95c0fb463f8caa 0x1df62a3853c8ef7)))) (q (q (q (w 0x1dfe20f80e50771 0x11fa3c0c38508f9 0x1bdc16946cd8d9a 0x11e23c2c4790f07) (w 0x1d1c2ab47878de6 0x1e2637d82d28e8f 0xe1423f478b84c2 0x1e3e3b384788f1b)) (q (w 0x7da3c8c23f05ad 0x1d142aa47938a9a 0x15523cbc2d90f2b 0x195430d479989de) (w 0x15523cdc5e30c37 0x169c2e345158a2a 0x8fc27487968b8f 0x1e7e030831e8f3b))) (q (q (w 0xeda3d0c38b08f9 0x1bf434947a385c2 0x155c29283b88f4b 0x169434986330f4f) (w 0x16962f985f70b46 0x16562cb85950001 0x14b42d1862f0771 0x16942ab82610d26)) (q (w 0x168e030813e8b2f 0x165a2f9c0610639 0xcdc2a9463381c2 0x1ea6128826c866f) (w 0x7da2f2c5a70bc9 0xe1418f41c98392 0x17e23d6c0610f57 0x1d740f745f98b4e)))))) (q (q (q (q (q (w 0x1ebe0da87a88ebb 0x1a3c2d0864d0f19 0x16962d282608f63 0x18cc07087b38a4e) (w 0x1ed61c283188c67 0x7ba3dbc3850e55 0x148c25845e98bd2 0x188631083248f73)) (q (w 0x1eee15b82b103ed 0x155a3dec7450ab5 0x18b434783b70a4a 0x19ec33c47bf8b42) (w 0x14843e0c6510cf3 0x1d4c18c47c388fe 0x1f161c282e108fe 0x1eda3e3c2e10631))) (q (q (w 0x197430a47b7883e 0x14842d3867e8f93 0x82c13745a78c0a 0x1f3607082628f97) (w 0x170c30cc67b0c31 0x6023e8c13f0f9f 0x17fc16b47d380fa 0x1843e887aa8fab)) (q (w 0x1f4627a84be8f57 0x23ebc6f10b7d 0xee22c7c5910b1e 0x16462df85a10c5a) (w 0x18b42d085fd05b1 0x1f6e33d85e08fb3 0x4e23e6c5f90f99 0xb4a3eec3b90fae)))) (q (q (q (w 0x1a1c2e047df858a 0x4e43f0c5ff0b83 0x160a3f2c2d70fc7 0x1e1c3bf47e78a8a) (w 0x1b943164787883e 0x1f663ec877e8dcb 0xf823f4c05b027d 0xbc426047eb874a)) (q (w 0xb643f0813c8fdb 0xb0a3f7c0610fc3 0x1812153c211054e 0x37409f474d8e9a) (w 0x1fce04080ae8fe3 0x1fd613085270aad 0x16862d085f10d1e 0x4e42e2871904c1))) (q (q (w 0xf5c374847c8be3 0x1c663e7813c8d1f 0x1a3a3e7c2f10799 0x96429e47f7870a) (w 0x180c3a047f98752 0x1ff632986550ff7 0x1ffe34b85f70fe9 0x2a405880830721)) (q (w 0x1bdc23f48018316 0x200e03580aa8def 0x2c405483450721 0x107c391877e868b) (w 0x3942d247238736 0x1e263c4825e8b4b 0xab615682ab0a79 0xb02401c07d1005))))) (q (q (q (q (w 0x90416a4805854a 0x195430182d8900f 0x202e23f88098ca6 0x1e02406c23d05b1) (w 0xb6430186550ca6 0x82c161465388b2 0x1cde39b85548f03 0x178433d85c3027d)) (q (w 0x17fc16c480f83be 0xd8e1b1849a9023 0xeda409c4e70a35 0x2056170855b0f4a) (w 0x178433d85c30279 0x1f8e3f182d88bc3 0x169240bc3a50791 0x1a6c32d45a58852))) (q (q (w 0x1b743d285569033 0x203a40dc0e50852 0x1840ef480f80c2 0xf5429484ca903b) (w 0x208621486dc903f 0x10a41dc482381b6 0x209e25484d8904b 0x20a600280030261)) (q (w 0x197a415c50b03ed 0x12dc2aa87398e72 0x20b623283de896f 0x20be09683ad07c5) (w 0xee2418c12d0011 0x130a419c6bf0dc6 0x164409b483585b6 0x134437783d48b23)))) (q (q (q (w 0x94c0dd826c89a3 0x1a4433441bb83e6 0x124025828c906f 0x20ee10681809073) (w 0x135a41ec6130639 0x1a1c33b483f8952 0x1b7437183d49083 0x1562421c39b05fe)) (q (w 0x211e1de88458f4a 0x12c232fc6870cbd 0x5840b7471f8e3e 0x19ae33d866a9093) (w 0x155241bc8370c59 0xbe426e484b89d2 0xb8427484b6909b 0x198633d8660896f))) (q (q (w 0x213e0ac801d02a9 0x1e02428c40f0799 0x1e06138826f0542 0x148430bc8410c2d) (w 0x214e0e982889083 0x18da42ac3e90fd5 0xb841ea84b51032 0x1c5231bc4a505fe)) (q (w 0x1674000421f843e 0x1c5623383e48b3b 0xa3240cc2090985 0x6140b7485783aa) (w 0x1a1c31c85cb07a2 0x172e316862f0d22 0x155a316c2cd0e4d 0x6dc138462f8852))))))) (q (q (q (q (q (q (w 0x1c9e11482888d0f 0x21662a282cd0b06 0x94435e82250519 0x216e2a481f7044b) (w 0xf823e5c7cb04e1 0x13fc2c4485d88ce 0x1b9637282d490bf 0xb54302c6070c09)) (q (w 0x218e1c4852090c3 0x133a432c62d0d79 0x1d82433c2ff094a 0x43a434c25110b2) (w 0xf1a435c0070006 0x394412486d887e 0x20ce1cd883290df 0x21c62b285310985))) (q (q (w 0x1dca045c0250115 0x157c1534045808a 0x1dce0c58802854f 0x2401c4250f1d) (w 0x164c000459b8b36 0x62cc80008b27 0x2da01dc5ab0075 0x16dc05b45998b6a)) (q (w 0x7be2f381ee816f 0xc922d5c61f0649 0x189419245b58c46 0xc9631383248b6f) (w 0x129a1b0c62906c1 0x1a0429744a78cb2 0x14be341852e8bcf 0x16622e8c69b0ba1)))) (q (q (q (w 0x1a6c1b045998d36 0x179e34885e686c3 0x17122d9c67b0b65 0x195401d45c58caa) (w 0x2de32a80b68077 0x7ba2e7c6070b9d 0x1a242d541ef8d12 0x164e34585928b57)) (q (w 0x182a2eac6850ba9 0x1a1430846078d0a 0x633780008c17 0x16c22dac66f0b69) (w 0x192430645b18c92 0x166e324859a8c1b 0x98a2dbc6490b6d 0x9343ae46118a56))) (q (q (w 0x9840ce861f849e 0x1974259462384ce 0x1e7416c85230bfa 0x22312c19f09d2) (w 0x17f2313c1270246 0x10a416c86298b42 0x73426c464981ca 0x21bc2e588428cab)) (q (w 0x10a417f839b01ca 0x196610885688b97 0x19be1a4853309f6 0x15343e582c304dd) (w 0x18b4145454d8a6a 0x90427488628cf7 0x117c22e85b68d03 0x9440d782708d07))))) (q (q (q (q (w 0x93c0ae85988d0b 0x1a26394825e8b33 0x9b2312c23f0c49 0x6ec129868b804e) (w 0x19e41c285208377 0x1a4627482d90c02 0x1a6e1cf839d0eb5 0xc82394c0db077d)) (q (w 0x1ec42ad479d870a 0x4fc3eb83be8f63 0x20462e088108faf 0x1ccc1304863827e) (w 0x165a439c7170de2 0x70c3ae45978f66 0x15142c2475d8382 0x94c0dd826e8f67))) (q (q (w 0xdf41c183248377 0x21d629a856a84a7 0x148243bc4eb0a31 0x11e2384c47f0e12) (w 0x18143a0487988aa 0x16dc33684f090f7 0x19b620883b689e3 0x4e243cc41110f1)) (q (w 0x13ea43ec0d1022a 0x11ac196487f869a 0x220e30282d89103 0x16ea404c80908f9) (w 0x10dc19640018002 0x15143818569069a 0x221630b83208b77 0x1482443c0cd0b35)))) (q (q (q (w 0xe1419081e1095e 0x1d4433c86b300c2 0xb642ff86010bbe 0x18417083209113) (w 0x22361c1847e9117 0x144447c1190279 0x224e030813c9123 0x22223b1c0cb0ec5)) (q (w 0x1b2c39f4889847e 0x225606583c68e7f 0x20c244bc5430aad 0x32c09f4831825e) (w 0x226e12882729133 0x3aa44ec7b90aa5 0xe426740018002 0x16406f813e8073))) (q (q (w 0xd7e1af84ca81d7 0x12c201bc0370071 0x3342174039894a 0x16d42ca864501a2) (w 0x86c0c440cd8c42 0xcec25842198432 0x227e1d283ca8437 0x22862a284e70ac9)) (q (w 0x23dcc7b90aa9 0xac0044001816a 0x7f60fe855a816b 0x4f2451c2c905ad) (w 0x15042ab48a58d76 0x8cc11b85ea914f 0x11f43a983208467 0x22a629885888ea7)))))) (q (q (q (q (q (w 0xb4a455c83107c1 0xe941f348ad8c0a 0x171c44c889e915f 0x11f43a9865705b6) (w 0x22661ce83b68ea7 0x22c62e085ff05a5 0x22ce227843b0659 0x22d62e186190641)) (q (w 0xbda45bc7db03c1 0x22e61e383c9068e 0x22ee16987bf0bf9 0x165245ec3ad07cd) (w 0x2246448887d01d6 0xb4a3a3c4250e8d 0xe7433647958f2a 0x22fe30c85f28cdb))) (q (q (w 0xf9a460c4e90a41 0x1aec23e48c385f2 0x1b2c44e48c5827e 0x94c23f489d8cba) (w 0x232607b8008918f 0x1ef627787bd05b1 0xee23eac5c10fa9 0x9ba379c4790de6)) (q (w 0x8ac288468b8d16 0x23363d987571197 0x9ba467c3ad0011 0x11f2084c1090f76) (w 0x23461bc831906b6 0x11f217bc34905ed 0x71c14448d388b6 0x235e23583de91ab)))) (q (q (q (w 0x1241b583dd0625 0x236606183b087bb 0x22161c488850d01 0x211a46dc4e90f71) (w 0xef2423c5230a52 0x12c429286630e5a 0xf4a2acc8470ab2 0x211e23c86e98dd2)) (q (w 0xf8a46ec12b07c1 0x148246fc12b0e5e 0x116442348e18716 0x9041c587c2908f) (w 0x238e1b583148f87 0x239628082fd0995 0x239e28f87c108fd 0x23a60aa803f02b5))) (q (q (w 0x15aa366c6cd0ab5 0x116423e48eb89ea 0x1c9e115872691db 0x219a477c3a507c5) (w 0xb8439448f1837a 0x23ce17f83d68e53 0x132a47ac2310a35 0x207a377c3d70dde)) (q (w 0xeea40fc6c90cce 0xadc3d748f78e3e 0x23e608286868f5f 0x12ca47dc12f11dd) (w 0x13b43d844b3894a 0x7f416c47b18842 0xf1401483c683fb 0x22fe45f85c291fb))))) (q (q (q (q (w 0x4e23a5c06f0e95 0x36409c48ff8b8e 0x240e38d82609203 0x5ca1b1c46506c5) (w 0x11a42c34087810e 0x241e0728260920b 0x15aa484c50909b9 0x17540d2490b889a)) (q (w 0x243e2fc8664921b 0x24461f0836b07c5 0xf22489c07102a1 0x12d248ac3c7068e) (w 0x19322fac5f50cc2 0x1b1a39fc78d0e7e 0x13fc26546c78616 0x14be31f852e922f))) (q (q (w 0xf8231fc43d0799 0x5a21efc3df0092 0x1b1428c4407880e 0x232c2c246c58962) (w 0x3f438848cb8b02 0xf1a48cc3a507d6 0x84c27e491b8752 0x247e25484c0923b)) (q (w 0xeea398c4610e61 0x152c20649039206 0x14cc2b2492188c6 0x248e19f8343078a) (w 0x249612083890a3d 0xf7a493c21109f9 0x1d442ff49298756 0x24b611f851e9257)))) (q (q (q (w 0x1312497c6970ab5 0x116423c4931832e 0x24d61d583e09267 0x7a249bc2590519) (w 0x24ee0d98939839a 0x179a387c70f0521 0x12c18a45e784ba 0x8f611e81e0927b)) (q (w 0x1b6a49fc43f0789 0x250e21f89418b16 0x9c24a2c1cd0519 0x10c46f49478206) (w 0xb1443040418082 0x252610681b891bf 0x1db24a5c29304dd 0x233a4a6c2930362))) (q (q (w 0x233e1f283e1061e 0x253e222808302f9 0x219c17f81db0639 0xae01581b883b7) (w 0x132c267821d0389 0x25462548654838b 0x254e06a80e70b39 0x167a4aac41d0f7d)) (q (w 0x1cc22cfc3a901ee 0x1f9a398c4330756 0xa840fb49578c5a 0x25662b485650422) (w 0x235a30fc61f04c1 0x3fc3e548d78756 0x25761f8815492b7 0x257e09583ed07c9)))))))) (q (q (q (q (q (q (q (w 0x25424b0c4f70985 0xdcc288495189be 0x7d4160422d845a 0x1c4c3d0496383e2) (w 0xe6c31b47138482 0x259620788328c6f 0x1bc44b3c2e10775 0x22c6458813892d3)) (q (w 0x1a124b5c46712bd 0x20fa4b6c29301fe 0x6d43e8483f83a6 0x25c61a482f492df) (w 0x25ce26b836d0625 0x25d6093806902a1 0xa2232ac9730ca9 0x84c27d497784ae))) (q (q (w 0x106c4464979869e 0x25ee1b284a0911b 0x21b238dc71b0771 0x16124bec3a507d2) (w 0xd3c48e497f8a7e 0x1a161498684923b 0x253a491c3411245 0xa5c4ba494f831e)) (q (w 0x1666069859892eb 0x1ef22a6c5450a99 0xc03a47bd8476 0x7c4124407380e6) (w 0xc9c1ca4075848e 0x106c1924247872e 0x12943ba42498822 0xe5e06b8886872b)))) (q (q (q (w 0x6023bac5e70775 0x25e62b6888792f2 0x7724c0c1a304c5 0x1d5a028c1c300a2) (w 0x12ac29e41dd8b16 0xeec4a982488eaf 0x45c1ea49838f46 0x98a4c2c2ff0746)) (q (w 0x1b4c35f42638bea 0x1e9441245f58272 0x1b4e293852d0aae 0x14f2265c2ff0995) (w 0x72c0f449878a8a 0xc143ad498980d2 0x1afc1e881171317 0x263617f83d4822f))) (q (q (w 0xeda464c10b1191 0x1b2c3788427066e 0x87610e8506866f 0x14f226dc50b09b5) (w 0x1dac425498f8ade 0x264641584dc8ed7 0xf9a4bdc97b0939 0xfa449f499388ce)) (q (w 0x252e128894a927f 0x265608d845d07a5 0x4f24cbc5370795 0xccc23c49998236) (w 0xde4385499b88fa 0x1a7c1f586ae933b 0x3b407c8008933f 0x268e2da86449343))))) (q (q (q (q (w 0xf4a181c303099d 0x137c26b49a58242 0xc924d3c4a9039a 0x166c2eb49a992a6) (w 0x1c40ac49ab834a 0x1a8c34f869d0316 0x26be1c2851e935b 0x189c004806902b1)) (q (w 0xbec18c49b18e96 0x4b41f049b386f2 0x149c2d249b5875a 0x8440c049b79036) (w 0xa5411249b98426 0x1fae09587ea9377 0x26f62d586430855 0xafa2fac11b0be9))) (q (q (w 0x1ea24dfc1f103ea 0x114c31049c18526 0x71c3bd445388ae 0x1fd23bdc28f0516) (w 0x1b2c38b842901ca 0x3fc14a86868feb 0x271631685889387 0x21323adc2dd0eb5)) (q (w 0x10c18949c7837a 0x272e095828c9393 0x27360ac80b902b5 0x56a4e7c4ef0e15) (w 0xbfc18c49d18202 0x12fc01584bc93a7 0x275607c81508057 0x23f249fc3a5127d)))) (q (q (q (w 0xa424ebc43f074a 0x19fa4ecc2c50226 0x140c38549db90c2 0x277e081826e93bb) (w 0x26324f0c4e91029 0x166c2ed49e38d92 0x279e33084b093cb 0x27a635c85290995)) (q (w 0x21ca4f5c39b076d 0x1f2418c49ed81c2 0x1e943d147c98962 0x9e01381b893df) (w 0x27c62ce860f05d1 0x27ce07082e110e5 0x226617084171131 0xdfc16f821b08fd))) (q (q (w 0x27d603083208437 0x14824fbc5ed04a5 0x16342c149f9847e 0x27f62a1855493f7) (w 0x16224ffc23b05a1 0xe6c19b47df8fbe 0x99c0cc8622866f 0x1f3e08387ce9403)) (q (w 0x2752501c5230999 0x4040ab49d580de 0x241c296877e940b 0x1652503c5f90de2) (w 0x162c3d94a0981ce 0x45c182835e9417 0x1b241cd85950c42 0x191421641178cce)))))) (q (q (q (q (q (w 0x2264192435f8b6a 0x16d62238704885b 0x167421646458576 0x22660308998885b) (w 0x99a506c2410a41 0xa5443241a18342 0x28461ae892c941f 0xebe07d8295075d)) (q (w 0x1362509c2950519 0x5c0f04a1583aa 0x9445094a17801e 0xd541ae85189433) (w 0xd760cc826686ab 0x129e2ce842d094d 0x1882451c2331145 0x17a250dc427082e))) (q (q (w 0xb4c50ec2c70592 0x158e2b184c2943f 0x130c4a4c0231291 0x57408f80b69443) (w 0x288e0938008816f 0x6e2512c50b03b9 0x7fc0d34a2789ea 0x7fe39389c4834f)) (q (w 0xd5e1ad83570631 0x1642371c6e31319 0xdc0e24727809e 0x71603e802c806f) (w 0x247a514c52704bd 0x28a42ab491f89be 0x28ae18083d49453 0x159a25ac4a50969)))) (q (q (q (w 0x15140ff4a2d89ea 0x161a0ffc7cb0ec2 0x1dc43734a2f89fe 0x9440ff894a8dcf) (w 0x1eec31688d483ff 0x2356128894b056e 0x1b9a509c1cb1425 0xb344ac46e78b16)) (q (w 0x1514519c5851463 0x4e251bc58b146b 0xb1c3854a398236 0x28f6164870a9477) (w 0x2702515c1211455 0x1dbc1dd49c18362 0x1f9c1b7846e8edf 0x18b43bd4a3f8f66))) (q (q (w 0x290607681548ef7 0x290e12887cb10c9 0xb62522c4ff1249 0x26e436d41fb83f6) (w 0x2512523c58b088e 0xabc0fb4a4984a2 0x1d6e171875a9497 0x293606880df0b39)) (q (w 0x35407385951435 0xf42527c3bb076e 0x7da41ec2ff107a 0xccc18c4a51841e) (w 0x279600889e494a7 0x1dea52ac447146d 0x10a44224a47948e 0x25cc26c484590de))))) (q (q (q (q (w 0x1a8c06d869e92e7 0x147e3e0851e81b7 0x7943e0c2050c59 0x25b43134a578512) (w 0x29661c288ec92db 0x219252dc7cb0ef5 0x1a1406d8a5d8c4e 0x235406582510f96)) (q (w 0xd7a342c6a90196 0x174442435f866a 0x6a4136488585c2 0xa24166862d0f76) (w 0x3cc08280090396 0x296a46ac25111aa 0x224b6c25112da 0x3fc07786271426))) (q (q (w 0x45a4b6c25112da 0x57419e800d060e 0x5bc0b883d50ab6 0x11742e786c90d2e) (w 0x20cc31a862b0e5a 0xe6c21488250b22 0x7fc20288d8801b 0x129400686b70a7a)) (q (w 0xf3c1d986b50956 0x44c4a686b304a2 0x295c2148726822f 0x18b43b081a90d6e) (w 0x45c0e68289059a 0x296c128839b0226 0x1a8c2a6894b04a2 0x2e4414810e822f)))) (q (q (q (w 0x1c02087c3cf0766 0x2094006872d0a46 0xe6c3b086b70852 0x6a435a826d0236) (w 0x43c3bd8a49044a 0x1a8c4b6869f022e 0x36128868511aa 0x43e13787610f01)) (q (w 0x1f42006c00d0d51 0xa4c3544117835a 0x1a72006c00d03ff 0xe3c196440580ba) (w 0x1c434e4591871a 0x162c38146858d02 0x1a7c06d87dc8e03 0xe6c37187a28e4f))) (q (q (w 0x1e0627a81f68dc7 0x155a3e8c58b0fcd 0x148c4f348d593de 0x13a43d188d50c62) (w 0x2356170841d0736 0x130425f834909f9 0x3ec3dd82749297 0x25b6302867e929b)) (q (w 0x1a5c318866111b5 0x236e17083bb0e5a 0xa44b849e78736 0x166a4b8c4c1097e) (w 0xc1434749ef805e 0x273a182c45706fa 0x1114196437d89da 0x1c7c1db4435886a))))))) (q (q (q (q (q (q (w 0x1c7e2e38998876f 0x4f24e7c2b704e5 0xbd43af48b5916a 0x292630c831e9427) (w 0x296e23184690659 0x1dd21dbc2e1076d 0x263431b86390de2 0x18de25282e10736)) (q (w 0xd5418080d5094d 0x19e41ea83bb0962 0x1a5436486fd0cbe 0x18dc0d1868d0d26) (w 0x109c17084b71096 0x129e1cd84e9102a 0xf541aa83010859 0x1974364872d0cea))) (q (q (w 0x354073865b0cc6 0x129c29188f70962 0xe6c1708815084e 0x1cb4497435589d2) (w 0x28e2216c86f0852 0x129e13085f70b8a 0x244a1aac3550019 0x1a041dd869d0196)) (q (w 0x1bf41cd818d05c2 0x12de34a86790d26 0x12dc31bc11b0d3d 0x1a140a844b78226) (w 0x23dc32e80cb0cea 0xe6c0c682e10962 0x1554291863709d2 0x1a8c1aa8113096e)))) (q (q (q (w 0x13a4006839b085a 0x10b647f869886ab 0x10b42aa8527094d 0x46c216c00d01c2) (w 0xd5427482970d3e 0x1342253c6b70d66 0xdec2898a4f0066 0x155c1da8319063a)) (q (w 0x1b2c37882ff0aaa 0x263431e86190c72 0x8140c040338736 0x6f44e281e5010a) (w 0x148c26584cf09fe 0x28ea258c2ff0a7e 0xb5425bc5010a06 0x1f434e8241124a))) (q (q (w 0xeec267c2db005a 0x1e642ab8033082e 0x123c24384b1066e 0x1a8c0c680f91362) (w 0x1b2c335867910de 0x18e431e86050de2 0x263403781b30c82 0xe6c08986270246)) (q (w 0x2219bc6b5001a 0x25d403781e3126e 0xca417a41e382a2 0x14e40bf84c302d2) (w 0xa341048205040e 0x3b400481cb03ca 0x81e07c81ad03e6 0x125c24781e3028e))))) (q (q (q (q (w 0x63452089b0828f 0x1dec2e586a3028e 0xecc26f86b5066e 0x1bc49d4147801a) (w 0x78e0a38627066e 0x1872103c20702a1 0xc7c162833790c2 0x96412083890516)) (q (w 0x1bc03880090d3a 0x123c1034497809e 0x1a8c0c6849702b2 0x12c61d982ff0b96) (w 0x254449c82f9092d 0x6b44c484b10d6a 0x340a381e30ef6 0x1242848312828f))) (q (q (w 0x117c1638a3c83c7 0x13bc258c5f51162 0x105c21380e1085a 0x10b6089800d0c66) (w 0x1dec0fc811b0961 0x18cc2138417085a 0x129c0a3869f01c2 0x9820a3c00d0d6e)) (q (w 0x1c5c36486830dae 0x16fc2de823b0bd6 0x4e43f182c70592 0x18cc213811b1162) (w 0x1a7c253c0e1085b 0x3435b8147052e 0x12c63768676828f 0xe6c289c113108d)))) (q (q (q (w 0x73443386b48c6f 0x51c2c6465b837a 0xa3c2ba86ce828f 0x2232fc1cd128a) (w 0x184c35f46639072 0x165412484531366 0x106c06a80e712a6 0x1a1617f876e88a7)) (q (w 0x17d2309c6130631 0x1c942ad46ed88b2 0x79237ec429120e 0x137c49c47258366) (w 0x1dd612c80088edf 0x11de1c284770d71 0x19e41dd8799099d 0x105c30286f10d96))) (q (q (w 0x190431c863d084e 0xe6c019898d1086 0x5ca019c81b0d46 0x118c2408085810a) (w 0x133e2c185810c5a 0x148c26784ff0995 0x1d2c33580330a7e 0x1a8c31e818d01f2)) (q (w 0x1dbc35a85cb131a 0xe6c1aa86b30366 0x48c0898297001a 0x1adc0a3862700de) (w 0x2062019c69f0d62 0x72c14681e50a72 0x3b4222800905ea 0x6344ea8151040e)))))) (q (q (q (q (q (w 0x1dbc35a85cb0d46 0x51e0d682970766 0x96417f89450d69 0x1bc0348009092e) (w 0x341aa86b3028e 0x1ac435b82970ef6 0x81e4868a1c828f 0xce34f8033028d)) (q (w 0x28720a3c41d0c6d 0x48417183558b2a 0x211c4aa86f9023e 0x90423f864d08b2) (w 0xa5c3bd89ad03f2 0xfc420e869f0736 0xe141d983cf08e2 0x340a383850e46))) (q (q (w 0x1ada019c6b70066 0x3401980e1085a 0x51e231832c8067 0x262a216c1230519) (w 0x1dd44a24307860e 0x162c358449793aa 0x260a2e5c033099f 0x1d444d987c70602)) (q (w 0x23b4326864f0de2 0xb84006839b070a 0x78c32f46378b96 0x1ad426f89a712a2) (w 0x23b432586c90d72 0x162c358838508b2 0x18dc359839b079e 0x13cc19641e38066)))) (q (q (q (w 0x1a7c14b81e28c6f 0x172e22c85ca83c7 0x17d232fc23b05b1 0x78c2e5800d01c2) (w 0x111c2288a3683c7 0x342e5c0e50d46 0x25623a5c6b10066 0xb342a283b9081e)) (q (w 0x1844390476f8f66 0x7940e684e08c23 0x5623ccc29703da 0x189c059856d091a) (w 0x6ac105820d041e 0x1a740c880710f32 0x181416a82310482 0xb14316876f0c6a))) (q (q (w 0xcc1cd82970f66 0x1144256869f03c6 0x1dbe22c874b0d62 0x3943518a550065) (w 0x1ad23ccc6b1001a 0x125e0278497107a 0x291c09180870c4d 0xcb40c68447052e)) (q (w 0x1a8c3cc846908c6 0xcc00680cb01ca 0x18e23ccc6b10d3e 0x1f1e1cd86bf12d2) (w 0x5423ccc76f0f32 0xe6c14b8975092e 0x1a8c0c680cb0ede 0x1e6408982e101ca))))) (q (q (q (q (w 0x125e006869f0d62 0x11a423184f90659 0x1dec2238a370db6 0x8d428d4815852e) (w 0xc940ee84eb09fe 0x57c1a984690bd6 0x110c0b7832d02c2 0x16744ac840f0866)) (q (w 0x196c0d1828f0b36 0x173c33386790c22 0x18d431586310bf2 0x125c1cd82e10776) (w 0x1dec0fc81f10a8a 0x3408f8121052e 0x1e6408988150d46 0x1ac401981e30d3e))) (q (q (w 0x5861f889b0823f 0xf3c1d9895d0246 0x1a8c065829708e2 0xc6224bc00d01ca) (w 0xe1c2298321006a 0x18641cd82e10f46 0x1afc31c863d0de2 0x1a8c24b818b0d3a)) (q (w 0x2382229c00d01ca 0x114c3e344978482 0x18463c386a288a7 0x47c3b784530d3d) (w 0x44c14b895c88a7 0xecc1e784710196 0x7e450e87128c63 0x48414b85950ef6)))) (q (q (q (w 0x1a8c318818b0d3a 0x3406a80e501ce 0x3b40b046318226 0xa5c4ae87870d46) (w 0x341cd83cf0766 0x22820b0c11308e2 0x19e41dc8521081e 0x11f432686510de2)) (q (w 0x62c34e82410716 0x18c40b087870d46 0x78c019800d0736 0x1a7c3b7811f08a6) (w 0x13d452b8702823f 0x1ecc3168283050e 0xa5c313806f0366 0x1ad20b0c6b308a2))) (q (q (w 0x110c421832d0a12 0x7c44ac840f0866 0x15143bd81dd0f66 0x1a7c0f1829708a2) (w 0x111c37344538066 0x1d2c0b084528c63 0xcc08f869f03c6 0x1bfc1dc41618d62)) (q (w 0x25640c2840f02de 0x29543d981f10d46 0x44c22885450ef6 0x5841cd82970b96) (w 0xcc34f81e3001a 0x118c31b41618d62 0x151452a856508d2 0x1ac407286a3088e))))))))) (q (q (q (q (q (q (q (q (w 0x18b452d87b288a7 0xb6c43884f309ea 0xe6c41983bb081e 0x114c35f86390de2) (w 0x1a7c35886270366 0x1594072896488a7 0x1dec40a84f50d46 0xa5c35884530a8a)) (q (w 0x1ae435a44538d3e 0x11a436481dd0a12 0x110c1dc832d0c56 0x1594072840f0866) (w 0x1dec40a84f50d46 0xa5c22981130a8a 0x114e358869f0736 0x1a8c072871b120d))) (q (q (w 0x114a2e5c40f088e 0x1acc0f1800d02c2 0x11640b0c033023e 0x88c037872488a7) (w 0x1dec4ab81c70c4e 0x28fa31bc2bd0ee2 0x15a427a843b0c5a 0x18442a286370e06)) (q (w 0x341cd83cf052e 0x1acc34f81e30066 0x114c0b08471023e 0x117422f835e823f) (w 0x16fc37883bb0bea 0x5ac08d81390fba 0x384019854f0736 0x28ca0b0c00d023e)))) (q (q (q (w 0x1b2448386d708a2 0x16f420785450e2e 0x46c48087270b7e 0xcc1cd81610d46) (w 0x3408f813303c6 0x3408f80e10dda 0x47e20786f28067 0xf444468879060d)) (q (w 0x78e3b8856882c3 0xc1e0cf82e10e39 0x15142c1836f0f65 0xeee33c89ae86bf) (w 0xc1c21dc52b0e41 0xa3a183c19f05c2 0x8a428844538452 0x18de10581b88c23))) (q (q (w 0x196e25e8a270981 0xec235fc50b09ad 0x72435f43ff87fe 0x84c0bd41c983ee) (w 0x84e285895682f7 0x1afe3828631057a 0x1e0236bc5110fcd 0x113c2b245498a92)) (q (w 0x17e41ae444f89e6 0x106c208864109e2 0x153c23b86b90a02 0x184a373c39b060e) (w 0x11dc17f86b9076a 0x84a23bc3850736 0x15b2309c63103e2 0x15263b885690a92))))) (q (q (q (q (w 0x188c02a81c303bd 0x1b742078549042e 0x17942fc86f106ba 0x1b5a2a4c6410c72) (w 0x1f5409f456d86be 0x18443145e580c2 0x1b7610584c28daf 0x19e44d786e70a41)) (q (w 0x8fc1cd86b90c7a 0x1e6c3ce46e7870a 0x1c4e0078a170dff 0x277238dc50b107d) (w 0x237c1af47258a02 0x110c1dc832d0c6a 0x1d2e2c5840f0866 0x21e412989a512a5))) (q (q (w 0x21ec320865711da 0x582129c39b08b2 0x17742f186c90dea 0x1f4a0b0c4590736) (w 0x1bd447645dd81f2 0x15ac27389f90cfa 0x116408f45e38a8a 0x20d208fc39b0bc6)) (q (w 0x92c00189030372 0xf741b582910626 0x16243f384dd0ac2 0x1dc4316850b03a6) (w 0x15141e7811f057a 0xe1418386b30952 0x1a9411f87d90d46 0x184a08fc39b0d52)))) (q (q (q (w 0xd7c0a345618b16 0x26fc27989590b0a 0x162c2a287050aca 0x11a428486d08bc7) (w 0x110c125832d0a7a 0x15842f185cb0866 0x12a408f86b10b16 0x1aa435283070d66)) (q (w 0x1b9a08fc5450736 0x28022b0c6b508b2 0x61c09082cf0df6 0x152410b898d0d72) (w 0xe6c18386b30c62 0x1d2c2f142178b16 0x1ad42b086b1042e 0xc1c359823f023e))) (q (q (w 0x47e1cd86a90d4a 0x31e06384090761 0x85e12b8777055e 0x162c223818d12f1) (w 0x32c25682530d62 0x39435180e10d3e 0xabe032800884a7 0x162436783dd0521)) (q (w 0x18b428581d309b6 0x1acc12982bd0ee2 0x39435186a509ca 0x194c35842538a8a) (w 0x1d2167c23f0b6a 0x11c0a9822f0316 0xf7418989c907e2 0x1f9c4c8836b0b16)))))) (q (q (q (q (q (w 0x18b428581d30b12 0x151415e82b50ee2 0xecc12984a9059e 0x1a7c06586a5079e) (w 0x47c07286a301c2 0x116423b42538d52 0x19e440986da856b 0x13fc22886b90c7a)) (q (w 0xaf431689570f66 0x1ac42c584470b6a 0x1a8c11f839b056a 0x1a9412986b501ca) (w 0x1faa129c6a9023e 0x9444e142b587d6 0xc1e1f489d6859f 0x2652204c2971311))) (q (q (w 0xe8c05b44778742 0x136e21486d2816f 0x4fa272c11b108d 0x14d4148454980ba) (w 0x47e019811e8ac3 0x1c3a2dac5a30d49 0xffc4c345cb837a 0x83c0ea856b0956)) (q (w 0x3bc1368009036a 0xa2c087876112b6 0xebc50c89bb10ca 0x94408d869f052a) (w 0x151408f83b3079e 0x1bb434f410f8226 0x1bcc20f86a3075e 0xffe22c811f0736)))) (q (q (q (w 0x29422f1c5f50d3d 0x21a413687030376 0x178c0ddc29510b2 0x162c08f8251095a) (w 0x9b40da88648beb 0xa5416788690c4e 0x9442fa86b30bc6 0x1c9a2f1c58b023e)) (q (w 0x1c0c10787a9052a 0x18b44ac8761081e 0x178c2288585059a 0xffc358858b0e1a) (w 0x43c2a2811f0736 0x9440dd410f8066 0xb8437f81e0823f 0x1a7c359823f00c2))) (q (q (w 0xaec44d81970d4a 0x43c065825301b6 0x13741ee89c48377 0x7dc0e9850b0522) (w 0xffe31684a9042e 0x104420d80510199 0x46c2728161060a 0x1ad406880df0736)) (q (w 0x153c1e7825107fe 0xaec2a2810f0766 0x226c0cb81bb036a 0x32c34f80db0576) (w 0x1463528253021e 0x1f2c20f851310c9 0xa541d782510d46 0x94c08780cb0736))))) (q (q (q (q (w 0xe2c37b8806819b 0x146066805081a3 0x94416787cb14b9 0x1ac0a940cd852a) (w 0x14602886b081bf 0x94a0b0c2530c8a 0x43c0b080db023e 0x1aa208fc0510b16)) (q (w 0x36c07081618c8a 0x146028810f0d3e 0x9bc31389bb0ec1 0x32c14a8251059e) (w 0x94c028811f021e 0x43e068869c80a3 0x47e11d82350bd9 0xbd2019c03300a1))) (q (q (w 0x14e41454051867e 0x94e07081388377 0x72215dc2970ef5 0x276409c430584ae) (w 0x46c36a438b85a6 0x68c30f43ff9472 0x1b5a0d0c1a104ce 0x20442da41a3847e)) (q (w 0x144e28f847c89cb 0x17aa28fc6bb0271 0x196436d45b58b62 0x74c0fb45e38a8a) (w 0x13cc17584c28bdb 0x171c32b8a588beb 0xcb2309c11b0272 0xffa21bc4370892)))) (q (q (q (w 0x1ac21ffc2610a5a 0x8d40d046138c26 0x16fc38b83fe8c63 0x73432a43ff8272) (w 0x161422883fe8c8b 0x46c45882c50a8a 0x29242e146538d52 0x15262a4805d0712)) (q (w 0x184e309858b0ca5 0xe2e130824b0715 0x1fb2329c20903cd 0xb4232ac4a90366) (w 0x12418946318c62 0x10fc2c586be8cb3 0x18b412b82908d77 0x184e309869e8d7f))) (q (q (w 0x78a0fdc1fb04cd 0x19bc36c41e3889a 0x19be2268711079a 0xa3a367c2eb0659) (w 0xc042d446d183aa 0x182417446d380a6 0x1b4e08e86d28c13 0x1b3a36ac23f0fc1)) (q (w 0x1c441e6866f074e 0xfd42f1862d06be 0xd7e22683cf0d76 0xd7a337c23b1439) (w 0x36406586a3099e 0xd7e01986ad0c26 0x11342f1821303c5 0x36435141e38a8a))))))) (q (q (q (q (q (q (w 0x116437488ec8427 0x1c441cc83850236 0x32c23883cf07ea 0x1ab4309835f0426) (w 0xca423742138066 0x84c354435f864e 0x163c2dc80e8899f 0x16e600c871281d3)) (q (w 0x2022267c4cf0d3d 0x132309c385047e 0x1aee18684dd06e6 0xa2236bc0130349) (w 0xe9c29e46d98a76 0x23f417b83c48db7 0x1c6418f42f78aca 0x1b9e48782668acb))) (q (q (w 0x9e26180270795 0x432374c2ff0ddd 0x137c0e446ed8172 0x8f602f823c8ddf) (w 0x242a379c9a3085d 0x1fc237bc44d110e 0x14dc261405980b2 0xc6400882e88df7)) (q (w 0x33c2ce46ff863e 0xcfc25e470381ba 0x3641c543438686 0x1c1617f85f28717) (w 0x27c236ec6dd004d 0x7841c081c30036 0xc720e1c79f103a 0xe5c3f440198032)))) (q (q (q (w 0x176e2ec85db0b26 0x17ac1cb87e90b35 0x6dc17884c2872f 0xe143fe88ec8e1b) (w 0x1c463c1847c8e1f 0xb642ff85c11131 0x1c6634f8713847e 0x1f6c30185cb1039)) (q (w 0x172e11f85c30b8a 0x1c82393c36d0a21 0x67c17082630a5a 0x1c8649e828e84c7) (w 0x2562343c10b0d0d 0x1d3c1dc474b8b16 0x1dbe3bc85548e9f 0x3a23bdc4e70aa9))) (q (q (w 0x16543108a1b0832 0x1e0619e807a81d3 0x23323c1c4250e7d 0x5d40b247878b16) (w 0x2fe2b480bf054a 0xb620bac96d0a39 0x2fc49a451d8b4e 0x1cc4219849d0a8e)) (q (w 0x2ea05fc0330d5e 0xe9c436840d054a 0x15a435684330a8e 0x2fc219849d0a8e) (w 0x2fe04e80a88177 0xa4203dc5b500f5 0xb8401c404b8096 0x12fc106802a8a8f))))) (q (q (q (q (w 0x12a42f684dc8057 0x16d603088a48b4f 0x13f22f6c3670721 0x272421b81cf0ca6) (w 0x15cc20646538626 0x72415182ab0b76 0x194c0f3820909fa 0x10c18782eb0976)) (q (w 0x1b3c1d3854b0a7a 0x12a426f81cf09ae 0x12fc0d683048393 0x14f426f81c90547) (w 0x1b3c1d384a90a96 0x233c1e1840c8393 0xc4c06080c508d6 0x152c29e81c90012))) (q (q (w 0x195425486cf074e 0x119c50540c189be 0x7262a2856a818b 0x322155c53b1229) (w 0xc161d68259025a 0x18b21c1c38310ed 0x10943c243c38f96 0x15041be440d88b2)) (q (w 0xbfc3fb44bb8a86 0x4c605c81308b77 0x65c293877b0989 0x2632329c26704c2) (w 0x16f438b86c90dc2 0x195606c81390b7e 0x1b86131852912cd 0x294a398c4590b75)))) (q (q (q (w 0x145c37f477b866a 0x119c0ee451789d2 0xf34207855a8f0b 0x1e6e14a89468f33) (w 0x4ac15a88e307c5 0x1e623cfc3eb074a 0x130a257c2db095e 0x354504479989e6)) (q (w 0x1f1e18a83e68f67 0x1eb23e9c9db135d 0x16223d6c23f066e 0x1f562c3858d0a8a) (w 0x1b0a370c0e10dc1 0xf3216ec2dd09da 0x119c42a46c38882 0xcde19b85f28fb3))) (q (q (w 0xbd41a5833f0165 0x105e20b85568be7 0xb723eec879118d 0xfa41e242dd884e) (w 0x130c105883a884f 0x1b2c3dc47e19372 0x1f9e17087b98cba 0x1b0a3f4c2031031)) (q (w 0x14941ea46c387de 0x14f4205832c8fd7 0x226a3fbc4a90616 0x12a40db870d124e) (w 0xa9e15384c29013 0x204e2cf83a90559 0x1842e1823f116d 0x152c36d48159132)))))) (q (q (q (q (q (w 0x1ab406084c08db7 0x79c11887e301c2 0x19140e68043061a 0x1abc08d84a90d52) (w 0xb6c45f40c18526 0x30435284c11132 0x30617c86af0952 0x6c10e81a70a35)) (q (w 0x207418e85d70ce2 0x1f6c30c86790d06 0x8fc1c085a906f6 0x96c03085650b86) (w 0x1a9414c8899102a 0x131c25680c109be 0xbe4357811b0266 0x2ee2c580ba8037))) (q (q (w 0x1a7c35480e10d59 0x149429183b68183 0x1d0210ec553034f 0xede2ad82938e8a) (w 0x17e42a9c6cb1451 0x154a2d4c6570c9a 0x17840f045538e2e 0x17862fe874083c3)) (q (w 0xda605983690151 0x1f4a2d4c5a90f19 0xde43474645847e 0x149c425445788ae) (w 0x19842fc869504be 0x12ce27484b30cca 0xf92330c4510569 0xcb21b7c36d06de)))) (q (q (q (w 0x20b21f2c44b0872 0x13bc2ad46658616 0x5f440281808d1f 0x188407488a68e8b) (w 0x1f4e2ca837b0702 0x24d2174c33105d1 0x10e41e3433188c2 0x1b0e07e86c28873)) (q (w 0x201632b8a070c99 0xb0240cc1bd0e5d 0x6041a882a509ee 0x1114041894f071e) (w 0x16dc451870a8583 0x11fc43c837f06f2 0x180c32b889703fa 0x16fc2e285c70d96))) (q (q (w 0x287416b437f883a 0x11fc32b860503fa 0x1b2c44b8233070a 0x19343ee41fd883a) (w 0x4642cd859d03fa 0x224443e80eb1126 0x11f20fec41d06fe 0xbac31f42338b6a)) (q (w 0xca4222808686ff 0x18fe21483b6810f 0x1f761c2823f11cd 0x22e2086c0030219) (w 0x185c4fc482d8dda 0x20d602d83209067 0x11d620e876708e9 0x11fa11cc2390a41))))) (q (q (q (q (w 0x24a418a451f8a3e 0x14c2ca431591ae 0xa141f3476780b6 0x119c3c342858a76) (w 0xc8401a83088f0f 0xc3c1f143098632 0x964096828c9077 0x210e22a870a907b)) (q (w 0x232a086c0070219 0xbc444f48478a96 0x2186123835090b3 0x234a1acc3590e15) (w 0x267c1e3487186f2 0x14643dc867490ef 0x3e4043487b89d2 0x1db2043c18d000a))) (q (q (w 0xa5450780ef036a 0x12a426f8116910f 0x941a582f4822f 0x224e5108350804b) (w 0xf5c1e88529006d 0xd521e8c6670d92 0x16521aac1150232 0x7ba44cc1150232)) (q (w 0x85a0f7c2c9058e 0x8ac148489b8c5a 0x22860e9883f0457 0x12a414882a11135) (w 0xea429981f304a2 0x9ba44dc0c3075a 0x9be12882a104fa 0x1af415982691295)))) (q (q (q (w 0x14cc0f984a9042e 0x30e06183ad0752 0x2f4061826f1135 0x30c3c9853c8187) (w 0x7cc0fa84a904a2 0x1a8c31f86a48187 0x3dc4b842178d5a 0x6d425f821104e6)) (q (w 0x94425481d303ee 0x15ec29e426f8186 0x2e405e863f8522 0x12a413784d704a2) (w 0x12fc1088272817b 0x4b4189489b836a 0x2f444d81f71142 0x9bc26c84d706da))) (q (q (w 0x94425480070186 0x13f415981f6817b 0x25c4177889b04e6 0x240db84c1097e) (w 0x12a426b883f03aa 0x292a061c0bd04a2 0x142c31680c70ec2 0x12a44b789870a8a)) (q (w 0xbd2137c0c304a2 0x13f43af84bf036e 0x1e4c29e83b10652 0x9bc05e82510952) (w 0x6d44b8889a84df 0x9bc3afc2510952 0x228432c84d884df 0x12a413781d30a1a)))))))) (q (q (q (q (q (q (q (w 0x22061c0c304a2 0x9be00481b70fda 0x2f425484d703aa 0x6dc004450d8186) (w 0x226c1e084c08cb3 0x15ec316853d036a 0x75426c80490522 0x2f412884a904de)) (q (w 0x9ba061c50d0186 0x2852137c4a9017a 0xacc27e43c1861e 0x2d41778273097e) (w 0x2d625480090052 0x7dc05a86590981 0x94426c81d30ebe 0x30c1e0826f017a))) (q (q (w 0x157c27e40b58952 0x9cc19683ab0a7a 0x130425f897105de 0x9443af8009036e) (w 0x12a41e0826f017a 0x2d606180b50616 0x1df205ec4f70c59 0xbbc3cc40c38756)) (q (w 0x261a137c1b7065a 0x30c1378009075a 0xc2c18782510952 0x187430287488187) (w 0x9be2028389063e 0x41401644fd8d3e 0xbe427e869c8a1b 0x18b40da89ce89fb)))) (q (q (q (w 0x94409680f30522 0x1a943d686b08abf 0xb140b4894f0d3e 0x29c117457b8652) (w 0xd342bd81730146 0x9cc26187bb0562 0x6dc17781050a1a 0x13f4041855f0012)) (q (w 0xbe426f82510952 0xc3c05a84d509a6 0x85c35b40a38652 0x6dc17784c309ce) (w 0x12a4148812d0012 0x2d426a84df04a2 0x29e06180a3061e 0xbbc26140bd817a))) (q (q (w 0x139434f40c3836e 0x32c13582150462 0x20f43168167060a 0x18b40da84c3004a) (w 0x241d6853d0552 0x94425480bd0186 0xc3c05a84d509be 0x28e05380a30652)) (q (w 0x1a7c35280db0345 0xeac2a5853c814f 0xc2c12884a9065a 0x20f400440a38146) (w 0x28c1678295017b 0x28e05a84d5061e 0xb3c14a842d0cc5 0x9441e140c384a2))))) (q (q (q (q (w 0x1a2c01482a6842f 0x2e400481b7020a 0xcac46c853d042e 0xa2441c828d0626) (w 0x2d426a82510952 0x205435240298146 0x85e26f86af0d3e 0x30c00dc01b0d3d)) (q (w 0xa405a84d504d7 0x65c10b40298146 0x13540618029042f 0x18b2014c0a3016a) (w 0x9ac14440a383e2 0x9a412880b509aa 0x94405182698512 0x9a2051c0b509aa))) (q (q (w 0x9a605a84d504a2 0x9ae34f83370d49 0xb6c135823f0d49 0x7dc0da82110986) (w 0x28c13482c50542 0x30c17c84df0952 0x85a051c0b509aa 0x9a605a84d50186)) (q (w 0x28c134801b0f51 0x28e05a84d50186 0x1c34200834d0659 0x112c0b340c390b2) (w 0x102c134c2eb0796 0x4b42cf88130fee 0x232429e80c30012 0x28c187830b074a)))) (q (q (q (w 0xa612884a90052 0x28e20583a504d1 0x102c051846d0659 0x4b42cf881307ce) (w 0x9441d2853d0052 0xd3449340a38952 0x6dc38682730aba 0x15e426e40c390b2)) (q (w 0x9a609781d507ce 0x28a061c10b0185 0x9a4061800901ee 0x94425483a50a7a) (w 0xae413940a38052 0x74c11540c3836a 0xa412881f70b4e 0x9cc15b81668457))) (q (q (w 0x204c205822b036a 0x1fe407b82510b3e 0x1c4c35242698952 0x48c135c69f0d5e) (w 0x2d426f80a304d2 0xa441585a684d3 0xa9e10b82728543 0x9aa154c4490ad5)) (q (w 0x28e05180b509be 0x28a135c1b512c1 0x7543168291024e 0x12a4175826b04a2) (w 0x2416780a284d7 0xcb2051c26904d6 0x75426e85090db6 0x12a412880a30052)))))) (q (q (q (q (q (w 0xbbe093885684d7 0x9cc27a82b30541 0x42c0db870d1012 0x12a4051826b0012) (w 0xfda051c26904a2 0x9a61d6882f1326 0xb3c14a82ef0011 0xadc115426b84a2)) (q (w 0x221c134422b8562 0x9a60518029025a 0xa8616c866f05a5 0x41400442b18ece) (w 0x221c135410581e6 0x1ab2135c2cf0c4e 0x8ac15342b3814e 0x28c12882690566))) (q (q (w 0x9a605a84df04d6 0x240ea862d0521 0x6de12881b7036a 0x6dc139822b014d) (w 0x28c356825104d2 0x6de05a84df04d6 0x1374053850b0f75 0x12a43b682730502)) (q (w 0x28c356802904a2 0x6dc05a84df04d6 0xa40cb81e08053 0x18411f81b70226) (w 0x137c352826b0d3e 0x204409d4029816a 0x1a94030823f0226 0x9442e540a38196)))) (q (q (q (w 0xa406580a3027e 0x1a94135869f00c2 0x15aa014c0b509be 0x158a051c567091e) (w 0x28d42b383470c6e 0x13cc2a2857f0aea 0x17d431b82a8814f 0x29c26e830f0762)) (q (w 0x261c148862d022e 0x15140ea80290952 0xaa41f840b589e6 0xd1c3a540a38146) (w 0x18dc2fa84c307e2 0xb3431681170146 0x13cc2a280290952 0x134c3e883f0822f))) (q (q (w 0x13cc25484bf0bea 0x6de2a280a28277 0x6dc31b820b0ddd 0x12a418781170276) (w 0xf9a08bc4f30052 0x15142b380a30ae6 0x130c2f9809a8147 0x28c31b82050bea)) (q (w 0xa640a6814f009a 0x264428580a7051e 0x95c08b895109ba 0xa425480b50a76) (w 0x28e19684f303aa 0x4bc1f9894307e9 0xcb427980a3024e 0x1b3c10b84c28147))))) (q (q (q (q (w 0x1364093812f07e6 0x132053c1d50952 0xd441c780730136 0xa641474073887a) (w 0xfd41d283e70afe 0x75426e850b00e6 0xa425484c31292 0x1e24354407392a2)) (q (w 0xa3c125809b858a 0x45e0ea814d10ae 0x103c35287dd0d61 0xfbc0ea84dd09fe) (w 0x14d404d85848277 0x7862c681b78496 0x1a8c357840d0d61 0x78414882c50d6e))) (q (q (w 0x5a41af80a502fe 0xd441238065009a 0x1cc1f583ef0276 0x18dc4a481b903e6) (w 0xa436784c3032e 0x7542548951065a 0x1ce00480a3014e 0x2962d280e509b5)) (q (w 0x17f40b986cb0e85 0xb1431682d10112 0xa4414c814d0292 0x4ee1258527051a) (w 0x5c07080d50fa5 0x19e4130825f125a 0x17f430087170d96 0x294351813b05b2)))) (q (q (q (w 0x13fc196802f047e 0x12a44a886a509ba 0xa40ea86a90d6e 0x28c05380730d5a) (w 0x49c14c40738012 0x18b412b82910512 0x142c03984f703ee 0xa4254895109ba)) (q (w 0x1ce004832d03aa 0x7da052c6cf0979 0x1c6c0d680a78d7e 0xd420f0c4df123e) (w 0x1b74044817f092a 0xf2c0b484f7021a 0xa3c39782570c5a 0x10f40f082991072))) (q (q (w 0xa425483f30d9e 0x754196830f0092 0xc3c1fa800900e6 0x161a10bc00900e6) (w 0x26e2c6835f0136 0xb4c2fe85530d6d 0x1a9c3a386a08457 0x149c162822b0d56)) (q (w 0x103c1af809b0b0e 0x2a42c6824706a2 0x218204dc3ef022e 0x134c04d844b1002) (w 0x6e410184f7097a 0xa425481971292 0x10c18780a3065a 0x2403980470092))))))) (q (q (q (q (q (q (w 0x26e10b83ef0d9e 0x134c316856113f5 0x26c26184c109ee 0x75425486cf07de) (w 0x1cc02480a3065a 0x127a04dc2170012 0x1441a38197022e 0x15d427b84bd097e)) (q (w 0xa4147862d0afe 0x135c18783f10092 0x1a8a028c4a903aa 0x1ab435486b70b4a) (w 0xac1a386370302 0x7dc27b84bd097e 0xa4254824b04ae 0x10d404481728057))) (q (q (w 0x1adc35789b70d46 0xa4431686ad0d52 0x1440a681490056 0xcb40ea80290e36) (w 0x26c1f880490146 0x240398217061e 0x17c160869c8057 0x1f4c18c831f05b6)) (q (w 0x9840ce80cb01aa 0x1c5c365875104be 0x14635b85fd0bfe 0x15842c484870b05) (w 0x63409d80508153 0x8fc4db82d10d46 0x1ab435286b70d5e 0xa41f886a90266)))) (q (q (q (w 0xac26980a9058a 0x754017809b07e2 0xc3c17c80a3065a 0x2403982170092) (w 0xaec0d684088057 0x85c015809b89be 0xae00480730092 0x1adc35789b70d45)) (q (w 0x1ce354818d0d5a 0x1cc0a9817f0221 0xc3c25484bd068e 0x18dc00480490086) (w 0x1c040b480291292 0x24024809b0c6e 0x191435840738052 0x6dc14882c50d4a))) (q (q (w 0x1634004804906be 0xc3c0ea84d709fe 0x12404d8029032e 0x13dc25480a500e6) (w 0x24196802b03e6 0x196c1a3856a80e7 0x12a431b80730a8a 0x13dc024809b0052)) (q (w 0x13dc25f8009065a 0x1c6c05384a9065a 0x1ce004804903aa 0xd3c1a580270221) (w 0x120c0a980ab0106 0x1d4237848b0912 0x14ec12b81f7045e 0x158414885890b06))))) (q (q (q (q (w 0xcb401484a90c5a 0x11c021830f0056 0x240ea80490136 0x1aba013c07309a6) (w 0x11ba051c6ad0066 0x160c2c4830f0b16 0x2402481d50ac2 0x2032052c07309a6)) (q (w 0x1ab4352869d00a2 0xd2c35481110156 0x120c0a9889305d6 0x2942c6848b0912) (w 0xa442c485830496 0xbc01484a90ac2 0x11c02182f90056 0x754024809b0266))) (q (q (w 0x9c27b807309a6 0x852028c009065a 0x4440c5817700ea 0x124021815902ae) (w 0x116423a40758012 0x1abc24c86b1070a 0x15c42be86ad0d6e 0x9dc4c3853d0a7e)) (q (w 0xd1c1a583b100ea 0x12a425c82eb067e 0x12404d830f0052 0x1a7203ac4f70012) (w 0xddc1c7831f00be 0x1ac2052c44506a2 0x1d4437a80a514b2 0x1a8c2ff86030112)))) (q (q (q (w 0x1abc11f89b705a2 0x1aa435686a50d6e 0x32c42885528113 0x8fc16887070bfa) (w 0x65c35486a50d6e 0x12a405a80890986 0x26c18782f90052 0x22627b80090092)) (q (w 0x10f41a080ad0325 0x224a052c3c501fa 0x62c0c68179048e 0x55c4a480a50222) (w 0x9dc26187e902b2 0xb1403a80890a76 0x1cc01384f700a2 0xcb401484a90136))) (q (q (w 0x11c02480430056 0xa414c40278012 0x92c060878a808f 0x20e414782c50d52) (w 0x2402481d5008e 0x432023c0270052 0x14ec15583c50896 0x14414c866280a3)) (q (w 0xcb401480470d9e 0x9e01380090056 0xa8a015c6cf03c1 0x12a40f0863f0692) (w 0xac1d889a709be 0x7541878049004e 0x2422013c009065a 0x87a015c1d5061a)))))) (q (q (q (q (q (w 0x104c4ce404784ae 0x1464cd847908fa 0x14fc29189170b11 0x1d6251884c80e7) (w 0x10c4044c43d0659 0x29610087808137 0x1772053c4630175 0xbec22b40a98316)) (q (w 0x2ac110809c816b 0x139c49840ab8166 0xb6c1da855b0aa6 0x26e43a240bb8d96) (w 0x22c3a240c1923a 0x43631689768117 0x4462a083fb0aad 0x45e003812d0f8d))) (q (q (w 0x4ee233858b0939 0x246a0bcc46707bd 0x224431041b781ea 0x8063b8890a83c3) (w 0xc7210ac5b50f19 0x263210bc31f05d2 0x222a10fc39b0dd6 0x14ac3e6422b9066)) (q (w 0x67c37082630c6a 0x10ec38e422f81c2 0x3fc0778662848f 0xe7c3ad426984a2) (w 0x9ae1df83b9073a 0x2172139c2510519 0x9de1f68125075a 0xe14140c7fd08fd)))) (q (q (q (w 0x259c19d869a8547 0x132a153c2e1077e 0x2872154c4ed0e4a 0x70426642b39122) (w 0xbb41e641c18a06 0xaee441861c856f 0x27aa160c4251015 0x11944af42d1883a)) (q (w 0x1b2c3b542e98616 0x1e4c3bb42ef8cba 0x464526430583ee 0x18843b3813f027a) (w 0x2234438887d064a 0x3e406f430b90f2 0xc3608d83d681bf 0x22f211cc4ef0471))) (q (q (w 0xcac423431d85f2 0xcfe2a58584866f 0x290a1a3c4590465 0x1f40564349852a) (w 0xd3623688808697 0x20ea1a7c83b0011 0x1534354435f8252 0xe7e128879a873b)) (q (w 0x1bc43bf85250ed1 0xec620e847f0c9a 0x3d608380f50011 0x1cea1dfc46b1269) (w 0x92c42b43c38852 0x12fc108817a879b 0x5d416c417b8d82 0x2ee05d87be82eb))))) (q (q (q (q (w 0xcfa108c5270aa9 0x17fc3a043d788c6 0x8763d2821c87e3 0x1cda1c7c38f0941) (w 0x9821f9c52d0a4a 0xfcc46d42118422 0x68a1fac4e901c2 0x87439443f781c2)) (q (w 0x68a10ec4e90852 0xb3442941a381b2 0xd3e418834e8803 0x221a3c11b068d) (w 0x56c474812300d6 0x14a4123415b82aa 0x13a4177424784c6 0xb840cf824684c7))) (q (q (w 0x54c06f82ae848f 0x1026274889c85df 0xade19683e5056d 0x13a421481a71089) (w 0x102e402847e834f 0x22206c4e90fcd 0x142448241298252 0x10ee221832c885b)) (q (w 0x233a221c129119d 0x10e2221c443024a 0x12bc1314439874e 0x112636584e90f72) (w 0x112e078835f0011 0x1d9a1c7c18f071d 0x182222bc13d019e 0x25ec0a3446f8b56)))) (q (q (q (w 0x1c920a3c38f093a 0xcce28d85210666 0x1ada0dbc441036d 0xf121c7c0331042) (w 0x239413544758d9e 0xbf41b044798a52 0x120e34586a886c3 0x1fc21e8c2ff07a1)) (q (w 0x3ec354448b8ece 0xcac235831481f7 0x94612886a8862b 0x1e3a12ac2550d51) (w 0x1e9a24ac5410826 0x5c224cc6350d32 0x127621484990b9e 0x1aa20d4c1a90d51))) (q (q (w 0x9c4354426d84da 0x12be35e86a884e3 0x1aa2081c1030d51 0x3cc354427584ea) (w 0x3be07786a881e7 0x1aa207bc0f70d51 0x42c35440ff81fe 0x6be0d786a88217)) (q (w 0xafa14ac2950d51 0x6c435442bf84b6 0x6d60da86a88363 0x6e214cc25b0531) (w 0xae435441b984b6 0x12e63d486a88573 0x1aa225ec7bb0d51 0x1d8435444cb8f96)))))))))) (q (q (q (q (w 0x134e43486a8899b 0x1aa226ac8650d51 0x4243544225844a 0x136e3d786a88213) (w 0x258a272c8f90d51 0x1db435444fd84b6 0x146e46486a88a1b 0x1aa229ec9bb0d51)) (q (w 0x96c4df42cf859e 0x157642d86a88a9b 0x1aa21d7c3af0d51 0x2704354455f9432) (w 0x15ae4a686a88ac7 0x84a066c0cd0d51 0x96c267421384b6 0x15d612d86ec899f))) (q (q (w 0x1d122bcc9df0d51 0x96c416457b84b6 0x167e52186a88afb 0x1aa2045c25b0115) (w 0x41435440c38186 0x169634386a8820b 0x302014c0290d51 0x9cc35440c184b6)) (q (w 0x9a613486a884b7 0x1aa2139c39f0d51 0x1ccc4c043498692 0xfb418a42e785ce) (w 0x77c4e3831e862b 0x71607c81c4873f 0xcde0b48407066d 0x59a203c6290e81)))) (q (q (w 0xe9423a41678806 0x247437d440387d2 0x221e4c02d0792 0xc1c43680b907be) (w 0xfa43ec8467074a 0xff41a0832c8173 0xe439c85588683 0xff614a84ae87bf)) (q (w 0x84638b86cb0421 0x44c09a85990ecd 0x287451c86af0fb2 0xb642df83f30476) (w 0x36410885fd05a6 0x156c21286b10bde 0x1ab436f85f90d32 0x1f9c5270dfa)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799404313821626372),(6,92914571714612),(12,1477219162093846533),(13,69823915655410327894655128),(18,14228693133),(19,69823915673428575634210948),(20,15504023604),(21,127008761307271),(25,16979255381),(27,108209708004949294739423255),(28,1603340847884836932),(29,129659876868988179732037639),(32,7969961814927749488775),(34,13825794191),(35,105015374389413),(37,896320791397974151),(40,106390084249006639556182060),(44,1261037035473543173),(57,13208868660355175080006),(58,1071983716048068679),(61,22971730602180277816107012),(66,544759510126030430011116372101),(67,1013422626637553797),(68,1013431426824708302),(69,5111711973283449530799767854121013),(77,123709890928846),(81,16980295892),(82,1207024624592855044),(83,139103322202328),(84,8117414155484079988869),(85,62871743399174749788635270),(90,53332153065494),(91,15827698255900113534995),(92,139103322169557),(93,1032512118910716584053638078485),(94,968375086095581316),(95,510084495341827310257418862726),(96,76171071383292465822990389),(97,9335083923479846879284),(98,139103322169534),(99,117661972979867),(102,125904350249012),(104,53332488470545),(109,85772108210197),(111,65287897924442826694860933),(116,2535531480880623379406947543465988),(117,1261054627659587589),(119,84122639949876),(121,86321663205428),(122,117108525670534),(123,117107988783156),(125,86321931657268),(127,84122639835188),(129,117108257234996),(130,86321663098932),(132,7859141735599918260276),(133,117107988668468),(134,102816686637222),(135,79171347513406),(136,208915598663771),(139,8486502191235264528531),(143,27448000561),(148,968358042658816132),(152,963853893275656326),(157,9335065932173967810720),(163,77379554481080112495435921),(173,7969822190145161560209),(176,139103321694260),(177,9224371956933029240979),(179,121508518396059),(185,66498963579883003948712076),(186,60480387940400),(188,1013428677844287623),(189,574473397570296917097165570196),(208,11363649242107593523206),(209,29139809837081),(211,4612140928724499865629),(212,95119098552372),(215,92919806599220),(216,125905424130100),(218,125905692565556),(219,1013428677709635731),(220,774711505958502453),(221,124807321944214),(224,1612345298024521769),(225,3657725123997295481038840810582460816089563144),(226,59243416400322270162124933),(228,139104060407996),(237,886464203846024866999950450725),(238,139104194666718),(240,84628128169806164329308185),(241,1153060608331653277),(247,26105864236),(253,1441321209106374676),(254,563003285439848473),(255,12416524340),(256,9335178530960543432861),(259,3689632565710375133188),(264,1878069771338424340),(265,9335092916379678318617),(266,436899744141484054),(267,99143871148965503038455812),(268,1288081173763186710),(269,13135667103081949831245),(270,563005484463005721),(271,3800421139085556629524),(274,101166815035444),(277,3984951630218240794649),(278,16040902799),(279,454910295165706265),(281,3579091732647842619414),(284,1657393387718156329),(286,162730472669201),(291,454910295165706260),(292,1837521980522930254),(296,1466420),(297,1261054628464893974),(298,12013690932),(301,101166211055668),(305,229256563826724),(308,896317491185360948),(309,12544200348022692020230),(310,846777896962129972),(311,79169535025169),(312,828760198978109492),(313,117108995465268),(314,846777896022474804),(315,123709487784083),(320,53332488618025),(322,999917328065257639),(329,3121193),(330,12416393268),(332,101716101103669),(336,3244352),(337,6510313513),(339,841832173669268237316366843908),(340,7261412156064148412021917264330796),(341,972894631259168916),(342,124258908332187),(343,689131017068421252),(344,175923538313225),(345,10330559521883244797977),(346,122060220833945),(347,65894427121817113412665477),(348,139100905906228),(349,2695216),(351,851282595698409525),(352,563003285104361501),(359,125904350126132),(360,12544348973408069525572),(366,1711554783766814797),(371,102770058316503180099354629),(372,1040455223410811033),(375,534838459797035636284502196369),(379,633901773896604304574244364498),(385,1612345298024448007),(386,124258908225708),(387,1139534415213011077),(388,99143944944950097314693188),(389,1585421006972559385),(390,1540282755446259737),(394,1035951624051941529),(398,999917324843769927),(402,224306412503116),(408,1013430327178879126),(409,911156513711617640744901541932),(411,1153047960927559826),(415,140752388317374),(416,122610379268302),(417,1044961022799651021),(418,67707446749699107198189704),(419,436896997979791385),(420,84122707066932),(421,62870636581019528467644549),(422,14967038156),(423,8523368657784918917252),(426,283750967458062340),(427,180326282944580),(428,27203819656174557982982159),(430,1387137825308483604),(431,8523368657784918974599),(432,124825649622829122424791054),(433,68010194893611054185111712),(436,7637744768020833730696),(439,1076479072627450006),(446,4612176960270029504558),(447,8449622214436684669076),(449,1657385142790660173),(453,96725430024618897746141209),(455,1531271707766267924),(458,13134545706772720951337),(459,693263953121495995176022327302),(462,1130504672009945140),(463,6653363282440614524867427883622408),(471,139098758258740),(472,4612122914325856165917),(475,68726725247017),(477,233653603672112),(479,120411020517526),(480,1044962122311327879),(481,1391681012522197021),(484,5111734261948067105961683677413509),(486,1040432679059775539),(488,15238334719805694337064),(491,140752589643966),(494,14966907031),(495,309517654618958857042269863956),(498,121510330744989),(504,3440681),(505,4612240020558739382297),(506,563005484463202329),(507,46732801286169),(510,104463873523764),(511,3468379728163712974868),(512,127005942497455),(513,69219305198682468769243342),(514,9663881225),(515,563000534513295380),(516,1878069770868981828),(517,3579082728199984422941),(518,229256563826773),(523,1711436586065551445),(531,8302025743299115630788),(534,1153048513301045438),(538,123709890871453),(539,139103053717710),(540,986407079945412756),(541,1139534415615705294),(545,8523395679932774555780),(548,15385557452101199568997),(549,571993588077164210853556428932),(551,9445872513899338244253),(553,1076464776895651990),(555,14647975831559783759893),(567,30226466282644251840389124),(571,188022595969049),(572,886467830623443177392323067910),(577,846777896961876020),(581,14647975831559783727109),(586,68725987065947),(587,202317388062737),(588,1945623764675502100),(590,562996684611813388),(595,562997787881807897),(600,3023157),(601,563006585048571940),(602,1603338098971279396),(603,4095641104608263659564),(604,103366442385460),(605,563017580701925422),(606,103915527053364),(613,828760199582089268),(614,139100905914420),(615,1139537709519003701),(616,33249260460539738727956502),(617,1153060605512843316),(618,101166613708852),(621,1031425481348718644),(626,8449437545957482864692),(632,37480722248671019093557292),(638,138551150108725),(646,101166076821556),(649,495449291633590320),(650,1711436586065715249),(651,812186593374775202268337193009),(653,117107988676660),(654,7248412720),(655,3579082725447514112020),(663,1544801748974714930),(670,96217536315444),(675,1603340847884836949),(676,38484584857617),(678,103915594154037),(681,1878069770264682532),(686,9335183005970116821044),(687,91269733990452),(688,138001461330070),(689,125906699231284),(690,360326454774513672),(693,6789185535630768283700),(694,1153060608264356014),(698,5756068781163868618805),(700,7859159753297231028276),(701,623988277066311086771828523061),(702,4624924244112600370573806167687221),(711,213856219611140),(712,123709689569425),(713,216055242866692),(714,218254266122244),(715,563000536660877332),(717,222652312633348),(718,224851335888900),(719,101165137297460),(720,1878069770264682516),(721,153934379556884),(722,8449568153646620778548),(724,563003285909708836),(728,3318029),(729,3481873),(731,222657145061452),(732,436875554885640197),(733,463924094242054166),(736,3449113),(738,3514649),(739,3547417),(740,3416349),(742,3514653),(743,3547421),(744,3383583),(746,3252517),(749,10884840027328895664134),(751,3449129),(752,3407913),(753,140754468700333),(754,279249567927705620),(755,126035018141776923609833493),(756,217707194990636),(757,222105241501740),(758,131406673617100),(760,238718269719232532),(764,3547445),(770,3547457),(771,3252549),(773,3252551),(774,3318085),(776,131407076245671),(777,6510329897),(779,3023177),(780,3481929),(781,3514697),(783,93089243672388033121927172),(784,217709342736460),(785,93089243672388034531328006),(786,68726255165481),(787,10268893316),(790,1564844),(791,1711436586065502237),(792,96725429218417389842104326),(793,563000536660877337),(797,3449175),(804,562996686222655517),(809,940927525705320017646215143444),(810,3800421121490753363990),(814,3416421),(815,2621485),(816,118211795427423),(818,8523409190731657134287),(819,3383655),(821,3481959),(822,1531277205727518788),(823,26575626289),(828,3481969),(829,101167016542358),(832,202318528946193),(833,222657480679500),(834,31133049971396580383162388),(836,29140413972516),(839,208915598639149),(840,68726255525936),(860,1540287703718486098),(861,69823804943402543954854023),(865,1013427027301343385),(866,4058770140507771895876),(867,1040450275608510671),(868,3383639),(869,3416445),(870,563009333559525456),(871,1031444175731146949),(872,1040435979876483207),(873,51682885181447),(874,22541666271240),(875,10773348923201055662093),(876,116011228922022),(879,1387137825643929625),(881,3800484193329906098198),(882,22884630576),(883,196266382622740),(884,4058747620860099223574),(888,3416405),(889,37480131907821365579317276),(890,3514721),(891,626473226154803001119393161364),(892,436900846270660656),(895,99143871148965503710101574),(897,1842001386330562566),(898,12101528030948404568089),(900,911230263721344474257608540208),(901,3320765255823988736044),(903,6510272553),(904,53332622835774),(905,5838807065),(906,1013428677844189334),(907,3416373),(908,10201260073),(909,127558852845743),(911,238050106089480),(912,8486430124843791220886),(913,3579060210201847570461),(914,4095641104608263618604),(915,131407076188334),(916,12544240884268098887705),(917,3579082728199984545812),(918,3514709),(919,116010826121366),(920,56631359102998),(922,139103322153148),(926,4612235508163019046932),(927,68726255525980),(928,2621481),(932,2621457),(934,176480005865564),(935,12545173129390964776980),(936,3449161),(937,544758604907121483520294461448),(938,436900846270726152),(939,1126026365982359730),(940,231452566929416),(941,3320796782121629925382),(942,31131979875570177766735876),(945,959382182504931349),(946,235851754487888),(947,218254735982601),(951,188574633771116),(952,139100905914525),(953,7674552683927042113669),(954,12013584516),(956,3121495),(957,180326148710470),(961,68726255525917),(962,139104194666711),(963,1139537164663185614),(965,34088417640468),(966,23623114844),(968,21475344425),(969,16845750444),(970,68727664902206),(971,68727664902192),(974,180326417072136),(975,1035946126090641542),(976,193520556818449),(977,1531279404817883218),(978,3121493),(981,436887649513578516),(984,8389402701),(985,1787975784867209222),(986,180326417088580),(987,436895897662758932),(988,1878069771338817604),(990,8389361709),(991,1878069770264944708),(992,12819341489),(993,59380138213393),(994,454916894853079110),(996,3984951637365066612804),(999,8449599696438547423365),(1002,130856917909694),(1003,3394583752915957219336),(1004,123709488275606),(1005,3481897),(1007,175938639610078),(1008,567044850418962585529831628948),(1009,26389956968468),(1010,279249566853939220),(1012,1031448572636569773),(1013,1540298698364862486),(1015,26391030734870),(1017,62870636653085369849487502),(1018,1878069769794920477),(1020,137454121820307),(1021,3506217),(1023,1927609366165757972),(1024,554659403773521579766935830664),(1025,563017030140936221),(1026,1589824000480419869),(1027,21475344401),(1030,21475172369),(1031,216195324652494868),(1035,972895731307806868),(1036,116010825990183),(1037,4612235505416387600413),(1038,1333091880732508185),(1039,15237506057473788264470),(1041,12544348967910376710169),(1042,12544348966810663755796),(1043,1044962122512515238),(1044,117657945956485),(1047,118761685827731),(1048,14429642884),(1050,1477224662806241285),(1051,2941269),(1052,109413756452999),(1053,8523368657784918950023),(1054,118209849376915),(1056,180876911181872),(1057,29319956358351318570876972),(1060,1279072877815242772),(1061,208915598884965),(1063,7969822190145161576581),(1066,1013431976379195542),(1068,8449599695888791535749),(1070,1013428677844287638),(1071,137453853196399),(1073,26389956952072),(1075,1612345298226176038),(1077,954848893111279751),(1079,12544348966810663952413),(1080,23623114831),(1081,1878047778421514260),(1082,1139540462862303411),(1083,8117526774611486359576),(1084,193520556793941),(1085,563010433339490372),(1086,153937332346899),(1087,130307430523052),(1090,563005484462972945),(1092,125350835462169),(1094,193520556744781),(1095,153933305675783),(1096,1788082989398564889),(1098,990910679573217301),(1099,208915598639163),(1100,218254736023556),(1103,990910129817288852),(1108,130857119236286),(1109,999917878962176132),(1110,3547198),(1111,999917329072046230),(1112,34086538362900),(1113,139103053660317),(1114,360325355262885896),(1117,563000536661000254),(1120,1657393389127729200),(1121,999917328870326343),(1122,3579091732646768836616),(1128,1585447395251576900),(1130,563005485268787285),(1134,999917878962176153),(1138,196819494387791),(1141,9335178527112722612397),(1142,193520556761168),(1143,972895731307823254),(1144,1612380482732597335),(1145,1540287703718486038),(1146,202322018680940),(1149,972895731307823239),(1150,990910679573217413),(1155,1387155418031472669),(1160,972895731106570390),(1162,972894631594926228),(1164,1139528917520195737),(1168,1013430877135978650),(1169,9445872495206566863053),(1170,24696963089),(1173,2695489),(1174,202317522141225),(1177,193520556802135),(1182,126457663250599),(1183,1139534415213011140),(1184,139104060448988),(1185,139104060448981),(1195,140754468847788),(1205,123709488152729),(1209,8560329705974331129990),(1213,9445746396616225054880),(1214,1139534415213011092),(1215,140752388079739),(1218,1540287703248216083),(1219,139103389237426),(1222,1540287703248683030),(1223,1157556511042060466),(1224,8523413684433733386406),(1227,1022438075987951764),(1228,153937466564616),(1231,119311306506264),(1232,86321931657350),(1236,27203967239144242988359686),(1237,30224768984008543076139012),(1242,122060287959187),(1243,562997787881807901),(1246,29017651170518961356374044),(1250,137454927200428),(1253,968375086901149849),(1254,7969822190145161552008),(1256,65289853400915678338285701),(1257,1477237308465479748),(1264,563005484933226578),(1265,1860043276791988246),(1266,1328599824433487878),(1267,563005484597682196),(1268,13209409048328652177495),(1270,1878047778421514265),(1271,222660164468740),(1273,1878056575655387161),(1274,1477224662806372377),(1275,3579073718800229974060),(1278,208915598770235),(1279,21475344429),(1280,11363433065476853497862),(1281,1612356293946564646),(1282,65289853400911829846261893),(1286,202317387923473),(1288,1657368648639635497),(1289,76170886956420412948971652),(1293,1783494178157273166),(1294,26575626284),(1295,26577731628),(1297,84122774159492),(1298,1139537714419056815),(1301,188022327492615),(1302,9445872513899338105005),(1303,140752388079727),(1304,1153060609606779071),(1306,140754468716764),(1307,139103322226908),(1308,153937466564628),(1314,24698019857),(1322,139103322226845),(1325,15101321420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2748063,get4 s2748063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2748063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3a23ac0330d6d 0xfa449f89110662 0x4ac1a444af874a 0x1c5c378874e8693) (w 0xca41c880aa8a4f 0x3e403e81730656 0x160c580050006 0x67429581c10c3d)) (q (w 0x2ae13382610332 0x194a09ac1830269 0xe9c19641838196 0x12e024804a8383) (w 0x222acc4f10a41 0xa435a459981ee 0x5b400982668b4f 0x28c2009c5c90e2e))) (q (q (w 0x16722d5c5450aee 0x24ac18f45b5806a 0x162c2338a348b93 0x17761bd85188b97) (w 0x1f522f9c3ed11b9 0x26dc23a45f5858a 0x89e11383748c13 0xf9a135c02f04d5)) (q (w 0x18a1bac3ad025a 0x18842d683570f42 0x18e06a87b30b26 0xa9e37888d1054d) (w 0x19b415380e100c5 0xc6401a84eb0de2 0x39c1734035870a 0x39e27483de80c7)))) (q (q (q (w 0x14b429283c3120d 0xa9e3ff872d077a 0x1aba173c4330875 0x15342b4435791e6) (w 0x15a21dec5450ada 0x1a921e1c56710fe 0x150420b43df8ac6 0x1444388842882f)) (q (w 0x2ac3ae830280a3 0x14ac126824f033a 0x16d2055c26104ce 0x3e1908319001e) (w 0x4fc26483bb0b85 0x8fc03087ab101e 0xc661ae80aa8607 0xa9a190c3891419))) (q (q (w 0x7b435242a781ca 0x6c60d886a483db 0x3be077825504e1 0x4a21ddc12b0a79) (w 0xb4423a4125824a 0x1a603486a48253 0x13520f4c1e90d49 0x1252168c12b052a)) (q (w 0x10dc1e541118222 0x4cc10944338196 0x10ee41184748427 0x37a1a0c3650681) (w 0x41c15b40df8316 0x71603581c4856f 0x45a1b2c81b08e9 0xa541344117875a))))) (q (q (q (q (w 0x51e0c7814684d3 0xbba009c0e30025 0x13b428b418f8316 0x151c2a885e685df) (w 0x1a9400684a50dc6 0x18f4335861903b6 0x18e432e84b5043e 0xb8423a839b131a)) (q (w 0x76e12286a4801b 0x1a920d5c1ab0d49 0x137c35241a98352 0x90e12186a4843f) (w 0x1a92038c0710d49 0x1b4352406f80de 0x19e03386a480db 0x1a920d7c1af0d49))) (q (q (w 0x7fc3524245852e 0x71e0e386a483ff 0x1a920e7c1cf0d49 0x6b435241cd839a) (w 0x6ce0d986a4835b 0x1a920e5c1cb0d49 0x7ac35241e583ca 0x79e0f386a483d7)) (q (w 0x6e20ebc1d903ad 0x76427141b983b2 0x7660ec8298852f 0x136214cc1150ecd) (w 0x1d8c1334495839a 0x1d8c10844c98aa6 0x65c26184e70ab6 0x15e2264c6cb0992)))) (q (q (q (w 0x2f226cc251052a 0x272a05ec24500de 0x176c01b44df848a 0x1a8c06d8848806f) (w 0x11f410c835889c7 0x6260c488790fca 0x11f40c482c913ed 0x195c43c85bd0ba2)) (q (w 0xf2a0c4c1390b8e 0x8661d282ed020e 0xbb619388b30d5a 0x70a1acc3a5084d) (w 0xbfc31d85df130a 0x70e3a8870500c2 0x1c621e5c6830bd5 0xbac1ac86af07de))) (q (q (w 0x139c1904427887a 0x8d414f839689d7 0xb64169811d0476 0x1a8c4c2813902da) (w 0x1b242e285cd0bfa 0x17bc2fb87170106 0x1a7c2a482670d3a 0x1a7203bc07705fe)) (q (w 0x1a8c041811d84de 0x65c0d8807701b2 0x4e203bc2ff0d3e 0x199c2e08985006e) (w 0xbfc2fd85ff0d92 0x44c0ff828a806f 0x1fac28a416d8a72 0x16f436586c9103e)))))) (q (q (q (q (q (w 0xb140b681390b7e 0xbc01b82d905a6 0x128c17f80f70012 0x46c32a40378196) (w 0x1a7404186a3006e 0x265c06580210a92 0xfbc34f80770986 0x109c35786b505fe)) (q (w 0x1adc21e82eb06b2 0x101408d85648043 0x8201bc3770b22 0xbfc01b83511282) (w 0x1abc1f7869f0d6a 0xca421e82eb06b2 0xb0c36f83de8043 0xc3201bc29b053a))) (q (q (w 0x8ec11a80370796 0x17e436482d905a6 0xbfc34c868d0c0a 0x27f435b40378d46) (w 0x146430b86fe80ef 0x17ac392837b0c1a 0x8ec11a80770e16 0x177203bc4ad05b2)) (q (w 0x35c10b416d8a02 0x18843038767027e 0x170433c898502da 0x17fc30086c90ea2) (w 0xbfc25680770bf6 0xdc2ad84190d46 0x155201bc6b70d46 0x1b2423b40778a82)))) (q (q (q (w 0xfbc34f80770d1a 0x85a03bc3590d5e 0x181c3b3813f0032 0x19e44c2816d0c42) (w 0x1a542e386c90ea2 0xbfc34c868d0d26 0x183c1bd86fe8033 0x14c3b3859d0c42)) (q (w 0x26f42ad40d780b6 0x35c18f837b042f 0x35e0b583b308e2 0xecc238816d042d) (w 0x261406b421782d6 0x19cc33b86c90ea2 0xdc03b8019042e 0xfbc34f84ad0766))) (q (q (w 0x1adc1ac86af05fe 0x8427384f309ee 0xbac21386b5065e 0x72c1444019887a) (w 0xc4c00380268043 0x12a41948327092a 0x87c26081b3043e 0x6421e83590952)) (q (w 0x206440e400785d6 0x44c38b85df0992 0x1d0436a85fd0bfe 0x12a40ec82130d6e) (w 0xa411f869f00c2 0xbac1ac86af000e 0x1e00c83ef087a 0x66059803d015d))))) (q (q (q (q (w 0xd4410680230371 0x288c0ac40378986 0x3b4004403d939a 0x2be218832c80ef) (w 0xe9447789110e41 0x554020807681af 0x1372020c12b02b2 0x98c2fe40778afe)) (q (w 0x30429b84be8427 0x34c0744217878e 0x35e09580d681d3 0x15d2137c06f1409) (w 0x66c199429b91fa 0x98c1db89fd0a82 0x1b2c11f84e91096 0x1d0430086790bfa))) (q (q (w 0xa7617888168337 0x24f2161c9d10079 0x6bc13a431386d6 0x12c449640ff81fe) (w 0xd460e680bc8667 0xa3c146804703d5 0xa3c0e381f6808f 0x7ae33d862d04ae)) (q (w 0x14321acc6e5071d 0xd6c1e9436b8362 0x87c413435b87aa 0x11e02381e8871f) (w 0x2441783131369 0x1a4037814b017a 0x52e1348348817b 0x2ba0f4c2e71469)))) (q (q (q (w 0x2be28d83c7122a 0x9a621683d70659 0xb9e034806f0011 0x81e0fd820705a5) (w 0x792189c1a90971 0xb4a1a4c1cb00ce 0x4bc12d439786aa 0xc4a097c1ff0396)) (q (w 0xf0a12dc1ff0572 0x1514269825b07be 0x47c19242b983fe 0x3541da800e823f) (w 0xc4e2808360801f 0x162c52a844f14b5 0xd9c24f43618a8a 0x162c3c38785088e))) (q (q (w 0x13b439243b588ce 0xae62c582b88787 0xd521e5c52911c9 0x25aa1e9c23b00b6) (w 0x13b42ad414b8296 0xf5650d84170c42 0xa1c1ebc7c103c9 0x9141a880468833)) (q (w 0x12a41e081cd0256 0x217c28c43c1843e 0x119c2c581e8884f 0x86c27f807483d3) (w 0x11a03ac3830ef6 0x209c4b980430092 0x10e0e684a9043e 0x7c416684531389))))))) (q (q (q (q (q (q (w 0x162439382848093 0x126024828f0516 0x8a40eb421b8a6a 0x12e02585890522) (w 0x782142c4f31281 0x786446887110f2 0x1fca1c1c2c50189 0x284418f42038406)) (q (w 0x7a2216c06106f6 0x16da1b7c78506de 0x10c643c888d10e2 0x17aa1fec12b07f9) (w 0x142218c2c70862 0x1b40044051858e 0x230c3bd406d80ce 0x5ac08386f31062))) (q (q (w 0x35a21ec3a50766 0xd2a06bc3eb048a 0x1b441884e711ea 0x143c1ba83e70402) (w 0x13fc2a283a506da 0x20c11180ac86db 0x45c196851100da 0xa2a08bc22d06da)) (q (w 0xc3c3ba421b8436 0x73441883e70522 0x5e433280ae8447 0x2162057c3a507d2) (w 0x404004436d820e 0x113e0e6828e86eb 0x542229c6cf113d 0x1d6a24ac2450256)))) (q (q (q (w 0x4ac34f44a3849e 0x12427c834c8963 0x151414781cd0392 0xca41c8404983d6) (w 0x2cc1b480ed02d2 0x204038818102fe 0x8c4120869d0316 0x19d4384417f83e6)) (q (w 0x1482194c3850c9a 0x19e437a879d006a 0x180430180630ea2 0xb8438b86f10bfe) (w 0x5fc359832905ae 0x7ac15e88eb0d3e 0xe142a284710962 0x18e122869e806b))) (q (q (w 0xaf402482c50069 0xd603184b103d6 0x6220bfc24d0f15 0x17a422d88c50532) (w 0x106c2088235023e 0x1bd41854189870a 0xa662ff86030b82 0xa6416b89ff0311)) (q (w 0x1220bfc0e102fe 0x10c2024c1eb057a 0xb24070829903f6 0x171c32b85bf0e2e) (w 0x7ec1aa418984a6 0x195c02d86050bf2 0x6240c3847d118a 0xe1401a80e102fe))))) (q (q (q (q (w 0xd620e86b7081e 0x5fe30285f903f5 0x1a7420283870ea5 0xb4c32f81ee8313) (w 0x190c43886570c0a 0x5ac2a786f3085e 0x20c4457416b806a 0x1dec21e82f910b2)) (q (w 0x18720fdc323081e 0xd342a781fb115a 0xa0c2c44253865e 0x261c17c84ff115e) (w 0x12ac25287c90d8a 0x1ad42a283a50d66 0xb1433e84268507 0x153c0fd82530c36))) (q (q (w 0xcbc1a6833b0a8a 0x19e437a807483f7 0x1804301865d0ea2 0x65203ac5fd0bfe) (w 0x824001809d0696 0x227c37b84fb003e 0x142c08387710402 0x162411185090bda)) (q (w 0x73403a82d3058a 0x103c0fd86b30506 0xd342a283a508e2 0x5ac19783350676) (w 0xd43568919070a 0x80411081e68007 0xbe42738197009a 0x7e3da8039096a)))) (q (q (q (w 0x7c16d843304c1 0x1b4004824b04f2 0x138425587f9130e 0x7e35a85450d66) (w 0x90c04b80670689 0x72410080f502ee 0x12400f84f308a6 0xbb441882d3058a)) (q (w 0x15141d28471064e 0xd9c08b401f8d5a 0x7c1a6832d0fbe 0x195c2fc86050a8a) (w 0x193c3a8864d0cba 0xe1423e86510cf2 0x1ab448c869f0312 0x13741ec834e803f))) (q (q (w 0x15cc148853904b2 0xe60e682231062 0xd3419685090fa9 0xb140f1803905da) (w 0xe94238801f0e22 0xfe41fd86ad070a 0xe01a840f0006 0x5fc16983550271)) (q (w 0x195c02d86050b8e 0x364228847d118a 0x17dc0c38764803f 0x3643c582610be2) (w 0x171c2fc838a806b 0xb9444c40398c0a 0x47c30587e30612 0x187432b88710c42)))))) (q (q (q (q (q (w 0x12ac26381cd0072 0xd4125824d130e 0xd606c83850d66 0x18142fc820704cd) (w 0x11f4462865700b6 0x47c431403981b2 0x1884127824d0ece 0x1f8c163811e80cf)) (q (w 0x4c2fe406d9162 0x61c44c818505a6 0xe422d862100da 0x3641c28035095a) (w 0xe9435183cf133e 0xbdc2bb80d68027 0x244400486cf06be 0x49407883bf07c2))) (q (q (w 0xf141e388fd0a8a 0x7c1f04035874a 0xf1c01a869f0aea 0x1a8c1c2801311fa) (w 0x112a009c6ad074a 0x1054009401f874a 0x103c351841f0846 0x20e447d40038006)) (q (w 0x267c34f80630f3e 0x21da009c3cf0d5a 0xf3c01cc69f01fa 0x25e22b88b080eb) (w 0x25c08a848b1131 0x170437a88710c42 0x25e16985ff0c06 0xbba03ac3a500e9)))) (q (q (q (w 0x287417e816d0c0e 0x19e416c823b023e 0x193c32886050ea2 0x5d206bc2c70cae) (w 0xdf408f8451145e 0x1ad2083c87108fa 0x33c4f740d781ae 0x98410c8009002e)) (q (w 0x5e125825904be 0xa4441883db056d 0x5e1a6846b002e 0xcfc11182190659) (w 0xd4c06b81cd002e 0xb6411d811f0bd6 0x41c32b86050bf2 0x25c16282c9058e))) (q (q (w 0x1ab403a8385074a 0x35e10f84be802f 0x104c351858d002d 0x1adc20e84250842) (w 0xe0018471081e 0x171c119805906a9 0x1c2c32b837908b6 0x25c16382c900a2)) (q (w 0x44c125867a802f 0x8dc0cc87ef0d12 0x4cc0ec801703f2 0x1a8c1d283cf0072) (w 0x1b9c1ca40178d5a 0x104c00b4039833e 0x103c20e84250842 0x21044fa40178006))))) (q (q (q (q (w 0x8fc37983350676 0x184c239845508b6 0x68c1d980170006 0xfdc35640518006) (w 0x13c2028c00300a2 0xd74290892d0a02 0x17f430087170cf2 0xe411f83850e82)) (q (w 0x108c20a86b505b6 0x1a8c1e280cb003e 0x24644cf887711fa 0x103c1e786ad074a) (w 0x1a7c00b86b70006 0x184c001401f80a2 0x92415d800e8073 0x7c11f803908b6))) (q (q (w 0x1562007c3850006 0x180438b867906ba 0x116c3a0823f0bfa 0xe1420d84110c26) (w 0x5c001800f048e 0x3d41e34003803e 0xe941f4800f82f2 0xc358840f0d5a)) (q (w 0xc2e586b0802f 0xf4c09f401f881e 0x16fc16982d90272 0x46445840398bfa) (w 0x6942e9858f03de 0x99c27782e3049e 0x1c5c10889ed04c2 0x1a7c07083f50072)))) (q (q (q (w 0x5c1fb801f0d6e 0x119c35840178d3e 0x18c020401f8006 0xeac2f940418266) (w 0xfb40c6849b0b22 0x21c221829680a3 0xd8c29b83930686 0x63424d896b11ba)) (q (w 0x1894359805107da 0x63400f813b0d6e 0xc358801707da 0x213c020401f881e) (w 0x10609980630256 0x5c1f6818d003e 0xf1a00bc0030d62 0xe941f487d90536))) (q (q (w 0x28dc35b84290d5a 0xc358840f08ce 0x1ab200fc0170d46 0x172c35b8429056a) (w 0x5c351801f08ce 0xe20780030d62 0x160a00bc6f503c1 0xa2c14785350c22)) (q (w 0x11842328402803f 0x166171883480a3 0xe941f4836d1155 0x1f6c30c839e80c7) (w 0x4fc02d8396812f 0x18142e3851f02fe 0x1ac41c2878d0cae 0x14c44740e18006)))))))) (q (q (q (q (q (q (q (w 0x41c2ca82a0820f 0x171c07080dd019e 0x1ac43c686570c0a 0x12ba070c69f0006) (w 0x41e4be83070aea 0xd9c24881db0161 0x28dc1b783730c5a 0x119c0ee80c503d2)) (q (w 0x4fc089804f080a 0x1ab429385bf0272 0x3640708003020e 0x4d2058c6a30d3e) (w 0x1cf41f980a500b6 0x17a42d885d50dae 0xb4c11a829f0bd6 0x5bc0b8874905b2))) (q (q (w 0x1ef42e285cd0bfa 0x2c435b87ff0b42 0x1a7c06c8003095a 0x15f442e405b8d46) (w 0x1ab41d283e9060e 0x14c31840b181c2 0x18d43eb85fd0bf2 0xb1439482e113e6)) (q (w 0x38400180c50162 0x1acc351869f01b2 0x68402981348163 0x1a6411a816f0bf2) (w 0x1e5c2e285cd0f2a 0x13a43ff83f30ab6 0x16c35980b10d6e 0x1a7c00186a301b2)))) (q (q (q (w 0x18e028806280b7 0x172a058c0b901c1 0x41e02d80e1088e 0x18a08ac6330d59) (w 0x3a031c0e10882 0x4541d283e90882 0xc02d81070d6e 0x16fa007c69f01c2)) (q (w 0x16e35685a30a4e 0x16c05884070d6d 0x3c00186a301b2 0x3841b0805b8d3e) (w 0x8bc05886ac81c3 0x3c34f80e10d66 0x45403186b28163 0x3c34f80030c4a))) (q (q (w 0x3e05886b700b6 0xa7c00a833900f5 0x1734169816f02e2 0x1ffc12082350bfa) (w 0x1ef432482a70fea 0x201435640158d6e 0xc1e7899f08fe 0x16e1c2800f0266)) (q (w 0xe9401a8911086d 0xd6007812b0d5a 0x24441f1893d09bd 0xee426183990a72) (w 0x1acc37884f5035a 0x11fc16d82e10c9a 0x7ac01a80e50e56 0x3c001812b048a))))) (q (q (q (q (w 0xd6358805b070a 0x13840ed81ad0691 0x72c01e80470326 0x4ac3cf826f00d2) (w 0xec4356403d848a 0x4ac12281eb007a 0x3c02d80350d6e 0xa0435883850d46)) (q (w 0xd635883850006 0x24356899f04dd 0xf3c17c830f0f8a 0x1dc1f3403d8266) (w 0xa343978539007a 0x734359883d051e 0xc09582450782 0xd601a86b1001e))) (q (q (w 0x1ab437a866108f5 0x8fc16c840b0c06 0x3c0018385006a 0x5201ac6b10d46) (w 0x1f6435680e506de 0xd435183ed0006 0x268200ac00f0256 0xc7a01ac0cb04d6)) (q (w 0x54402782e7063a 0xc1a9846d006a 0x3c1f586ad002a 0x193c3a8864d0de2) (w 0x116c0498312807b 0x116c1894047870a 0x1bc44008035011a 0xc326864b007a)))) (q (q (q (w 0x1ab43588385002a 0x3c038815107d6 0x55407682e6807b 0xf2c1dc405b82b2) (w 0x22ca01ac0cb006a 0x12610d804908da 0x540c581db0079 0xb14024403d801e)) (q (w 0x5400186b701a2 0x3c09582450d62 0x225c088837c8093 0x1f0c02385030092) (w 0x7ac01e869d124a 0x1b2c33c812b048a 0x11fc326864b0ca2 0xe1435a800f0006))) (q (q (w 0xd3415a403d8d62 0x1ab407e80130556 0x4e00a800f0266 0x199c05e803502ad) (w 0x4ac12280410de2 0x4c23f864d0c96 0x540078003007a 0x4e35883850d6a)) (q (w 0xd61c280030501 0xc1c282810025 0xfb402040138d62 0x540078013031a) (w 0x5ec06585a0807b 0x18b43c881690bfa 0x14dc02582c50596 0x217438a85330a76)))))) (q (q (q (q (q (w 0x1894359812b08ce 0xc5413b83b50d6e 0x6341f68003052e 0xf400780150026) (w 0xf61c786b28027 0xf2020c06906a1 0xc3c0e7872b05c2 0x1ac41c280cb1342)) (q (w 0x43a01ec3eb0d5a 0xc00a800f0316 0x11c162844e808f 0x11e009800f029a) (w 0x54009803d0929 0xc3588047001e 0xf600780130082 0x26841dc83991075))) (q (q (w 0x1040ab40478196 0x19343788047048a 0x54007800308fe 0xf9403a40038026) (w 0x4cc35683a50d8e 0xc0098015001e 0x4ac3588385007a 0xd43584003801e)) (q (w 0xcc419640038006 0x110c043812b05d2 0xc1f6801308ce 0x39a001c00f002a) (w 0x224028400f85c2 0x19c36f401388ca 0x8c2bd401581b2 0x30417884c30fc2)))) (q (q (q (w 0xdfa011c0f50012 0x1c0c1ff4007800e 0x46c36980b5064a 0xc357841308b2) (w 0x12a406b40358f62 0x1b34359819709ce 0xd4151873f0b52 0x1abc26786b7070a)) (q (w 0xd635a869f0006 0xc357811b0e61 0x1aba01ac69f006a 0x1acc25280030dd2) (w 0x46c2288a5b050a 0x178c4ab8a3509fe 0x133c2c5843f0d6a 0x1ac434f80030d5e))) (q (q (w 0xac196403d806a 0x110425480070046 0x117c19d80148047 0x1c5c10885a108ba) (w 0x5606c803907fe 0xe403684ed0421 0x16fc0d285528057 0x1ef43b389990daa)) (q (w 0x16dc4de86210bae 0xac06780dd002a 0x135a01cc45d08be 0x10625481cd043e) (w 0x6c0e081ad0609 0x104413871b0a12 0x12a40038043043e 0x1c7c34c401b839a))))) (q (q (q (q (w 0x26f4310855b0ece 0x22d42fe82b08083 0x1041c082df0f72 0x33c00d86b309d2) (w 0x117422f802b0196 0x541d980350d62 0x1a7c01e86b70e26 0xc32015c0030d5e)) (q (w 0x10ac17d855b0ef2 0xb62023c647064a 0x21ec2fe8507046a 0xc8c1c082df0f72) (w 0x19bc3ca404989d2 0x12402385410f2e 0x6c33886b309d2 0x33c2cd87030b2a))) (q (q (w 0xffc36980cb01ba 0x1abc00a87130056 0xd435880030d3e 0x1ad401e86b70766) (w 0xc34f86af0236 0x16f429689e28037 0x1abc08d8a390be2 0x150c3ca402b8006)) (q (w 0x8ec11a8a1d0bd2 0x11e2b287670a3a 0x1041ab85410edd 0xbfc02383810072) (w 0xc357811b002a 0x287a024c02b019e 0x1b4c32085950c0a 0x13b4277803906ae)))) (q (q (q (w 0x37400186af0236 0x12201cc02b019e 0x46c01c804706f6 0x33c00186af05fe) (w 0x14bc23b40398056 0xdec02085410742 0x12cc023825d0702 0x33c01c84a509d2)) (q (w 0x46c17f80150056 0x1a7c00d80030d5e 0xf435b83b3006a 0x1ab42538474802b) (w 0x1a7c00186af002a 0x6e1ee8990802b 0xdd2015c62702a1 0x1ac157403581e2))) (q (q (w 0x201c27f85f48073 0x6ac182403d924a 0x1b640f285390c4e 0x7342858289051e) (w 0x27a428986b50462 0x9142a2858909fe 0x25fc4014041870a 0x116402086b70b1a)) (q (w 0x1c432586670d92 0x194433c803d0d3a 0xe1447686570c0a 0x5423880030d5e) (w 0x73417884e08083 0x1fc0f281ed005a 0x1c412281010356 0x4844f2402d83b6))))))) (q (q (q (q (q (q (w 0x274c1e887550746 0x116417f86b906ae 0x11e36483850d5e 0x2435d843710e9) (w 0x14e412c820f0416 0xb4313828d03ca 0x1c4020862d03b6 0x1c8c356803d0d3a)) (q (w 0x194433c86570c0a 0x1acc3c186b7039a 0x1d4402386b50086 0xe14476864b0c9e) (w 0xc3578015048a 0x8c4289402d88e2 0x6ac26e81e509fe 0x189c1ee899105ce))) (q (q (w 0xa3c29c825704b2 0x1ad40e684590512 0x1d4400a8245008e 0xe14476864b0c9e) (w 0x10601680030d5e 0x1c4056820d03c9 0xd04118869d06e2 0x16ac37c8807086e)) (q (w 0xb402082c50c5a 0x10c35987830d6e 0x1d4402386b5039a 0x195c325864f0c0a) (w 0xe1439188ed0d5a 0xc357824508b2 0x1abc22c8613002a 0x11c401e402d8006)))) (q (q (q (w 0x1c4002802a807b 0x6a002c2450316 0xa3c0f881f50a72 0x139c2d582010512) (w 0x1434e8497007a 0x19e402386b5039a 0x193c32886050ea2 0x3f447686570c96)) (q (w 0x1abc051844d0a8a 0xe1401686a308e2 0x6e0018015048a 0x1a7420780fd0009) (w 0x2354340873f0d5a 0x11c35a80430d66 0x193c32887510cf2 0x6c35b88ed0c96))) (q (q (w 0xc3578015048a 0xe1401686a308e2 0xc38786ae800b 0x16441c94005800a) (w 0x10fc250897b1246 0x19e427589428037 0xae00286b10c02 0x178c15f81cd0219)) (q (w 0xb142c58735077a 0x91421f802b100e 0x1435880150d5a 0xc6c02b89aa8057) (w 0x1c5c3a880b704ca 0xb6c2fe85ff0c06 0x14e416284c3100e 0xa3414782090496))))) (q (q (q (q (w 0x6b401781cb03ca 0x7ac065803503f2 0x12b41c4824502ae 0xbc40d983c8805b) (w 0xbfc01686270282 0x64434e80430d6a 0x1ac435783ef0586 0xc00a8245000a)) (q (w 0xb140e5828e805b 0x112440380350282 0x1a0433f86750c0a 0xac35b802d0d66) (w 0x91416181910d3a 0x5435686a307de 0xf1a015c0050d62 0x3240f581f302ce))) (q (q (w 0x3c41d4812304b2 0xfbc122802b05ce 0x5400286b10d5a 0xb0c09182e68057) (w 0xfbc015818d00b6 0x91400286b10d5a 0xaa435a402b802a 0x1a5c021868f0ab6)) (q (w 0x18ac39686b30cce 0x69c29185410a86 0x914214836510de 0xac23a839b002a) (w 0x1a12016c0030d5e 0x1fa434e82db0712 0x6b435a81e503b6 0xd6357839b0086)))) (q (q (q (w 0x14e401a89e70d65 0x32c4d081cb051a 0x7ac357847502a2 0xbfc3ac4035848a) (w 0x73440386b50bfe 0xa2c1468389058a 0xb9c03882590d3a 0x1abc1228035009e)) (q (w 0x14358818d0006 0x2143c94035802a 0x155c2c4840f0a96 0xa1c268807309fe) (w 0xf608981bd038e 0x249440384ef096d 0x4340fb40418642 0x10434e81db0486))) (q (q (w 0xb7420b803d03ca 0x1bc4365866b0cf2 0x190431c863d0c0a 0x6cc35a82ff131a) (w 0x1abc23a839b0086 0x6ac2bd403d8226 0x103c34e81c500fa 0x13a44f086750642)) (q (w 0xf435982f3081a 0x1bc04380f914b6 0x63401a86270246 0xcc23a802d0d46) (w 0x1abc01583b30736 0x91400286b10006 0x3a42ab402b802a 0x250c35b84bb1402)))))) (q (q (q (q (q (w 0x24c0ce84e7067a 0xc84050808f0122 0x17c1c4809f047a 0x1c5c11f80150266) (w 0x17fc2ef85fd0d96 0x1d0430086790b66 0xb601580050d62 0x6e2c580a70035)) (q (w 0x8e41d388950155 0x60a01ac3770b22 0x126c52d800705d6 0x199c35a8297006a) (w 0x17f436587170bf6 0x1acc3a086010cf2 0x64400d86b70c4a 0xfbc351802d0d3a))) (q (q (w 0xac00286b1002a 0x1fe40b240358d5a 0xe9c2a58921055a 0xdc2738210807b) (w 0x296c00382eb0196 0x12a401e85910936 0x1acc3a085fd006a 0x64400d86b70c4a)) (q (w 0xfbc351802d0d3a 0xac00286b1002a 0x25401d40078d5a 0xc0409081bf00aa) (w 0x150425d86210b2a 0xd4c06980e309da 0x26c20383b70aae 0x6c35b8007081e)))) (q (q (q (w 0x1b2c016869d0322 0x1a8c3a085fd0c06 0x541f7802b0d5e 0xc35680050d62) (w 0x5cc1068216800f 0x8c0c782970116 0x1f3c0db84390c4e 0x6c35b86250d66)) (q (w 0x63422086c301fa 0x5435683ef000e 0x1e01580050d62 0x98200dca45012d) (w 0x8e12584ff0666 0x17c1c485c91019 0x284c1938510805b 0xa3c29a81d10b12))) (q (q (w 0x26840a481bb0516 0x22a4509403581f2 0xc9c27e850f0152 0x131410181b8806f) (w 0x158201dc77305ea 0x8b404c858903ae 0xc9c1c680370076 0x6e42624037831a)) (q (w 0x13f42bd80a9004a 0x114101403b83e2 0x124c2b08793097e 0x14442c385891152) (w 0xd406080370076 0x1acc0c680330766 0xb434e82970c4a 0x1a8c23a86b505fe))))) (q (q (q (q (w 0x1abc00380150c12 0xac00286b10006 0x105c22f89a8806b 0x28ac35c80ab05ba) (w 0x199c38b86f10d96 0x7e42fd85fd0d92 0xe6c162862d0f22 0x8142bd403788ea)) (q (w 0x53c0a480b30302 0x121c2428083003e 0xdc01a8a5b08d2 0x1ad417f802d0d3a) (w 0x1824351818d0066 0x5400286b10056 0x7e00186af000e 0x203430086790035))) (q (q (w 0x6e11f805f0712 0xd64d081490da1 0x2040c0820506d1 0xa2c0e9814f060a) (w 0x162429985350ac2 0x6e4261403b8a12 0xecc2bd802500fa 0x1acc254801b0d3a)) (q (w 0x63406084750c4a 0x18243518033002a 0x1c00286b10056 0x1fca012c0030d5e) (w 0x16242498561008a 0x164424f403d8b0e 0x10e2a5856f0083 0x663f980190139)))) (q (q (q (w 0xf402185850926 0x7c40408181040a 0x63401a803b004a 0x1acc254801b0d3a) (w 0x1a8c23a801f0c4a 0x1abc00380150c12 0xac00286b10006 0x5241e68260804b)) (q (w 0xee00a80cb1342 0x9640ef81bd0519 0xda40b9804f029e 0x15c4020403d8656) (w 0x20400c40418a96 0x24b427f85808033 0x10400c83770926 0xec0c087c1007a))) (q (q (w 0x180438b85df0cf2 0x1e4404085fd0bfe 0x94162862d059a 0x6c34e823f031a) (w 0x7c31286b30952 0x5430486a308ea 0x1ac400186af000e 0x62012c02b000a)) (q (w 0x6042bd84fd040a 0x75401380768033 0x644d080ed006a 0x118c24280870106) (w 0x1a740128a5b08d2 0xcc00f84a90036 0x1a8c31286b3031a 0x5400286b10c12))))))))) (q (q (q (q (q (q (q (w 0xc357800708ea 0x124c00c401f8056 0x5cc15283370656 0x1a74054807d02fa) (w 0x1abc35a82ff005a 0x1ac40c6802b0006 0x2fa012c015000a 0x5cc2bd832b040a)) (q (w 0x1a74054807d09fa 0x51401284a90036 0x189c09181270286 0x1acc0c68033003e) (w 0x1ac430486a30c4a 0x1c23a8015000a 0x7e01580030d5e 0x14c41b987731425))) (q (q (w 0xb42c285870d3a 0x1ad414b82ff006e 0x189435980330766 0x111421a8475002a) (w 0x1c01586090d46 0x123424080030d5e 0x14358801f091e 0x14fc3a68790804b)) (q (w 0x14241348581058a 0x1114240848f004a 0x1a8c00f840f086a 0x14358802b0c12) (w 0xc357800708ea 0x8b4114804c803f 0x162401c80090a22 0x1644188854b02c6)))) (q (q (q (w 0x37c0c6849b071a 0x17e43358318804b 0x64320863d0196 0x11a424486b90106) (w 0xc357845114b6 0x14358818d0056 0x13f42884035802a 0x189c2a580a90b12)) (q (w 0x126c012838d0b22 0xcc1cd8147006a 0x1a7401b801f031a 0x1a8c35a82ff005a) (w 0x1abc00380150c12 0xac00286b10006 0x75c1148226804b 0x19412c83170522))) (q (q (w 0x18e201ac1530072 0xd4089898d0176 0x165c234838d0196 0x1a74012840f086a) (w 0xa5c17f8037005a 0x1acc0c6839b0d6a 0x1ac430486a30c4a 0x1c23a8015000a)) (q (w 0x7c01580030d5e 0x16240118290804b 0x24b428284a28047 0x21cc33c862304c2) (w 0x7e42fe86010e2e 0x8c162862d0f22 0x54c01781d50196 0x152c0b180390012))))) (q (q (q (q (w 0x126c1bb859107f2 0x1a7400f80df031a 0x189435984a90036 0x18243518475004a) (w 0xc3578007002a 0x8e01580050d62 0x3b40ea802709b9 0x15cc04180191342)) (q (w 0x296c23484630912 0x63401980df0046 0x6c34e801f028e 0x9431286b30952) (w 0x1824351801508ea 0xc35780070056 0x162200cc0050d62 0x9ec063854b131e))) (q (q (w 0x56c0be817304fe 0x21c07c807d14b6 0x51c00c86270246 0x1a7400f818d0766) (w 0x189435984a90036 0x18243518475004a 0xc3578007002a 0x6601580050d62)) (q (w 0x155c3ad81210fd5 0x1b2436587bf082e 0x13742fd85fd05f2 0x11d4162827d0f22) (w 0x14fc14985568047 0x3540ad80230b12 0xd4c23485090196 0x6420784350b2e)))) (q (q (q (w 0x94254801b0d3a 0x63431286b3003e 0x1c23a86090d46 0xac00a80030d5e) (w 0xfc2001c0050d62 0x442c940058386 0x1ae42ec89d30746 0x193c36483d10ea2)) (q (w 0x1d5423e80310c96 0x1e2dd838505fe 0x47a008c1c70511 0x20c4257401586f6) (w 0x40c0664019860e 0x16942cc401b8006 0x9440ff812f06d6 0x42c14e401f8006))) (q (q (w 0x9600d869e8047 0x1144089804b07cd 0x30c31686130fde 0x1ad418180cb04a2) (w 0xc2a2823f074a 0x9400f86b70052 0x6435840278006 0x1a00cc6b7004e)) (q (w 0x6435785a708b2 0xae435840078006 0x1e00186b7000e 0x6c34f8385068d) (w 0x9e00380190d5e 0x28942ff81c30d69 0xa142668a5b0e82 0x1ac421f823f0e6a)))))) (q (q (q (q (q (w 0xecc2568007004e 0x64357801b0d3e 0x9c2003c0030d6e 0x8a00cc25501ee) (w 0xc00c401b8006 0x215419880128033 0x6c418401387d2 0xd22009c3e90026)) (q (w 0xbfc08e80210f82 0x642d286af0012 0x6c40ff801f07be 0x9401486b504a2) (w 0x464000401b8006 0xbf423740018006 0x159445a84210826 0x16e41608001042a))) (q (q (w 0x12b411f8303070a 0x6c03080070766 0x4c35880290d6a 0x600180250d5e) (w 0xecc256823f0009 0x401486b50036 0x5a000c003004a 0xc13640058b8a)) (q (w 0x4e0018270800f 0x3da00bc00304e9 0xc085401b8006 0x8e0018250803f) (w 0x12e2012c0030369 0xc25e40278006 0xb600184ca8057 0x134a017c0030999)))) (q (q (q (w 0xc11240318006 0xd6001839c8067 0x120a01bc0030211 0xc26d40398006) (w 0xf600184e48077 0x1572020c003059d 0xc1d740438006 0x11e001855e808b)) (q (w 0x332024c0030ad5 0xc2cf404b8006 0xa60018028809b 0x3ca027c00304e5) (w 0xc14a40518006 0x15e00180fa80ab 0x41202dc0030205 0xc0d8405f8006))) (q (q (w 0x19600181ae80c7 0xb42033c00309a9 0xc0ff406b8006 0x1c600181a880db) (w 0x3ba039c0030775 0xc1ef40758006 0x1ee001836a80ef 0x3fa03ec00309b1)) (q (w 0xc12d407f8006 0x20e001812e8103 0x52a042c003015d 0xc0b040878006) (w 0xe00183fc8113 0x22e21484791049 0x22046c0a30d6d 0x1b4031804100ea))))) (q (q (q (q (w 0x23e041869f00eb 0x8c01e80510011 0x1ab201ec06d00f6 0x7420c40518002) (w 0x71c01982891062 0x18c01186b7005e 0x76036807b00ee 0x1b2c41285250c5d)) (q (w 0x1e400a40338de2 0x1d9c09b889900b2 0x7e416a82350bd2 0x8c1458067058a) (w 0x156c3d2808a802b 0x14c3b385af014a 0x20c409e800b00ba 0x57c0ae80150226))) (q (q (w 0x19a42e7816f09c6 0x12642fe85bf0c2a 0x1a8c214849d0066 0x14400e808f0d6a) (w 0xa40418075007a 0x2e036807b0196 0x5600580010119 0x1a40e583d70041)) (q (w 0x1b4031802300ea 0x18b4010401d80ee 0x1ec011803b00be 0x6f4501402180da) (w 0x13b43928131051a 0x225c2ab855b0d1e 0x1cb43348697082e 0x21ac21d84290066)))) (q (q (q (w 0x7434f80210d46 0x8c00086b50d5e 0x1b403d80cb0052 0x2e02880150016) (w 0x1ac0178025004d 0x1fea00ac05500e6 0x1a7c0058051000a 0x1635886b7002a)) (q (w 0xb34316802f1459 0x1514002858b018a 0xf0c50140058d6e 0x18bc44b84170ab6) (w 0x17ec2fe86670d96 0x7e435181bd05aa 0x1ac01d8047058a 0x10402a86270006))) (q (q (w 0x1ac420e81fd0d3e 0x1ad4002823f00a2 0x286a00ac00b0052 0x19e42ff8751085a) (w 0x1d7440e401d8c02 0x21f400e87bd112e 0x1ad402880eb1122 0x1b2c043869f0052)) (q (w 0x17fc2e085df0bfa 0x8fc002801505ae 0x1d0400540218016 0x224400e87bc804b) (w 0x942ff85c10566 0x1a7c0058051000a 0x160108015010e 0xa2c35182c506b1))))))) (q (q (q (q (q (w 0x15431380cb00ae 0x1ab434f804b0082 0x1435780230002 0xf5200ac00b047e) (w 0x1b2c2e0835b1122 0x17ec2fe85ff0d92 0x2343a0839b0236 0x1400086ad0d5e)) (q (w 0x22000c00b002a 0x4a002c01b003e 0x132005c01f00ca 0x2c004801b025a) (w 0x4e011806d0106 0x1d5a00ac0010d65 0x4b441e8043039a 0x20401c8009075a))) (q (q (w 0x4011806d0106 0x2401a87f88037 0x8c1668010803b 0x1400e401180da) (w 0x1c420c8026800b 0xa34144803f0c5a 0x2c01b80050396 0x16008806d0046)) (q (w 0x22ea005c02f0035 0xb14358841d05c2 0x1acc34f8003010e 0x131c25580050d5a) (w 0x4008800b0d6e 0x19441881ea8007 0x5a00dc06d00e2 0x1aca00ec05f0056)))) (q (q (q (w 0xc09980db001e 0x6c00e86a30852 0x2c35b806d0106 0x1435680110d5e) (w 0xe00084c70956 0x10a443388370f45 0x6f403880490d46 0x1b4313804700ce)) (q (w 0xe6c23a80110d66 0x131c25580050d5a 0x199c478400b8002 0x1e8c089862b008e) (w 0xac3518429001a 0x1b434f800b00fe 0xe6c23a80110d66 0x12ac00286ad0006))) (q (q (w 0xa005c001098e 0x1435686b3001a 0x46c00084c70956 0x1fa001c0030016) (w 0x1b4313806f0832 0x2e10e86a2800b 0x4c04186ad003a 0x20435b80110d66)) (q (w 0x18b403880050d3e 0x1ad40e6828d0512 0x36000806d0046 0x1c004803f0831) (w 0x1e03680230032 0x7940ed88850d39 0x1acc00b8131007e 0x1ab434f80810d6e))))) (q (q (q (q (w 0x140068829000e 0xa34144862d00e2 0x1b401186b5039a 0x2a004c0010006) (w 0x1c35680090056 0x1434f800d1052 0x18b403880810d6e 0x440e6828d0512)) (q (w 0x8c03686b30d6a 0x1b54001c0010006 0x154016806a800b 0x8c34f86af00b6) (w 0x100439886b4800f 0x1f4026802f0226 0x1c34f805b00aa 0x1e01186b70d62))) (q (q (w 0xc00088890d61 0x19d2003c0070013 0x13c460819704c6 0x1ac41c2869f0d66) (w 0xc0008007047e 0x1aba003c6ad0012 0x1ad2005c6b70172 0x3635780850336)) (q (w 0x1cd401880550d3d 0x84a007c6b70b16 0x1acc0278741032e 0x1ab4003800f0d3e) (w 0x2a007c0010006 0x1ab40038015001a 0x46c00240078006 0xc0078061000e)))) (q (q (q (w 0x1eda003c3b3000b 0x11402686a30196 0x4ac11f86910d6e 0x1abc004869f00aa) (w 0x1435982e10d62 0x24ca004c0010006 0x4a420e86f10c9a 0x1acc170800908ea)) (q (w 0x2600080050d62 0x10242e088911435 0xc00285fd0bfe 0x8ac1bd80030e82) (w 0x1adc27480870d3e 0x1acc17080090112 0x2e00080050006 0x8742f283830d6d))) (q (q (w 0x1a8c043869f01b6 0x24359823f0016 0x2600080050006 0xc359840d0bc1) (w 0x240468001000a 0xe 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h122 h123 h124 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2748063 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1086 21),(R u101 Z2310 101),Z3617⟩,⟨Z287,(R u91 Z1375 91),Z2462,Z3835⟩,⟨Z500,(R u36 Z1774 36),(R u56 Z2812 56),Z500⟩,⟨Z723,(R u56 (R u36 Z2023 36) 56),(R u127 (R Z3258 u123 123) 127),Z723⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1158 85),Z2343,Z3665⟩,⟨(R Z379 u16 16),(R u85 Z1475 85),Z2487,Z3944⟩,⟨(R u15 Z530 15),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u15 Z530 15)⟩,⟨Z901,(R u57 Z2076 57),Z3331,Z901⟩⟩,⟨⟨(R u65 Z117 65),(R u56 (R u32 Z1202 32) 56),Z2368,Z3724⟩,⟨(R u65 Z446 65),(R Z1548 u96 96),(R Z2591 u122 122),(R u65 Z446 65)⟩,⟨Z592,(R u101 Z1933 101),(R u57 Z3111 57),Z592⟩,⟨Z943,Z2152,Z3434,Z943⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2409,Z3780⟩,⟨Z475,(R u36 Z1726 36),(R (R (R Z2694 u100 100) u120 120) u124 124),Z475⟩,⟨(R u15 Z622 15),Z1983,Z3199,(R u15 Z622 15)⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2219 u123 123),Z3512,(R (R Z1015 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1106 85),(R u101 Z2320 101),Z3632⟩,⟨Z293,(R (R u91 Z1389 91) u123 123),Z2469,Z3866⟩,⟨Z504,(R Z1791 u33 33),(R u127 Z2849 127),Z504⟩,⟨(R (R u15 Z749 15) u16 16),(R u56 (R u36 Z2030 36) 56),(R u127 (R Z3263 u123 123) 127),(R (R u15 Z749 15) u16 16)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),Z2348,Z3680⟩,⟨Z400,(R u85 Z1488 85),(R u121 Z2516 121),(R (R Z4047 u60 60) u124 124)⟩,⟨Z547,(R u101 Z1891 101),(R u57 Z2926 57),Z547⟩,⟨Z920,(R u121 Z2100 121),Z3341,Z920⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1234 u96 96) u120 120),Z2372,Z3756⟩,⟨Z455,(R u32 (R u15 Z1561 15) 32),Z2613,Z455⟩,⟨Z607,(R u101 Z1937 101),(R u121 Z3138 121),Z607⟩,⟨Z969,(R Z2167 u122 122),Z3452,Z969⟩⟩,⟨⟨Z175,Z1325,(R u127 Z2416 127),Z3786⟩,⟨Z481,(R Z1737 u33 33),(R u56 Z2764 56),Z481⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1988 101),(R Z3207 u122 122),(R (R Z670 u69 69) u79 79)⟩,⟨Z1039,Z2250,Z3521,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1111 85),Z2330,Z3645⟩,⟨(R u15 Z308 15),(R (R u91 Z1393 91) u123 123),Z2474,Z3875⟩,⟨Z510,(R (R Z1812 u97 97) u100 100),(R (R Z2855 u117 117) u120 120),Z510⟩,⟨Z821,(R (R Z2058 u100 100) u120 120),Z3318,Z821⟩⟩,⟨⟨(R u1 Z90 1),Z1182,Z2356,Z3712⟩,⟨Z404,Z1532,(R (R Z2562 u52 52) u58 58),(R (R Z4138 u60 60) u124 124)⟩,⟨(R Z560 u79 79),(R u37 Z1906 37),(R u121 Z2939 121),(R Z560 u79 79)⟩,⟨Z924,(R Z2112 u97 97),Z3378,Z924⟩⟩,⟨⟨Z149,(R u121 (R u91 Z1265 91) 121),Z2382,Z3761⟩,⟨Z463,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z2619 u52 52) u59 59),Z463⟩,⟨Z612,Z1957,Z3166,Z612⟩,⟨(R u91 Z979 91),(R (R Z2191 u44 44) u59 59),Z3460,(R u91 Z979 91)⟩⟩,⟨⟨Z184,(R Z1338 u122 122),Z2435,Z3824⟩,⟨Z489,Z1758,(R Z2778 u53 53),Z489⟩,⟨(R (R Z697 u16 16) u30 30),(R u101 Z1999 101),(R u127 Z3241 127),(R (R Z697 u16 16) u30 30)⟩,⟨(R u85 Z1060 85),(R (R Z2270 u100 100) u124 124),Z3564,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1131 21),Z2339,Z3656⟩,⟨Z333,(R (R Z1446 u96 96) u124 124),Z2482,Z3879⟩,⟨(R u15 Z517 15),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u15 Z517 15)⟩,⟨Z894,Z2064,Z3323,Z894⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1195 56),Z2362,Z3718⟩,⟨(R u65 Z434 65),Z1544,Z2583,(R u65 Z434 65)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1912 37),(R u121 Z2943 121),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R Z930 u81 81),(R (R Z2140 u44 44) u58 58),Z3412,(R Z930 u81 81)⟩⟩,⟨⟨Z155,(R u121 (R u91 Z1277 91) 121),(R u15 Z2389 15),Z3774⟩,⟨Z471,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R Z2644 u123 123),Z471⟩,⟨Z616,(R u37 Z1962 37),(R (R Z3183 u30 30) u58 58),Z616⟩,⟨Z989,Z2201,Z3500,Z989⟩⟩,⟨⟨Z265,(R u91 Z1369 91),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3829⟩,⟨Z496,Z1765,Z2799,Z496⟩,⟨Z710,(R u36 Z2016 36),(R u127 Z3251 127),Z710⟩,⟨Z1076,Z2276,Z3570,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1103 85),(R u101 Z2311 101),Z3618⟩,⟨Z288,(R u91 Z1379 91),Z2464,Z3840⟩,⟨Z501,(R u36 Z1775 36),(R u56 Z2813 56),Z501⟩,⟨(R u15 Z736 15),(R u56 Z2025 56),(R u127 (R Z3259 u123 123) 127),(R u15 Z736 15)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),Z2344,Z3666⟩,⟨Z384,(R u85 Z1478 85),Z2488,(R (R Z3958 u60 60) u124 124)⟩,⟨(R u91 Z541 91),(R u37 Z1873 37),(R u57 Z2923 57),(R u91 Z541 91)⟩,⟨Z903,(R u57 Z2080 57),Z3333,Z903⟩⟩,⟨⟨(R u65 Z118 65),Z1214,Z2369,Z3742⟩,⟨(R u65 Z447 65),(R Z1550 u96 96),(R Z2592 u122 122),(R u65 Z447 65)⟩,⟨Z595,(R u101 Z1934 101),(R u57 Z3112 57),Z595⟩,⟨Z946,Z2154,Z3436,Z946⟩⟩,⟨⟨Z162,(R (R Z1312 u28 28) u58 58),(R u127 Z2411 127),Z3782⟩,⟨Z476,(R u36 Z1727 36),(R (R (R Z2698 u100 100) u120 120) u124 124),Z476⟩,⟨Z651,(R u101 Z1985 101),Z3204,Z651⟩,⟨Z1025,(R Z2220 u123 123),Z3514,Z1025⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1107 85),(R u101 Z2322 101),Z3635⟩,⟨(R Z296 u69 69),(R (R u91 Z1390 91) u123 123),Z2471,Z3868⟩,⟨Z505,Z1808,(R u127 Z2850 127),Z505⟩,⟨Z814,(R u56 Z2031 56),(R u127 Z3293 127),Z814⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),Z2351,Z3707⟩,⟨Z401,(R u85 Z1490 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4048⟩,⟨(R u91 Z548 91),(R u101 Z1895 101),(R u57 Z2927 57),(R u91 Z548 91)⟩,⟨Z921,(R u121 Z2102 121),Z3347,Z921⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2373,Z3758⟩,⟨Z459,(R u127 (R u91 Z1592 91) 127),(R (R Z2615 u52 52) u59 59),Z459⟩,⟨Z609,(R u101 Z1938 101),(R u127 (R u121 Z3143 121) 127),Z609⟩,⟨(R u91 Z970 91),(R Z2168 u122 122),Z3454,(R u91 Z970 91)⟩⟩,⟨⟨Z178,Z1326,(R u127 Z2420 127),Z3789⟩,⟨Z484,Z1755,(R u56 Z2765 56),Z484⟩,⟨Z671,(R u101 Z1995 101),(R Z3209 u122 122),Z671⟩,⟨Z1040,Z2253,Z3524,Z1040⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1112 85),Z2332,Z3652⟩,⟨(R u15 Z309 15),(R u91 Z1422 91),Z2478,Z3876⟩,⟨Z512,(R (R Z1813 u97 97) u100 100),(R u56 Z2862 56),Z512⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z2060 u100 100) u120 120),Z3319,(R (R Z827 u79 79) u96 96)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1187 32),Z2358,Z3713⟩,⟨Z405,Z1533,(R (R Z2563 u52 52) u58 58),(R (R Z4145 u60 60) u124 124)⟩,⟨Z565,(R u37 Z1907 37),(R u121 Z2940 121),Z565⟩,⟨Z925,Z2117,Z3395,Z925⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1268 121),Z2383,Z3762⟩,⟨Z465,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2626,Z465⟩,⟨Z613,Z1958,(R (R Z3179 u58 58) u64 64),Z613⟩,⟨(R u91 Z980 91),(R (R Z2193 u44 44) u59 59),Z3488,(R u91 Z980 91)⟩⟩,⟨⟨(R Z192 u100 100),(R Z1339 u122 122),Z2437,Z3826⟩,⟨Z491,(R (R Z1759 u97 97) u100 100),Z2796,Z491⟩,⟨Z698,(R u101 Z2000 101),(R u127 Z3245 127),Z698⟩,⟨(R u85 Z1062 85),(R (R Z2273 u100 100) u124 124),Z3566,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1132 21),Z2340,Z3658⟩,⟨(R (R Z350 u69 69) u79 79),Z1447,Z2483,Z3881⟩,⟨(R u15 Z519 15),(R (R u36 Z1841 36) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u15 Z519 15)⟩,⟨Z896,(R u57 Z2067 57),Z3325,Z896⟩⟩,⟨⟨Z113,(R u56 (R u32 Z1197 32) 56),Z2365,Z3719⟩,⟨(R u65 Z437 65),Z1545,Z2586,(R u65 Z437 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1913 37),(R u121 Z2944 121),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z932 u81 81),(R (R Z2141 u44 44) u58 58),Z3417,(R Z932 u81 81)⟩⟩,⟨⟨(R u36 Z156 36),Z1288,(R u15 Z2391 15),Z3775⟩,⟨Z472,Z1712,(R Z2645 u123 123),Z472⟩,⟨Z617,(R u37 Z1969 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z617⟩,⟨Z992,Z2203,Z3505,Z992⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1370 91),(R (R Z2459 u16 16) u64 64),Z3830⟩,⟨Z497,(R u36 Z1770 36),(R (R Z2802 u117 117) u120 120),Z497⟩,⟨Z718,(R u56 (R u36 Z2017 36) 56),(R u127 Z3252 127),Z718⟩,⟨(R u21 Z1077 21),(R u37 Z2278 37),Z3614,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1104 85),(R u101 Z2313 101),Z3619⟩,⟨Z290,(R u91 Z1381 91),Z2466,Z3854⟩,⟨Z502,Z1782,(R u56 Z2816 56),Z502⟩,⟨(R u15 Z737 15),(R u56 (R u36 Z2028 36) 56),(R u127 (R Z3260 u123 123) 127),(R u15 Z737 15)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),Z2345,Z3668⟩,⟨Z388,(R u85 Z1481 85),(R u57 Z2490 57),(R (R Z4031 u60 60) u124 124)⟩,⟨Z542,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2924 57),Z542⟩,⟨(R Z906 u17 17),(R u121 Z2093 121),Z3337,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),Z1220,Z2370,Z3746⟩,⟨(R u65 Z449 65),Z1553,(R Z2593 u122 122),(R u65 Z449 65)⟩,⟨Z600,(R u101 Z1935 101),(R u127 (R u121 Z3132 121) 127),Z600⟩,⟨(R (R Z957 u17 17) u27 27),(R Z2164 u122 122),Z3437,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨Z172,(R (R Z1313 u30 30) u58 58),Z2413,Z3783⟩,⟨Z478,(R u36 Z1728 36),(R (R (R Z2699 u100 100) u120 120) u124 124),Z478⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1986 101),(R Z3205 u122 122),(R (R Z665 u69 69) u79 79)⟩,⟨Z1036,(R Z2221 u123 123),Z3515,Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1108 85),Z2325,Z3639⟩,⟨Z300,(R (R u91 Z1391 91) u123 123),Z2472,Z3873⟩,⟨Z506,Z1810,Z2851,Z506⟩,⟨Z816,Z2046,(R (R (R Z3316 u96 96) u120 120) u124 124),Z816⟩⟩,⟨⟨Z87,(R u85 Z1171 85),Z2353,Z3708⟩,⟨Z402,(R u85 Z1493 85),Z2541,(R (R Z4121 u60 60) u124 124)⟩,⟨(R u91 Z554 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2928 57),(R u91 Z554 91)⟩,⟨Z922,(R u121 Z2106 121),Z3352,Z922⟩⟩,⟨⟨Z139,(R u57 Z1242 57),Z2374,Z3759⟩,⟨Z460,(R u127 (R u91 Z1597 91) 127),(R (R Z2616 u52 52) u59 59),Z460⟩,⟨Z610,(R u101 Z1939 101),(R u127 (R u121 Z3144 121) 127),Z610⟩,⟨(R u91 Z971 91),(R Z2169 u122 122),Z3456,(R u91 Z971 91)⟩⟩,⟨⟨Z179,(R Z1336 u122 122),(R u127 Z2425 127),Z3816⟩,⟨Z486,Z1756,(R u56 Z2767 56),Z486⟩,⟨(R (R Z692 u16 16) u30 30),(R u101 Z1996 101),(R Z3210 u122 122),(R (R Z692 u16 16) u30 30)⟩,⟨Z1041,Z2256,Z3525,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1128,Z2333,Z3653⟩,⟨(R u15 Z317 15),(R u91 Z1423 91),Z2479,Z3877⟩,⟨(R u15 Z513 15),(R (R Z1814 u97 97) u100 100),(R u56 Z2863 56),(R u15 Z513 15)⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z2062 u100 100) u120 120),Z3321,(R (R Z828 u79 79) u96 96)⟩⟩,⟨⟨(R u1 Z92 1),(R u56 (R u32 Z1191 32) 56),Z2359,Z3715⟩,⟨(R u1 Z408 1),Z1536,(R (R Z2565 u52 52) u58 58),(R (R Z4151 u60 60) u124 124)⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 Z1910 37),(R u121 Z2941 121),(R (R Z586 u16 16) u28 28)⟩,⟨Z927,Z2135,Z3401,Z927⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1271 121),(R u15 Z2386 15),Z3763⟩,⟨Z469,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2630,Z469⟩,⟨Z614,(R u37 Z1959 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z614⟩,⟨(R u91 Z982 91),(R (R Z2194 u44 44) u59 59),Z3491,(R u91 Z982 91)⟩⟩,⟨⟨(R Z193 u100 100),(R Z1340 u122 122),(R (R Z2456 u44 44) u64 64),Z3827⟩,⟨Z492,(R (R Z1760 u97 97) u100 100),Z2797,Z492⟩,⟨Z700,Z2009,(R u127 Z3246 127),Z700⟩,⟨(R u85 Z1066 85),(R (R Z2274 u100 100) u124 124),Z3568,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1142 21),Z2341,Z3660⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1458 21),Z2484,(R (R Z3915 u60 60) u124 124)⟩,⟨Z521,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R u56 Z2883 56) u64 64),Z521⟩,⟨Z897,(R u57 Z2070 57),Z3327,Z897⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1199 32),Z2366,Z3721⟩,⟨(R u65 Z441 65),Z1546,(R Z2588 u122 122),(R u65 Z441 65)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1915 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z936,(R Z2142 u58 58),Z3432,Z936⟩⟩,⟨⟨(R u36 Z159 36),Z1296,(R u15 Z2395 15),Z3776⟩,⟨Z473,(R u36 Z1723 36),(R Z2646 u123 123),Z473⟩,⟨(R u15 Z619 15),(R u37 Z1970 37),Z3192,(R u15 Z619 15)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2214,Z3508,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z284,(R u91 Z1372 91),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3831⟩,⟨Z498,(R u36 Z1771 36),(R (R Z2803 u117 117) u120 120),Z498⟩,⟨Z719,(R u56 Z2019 56),(R u127 Z3253 127),Z719⟩,⟨(R u21 Z1080 21),(R u101 Z2304 101),Z3615,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1105 85),(R u101 Z2317 101),Z3620⟩,⟨Z291,(R u91 Z1384 91),Z2467,Z3861⟩,⟨Z503,Z1785,(R (R Z2832 u53 53) u63 63),Z503⟩,⟨(R u15 Z743 15),(R u36 Z2029 36),(R u127 (R Z3262 u123 123) 127),(R u15 Z743 15)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),Z2346,Z3670⟩,⟨Z396,(R u85 Z1482 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4041⟩,⟨(R u91 Z546 91),(R u101 Z1889 101),(R u57 Z2925 57),(R u91 Z546 91)⟩,⟨(R Z908 u17 17),(R u121 Z2096 121),Z3339,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1233 u96 96) u120 120),Z2371,Z3749⟩,⟨(R u65 Z450 65),(R u32 (R u15 Z1556 15) 32),Z2594,(R u65 Z450 65)⟩,⟨Z606,(R u101 Z1936 101),(R u121 Z3137 121),Z606⟩,⟨(R u91 Z967 91),(R Z2166 u122 122),Z3439,(R u91 Z967 91)⟩⟩,⟨⟨Z173,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u127 Z2414 127),Z3784⟩,⟨Z479,Z1732,Z2753,Z479⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1987 101),(R Z3206 u122 122),(R (R Z668 u69 69) u79 79)⟩,⟨Z1038,(R Z2222 u123 123),Z3517,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),Z2329,Z3641⟩,⟨(R u15 Z305 15),(R (R u91 Z1392 91) u123 123),Z2473,Z3874⟩,⟨Z507,Z1811,(R u127 Z2852 127),Z507⟩,⟨Z818,Z2052,Z3317,Z818⟩⟩,⟨⟨Z88,Z1180,Z2354,Z3710⟩,⟨Z403,Z1496,Z2560,(R (R Z4130 u60 60) u124 124)⟩,⟨(R u91 Z558 91),Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u91 Z558 91)⟩,⟨Z923,(R u121 Z2109 121),Z3375,Z923⟩⟩,⟨⟨Z141,(R u57 Z1245 57),Z2375,Z3760⟩,⟨Z462,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R (R Z2618 u52 52) u59 59),Z462⟩,⟨Z611,(R u101 Z1941 101),Z3158,Z611⟩,⟨Z972,Z2170,Z3458,Z972⟩⟩,⟨⟨Z181,(R Z1337 u122 122),(R Z2430 u79 79),Z3823⟩,⟨Z488,Z1757,(R u56 Z2768 56),Z488⟩,⟨(R (R Z694 u16 16) u30 30),(R u101 Z1998 101),(R u127 Z3239 127),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2262,Z3563,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1129,Z2335,Z3654⟩,⟨Z332,(R u91 Z1428 91),Z2480,Z3878⟩,⟨Z516,(R (R Z1815 u97 97) u100 100),(R u56 Z2875 56),Z516⟩,⟨Z883,(R (R Z2063 u100 100) u120 120),Z3322,Z883⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1193 32),Z2361,Z3716⟩,⟨Z429,Z1543,(R (R Z2567 u52 52) u58 58),(R (R Z4165 u60 60) u124 124)⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 Z1911 37),(R u121 Z2942 121),(R (R Z587 u16 16) u44 44)⟩,⟨Z929,(R (R Z2138 u44 44) u58 58),Z3408,Z929⟩⟩,⟨⟨(R u36 Z154 36),(R u121 (R u91 Z1274 91) 121),Z2387,Z3764⟩,⟨Z470,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2642 u123 123),Z470⟩,⟨Z615,(R u37 Z1960 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z615⟩,⟨(R Z985 u81 81),(R (R Z2195 u44 44) u59 59),Z3495,(R Z985 u81 81)⟩⟩,⟨⟨Z247,(R u91 Z1368 91),(R (R Z2457 u16 16) u44 44),Z3828⟩,⟨Z495,(R (R Z1761 u97 97) u100 100),Z2798,Z495⟩,⟨Z709,Z2011,(R u127 Z3247 127),Z709⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2275 u100 100) u124 124),Z3569,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1157 85),Z2342,Z3661⟩,⟨(R Z378 u16 16),(R u21 Z1461 21),Z2485,(R (R Z3937 u60 60) u124 124)⟩,⟨(R u15 Z525 15),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u15 Z525 15)⟩,⟨Z898,(R u57 Z2074 57),Z3328,Z898⟩⟩,⟨⟨(R u65 Z116 65),(R u56 (R u32 Z1200 32) 56),Z2367,Z3722⟩,⟨(R u65 Z443 65),(R Z1547 u96 96),(R Z2589 u122 122),(R u65 Z443 65)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1932 101),Z3105,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z942,(R (R Z2143 u44 44) u58 58),Z3433,Z942⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u15 Z2400 15),Z3778⟩,⟨Z474,(R u36 Z1724 36),Z2677,Z474⟩,⟨(R u15 Z621 15),(R u37 Z1972 37),Z3193,(R u15 Z621 15)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2217 u123 123),Z3510,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z285,(R u91 Z1373 91),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3832⟩,⟨Z499,(R u36 Z1773 36),Z2806,Z499⟩,⟨Z721,(R u36 Z2022 36),(R u127 Z3257 127),Z721⟩,⟨(R u21 Z1083 21),(R u101 Z2307 101),Z3616,(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
