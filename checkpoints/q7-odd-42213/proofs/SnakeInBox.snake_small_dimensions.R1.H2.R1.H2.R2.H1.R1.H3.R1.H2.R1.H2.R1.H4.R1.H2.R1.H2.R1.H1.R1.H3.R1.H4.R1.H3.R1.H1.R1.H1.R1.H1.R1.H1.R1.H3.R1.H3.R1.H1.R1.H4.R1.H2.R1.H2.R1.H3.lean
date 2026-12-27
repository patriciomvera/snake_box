import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2506578 : Store4 := (node (node (node (node (node (lf 155653) (lf 12819292335) (lf 909419) (lf 1925172)) (node (lf 122058542629006) (lf 7315529805) (lf 811059) (lf 16913358972)) (node (lf 8560118009301034123428) (lf 51682885648454) (lf 141303889133792) (lf 8560118009301034123428)) (node (lf 797232803100295312) (lf 1008928926708973774) (lf 92368640737296) (lf 797232803100295312))) (node (node (lf 11208302727) (lf 1614019) (lf 110016382146554406048989228) (lf 14362894422)) (node (lf 1368227) (lf 6376005711) (lf 16712130743) (lf 1368227)) (node (lf 1417261) (lf 16711950553) (lf 3326241) (lf 1417261)) (node (lf 1499191) (lf 9445746397715736690848) (lf 548892) (lf 1499191))) (node (node (lf 9731956871) (lf 6912794631) (lf 62129856897103) (lf 16913031292)) (node (lf 1368103) (lf 16040714383) (lf 8389615707) (lf 1368103)) (node (lf 3288719399) (lf 68725987057741) (lf 3227973) (lf 3288719399)) (node (lf 16711622825) (lf 1062977070777794724) (lf 1335363) (lf 16711622825))) (node (node (lf 1252047976952643590) (lf 647245) (lf 62129789829168) (lf 126459138850916)) (node (lf 6715398561535624495238) (lf 132506252353681) (lf 1139548160517701820) (lf 6715398561535624495238)) (node (lf 7583703087) (lf 1826911) (lf 3309923) (lf 7583703087)) (node (lf 4094009373) (lf 132506789404901) (lf 123156577386536) (lf 4094009373)))) (node (node (node (lf 1335431) (lf 4094042145) (lf 1958123) (lf 12214362166)) (node (lf 6509830173) (lf 3984911095072614285324) (lf 2023651) (lf 6509830173)) (node (lf 385069) (lf 9076798002144061571270) (lf 3227907) (lf 385069)) (node (lf 3691421747) (lf 53332689952801) (lf 13087408144) (lf 3691421747))) (node (node (lf 13356032135) (lf 1613893) (lf 132507057823949) (lf 15302418532)) (node (lf 29140078370853) (lf 5302181903) (lf 2039929) (lf 29140078370853)) (node (lf 4094009381) (lf 1794139) (lf 3309863) (lf 4094009381)) (node (lf 34088551858198) (lf 15504023779) (lf 15301640220) (lf 34088551858198))) (node (node (lf 13892706439) (lf 118211393151111) (lf 7449927727) (lf 14362173526)) (node (lf 56627600613383) (lf 62128917192783) (lf 16980599003) (lf 56627600613383)) (node (lf 3154436111) (lf 12839492374438441861196) (lf 3244363) (lf 3154436111)) (node (lf 4094124083) (lf 60480052543558) (lf 15302156388) (lf 4094124083))) (node (node (lf 1270046982634954770) (lf 1679555) (lf 141303419314385) (lf 136354743648356)) (node (lf 26940786663461) (lf 1728595) (lf 7449862207) (lf 26940786663461)) (node (lf 3288670225) (lf 6510338135) (lf 3309933) (lf 3288670225)) (node (lf 68723570810925) (lf 132506789404841) (lf 15771959336) (lf 68723570810925)))) (node (node (node (lf 4630585349) (lf 34088887386144) (lf 68727060930661) (lf 125356540198966)) (node (lf 1843361) (lf 14832738501) (lf 2056403) (lf 1843361)) (node (lf 1417379) (lf 1108007568621101254) (lf 3326211) (lf 1417379)) (node (lf 3691405331) (lf 53332622835744) (lf 15771762704) (lf 3691405331))) (node (node (lf 2751537157) (lf 11953940561512599404548) (lf 139104127590605) (lf 1925187)) (node (lf 55528894308389) (lf 14027448519) (lf 141303956054201) (lf 55528894308389)) (node (lf 11879686309) (lf 6376087635) (lf 3244331) (lf 11879686309)) (node (lf 855785096552530086) (lf 59380406698020) (lf 16107044892) (lf 855785096552530086))) (node (node (lf 7674638256168252850316) (lf 1035941177349128326) (lf 131407143362735) (lf 138552827412566)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 68727664902204) (lf 88859811084653856798556166)) (node (lf 4058562945784431820814) (lf 15101305051) (lf 3178833) (lf 4058562945784431820814)) (node (lf 12819325083) (lf 135805726957799) (lf 16107462768) (lf 12819325083))) (node (node (lf 51131384602653) (lf 1794255) (lf 9445818464107210014896) (lf 131956831289446)) (node (lf 26391030841380) (lf 1794259) (lf 7382745150) (lf 26391030841380)) (node (lf 91882494582086001678942224) (lf 12913153249393756520526) (lf 3285391) (lf 91882494582086001678942224)) (node (lf 1564735) (lf 136904835899561) (lf 12214255668) (lf 1564735)))) (node (node (node (lf 2617319431) (lf 565315) (lf 68727060930605) (lf 131953610063926)) (node (lf 319523) (lf 15906480269) (lf 1728691) (lf 319523)) (node (lf 1925295) (lf 1777879) (lf 3293463) (lf 1925295)) (node (lf 32988906012708) (lf 9445746397716005191888) (lf 1335324) (lf 32988906012708))) (node (node (lf 11342520455) (lf 5839118407) (lf 8855504637150434525356) (lf 16107724912)) (node (lf 55528894275589) (lf 14966972615) (lf 1121531562716496056) (lf 55528894275589)) (node (lf 15906218149) (lf 1810525) (lf 3326257) (lf 15906218149)) (node (lf 1107989974220161190) (lf 1062977070778040516) (lf 426019) (lf 1107989974220161190))) (node (node (lf 3422740499) (lf 5369282628) (lf 62129856946257) (lf 15772418144)) (node (lf 127005875314855) (lf 123709085573265) (lf 141304224653533) (lf 127005875314855)) (node (lf 16040583343) (lf 16980386013) (lf 3277149) (lf 16040583343)) (node (lf 68723570860085) (lf 8781695141208057757862) (lf 100066832859176) (lf 68723570860085))) (node (node (lf 122056529363086) (lf 1053962173398220994) (lf 1007715) (lf 16108052592)) (node (lf 97318121824421) (lf 52232641470535) (lf 141303956250849) (lf 97318121824421)) (node (lf 97318390276241) (lf 15101321431) (lf 3187075) (lf 97318390276241)) (node (lf 516143) (lf 1117024664621465768) (lf 15033172020) (lf 516143))))) (node (node (node (node (lf 548871) (lf 105015844192430) (lf 876643) (lf 16107044916)) (node (lf 1318945) (lf 6241755205) (lf 679987) (lf 136355548954736)) (node (lf 8560118005452542083208) (lf 51682885648406) (lf 3162371) (lf 8560118005452542083208)) (node (lf 1080961229026328744) (lf 1843297) (lf 9664102416) (lf 1080961229026328744))) (node (node (lf 13355786375) (lf 1630403) (lf 110016824881924623630434348) (lf 15033172035)) (node (lf 1466531) (lf 7449747535) (lf 16577781975) (lf 1466531)) (node (lf 3288703013) (lf 1843417) (lf 3227941) (lf 3288703013)) (node (lf 30239992635415) (lf 9445746396616225063072) (lf 1597468) (lf 30239992635415))) (node (node (lf 11745239183) (lf 56630687948871) (lf 7584211023) (lf 123159664394326)) (node (lf 30239724216359) (lf 1712209) (lf 8389615675) (lf 30239724216359)) (node (lf 4228259887) (lf 53332555702301) (lf 3293509) (lf 4228259887)) (node (lf 136351858475176) (lf 1892455) (lf 1597603) (lf 136351858475176))) (node (node (lf 1515681) (lf 745551) (lf 62129789599792) (lf 15301697636)) (node (lf 8486322024707362447522) (lf 1080987069898670284) (lf 1153060608667254972) (lf 8486322024707362447522)) (node (lf 3288703017) (lf 53332690034775) (lf 3342691) (lf 3288703017)) (node (lf 8389107757) (lf 136904835916005) (lf 125355600674856) (lf 8389107757)))) (node (node (node (lf 1597575) (lf 34088887386144) (lf 1925347) (lf 13087719478)) (node (lf 6509830161) (lf 14027432133) (lf 2023635) (lf 6509830161)) (node (lf 483373) (lf 999917878962176198) (lf 3252619) (lf 483373)) (node (lf 3959857203) (lf 53332622934096) (lf 117657408552976) (lf 3959857203))) (node (node (lf 891803995215036551) (lf 6778626117) (lf 132507057823917) (lf 15435874371)) (node (lf 24741763391493) (lf 7449862223) (lf 136905775325369) (lf 24741763391493)) (node (lf 7315234853) (lf 6376104027) (lf 3326247) (lf 7315234853)) (node (lf 30239925518358) (lf 1876069) (lf 15435874332) (lf 30239925518358))) (node (node (lf 1187857) (lf 127007486173319) (lf 110620845065368920025317422) (lf 15772336214)) (node (lf 56628540203047) (lf 6510223437) (lf 16980598971) (lf 56628540203047)) (node (lf 7449468967) (lf 12839366271999406604316) (lf 3260747) (lf 7449468967)) (node (lf 4501284810151336230938) (lf 60480052543526) (lf 15436374118) (lf 4501284810151336230938))) (node (node (lf 14631256219) (lf 1794253) (lf 141303419314353) (lf 138553766936676)) (node (lf 22542605918217) (lf 6107619411) (lf 8188182622) (lf 22542605918217)) (node (lf 7583703081) (lf 6510338127) (lf 3342701) (lf 7583703081)) (node (lf 68723570810909) (lf 136904835915945) (lf 131952670539816) (lf 68723570810909)))) (node (node (node (lf 4630814725) (lf 4161142816) (lf 62129722662989) (lf 126456051843126)) (node (lf 15100813457) (lf 15906480325) (lf 2056371) (lf 15100813457)) (node (lf 1925293) (lf 1108007568553951430) (lf 3350935) (lf 1925293)) (node (lf 92484965266054652776169490) (lf 53332488618016) (lf 131951059927056) (lf 92484965266054652776169490))) (node (node (lf 2751602697) (lf 15369609413) (lf 139104127590573) (lf 1597547)) (node (lf 55528088969221) (lf 14966989007) (lf 1153058410315186392) (lf 55528088969221)) (node (lf 12685025453) (lf 4501428942933745877018) (lf 3309867) (lf 12685025453)) (node (lf 1107989974287311026) (lf 55531914428452) (lf 16643981340) (lf 1107989974287311026))) (node (node (lf 7674638256168252850312) (lf 5436399685) (lf 1080995317913600174) (lf 125359358771296)) (node (lf 88859811120685952352403462) (lf 7583965201) (lf 68727664771132) (lf 88859811120685952352403462)) (node (lf 12819243183) (lf 139103322218715) (lf 3211601) (lf 12819243183)) (node (lf 1548349) (lf 131407277777095) (lf 16644333688) (lf 1548349))) (node (node (lf 414364153013288972) (lf 1925327) (lf 8892402629997261095088) (lf 136354877866086)) (node (lf 22542538801160) (lf 14698602707) (lf 141304224751857) (lf 22542538801160)) (node (lf 97318524493969) (lf 123710025195735) (lf 3309935) (lf 97318524493969)) (node (lf 516155) (lf 136905372803241) (lf 548916) (lf 516155)))) (node (node (node (lf 4764803079) (lf 581699) (lf 62129722466349) (lf 136351656640566)) (node (lf 417827) (lf 8707854109071898083468) (lf 1126035161941164210) (lf 417827)) (node (lf 1532067) (lf 136904298930391) (lf 3326231) (lf 1532067)) (node (lf 4026966066) (lf 8302034753247350751392) (lf 11274616860) (lf 4026966066))) (node (node (lf 11342585993) (lf 6912860231) (lf 9298240007368015970476) (lf 16643981379)) (node (lf 88255274378863047984037892) (lf 16040714439) (lf 1153058409375531192) (lf 88255274378863047984037892)) (node (lf 12684992653) (lf 68725987057755) (lf 3309875) (lf 12684992653)) (node (lf 12416639145) (lf 1062977070778040484) (lf 1335348) (lf 12416639145))) (node (node (lf 47832446984211) (lf 4698177544) (lf 62129856946225) (lf 131956428636256)) (node (lf 127004935774343) (lf 132505178595473) (lf 1153060609606910172) (lf 127004935774343)) (node (lf 1450033) (lf 139103322218701) (lf 3293533) (lf 1450033)) (node (lf 4094074925) (lf 9076843046387410583718) (lf 11274838056) (lf 4094074925))) (node (node (lf 122058542678170) (lf 1679437) (lf 1007699) (lf 16643981419)) (node (lf 128104984289447) (lf 52232641470487) (lf 141304157634800) (lf 128104984289447)) (node (lf 132503030833321) (lf 15101321423) (lf 3219847) (lf 132503030833321)) (node (lf 4228341815) (lf 1117024664621449384) (lf 15301640244) (lf 4228341815))))) (node (node (node (node (lf 548883) (lf 4228358177) (lf 1007723) (lf 16643981364)) (node (lf 2214830097) (lf 7315497029) (lf 67076786634802) (lf 138554572243056)) (node (lf 8560118009301034123400) (lf 47834259308566) (lf 3187075) (lf 8560118009301034123400)) (node (lf 1080961229026328720) (lf 53332690051153) (lf 100065222246416) (lf 1080961229026328720))) (node (node (lf 11208351879) (lf 1728707) (lf 110016824868412175078228012) (lf 15033983072)) (node (lf 1859747) (lf 6375989319) (lf 16577781943) (lf 1859747)) (node (lf 4094042157) (lf 2040025) (lf 3211559) (lf 4094042157)) (node (lf 34638307581975) (lf 6913040483) (lf 14362001436) (lf 34638307581975))) (node (node (lf 13892722831) (lf 56630687883271) (lf 7584210991) (lf 125358687682646)) (node (lf 56628003282983) (lf 6510223439) (lf 1007707) (lf 56628003282983)) (node (lf 7449485359) (lf 68725987057693) (lf 3162443) (lf 7449485359)) (node (lf 1531963) (lf 61029808365607) (lf 14362632278) (lf 1531963))) (node (node (lf 1515657) (lf 12175328519692063703106) (lf 62129655382064) (lf 15772450916)) (node (lf 8486285992611741450374) (lf 1008921229322190992) (lf 8255299679) (lf 8486285992611741450374)) (node (lf 3288702993) (lf 6510338139) (lf 3178861) (lf 3288702993)) (node (lf 8389107741) (lf 128108608659625) (lf 126455112319016) (lf 8389107741)))) (node (node (node (lf 13020446854) (lf 4161241136) (lf 2056427) (lf 117659958689846)) (node (lf 1297089471455658000) (lf 14832771277) (lf 2023603) (lf 1297089471455658000)) (node (lf 10994736881380318609442) (lf 1108007568621101266) (lf 3293443) (lf 10994736881380318609442)) (node (lf 3557187603) (lf 53332622934048) (lf 123154966773776) (lf 3557187603))) (node (node (lf 1122313) (lf 5167947781) (lf 139104396091597) (lf 15436636262)) (node (lf 55528357437477) (lf 7449731087) (lf 141303956185305) (lf 55528357437477)) (node (lf 7315365933) (lf 6241869907) (lf 3162411) (lf 7315365933)) (node (lf 34088551759894) (lf 59930162274341) (lf 876572) (lf 34088551759894))) (node (node (lf 7674566190327676371080) (lf 127008023044231) (lf 132507192058063) (lf 131955757547606)) (node (lf 56628540137479) (lf 7583965261) (lf 2072701) (lf 56628540137479)) (node (lf 4228243471) (lf 12839492372788972978204) (lf 3293515) (lf 4228243471)) (node (lf 12819341499) (lf 56631426072614) (lf 1335403) (lf 12819341499))) (node (node (lf 51129505521691) (lf 1925325) (lf 132506789224625) (lf 15435915366)) (node (lf 26940786663433) (lf 5839151123) (lf 8188182590) (lf 26940786663433)) (node (lf 62125695639569) (lf 6376087639) (lf 3211631) (lf 62125695639569)) (node (lf 68723570745373) (lf 136905372803301) (lf 136350717116456) (lf 68723570745373)))) (node (node (node (lf 1105927) (lf 4026925088) (lf 62129722662957) (lf 12214689846)) (node (lf 15100813457) (lf 13758931085) (lf 1859795) (lf 15100813457)) (node (lf 1433763) (lf 15101272279) (lf 3211543) (lf 1433763)) (node (lf 12550856883) (lf 141302345490649) (lf 136349106503696) (lf 12550856883))) (node (node (lf 9731907719) (lf 125358017388738) (lf 130307497500845) (lf 1925315)) (node (lf 29140078338053) (lf 16040730831) (lf 1153058410315186360) (lf 29140078338053)) (node (lf 12684992677) (lf 14967087323) (lf 3326251) (lf 12684992677)) (node (lf 1107986675685277862) (lf 59380406452260) (lf 16912449564) (lf 1107986675685277862))) (node (node (lf 7674638256168252833928) (lf 4765294601) (lf 1076488969238724782) (lf 126458870415456)) (node (lf 96218610196615) (lf 101553901350691461298487312) (lf 563017030879117372) (lf 96218610196615)) (node (lf 11745419407) (lf 16980353243) (lf 3178845) (lf 11745419407)) (node (lf 4094124085) (lf 9076870068535266394310) (lf 16912769148) (lf 4094124085))) (node (node (lf 14966841505) (lf 1794243) (lf 9445818464107209818288) (lf 138553901154406)) (node (lf 26391030841352) (lf 120960776290500) (lf 141304224751841) (lf 26391030841352)) (node (lf 132503030849705) (lf 15101321435) (lf 3342703) (lf 132503030849705)) (node (lf 4228309039) (lf 1080992019110461608) (lf 1597492) (lf 4228309039)))) (node (node (node (lf 2617434119) (lf 680003) (lf 68726792429645) (lf 138550679928886)) (node (lf 811043) (lf 1695823) (lf 16712130791) (lf 811043)) (node (lf 1925307) (lf 15101272279) (lf 3293467) (lf 1925307)) (node (lf 3557179428) (lf 9445746397716005191840) (lf 426012) (lf 3557179428))) (node (node (lf 112711552868493) (lf 6912925767) (lf 1957999) (lf 16644595832)) (node (lf 125905692598437) (lf 13893165199) (lf 2056315) (lf 125905692598437)) (node (lf 15906349229) (lf 53332555816989) (lf 3350935) (lf 15906349229)) (node (lf 136901614297257) (lf 1044961022799544484) (lf 12215148598) (lf 136901614297257))) (node (node (lf 47832446984199) (lf 5369282568) (lf 62129856716849) (lf 136354475212896)) (node (lf 127005875364007) (lf 132506252353741) (lf 1153060609606910140) (lf 127005875364007)) (node (lf 3288719401) (lf 16980353229) (lf 3211615) (lf 3288719401)) (node (lf 4094074909) (lf 9076870068535266164902) (lf 13087604776) (lf 4094074909))) (node (node (lf 999903581619568782) (lf 5436448837) (lf 1007667) (lf 16644923512)) (node (lf 128105521225897) (lf 47834326425623) (lf 141304157634784) (lf 128105521225897)) (node (lf 132503030833297) (lf 14967070935) (lf 9663905808) (lf 132503030833297)) (node (lf 4228309039) (lf 1925227) (lf 15435874356) (lf 4228309039))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228259873) (lf 1941739) (lf 16912449588)) (node (lf 53328528777233) (lf 7315628109) (lf 2056439) (lf 138555109113976)) (node (lf 8560118009301034107016) (lf 51682885550102) (lf 3195139) (lf 8560118009301034107016)) (node (lf 1466419) (lf 53332690051105) (lf 9664225296) (lf 1466419))) (node (node (lf 13355835527) (lf 1859779) (lf 139104396091621) (lf 15301640259)) (node (lf 1351717) (lf 7449731143) (lf 16577650871) (lf 1351717)) (node (lf 7315267629) (lf 16711950553) (lf 3227943) (lf 7315267629)) (node (lf 34088551858214) (lf 106993846205060452603936802) (lf 15033171996) (lf 34088551858214))) (node (node (lf 11745222791) (lf 127008023109831) (lf 7449927759) (lf 126458199326806)) (node (lf 56628540153895) (lf 7583965263) (lf 1007675) (lf 56628540153895)) (node (lf 4228243495) (lf 68725718491165) (lf 3195211) (lf 4228243495)) (node (lf 4228358203) (lf 61029808136231) (lf 15033720928) (lf 4228358203))) (node (node (lf 118759605141640) (lf 1695949) (lf 141303419363565) (lf 131956697071716)) (node (lf 1384489) (lf 1080978823360118928) (lf 8255299647) (lf 1384489)) (node (lf 7583703085) (lf 53332690001999) (lf 3260781) (lf 7583703085)) (node (lf 33538661785629) (lf 136905372803303) (lf 11275165736) (lf 33538661785629)))) (node (node (node (lf 2483101701) (lf 4161241120) (lf 1941613) (lf 123157516910646)) (node (lf 1319057) (lf 15906513101) (lf 2056419) (lf 1319057)) (node (lf 1433773) (lf 1108004270019068102) (lf 3318163) (lf 1433773)) (node (lf 3959873587) (lf 436900847076114464) (lf 126453501706256) (lf 3959873587))) (node (node (lf 2751537159) (lf 6778560517) (lf 139104396091565) (lf 876611)) (node (lf 29139809902597) (lf 4058707078566841466894) (lf 141303956185273) (lf 29139809902597)) (node (lf 7315234829) (lf 8255152219) (lf 3195179) (lf 7315234829)) (node (lf 105015777091763) (lf 59380406698052) (lf 1925148) (lf 105015777091763))) (node (node (lf 7674638247921714299016) (lf 963883583311200390) (lf 132507191861423) (lf 136353804124246)) (node (lf 88858040197222780681601030) (lf 7584096337) (lf 68727664902236) (lf 88858040197222780681601030)) (node (lf 7449600047) (lf 12839492374438441746460) (lf 3342667) (lf 7449600047)) (node (lf 12685107355) (lf 60480052314150) (lf 1925283) (lf 12685107355))) (node (node (lf 33537319477261) (lf 1695939) (lf 9445818464107210014928) (lf 15772467302)) (node (lf 26940786647049) (lf 1761491) (lf 8188051518) (lf 26940786647049)) (node (lf 7583703057) (lf 6376054863) (lf 3244399) (lf 7583703057)) (node (lf 12685099180) (lf 132506789388457) (lf 138549740404776) (lf 12685099180)))) (node (node (node (lf 1543577607) (lf 1597507) (lf 68727060930637) (lf 15772074038)) (node (lf 303139) (lf 15906611405) (lf 1859763) (lf 303139)) (node (lf 1532079) (lf 16711885015) (lf 3277079) (lf 1532079)) (node (lf 102266796662946) (lf 141302345441441) (lf 138548129792016) (lf 102266796662946))) (node (node (lf 92918464454791) (lf 1630279) (lf 139104127393965) (lf 16107044931)) (node (lf 55528894341157) (lf 14027448463) (lf 1153058410315055288) (lf 55528894341157)) (node (lf 11611185293) (lf 14698569883) (lf 3309873) (lf 11611185293)) (node (lf 1107989974287311014) (lf 130307766132933) (lf 11275624488) (lf 1107989974287311014))) (node (node (lf 1812127763) (lf 5436399625) (lf 1974385) (lf 15033262176)) (node (lf 100616656707719) (lf 132506252353743) (lf 68726725247036) (lf 100616656707719)) (node (lf 16040452263) (lf 15101305037) (lf 3195229) (lf 16040452263)) (node (lf 8389107771) (lf 9076870068535266394278) (lf 11274715176) (lf 8389107771))) (node (node (lf 104464343318670) (lf 1925339) (lf 9445818463007429755056) (lf 16107044971)) (node (lf 26391030824968) (lf 1761367) (lf 141304224686305) (lf 26391030824968)) (node (lf 132503030849681) (lf 123710025162959) (lf 3252619) (lf 132503030849681)) (node (lf 516151) (lf 1117020816129425576) (lf 14362001460) (lf 516151)))) (node (node (node (lf 4764917767) (lf 811075) (lf 68726792429613) (lf 14362001475)) (node (lf 1351843) (lf 5436465223) (lf 16712130775) (lf 1351843)) (node (lf 1053944579064430754) (lf 16711885015) (lf 3293473) (lf 1053944579064430754)) (node (lf 4026966052) (lf 9445746397716005126304) (lf 12214255644) (lf 4026966052))) (node (node (lf 13691617421) (lf 5839052807) (lf 7584211047) (lf 16912449603)) (node (lf 94569275629730) (lf 16040845519) (lf 1024123) (lf 94569275629730)) (node (lf 15906218125) (lf 68725718605853) (lf 3178821) (lf 15906218125)) (node (lf 16711622839) (lf 1062975421309026468) (lf 548899) (lf 16711622839))) (node (node (lf 1252030384766599174) (lf 5369266184) (lf 62129789829200) (lf 138553498501216)) (node (lf 127005875298439) (lf 123709085556881) (lf 1153060609606779068) (lf 127005875298439)) (node (lf 62125695688745) (lf 1135030266232520908) (lf 3318163) (lf 62125695688745)) (node (lf 8389107765) (lf 9076870067985174806694) (lf 117659019165736) (lf 8389107765))) (node (node (lf 122058542678158) (lf 6241787981) (lf 811091) (lf 16912449643)) (node (lf 6789194545579406164104) (lf 52232641372183) (lf 141304157569248) (lf 6789194545579406164104)) (node (lf 132503030800529) (lf 14967038159) (lf 10939924496) (lf 132503030800529)) (node (lf 12819325111) (lf 893035) (lf 876596) (lf 12819325111))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6da344c23d0601 0x13ba0d8c1b1091a 0x11ec27741b7897e 0x1a3611e83068d17) (w 0x1236246849707ad 0x8d2347c43f09d9 0x132426d82f5084e 0x11f40d4469185e2)) (q (w 0x9e234ac4ef0d27 0xc0a34bc37b06ea 0x6240d446998906 0xc2c24583108d37) (w 0xc460ca806a8617 0xf2234ec09100cd 0x15ec2a3469f874a 0x159e2b885668d43))) (q (q (w 0xc32351c3230bc1 0x11ec27546a586f2 0x1812354c3010d4f 0x13ba355c5d70382) (w 0x145402f46ad83ee 0x16cc0e0859a8d5f 0x1ace28a80608d63 0x5260a68149034d)) (q (w 0x13aa0a6c1890339 0x109c27146b588fa 0x143e28785188d6f 0x994299855f0a99) (w 0xab43544519821a 0x144c29a42a98552 0x1a2c18042ad821a 0x1ae606b81b08a6b)))) (q (q (q (w 0x17c235dc4810765 0x146a35ec5d70376 0x1afe02f851b8a26 0x32360c131023d) (w 0x138a31ec5d30c7a 0xde418546c3881e 0x1b1e26284ee8d8b 0x1b2624584990369)) (q (w 0x6d2365c35b0731 0x14cc08646cd830e 0x1b3e21f84f08a67 0x28c2de84a70369) (w 0x2c40cf46d18142 0x1b5620884d68da7 0x134a36bc1890335 0x12fc26946d9868a))) (q (q (w 0x1b7604182148db7 0x69a36fc1bf0be1 0x2c40cc46e183ee 0x994350856c8dc7) (w 0x962373c44b0dcb 0x11f435646e98452 0x1422375c3690dc2 0x1bb600385310aee)) (q (w 0xee41de81390875 0x1bc620784648ddf 0xc02379c4790761 0x74c10846f586d2) (w 0x69a37bc4e909c2 0x2c41d946f98312 0x1e40e882028df7 0x144c28846fd80fe))))) (q (q (q (q (w 0x144e05880f08a23 0x133a37fc195023d 0x7dc37c4701897e 0x1c160ef819a8e07) (w 0x1c1e30884110c31 0x852384c2cf0725 0x1064268470b83be 0x852387c1df0e1b)) (q (w 0x116c268471182b6 0x1c561be830c8e27 0x14262858509000d 0x6ca285c2ad0ae9) (w 0x1bfe05080dd0dfe 0x962376c6ed0219 0x14c40864717859e 0x1c6623c83ae8a63))) (q (q (w 0x144a2a4c54904c9 0x10cc1dd471b82d6 0x1c7e23e84ee8e3b 0x140c00347218dc2) (w 0x88c12745038a0a 0x112c0f9850a8a0b 0x142e27584ef029e 0x3ca391c1df09a1)) (q (w 0x11f426940f38162 0xbdc12747258336 0xda42ef424f8446 0x1ca61b4838c8e4f) (w 0xa411180a10019 0x1cb604780528e57 0x12e2397c31f0971 0x1cce0df8731864a)))) (q (q (q (w 0x14a39ac1dd0b61 0x70439847378076 0x85239dc49d0e73 0x23c033473d82d6) (w 0x1d060f5819a8e7f 0xe323a1c411099d 0x1d1e1a287458112 0xc943a4c2ef0619)) (q (w 0x1d36111800c8e97 0x157613286a10ab9 0x1c22108c16f0421 0x1cda350c089068a) (w 0x1114275470982fe 0x1d3e25f86ac8e6f 0xc94259475186d2 0x1d5624e84b28ea7))) (q (q (w 0x6ca3abc2d308c9 0x12041d84759837e 0xf223aec19d0eb7 0x14a3afc30508fe) (w 0x10fc27547618086 0x1d9619084b68ec7 0x12741f183a907b5 0x1da611982f48ecf)) (q (w 0xf2a3b5c2d30b05 0xaec229476d874a 0x111c22485188edf 0x1dce23f83cc8ee3) (w 0xf3a3bac02100cd 0x11e41e44777887a 0x1dee1b083a08ef3 0x1a5a3bec4bf09d5)))))) (q (q (q (q (q (w 0xe8234bc5f50c02 0xde41d0477f85ae 0xb5c1bb83a08f03 0x1e1620884d08f07) (w 0x1e1e21e823707bd 0x12e23c4c1f1036d 0x97a3c5c49d07c6 0xc123c6c03305a6)) (q (w 0x109c26e478f8ee6 0x1e4e11e83048f23 0xfa0a9c1530d81 0x144400342998532) (w 0x1b06019825e8a23 0x118a3cac0df0369 0x6c23cbc2d3087e 0x1e6e060879983e2))) (q (q (w 0x164a3cec43f08c1 0xf323cfc16b02d2 0x1e8e11e87a1874a 0x13b23d2c1a10da1) (w 0x123c1df47a7897e 0x28407147a989b6 0x65e051819681c7 0x94222ac40908a9)) (q (w 0x88411a42238446 0x38605080e0846b 0x114a072c0a101c9 0x101c21c42518812) (w 0x10ee203843a8873 0x1cba05fc09f017d 0x27c0a94453893e 0x1cbe204876e82a7)))) (q (q (q (w 0x108a212c3ff0849 0xffc210442387fe 0x33e04c80ce8843 0x342069c09901a5) (w 0x26c0c940998132 0x64e10c823081a3 0xe9a118c4010895 0x25c05d43a78806)) (q (w 0x112e25087588177 0x1a4237fc4a50dfd 0xdbc154469184ea 0x1d6620087708553) (w 0x1a286c50d000d 0x14b408640078a0e 0x436297810c8a0f 0x992068c53b01a1))) (q (q (w 0x151c132452d8a8a 0x14ee2a582648a5f 0x9922a2c54d04c9 0x158c1d342658a9e) (w 0xe9e2b083a68a8f 0x14b2283c5790a0d 0x15ec2ab452d8af2 0x1e2bd80068a97)) (q (w 0x14ba086c57b0219 0x15dc291452f8af6 0x149e2bb85268a47 0x14ea2a0c5770a81) (w 0x157c28e453b8ae2 0x147e2af851e8a3b 0x156a2a1c55f0a85 0x157c286454d8abe))))) (q (q (q (q (w 0x15162af85448a1b 0x1482295c53d0a55 0x14f429c45218a7a 0x14f631a800c8a73) (w 0x32137c26f0019 0x8840064225844a 0x153e319800c8443 0x3210bc2170019)) (q (w 0x9a40064227844e 0x9d613a800c84d3 0x322abc5dd0019 0x1904006455b8c52) (w 0x158631c800c8abf 0x322b1c6210019 0x18b400645718c16 0x15e6312800c8aef))) (q (q (w 0x322bdc5f50019 0x168c00645898b12 0x168e2e18278801b 0x168a005c00b04f1) (w 0x173c29e42798b9e 0x153e2e6854e8a7b 0x89a10bc5c1042d 0x2742a34227814a)) (q (w 0x27604e83a68a8f 0x156a1d3c5b70aad 0x17542af45578b92 0x157e2e885608ab7) (w 0x15c22b0c5c50ac5 0x172c2bb45638b7a 0x15de2e385788ae3 0x16222bcc5bb0af5)))) (q (q (q (w 0x1664006457b8afe 0x15fe37f81b0801b 0x1d722c4c26b0d21 0x1aec0cc45a38162) (w 0x77c2da45c38162 0x62c37645cf83ba 0x66c05785dd831a 0x2c31e45f5833e)) (q (w 0x77410a460b8cfa 0x36425283da8c43 0x132c0bd81ee8c4b 0x109c27184db08ee) (w 0x4f426f462987de 0x10443ab413d8872 0xa1428c443982de 0xec41d983ff024e))) (q (q (w 0x18ce11e85fc8c5b 0xc1c176823f0a11 0x5bc10946358606 0x77c0f2859c8c73) (w 0x4f609e84da8c83 0xf5a1ccc2d70731 0xce41c6469181b2 0x1e1423e86e28dff)) (q (w 0x1dbe21e84ec8ebb 0x1dc624784bd07be 0x97a3d5c4c70d59 0xc5c25b47ad859e) (w 0x32437647af893e 0x31c1e546ed818a 0xf7a3d8c3a5087e 0xd9436347b384a2))))))) (q (q (q (q (q (q (w 0xffc20084608d8f 0x15142b484248f6b 0x1ee60c881a88f6f 0x6a23ddc3650719) (w 0xb407b47bd8906 0x1f0602082208f7f 0x13ba3ddc33d0f75 0x31c1e647c386c2)) (q (w 0xe9421f83c88f8b 0x1f2623e81a68f8f 0xffc20284d10cfd 0x1f3625f87848f97) (w 0x12123e7c405099d 0xdfc18547d1831e 0x1f5626184d28fa7 0x1f5e0a1814509d9))) (q (q (w 0x1f660a1814509e1 0xffc29685650845 0x1f5a3eec1270fb7 0x1f260a181410f92) (w 0x108a3efc52d0aa1 0x12041e647e1824e 0x1f3e1ff87ce8fc7 0x1f523f2c12509ad)) (q (w 0x1c6426747e783ae 0xf323f4c41d04fa 0xe941d847eb803e 0x1fae00e87ea8fdb) (w 0x15223f7c3a5075d 0xa1c1da47f1858a 0xab42b547f38506 0x13aa3f0c3ff0fc2)))) (q (q (q (w 0x13ba3fac4050802 0x1faa3fbc1f3098e 0x74c10747f9874a 0x1ff620784da8ff7) (w 0xdac1c882a309d5 0x107c09284d08fff 0x20060f9820e824b 0x49620f86f30249)) (q (w 0x1f92379c00b0aad 0x37c0dc47e5824e 0x20160f884ee9007 0xc2a403c09f0441) (w 0x202e11b880986c2 0x11d2406c56f0461 0x131c276480f82fa 0x203e21e880e9023))) (q (q (w 0x1082409c0c10371 0x8c240ac5450ad2 0x75c40048178aea 0x5740b185329003) (w 0x192c005856082bb 0x206e253830c9033 0xc2a40ec7f70a31 0x132c26e481f846e)) (q (w 0x208e1a2838c9043 0x20961a281e509a5 0xd961b583650a89 0xe423e2c3a50f89) (w 0x7dc34a482785a2 0xf540ab80e08d2b 0x10741d7482987b6 0x149c04c482b8456))))) (q (q (q (q (w 0x20be1498234905b 0x20c610d821904b1 0x32e0fa80cb034d 0x7d6151829f0791) (w 0x88a419c28b0c15 0x2621e9c3d30576 0xfc028483580ba 0x20e606081b0906f)) (q (w 0x12da41dc43f0ef9 0x1044230483d89ea 0x210627b84da907f 0x20f2421c021074d) (w 0x136a422c3270942 0x12943ca4847884e 0x1a9618e86a48f2b 0x12da424c2cf0721))) (q (q (w 0x1b24187484b89e6 0x210e4218066909b 0xc3c18682b90445 0x214601a873e909f) (w 0xa9c22284c70a31 0x214e18084f109de 0x3043b9c7730d11 0x6dc42ac1f10362)) (q (w 0x1cac1eb4857847a 0xea41dd472b87aa 0x216e1f684b490b3 0x21761f183a90771) (w 0x1e8a42fc2ef061d 0x13cc42d48618182 0x218e161847490b7 0x12741f183a90e55)))) (q (q (q (w 0xaa615482ae90cb 0x138a157c4430472 0x1f9410a486786b2 0xea424d47e583c6) (w 0x1d760ef875c90d3 0x21ae10c821b04b5 0x13b2436c0910739 0x1bd430f47138e26)) (q (w 0x86410d871690df 0x21c60fb820e8e2f 0x21c2439c1dd0112 0xb0c418487583a6) (w 0x21e6049839a90ef 0x1bd243bc8770735 0xe6a43dc21d0436 0x86c182487d8586))) (q (q (w 0xb412d487f843a 0x220e10c821b1103 0x624442c1dd0335 0x222615b807e910f) (w 0x1bea445c4a3061d 0x2fa10cc21f0432 0x77410741398272 0x223e0fb820c911b)) (q (w 0x224618682b9061d 0x87410d86f50c45 0xf9c25948938122 0x7dc2764895893a) (w 0x1d561f18754912f 0xc2a44cc1f70d1d 0x127c3a542498492 0x10d621a80be8e97)))))) (q (q (q (q (q (w 0x226e0c481f70351 0x226244ec87b0c3d 0x31c3754899897e 0x5fc020872c913f) (w 0xb4416785870c6e 0x13c2396c0390586 0x21410948a183ee 0x229644385a09147)) (q (w 0xe8a43bc09110ed 0x2c10b48a78122 0x22ae04282149153 0x22a2410c4271041) (w 0xc0430f48a98c62 0x87410d836106f2 0x182445285f2915b 0xbd424884da8c13))) (q (q (w 0xe6a452c28b051e 0x2441d048af8122 0x1d060c487409163 0x118a386c1e30e19) (w 0xc32459c16f05a6 0xfac25c48b585e6 0x22e60b58462916f 0xc7c45dc1c10971)) (q (w 0x11c245ec49f07d6 0x224310444f889e 0x230601c8216917f 0x1c52461c0e107ad) (w 0x6fc25c471585e6 0x231e0f881b8918b 0x18243a4c4a70e91 0x232415c885e9193)))) (q (q (q (w 0xbd215cc609094e 0x22a4179830d066a 0xae630484a70572 0x18fc464c1eb0db5) (w 0xbd42d0833906ba 0xae615c82ef0be6 0x12541de81390771 0x3a445f86228273)) (q (w 0x18ac31f83cd06b2 0xef420783a909aa 0x67c23e80a70782 0xce410f821b0336) (w 0x176c17a85a103ba 0x4e430485f30376 0x227226ac6090376 0x1a7215cc6230572))) (q (q (w 0xae644182b909aa 0x135603380950b0d 0x25441882d30b0d 0x230403387170c46) (w 0xcc26a8622913b 0x176c4358717005a 0x23c2c344d5913a 0x21ac016803300ce)) (q (w 0x135431b83ef0bb6 0x1bc427042b98572 0x161e042862089ab 0x6e4378c1f10419) (w 0xf3431584a501be 0x67c0c380eb01de 0x85c2d081dd0336 0x176c10f821b10d6))))) (q (q (q (q (w 0x182415c85f30376 0xc6443786228573 0x1c5e10e821b0646 0x129c0dc42b98572) (w 0x227619284b690df 0x6ec2f982190bb5 0x20c37f48c18c12 0x85c011806705ea)) (q (w 0xbbc186830f06c2 0x230430484a70632 0xae4313887b0c3e 0x230601482228dff) (w 0x19a465c16901ed 0xbd2466c86b005a 0x6ec34e48cf86b2 0x182444182190bb6))) (q (q (w 0xae431386ff0c46 0xae637f86230646 0x17ca37fc0d90369 0x8c42642b98572) (w 0x19a426c4a70042 0x1cca441c8831126 0x61c0cd47338942 0x17cc469c1b311a3)) (q (w 0x20c304820f03e2 0x23363208717119a 0x129c30f87171105 0xe6a441c609119a) (w 0x224c19c862306c2 0x187c36d86f50602 0x182410e821b094e 0x18ac0f888029127)))) (q (q (q (w 0x3bc0c383cd041a 0x85c0cf819b01d6 0x17cc0ef821f0436 0x220c0dd85db10d6) (w 0xb0c0ef88930c12 0x852077c5f31062 0xe2428787e702ba 0x21fc180805f070a)) (q (w 0xc8c18c86230c3e 0x176c0ef883101de 0x86c44181bb0be6 0xc31785bf043a) (w 0xe30481a1000a 0x22b41ac871710ed 0x176a001c0030c7e 0x189c10b82190e5a))) (q (q (w 0x22a404482330722 0xdf41b0837f0b42 0x187c25382ef061a 0x182410e821b0dea) (w 0x1c5c00186230572 0x93411240038be6 0x16251830b061a 0xf5c1ec84a30a09)) (q (w 0x86619084b281df 0xeec09ac135017d 0x1adc26d848f0437 0x33a10ec4f3084e) (w 0xae61e483cd0296 0x1aa1c4c3a90c49 0x17740cd45bf83a2 0x16fe2df80788bbb)))))))) (q (q (q (q (q (q (q (w 0x187e25f81eb0db1 0xe22317c31d0615 0x14bc357438987ca 0x1b661b488568c7f) (w 0x14a38bc3390db5 0xc0a396c2e1012a 0x13d43d748318d4e 0x21ae0e984e090af)) (q (w 0x118a43bc28504b1 0xda4275487f859e 0xaec2824883897e 0xf9c398489387ae) (w 0x6f425c48a9893a 0x7740cc48ad8942 0x1b0e0e986c2919b 0x16e404b809b0339))) (q (q (w 0x26e0df8844812f 0x1d822dcc4a11189 0xacc1d1417382e6 0x211613f834c8ec3) (w 0x1ffc14f847b0de9 0x25417083a0918b 0x27610f809c91ab 0x1caa2a3c21f0a8d)) (q (w 0xa34452472b893a 0x21a624e8868914b 0x162246bc4a710bd 0xffc3db458986aa) (w 0x1dc624387708f6f 0xaba092c1230249 0x12241ee42af86de 0xfb410e43d987b2)))) (q (q (q (w 0xf7613f87e8843b 0xaba3f4c3690d11 0x2c40a642af858e 0x1bee1d286fa858f) (w 0x67212ac2550765 0x6f425a48d98172 0x5f423b44b58942 0xa4c2714477885e)) (q (w 0x2376161825c91b7 0xf2225ac3f30969 0x23861d288df847a 0x33a379c6650de5) (w 0x1ac04048e38032 0x16c0c881aa8103 0xb3c16885928357 0x1d863b0839c91cb))) (q (q (w 0xcc619683310715 0x239e0a0814b08c5 0x134a474c315119d 0x7403048eb83c6) (w 0xc2a030c1a9034e 0xdb427548ed8046 0x24c03c48ef898a 0x1a4e34984ec80f3)) (q (w 0x25c1b6836f0a31 0xe4413f838c91e3 0x127c27984b291e7 0x142e04b850a91eb) (w 0x17d23acc0970eb1 0x25c37645f5812e 0x18b604b862c8ddb 0x1a281c0970a05))))) (q (q (q (q (w 0x25c2884007812e 0x142604b85088a23 0x14ca286c0970a19 0x25c1564533812e) (w 0x14c604b8530855b 0x432283c0970a0d 0x25c31a410d812e 0x207604b881c8c6b)) (q (w 0x57228cc0970a31 0x25c3f0415d812e 0x214e04b88528fc3 0x1b6a04bc0970bb9) (w 0xfc445645dd83be 0xc9418c864e91ef 0x110c223867091f3 0x12d627984b491f7))) (q (q (w 0x23f628685290131 0x211447fc53b0ab1 0x90612083cc9203 0x8fc11885090add) (w 0x240e34486f5054e 0x6d2482c4a911f1 0xf941eb4907891a 0x3fa484c3a901b2)) (q (w 0xec033490b8076 0x14c429380ce921b 0x244618d883c921f 0x15da489c36909e1) (w 0x99248ac6590016 0x8e412c49178a22 0xa4446d4919858a 0x236e058819c8523)))) (q (q (q (w 0x1aa48dc49309b5 0x15541a54337866e 0x8e4180434b8a5a 0x1c357491d86de) (w 0x43c08b81ee8d5f 0x248605b8198923f 0x248e1b383630a91 0xe6a492c1450461)) (q (w 0x1bfa493c297051e 0x12fc34746ff894a 0x24ae06c83de9253 0x24b6203840d09b9) (w 0x1412497c4a51211 0x129434849318046 0x1be4075814c8d23 0xf5c01483d49267))) (q (q (w 0x1a0249ac40b0812 0x31c37c4937925a 0x24ee21f883e9273 0x146240fc81f079d) (w 0x31c07a493d8832 0xbbc253849a927f 0x6e24a0c40b081a 0x2c43004943894a)) (q (w 0x251e1a285ae928b 0xeea4a4c3bb0cc9 0x101c089894b817e 0x16c181494d8816) (w 0x25460138080929f 0x14124a9c2ef0d49 0x134c19c839b06f2 0x9cc30081df012a)))))) (q (q (q (q (q (w 0x44c0c1818105c2 0x93a4aac4bf0232 0x2554340424f84e6 0x101c170846f09ee) (w 0x24d408981810306 0x16ba4aac4090232 0x7dc106895783ca 0x56c4aa84a50c2e)) (q (w 0xb8423784f70d02 0x6040c18409080e 0x1bf24aac1190226 0x9410983610106) (w 0x185c07081f70e9e 0x102c1ea83d9094a 0x11bc27b868102b6 0x60c204840705c2))) (q (q (w 0x256608c81130302 0x14144adc0270df9 0x9cc08c84a50946 0x93c18e864a92bb) (w 0xe541cb895d126a 0xb84237895912aa 0x6040c184070812 0x202127c1190226)) (q (w 0x80c0708381004a 0xf541ec84a50946 0x9dc139811d0812 0x20608c824f0816) (w 0x474101827712a1 0xe0406080ef0232 0x9cc20482f70dd6 0x93c32c840b04ee)))) (q (q (q (w 0x230a127c6170102 0x93c32584a3049a 0x20420581190812 0x2c44a686648103) (w 0x17a40ad80f10c02 0x20425283d70182 0x24da040c4090816 0x56c10a81d303ca)) (q (w 0x19641bc88d4849f 0x11ac0c0824f0112 0x46408981830102 0x3c2127c3190b5e) (w 0xde43174381928a 0x17a44a280f6872b 0x77c49b43978cca 0x1abc18246eb83a6))) (q (q (w 0x1bac0cc8483031a 0x25140d086310c02 0x141400a83970062 0x17a40ad8273046e) (w 0xe02182c64b0cca 0x93c18283df0182 0x56c2058409094a 0xf84332846b0bd2)) (q (w 0x46408981830102 0x185c0ad888e849f 0x255c340424f849e 0x93c0e9892d060b) (w 0x44c0c1808108d6 0x102434840818232 0x7742d7424f8816 0x56c1cbc20d0703))))) (q (q (q (q (w 0x1802348c1f70c02 0x235610688c38702 0xc32474c2ef11d1 0x7c446a49378d92) (w 0x36412780fd0362 0x2040ad86910c2e 0x1024252892a8103 0x32c28c424f8816)) (q (w 0x1314140812d03ea 0x118c408847d08f2 0xff421f868f0f3a 0x204337815b0c62) (w 0x2142d7492b83ee 0x24ac33c817f0b22 0x56c0fb888f0426 0x1a3c23c88de9257))) (q (q (w 0x5fc33c8955887e 0x2566040866f0b22 0x9624aec1bb0361 0x185a11dc23b03ea) (w 0x8340f8895d03ee 0x6b24afc15b0702 0x4b41d8496185fe 0x257c30049638252)) (q (w 0x25960ef820c92bf 0x1a224b3c43f10fd 0xec39f49698d16 0x25ae0ef888e8e7f) (w 0x185a4b6c0c70a25 0xc8c32c496f837e 0xf044a2866492e3 0x3dc12d80a70452)))) (q (q (q (w 0x77c0cf4945880e 0x1e844a449738c02 0x25144b980a701d6 0x19bc0ad840b080e) (w 0x8dc36240eb8102 0x2bc0cc40eb81d6 0x1abc30086c583be 0x120c23f82ed0fd6)) (q (w 0x18c4183874f0602 0x1b6a4a2c0810cde 0xd841cd833912ae 0x23c0c182e1128a) (w 0x46408981810bd2 0x19bc075864b047a 0x13dc34089710102 0x102420382e108de))) (q (q (w 0x44c0c081830cb2 0x3ae4af85e90232 0x1f8e06387e30dc1 0x251617784a70d49) (w 0x230e0ad88c30429 0x25340cc80b10cc9 0x81443781870c02 0x230c46a85e903e2)) (q (w 0x1aca461c95f02b6 0xbc0188191000e 0x7dc49f81ad0dc2 0xbdc4618617018e) (w 0x20433785e90c62 0x3da0c8c15b12be 0xc430086b3815e 0xbb43f586310d5e))))))) (q (q (q (q (q (q (w 0x1a2418387e308fe 0x6443258369047a 0x204337815b01d6 0x1992075c95f0bd2) (w 0x8f43b941918f46 0x91402e878e8ee7 0x230e4b686008f1f 0x25bc040866f02b6)) (q (w 0x60c1f686650bd2 0x24fe07581190226 0x185a4a4c4a10ec9 0x24fc3e2c9490f8a) (w 0xfb4332846b0bd2 0x4640898183047a 0x24fe040866f01d6 0x7c41b4868b0de9))) (q (q (w 0x8f444f86170362 0x24fc32c80810cde 0x227c30b81bf0bd2 0x204337893f0cb2) (w 0x6fc3d7493f8bd2 0x464089818308d6 0x24fe49f864b01d6 0x56c49f88c30c2d)) (q (w 0x19942f480810cde 0x464089818307da 0x21fc32c48c381d6 0x56c49d86811222) (w 0x10fc1f8866501fa 0x3ac46183f30cf2 0x244624f80810cde 0x7c40fb81b10c2d)))) (q (q (q (w 0xfc447086649277 0x230c1f98679087e 0x230e040866f01d6 0x230e46189110c95) (w 0x1802488c0830425 0x24fe2f481f71272 0x10341fb87910609 0x44c0c1846b0102)) (q (w 0x8340e980eb0232 0x66a182c8c302b6 0x6e40c386010dd6 0x60c235830503e2) (w 0x129c07581190226 0x2352182c6910c2e 0x56c18280fd1276 0x2242d7430581d6))) (q (q (w 0x1a02348c6590b5f 0xe8c19c83590db6 0x85404186910646 0x11ac23686eb02b6) (w 0x2562236c0eb0c02 0x60c02580fd0f32 0x464089846d030a 0x12e182864b01d6)) (q (w 0x3ae1ac81ef09c1 0x1c8207ec92b0c2d 0x31c0fb87e312c2 0x185c4af85e9030b) (w 0x192c040866f0096 0xa446b404b860a 0xeea182c0e501c6 0x102c20380fb01f2))))) (q (q (q (q (w 0x13a446a40f98096 0xf341e7847f0602 0x12c060815b047a 0xc22236c0810cde) (w 0x129c06b822306f2 0xc5418282ef04e6 0x3f408c80810096 0x12c08c8315060a)) (q (w 0x3f6236864b0102 0xe4427e83390ded 0xb44045846f0726 0x19e40bf859105ca) (w 0x3e4332876d087e 0x9b4204840d01f6 0x3040ad840704e6 0x3f432c84a90096))) (q (q (w 0xc1207ec0810cde 0x11b432580fd0632 0x3f602580810232 0x642136c2ad0ae9) (w 0xc7c45640f981f2 0x24ac30b804b01f6 0x192a07dc0fd0cfa 0x20433780fb01f2)) (q (w 0x12ea07cc04b0182 0xc9442840fb864a 0x44c0df80e50302 0x12c08c80f901c6) (w 0x12e07e867d0102 0x382040c3170609 0x38624e83d7126a 0x24b408e811303dd)))) (q (q (q (w 0x2c43f640e38d02 0x46420480e081f3 0x104407c40e18816 0x17a4300894d0cca) (w 0x38c0e080e10cde 0x102402584710cf2 0x1342025c1bf080e 0x12c07d40e1897e)) (q (w 0x1ccc45086168097 0x1024395866f087e 0xda427986790816 0x13d432c84530c96) (w 0x25b433240e38096 0x17a44a6860102d6 0x38c0df81c10c2e 0x1cac33784f30cf2))) (q (q (w 0x38e20584090096 0x185a07dc3691091 0x38c34087330e9e 0x3f6229864b06d2) (w 0x185a0c8c0c70e05 0x3f40df81c1127e 0x102c204872b0cde 0x19bc44c861681fb)) (q (w 0x13e433c849d0942 0x1a0402580fd0cb2 0x77c3e642e581c6 0x13e433c8601060b) (w 0x38c34080fd0cb2 0x22ec4a6404b8096 0xc9c172804b0cca 0x67a025c0fd0cb2)))))) (q (q (q (q (q (w 0xda41c540e3814e 0x2382172c2cf01fb 0x1ebc3254453887e 0x19941f5866f08a6) (w 0x12c1f9867907e2 0x30449d892888db 0xd7c17a44718eda 0x22c486859086bf)) (q (w 0x8dc3e3467d8106 0xe441b0830b0d23 0x192c16783f10cca 0x1964256867d01f6) (w 0xfcc33c846d09ea 0x12c2f483eb0cde 0x11b4238868088db 0x19bc3328679087e))) (q (q (w 0x17a41f583f107e6 0x120c344446d8096 0x12b606387a288e3 0x227c30b84a11139) (w 0xf9c337864b08da 0x196233ec04b0cf2 0x192c11e867d0f8a 0x19941f3866f08da)) (q (w 0x1ebc33c804b07da 0x13cc4a386808cfb 0x19e433e84f90cb2 0x1bdc2d7838c8def) (w 0x19f427c865906d2 0x24ec3e146f78cf2 0x39c08c80810e96 0x12fc02583e708da)))) (q (q (q (w 0x19e433e84f30d02 0x2542040c6f70c96 0x214429e467d8406 0x1c6c30045918b22) (w 0x7dc30b81b10182 0x84c040846d03e2 0x204236816b0cca 0x5ac4b3866e8def)) (q (w 0x1bda3e2c08108da 0x1bde02587c507c6 0x105620a84130a31 0x180237bc5af0ded) (w 0xc9c41e86810eba 0x20437b86590cca 0xb3423247c588da 0x19bc3d886168f9b))) (q (q (w 0x11b4040849d0942 0x16423e2c7c50cca 0x2040b5866f0f2e 0x1bdc32c832708da) (w 0x20602587c507c6 0x19ba236c0270445 0x7042f483e71272 0x185c300804b03ee)) (q (w 0x8322c8c081037e 0x164433c86f782d6 0x17a430081f70dd6 0x12bc0df81c10c2e) (w 0x662025c04b0102 0x111c27540818316 0xc541cd459186d6 0xdb418046eb86f2))))) (q (q (q (q (w 0x15923e2c23d05d6 0x1bb41e645078a0e 0x2b40b180f6913b 0x1f7e3ef82d4915b) (w 0x1e8606482450f41 0x185c0c389410c95 0xcb435684850d12 0x2042196c38d065e)) (q (w 0x5ac232481183e6 0x230e0f886f69177 0x235626181d909a1 0x93a486c3410a31) (w 0x138a127c66f046e 0x6c2495c33903a6 0x59c106492d81b2 0x118c093845e926b))) (q (q (w 0x24fe11582589277 0x14624a0c27d0a31 0x434292494782c2 0x254604c818f1293) (w 0x105c267827f08bd 0x25264a4809892af 0x7cc2994959888a 0x1de4347495f83f2)) (q (w 0x2586042820e8ef3 0x3d402e800f0a11 0x52c0d681ab01e2 0x14bc2b68231124a) (w 0x6ae31883fd0a92 0x3d405780a90dd9 0x1bb631883fd01ee 0x474206811301d5)))) (q (q (q (w 0x3ae3408659080e 0x11e406087990d1d 0x13c2089c8df079e 0x250c337440d92b2) (w 0x7cc07a86ed0182 0x17d2376c20d03e2 0x18c41fe819f0152 0x1e6600a820d03f2)) (q (w 0x1e640b187d70be9 0x18c41fe853d002a 0x17a430081df097e 0x3aa4acc1bb0f33) (w 0xe429e47998f32 0x25643cc897100ce 0x14f632c80eb0122 0x77c29e86d70c2d))) (q (q (w 0xf3a075c60101d6 0x18e229ec1b10182 0x48c0cc4659810a 0xe3449582148f33) (w 0x3ac2d780eb080e 0x1c3c221890c880f 0x77c44186db0676 0x7e42038681097e)) (q (w 0x115c0b58501072e 0x18041c1863107fa 0x3ac1b4804b0fee 0x16bc075404b8bd2) (w 0xbac344850a872f 0x8540b18519098a 0xe4447982c50702 0x18c41fe81f9072e))))))))) (q (q (q (q (q (q (q (q (w 0x12c07583690fee 0x9521cbc6010bd2 0x30433280f30162 0x12941ea83df07c2) (w 0x1a2423c82370cde 0x102434584ef0dea 0xe5c07583690816 0x12c33c85e90c02)) (q (w 0x9560b4862081e7 0x240c165822d04bd 0x12c37a82a70356 0x1a2c27886c71266) (w 0x1c0c0fb805b0186 0x3cc30b81850d2a 0x3ac1b486310bd2 0x11e41e5404b8c02))) (q (q (w 0x6ae21f876301e7 0x24b406087730cdd 0x93a1cbc1bb12ba 0x7c434586f50d12) (w 0x93e0758369072e 0x1c0ed80b50331 0xf1c04c8525021a 0x1a2c27886f50296)) (q (w 0x1c0c0fb805b00ba 0x18c41fe81890d2a 0x1e07583690fee 0x39c003824f0c2d) (w 0xe4a003c6010096 0x3343c7404b8112 0x51c0a783ca819b 0x12141988264849f)))) (q (q (q (w 0x110c27382870a8e 0x21fc1c58465087e 0xff40cc80b1059e 0x1422198c0eb0c62) (w 0x30407880af005e 0x61c0c681b90dda 0xff415685310662 0x1c32584a70c62)) (q (w 0x18043fb816b03e2 0x61c409433183f2 0xf2e0cc80f1072f 0x5ac1e580a90661) (w 0x7c4003864b094e 0x6ec46943318c02 0x129c19885e9080f 0x7c430080070c96))) (q (q (w 0x32412043318cf2 0x19bc0cd85f50902 0x2a4332894d07c2 0xcc431883fd0162) (w 0x9060fc85e90c02 0xab4285832d04c9 0x81c0b187ff11e6 0x6641e5847d0902)) (q (w 0xff43fb81f90482 0x1c32584a70c62 0x3ac198845703e2 0x129c20385e90c02) (w 0x7c430080070c96 0x3ac2d7820e8483 0x662120c24101d7 0x83437c80e981d2))))) (q (q (q (q (w 0x7dc075432d8312 0x18041c082410c2e 0x19f4139822281d7 0x1d24185830d0946) (w 0x47408c82ef0632 0xd84003864b04ee 0x2b4299400781d6 0xa8423140eb8a8a)) (q (w 0x7844af41198556 0xa9c3be411d842a 0x9ce1b783010483 0x13aa13bc41f09a1) (w 0x1342198c4e1097a 0x4a407b43818986 0x57408e82128797 0x2c40ee819e823b))) (q (q (w 0x34628680d087fb 0x101e0ed80b7033d 0x1ed213bc1e304ed 0x1e6c367440982d6) (w 0x37c1ed41ab8356 0x101420184848817 0x2a40ed819e89cf 0x16be09380f68a8f)) (q (w 0x168c0cf812d0845 0xc35744238162 0x180622284f08bd3 0x13ba30bc0410055) (w 0x1aba0e3c4c7038e 0x272263c003015e 0x27611c823d0a8a 0x18c63e581df0cfd)))) (q (q (q (w 0x202212c2870849 0x1cb42c1408183b2 0x199614284d68c97 0x1ea2337c18b02b9) (w 0x109c35b81d301c6 0x19f600b825c8cf3 0x832340c1d30de1 0x21ac0cd46af83b6)) (q (w 0x2a40f3819e8ddb 0x14460c6851083cf 0x1bc611f802f04b5 0x180a204c4090ced) (w 0xee23c7c5f909ee 0xf841dc479b891e 0x1ee602d87b88f53 0x47a3d4c3a90f51))) (q (q (w 0x1c2bf411f800e 0x1bbe00386ee8aff 0x2a0a9c00702a5 0x130c3e84007800e) (w 0x130e00385708017 0xf023e8c0070af1 0x10ae1f780bd0856 0x12602485bf00fd)) (q (w 0x662409c7eb0571 0x1c2ad48d388fa 0x7540ed85329207 0x24ae0f2859a921b) (w 0x15f2496c0910b4d 0x18e604180950c72 0x97a499c1d7041d 0x5ec08f476b8ed6)))))) (q (q (q (q (q (w 0x7fc08f494d82ea 0xe9415c49598402 0x354023802a8573 0x356003800c808f) (w 0x240a490c1db1241 0xe9a481c2d905be 0x1c2b1496d800e 0x1bfc24b862492df)) (q (w 0x25c613f82588c4b 0x25724b9c44509d9 0x1cbc484497592b2 0x662484c4a50712) (w 0x116c10649778256 0x1344387895f09da 0x832387c4bf03be 0xe7a4bcc4ed124a))) (q (q (w 0x14f24bdc4f705ae 0x1f5c106497d83e2 0x1186222846092ff 0x1e6a312c3e90c49) (w 0x1e6e42383ef084e 0x260606785270a91 0x6740cd81290175 0x4a60c484e68177)) (q (w 0xfac273c89307b5 0x260e39783d69127 0x1c72498c9310209 0xb7c3054985817a) (w 0xb841d1498785b2 0x262e1bd860a9313 0x211a4c6c28104b1 0xfbc1dd498f89ee)))) (q (q (q (w 0x13e425d4991884e 0xe42ad499387e6 0xeec149843a932b 0xc9c41e443b877a) (w 0x266604480fa932f 0x229a4cdc4530cb5 0x267609e84db051e 0x267e276843d07ad)) (q (w 0x26861f984f30975 0x6da45bc49d116d 0x105c49e49a383f2 0x269647388fc927b) (w 0x1f424c9c3271325 0x24c24d3c35306b6 0x65424682bb129a 0x189606c86ff0c4a))) (q (q (w 0x1182498c1f912fd 0x10f41ec446182c2 0x26a601c855692ff 0x16d2382c1890e09) (w 0x10824d5c61d110e 0x8040dc45078a0e 0x26b616e83a28403 0x4024c9c1c11325)) (q (w 0x224a080c09f0142 0x125c1ef4893893a 0x25fe11b897e935f 0x3fa413c08b104d) (w 0xec4ba80bd02f2 0xd4c1ad860a81ff 0x26ce44285a69363 0xe824dac72f10c9))))) (q (q (q (q (w 0x5bc3cb49b7864e 0x27c4c885d08f2f 0x178424e89969323 0xb0437e49978bca) (w 0x1862228c451057e 0x67a37ec61107da 0x79c2fa49b983a6 0x67c36185a29377)) (q (w 0x1b0e4c183da8b47 0x1fc03b83750621 0x241e25289068623 0x121c244821b0f21) (w 0x86e1f684f3084e 0x4c64a581310775 0x17e2244c0c112fd 0x10f419849bd913e))) (q (q (w 0xf8442c433188e6 0x12840df84b690b3 0x26fe4ac857e896f 0x24324e0c1bf00cd) (w 0x15144af49c38a1a 0x17d60fc85f4938b 0x1eda3ffc47d0ffd 0x219430949c78502)) (q (w 0x1c0a4e4c43d087e 0x30e286890d0186 0x14624e5c1f11271 0xa3c09e49cd8316) (w 0xa3e44385aa827b 0x136a0e6c1cd03dd 0x374100413d827a 0x273e0b5887e8403)))) (q (q (q (w 0x16724e8c1611219 0xd6c34b49d38112 0xc9c27a83a3136e 0x2a40cc435b8122) (w 0x275e36b861a93ab 0x2212100c4a50401 0xd431e49d9830e 0x1d2618c874893b7)) (q (w 0x26424eec1bb0d71 0x49c3f04991814a 0x24de25389368fc3 0x2724efc3790009) (w 0x6ec07f409d843e 0x87e1ff893c81ff 0x189220ac3ff0829 0x1fd4285462587d2))) (q (q (w 0x12ec1db82348a17 0xc8424582f50526 0x1d94243835909b6 0xc744ef43b789ea) (w 0x276201809c8ecb 0x1dca024c2710091 0x227c329493d8182 0x271e4e3846293bf)) (q (w 0x278632d889f0ce1 0x278e24384930371 0x22e24c5c3751315 0x13cc44a49e58586) (w 0x1c8424484f0912b 0xe72244c3690dea 0x228a4f3c35306ea 0x7dc24449e98f3e))))))) (q (q (q (q (q (q (w 0x4d609a885893d7 0x10f40dc81f109e1 0x8dc1ed83d9092e 0x27b61b484a50dea) (w 0x24224f7c1bb0c49 0x7540cd490982b2 0x27ce456850a93e3 0x25a2d1c0b10b45)) (q (w 0x25e203819f0172 0x1a5a10cc4f50431 0x34a4fac39d114a 0x43429280d38032) (w 0x84c0ea81db028e 0xe6a4fbc16b0da6 0xd744b649f985b2 0x2840da49fb86aa))) (q (q (w 0x274410949fd8146 0x27fe4af89d1841e 0x26fa500c1f912e5 0x1fa4dfc4a513fa) (w 0x117a501c37b008a 0xd7406a4a05859a 0x59c4af4a0786aa 0x10f424681b89413)) (q (w 0x11ec34584eb03e2 0x1236252836913da 0x25a484c909125d 0x81404b49ed921a) (w 0x282410a4a0b83f2 0xb341444a09841e 0xcca144c4130456 0x2812199c2eb098a)))) (q (q (q (w 0x281647782650826 0x2e446c822f0d75 0x6344b989c291b3 0x67c0ce820508fa) (w 0xd3c0348332833b 0x14742a6854511e2 0x1184232890d059a 0x75410484e1081e)) (q (w 0x1a626681d303b6 0x27fc50481091219 0x1514166893e8667 0x185a1a7c2ff06da) (w 0x82426a4037806e 0x62c0cd44d583a6 0x67c09182148a3b 0xfa44f5412383b6))) (q (q (w 0x7dc1b485010d16 0x185e16788ba8a9b 0x103249fc1db0dad 0x1a2c244440d8fee) (w 0x20d4381448986d2 0x12f44cf48359136 0x250a4b9c487091e 0x201625e88050926)) (q (w 0x1aa24cfc4990371 0xe244978237087a 0x9e400382208713 0x36424646a98466) (w 0x20324e1c3e9125f 0xc1c4188635054e 0x203606e88048c6b 0x20c4181814f0d15))))) (q (q (q (q (w 0x24bc2d346358c6a 0xd743e848318b3e 0x149c41a492f86aa 0xb242a248358a62) (w 0xccc47983910f76 0xbb44a742c98112 0xe443dd87f0929f 0x120c0cc47f191e6)) (q (w 0x3044bf86f493ff 0xda4370868b09e2 0x22fa4bfc18903ee 0x7c431c4a0d82d6) (w 0x6ec01c89dd00ce 0x132413d80d48c73 0x84c48684d50a8a 0x22e42748445041a))) (q (q (w 0x24b41cd80490586 0x16b4001836106da 0x13144294a0f82d6 0x81416684ef0d16) (w 0x17d410644d589aa 0x10418845f58a8e 0x1d5c0dc857d0623 0x84c20781f1125a)) (q (w 0x17d40e984d509c2 0x5ac2a38a0f100a 0x37c15786390b36 0x342d685b1002a) (w 0x1bfa26ac4a50006 0x18e60dd819b030e 0xbc412c8229119d 0x37c0158007046e)))) (q (q (q (w 0xd402082df05b2 0xb0c1918581074e 0x22e4274820c8eaf 0xe6c161875702d6) (w 0x774191835906c2 0x4323abc0850106 0x2d428a85e70e6e 0x8fc2f4805f015e)) (q (w 0x6843ab86990602 0x62c241847d033e 0x2d60ee819b031a 0x5ac0f88803074d) (w 0x61c05a8621041e 0x2d60ee84a50336 0x2d228ac7870601 0x24c205ac1dd0c72))) (q (q (w 0x540cd89bb08fa 0x2d433b85eb0abe 0xc8c26a81dd0c72 0x280205ac00306b2) (w 0x13560cd89bb08fa 0x77400a86390bc2 0x169c32b865b0aee 0x160205ac0b50006)) (q (w 0xaa31cc16b02de 0x92c354402b8582 0x13244b9877107f6 0x13841d4882e87f7) (w 0x6e40f883fb0936 0xf7a1fdc0df094a 0x13c2015c24b0056 0x6e2125c68b0a2a)))))) (q (q (q (q (q (w 0x37c25283fb0d02 0x6bc188858287f7 0x233c11483fb0f1a 0x6be301816b06b2) (w 0x256421b886b0419 0x6e401587d103e2 0x124424c849505e2 0x194031816b035e)) (q (w 0x12940d086bd0376 0x37c19183590b76 0x1daa0d7c6030af2 0x8a434e802d006a) (w 0x180c0d786c9119e 0x17e42bc80df0646 0x221c00641af816a 0xda21bc56307f7))) (q (q (w 0xa2c12c82e7046e 0x8a4024839b0586 0x1a06020804c8a2b 0x13bc38f84bd0dd9) (w 0x18440ee80968ddb 0x1bb40fb81f90b3e 0x1fd400386a90526 0x14541b0837b06ea)) (q (w 0x5419183590006 0x247c4ad87b28ddb 0x1eca39bc92709c2 0xd841808237008e) (w 0xbc401580070e6e 0x122c24882e9092a 0xc8c1ac86ed05ea 0x221c30c402b81b6)))) (q (q (q (w 0xac21b40478b62 0x6bc0e1806500c6 0x167c2c385848057 0x1dc4034821280cb) (w 0x1ed415781f70f72 0x18e403286d703ba 0x1a743ba80390046 0x11c21b809110a2)) (q (w 0xac19183590006 0xcdc17a402b835e 0x1e403f851503a2 0x14d2023c0410646) (w 0xdc11b804706c2 0x11c32c8582808f 0x15e40e180db0c06 0x228a023c5f103ee))) (q (q (w 0x214401c85830c72 0xc8c1ac804700ce 0x7dc2bc859d0c06 0x6bc01580910be2) (w 0x11e0ee85a68057 0x1a630780658dae 0xae0d7802b0bf2 0x1d842c482dd12dd)) (q (w 0x13dc19183590746 0x88446740798122 0xb740038279044a 0xd641d187610b12) (w 0x24406dc4f70646 0x47a0e8c02b035f 0x124c265842f0402 0x194a100c4df09c6))))) (q (q (q (q (w 0x216219bc5e10da6 0x11c19b842701c6 0x38e2e382f713de 0x1a219bc2ad102d) (w 0x38e01581d101c6 0xac07181af0bf1 0x38e11a88ce8057 0x267445281d18922)) (q (w 0xf8c28ac3a30927 0x8641ac84f500c6 0xc9444a849d076e 0x19663df80668b0f) (w 0x265c329816b0162 0x1ccc0df83eb07c6 0xc9444a865b0786 0x1cde0e088b68ddb))) (q (q (w 0x11c376888f0c1d 0x196c39b85e102d6 0x24b2376c325112a 0x1cdc2f0816b0c42) (w 0x20c19288950cb6 0xac2c385f90dda 0x1b8c1cb85128057 0x2814290808c872f)) (q (w 0x243419984451166 0xdbc0ee8003069e 0xd3e19c82e48667 0xe5e25283970b51) (w 0x7c41cb86d30c21 0x5ac36b82c9041a 0xb261b487f50006 0x199a1cbc1890dc5)))) (q (q (q (w 0x22ea164c2c90da6 0x15ac16782e5084a 0xb961d580a9055a 0xbd2212c1dd0dc5) (w 0x4d2376c35505e2 0x4cc23a4135884e 0x7742cf442f885e 0x136c41782f48e6f)) (q (w 0x86e10d84b28eaf 0x1dae19281c11341 0x121c24584ab0ead 0x1e6c26486a88957) (w 0x124417a4757908e 0x25ec15f84748f0f 0x25406d478d85ae 0x11d416d858c8f37))) (q (q (w 0x24523d9c15b02d2 0x47a3dfc35506ba 0x132c4c2894d089e 0x113e1f78427091e) (w 0x1d5a2b7c5270add 0xc9425b444f889e 0x124e1ac84928eaf 0x1f6a13cc2790449)) (q (w 0x1b8c3f6822b12c6 0x20161d280b10df6 0x1a3434481a50d15 0x205e39381a58ee6) (w 0x20be16385e105ee 0x120c17584471009 0x2012429c68911c2 0x14461b682650a22)))))))) (q (q (q (q (q (q (q (w 0x1bd4153814b066d 0x1c0c3fb868b09e2 0x24841b487f503ee 0x243a19bc189105e) (w 0x11243fc84831242 0x1e8c470868d0d12 0x21ec42987f70fea 0x1fe622b84cd06d2)) (q (w 0x15b449082310d69 0x1f64162852f0a32 0x18841c888f30f76 0x166c3fb87f50112) (w 0x1f6643d836908ae 0x2016162854502b9 0x1462417c3fd0b55 0x1b1c27880f10296))) (q (q (w 0xa7416582050412 0xce4503838b071a 0x1fd42cc87370402 0x20bc36981db03a6) (w 0xff405883690fee 0xcdc3fc87d910f6 0xff42d3420188ae 0x80610082098bc2)) (q (w 0xe4447987bb1009 0x1fdc2d480890c42 0x198c31385e306d2 0x20da100c2010ca6) (w 0x20b219bc10f02ee 0x1c843f886890296 0x22402e868b09e2 0x1c9c2cd869503ee)))) (q (q (q (w 0xe4a3ecc2f70bce 0x4721a1c2cb0686 0x142a08ec7bb0a8a 0x1fe617584c50d12) (w 0x23cc162811d0b39 0xda43fb85ff0722 0x8042eb89d30be6 0x20b601988ca900b)) (q (w 0x80610088050bf1 0x146028813b106d 0x7bc0e681cf00ed 0x47c40784ea80ef) (w 0x7363c88821097a 0x854161815b08e9 0xacc03f48058722 0x10bc0f742b7856e))) (q (q (w 0x10f44028083056e 0xda427784eb03e2 0x12f421386790d52 0x74c42384c90996) (w 0x274c40241ef8d6e 0x12f421384eb087a 0xda435b81d3108e 0x23c02841ef83de)) (q (w 0x1440be8076856f 0x15f40228337039a 0x2240458599140e 0xe2c1c682c30106) (w 0xd7419c842706d2 0x47a0e6c20103de 0x23c029813302ee 0xb4019858d008a))))) (q (q (q (q (w 0x8f412c825b0586 0x195433c82290d52 0x7342f085c7026a 0x80442384c90996) (w 0xada0bbc1cd0bf2 0x1ecc2c682b50582 0x169c310815b02d2 0x144099807683df)) (q (w 0x2142c682db008a 0x109c2fc81ef0106 0xd743df85a70bc2 0x1de0e6820102ee) (w 0x237c1e7848101d1 0x10f42268655047a 0x2502074c2150f66 0x97412d81f303f2))) (q (q (w 0xb411e84ed11de 0x11d40298655087a 0x48423b817d07c2 0xb6c0228337023e) (w 0x3a404180850b1a 0x195c311842703ba 0x17e414e85a70b8e 0x1adc25e835d0f7e)) (q (w 0x178403b87911042 0x180a03bc201039a 0x3a60b586670da6 0x15120bbc40f0c2d) (w 0x854504845d11de 0x73407485ea839b 0x8541c888f3118a 0x3a61b487f510f6)))) (q (q (q (w 0x3a40e6c0890b35 0x1b4c164866083df 0x16c445c843f0b3a 0x16c416781d30112) (w 0x74c0f780e90112 0x73442440e980ee 0x7be17b85eb0e4e 0x212433385a30c05)) (q (w 0xda40f7838d0672 0xd3c0bb84e28403 0x80404485b102ef 0x3a603b80e903de) (w 0x1ff2099c1330305 0x11ec3444183897a 0x1e1c26f42018ec6 0x23143fc8544856f))) (q (q (w 0x83c1c888f312be 0xb261b4821502c6 0x23cc3dd88c50a89 0x83c0b1895f0722) (w 0xb2219bc369042a 0x17ac33b863703a6 0xd3e04485b08593 0x3ec164c0770592)) (q (w 0x11de10085e488bb 0x67c0b587b505c9 0x7e41b487f7099a 0x166c0b5820d01d2) (w 0x74c164845d0112 0xb2622e80890b3a 0x13bc0f8893d13c5 0x1ab430c880d0ce2)))))) (q (q (q (q (q (w 0x132c08f8369097a 0xce427184df0866 0xb241b485d1071a 0x1dc1a7807701d2) (w 0x5dc0e680fa81d3 0x1e72074c2c901d2 0x1eda07dc7630306 0x23bc231828103ce)) (q (w 0x17e20bbc43f0f3a 0x60e2f086530b46 0x133407d836f02ed 0x3ec05a865481f7) (w 0x188c2fc888f0c1e 0x60c1d585e102d6 0x3a403b865b03a6 0x14205ac0e90b4e))) (q (q (w 0x1fc48f82b30266 0x1634022820d03e2 0x74c10a8083010a 0x169c2f0865b02d6) (w 0x3ee015865480a3 0x2d41ae80510f7d 0xaa028c07701d2 0x3a410440b581d2)) (q (w 0x4ce07486530bf2 0x5ac207879d01f5 0x1dc07485e10cb6 0x2d40bb865481f7) (w 0x3ec27187bf053a 0x5ac0288623099a 0x3a42f080770cb6 0x3a42fc81330756)))) (q (q (q (w 0x2482028c0e90b4e 0x1f844af80b70eb6 0x774310820f0286 0x23142a285d700ef) (w 0x1fdc479839108ae 0x13341b487bb0a02 0x176c1c180510952 0x2d604485e30bce)) (q (w 0x142c05b86bb1241 0x2d42cd40e984a6 0x3ee47f834c816b 0x5de22082430d3d) (w 0x4740c1c8c50721 0x23cc3fa811d8fee 0x79e05a80030112 0x1672104c4570a01))) (q (q (w 0x14b42b282c98846 0x79c00180b5099a 0x14ac06942e588ae 0x2b4456857501e2) (w 0x34e356850b0462 0x3c402c80b301a1 0x34c1d283c7090a 0x7c10382050da6)) (q (w 0x7e435683030602 0x1a2412b89f28167 0x1b1c47780b30722 0xbac18087f7098a) (w 0x115c00180b505ca 0x11e41d2850a8167 0xa0c1d780ad815a 0xed2068c2870fe6))))) (q (q (q (q (w 0xa0413e83af015a 0x2d405980d10716 0xb22056c7f508ae 0xd342ac856704c2) (w 0x115c05a84cd0716 0x2b40f3826304c2 0xa8c35386f48167 0x140405680b3053e)) (q (w 0xda41c180510952 0x2ce1628390815b 0x34604483690239 0x2b43138663016a) (w 0x85205ac0ad0b52 0x23ca069c1e102c6 0x2d42d483690112 0x4c419840ad815a))) (q (q (w 0x109c1f083a9026a 0x13ac0a78230816b 0x4c623d868b023b 0xefc1e083a907f1) (w 0x3dc114840f014e 0x5b401986c108ca 0x5b60538858826b 0x8f423f8813060d)) (q (w 0x2d42f241e18d12 0xc3ec81e1016b 0x1fd42a2852901a2 0xcf416182c50a02) (w 0x144254838d0722 0xd0c00180ad0706 0x79e337819881a3 0x1ca2068c36901a1)))) (q (q (q (w 0xe32068c0d10672 0x852102c363067a 0x2d428581630796 0xcbc180868904ae) (w 0x1334162890105d6 0x14040688003015a 0x23cc1c180510952 0xb0c1c683390fea)) (q (w 0x12a410483690722 0x73405ac38300a2 0xbb4017850281a3 0x1554180825d0022) (w 0x3ec1a682391232 0x123406f800c82c7 0xf8417e89eb0b3e 0x8f400185ab0c6a))) (q (q (w 0x96412f8031039b 0x13341c581630506 0x34405a80030112 0x3da0b1c7f5015a) (w 0x8f412b85ab02da 0x1ab43f5805e82db 0x11ec23f82ed0262 0x5740b68301060e)) (q (w 0x145c2b987f50fee 0xb1416585450a76 0x2d4001808902c6 0x1fd4056842701a2) (w 0x81c05580f682c7 0x734277850b0062 0x1a2418082630112 0x2b40b184c505d6))))))) (q (q (q (q (q (q (w 0x12a428080d1016a 0x12a4104838300a2 0x2ae1b4838300a2 0x1982056c0710dad) (w 0x20d205ac6111386 0x7dc0ed84f10296 0x1fd43fb86d70e06 0x2642b7823081a3)) (q (w 0x1740a58689123a 0x1a5439084f10d16 0x115c05580e703ee 0x14942a5884482c7) (w 0x5b634481e105d6 0x149c03b81e10169 0x39c3dd87f10a8a 0x60c3fb87f508ae))) (q (q (w 0x3a4180407791e6 0x5b417584c5016a 0xe3447980771202 0x115c07381830722) (w 0x16442a440778fea 0x78423d82eb0a4e 0x142a074c7f50d12 0x1c620e6c4c5080e)) (q (w 0x282c20384ef0fb6 0xc0c180801f04a6 0x14bc1c5856d0262 0x1fd400181cd01f6) (w 0x5c2f441318112 0xc1c12e822f05da 0xb1411c8919123a 0x39c07480b50262)))) (q (q (q (w 0x1de001807708ae 0xebc05b84790a15 0x96411e80b50fe6 0xb2c1c582870506) (w 0x1de22b807704c2 0x3a42f889c30bf9 0x274c073800311e6 0x58c05584cd00ee)) (q (w 0x180c44385b080ef 0x246a05ac0771092 0x1bfc02a8501027e 0x3644ba808f02f2) (w 0x152429381e10ce2 0x6ec01d85b1040a 0x174433b86190b26 0x12a442482c505a2))) (q (q (w 0xc05580e70706 0xe4416188f300ee 0x1de05a838d0672 0x2d605580e701a1) (w 0x2d428680cb13d9 0x16b40c4801511b2 0x2242ce84370b52 0x1dc00181a1129e)) (q (w 0x7c411b8534816b 0x15f406b89dd006e 0x224045800d0b3e 0xde03b80ab016a) (w 0x1c240b9804508a9 0x1534239808f0076 0x18a4443858302fe 0xe0c25483ef084e))))) (q (q (q (q (w 0x1dc443860280ef 0x212416182d10672 0xdc0558391071a 0x69406840778112) (w 0x1dc2ce80ab01ce 0x17c431285fc80ef 0x1e6205ac0e70d7a 0x50c49281710d6a)) (q (w 0x2d40ee8621041e 0x14ac29c856d03c2 0xcf43fa82650a5e 0xe3447982c505a2) (w 0xc07382f70722 0x2ac04484571322 0x19c2074c077006e 0x99429581e10712))) (q (q (w 0xb1419e86190cee 0xe441c688f31092 0x3a4044800301ce 0x3a603b80370156) (w 0x10f40ed871108e5 0x3ec19788ef0a16 0xb140b680b50fea 0xe441c688f30586)) (q (w 0xc07382f7099a 0x115c4c8842707de 0x3fc49e85aa816b 0xe0c2cf857d1062) (w 0x22c22b899107de 0x1dc01b80ab016a 0x21242d840b581d2 0x3fc06b800c81f7)))) (q (q (q (w 0x22c2cf85990afa 0x1dc07480b501f6 0x15ea01bc0370156 0x2404f80a11216) (w 0x964008819280ef 0xda401b408b84ba 0x22c2a08922806f 0x2d637680068157)) (q (w 0x29c24789b909c1 0x17e2074c3b90782 0x17843078653058e 0x183a07dc037035e) (w 0xdc32a85e1030a 0xb7433c87d08263 0xd843c6839f0d52 0x20c44786ad02b6))) (q (q (w 0x219c0e981f7041e 0x210426484bd09ee 0x3ec03c8359084e 0xdbc28840798262) (w 0x195c3118853045e 0x2c43f682850f42 0xdc22b84cd0df6 0x1a3417685e881f7)) (q (w 0x1042bb41318d12 0x58e1b081f100fe 0x56c076877708e5 0x16340988163041a) (w 0x96c16180310066 0x8f411486f104b2 0x3ec329842701d2 0x73c03d40e9806e)))))) (q (q (q (q (q (w 0x4ec0218959023e 0xd8403dc05500a6 0xc401981310b1a 0x684378825b005a) (w 0x66209dc23d0b8e 0xbb43f58163898e 0x1a24346848308fe 0x64c0b486b282db)) (q (w 0x15242a9854105aa 0x5ce12e827d0a5e 0xb4019807b0b19 0x11ac234813b02e6) (w 0x195c311845701d2 0xd8411e80fb0b8e 0x74c0b6836d06de 0x163203dc0370342))) (q (q (w 0x20c047821502d2 0x1ee01b81d300f6 0x11408f803d1229 0x163402a80530086) (w 0x10e2e3802d0066 0x10a02ac17304b5 0x23c074846b08d2 0xdb402a80330b1a)) (q (w 0x188c22b816d06de 0xdc11e80fb0cae 0x138426584c9008e 0x194c21381a100f6) (w 0x1442fc85e101f6 0x5f44ac4043806e 0xb6c022805300fe 0xb4019858d011e)))) (q (q (q (w 0x5b41b0836d00aa 0x1efc2d3829d03ba 0x188c0d084570086 0x178407d85c70cae) (w 0x10e01b85f9047a 0x1161b7836d00a9 0x1e401b80430ca9 0xbac0fa80548087)) (q (w 0x116022868908fe 0x142021c1af0085 0x14625480430a02 0x180a02ac1d30db9) (w 0x178a022c23d008a 0x1f6a03cc5eb0f8e 0xdb427487dd0d5e 0x214c3f6822b11f6))) (q (q (w 0x199c05886fb11c2 0xc8c1cd407b8c06 0x22e41b080910586 0xc03d843f0402) (w 0x8f403c8359099a 0x14ba03cc0510086 0x14943ce84630502 0x7dc48780cf02ce)) (q (w 0x7434781f303f2 0x1d7c1e788ef08f2 0x17ac157843f11be 0x1ee11e85db0bce) (w 0x8a41dc8495119d 0x3a645d8259081e 0x9641148139119d 0xd8409840fb8646))))) (q (q (q (w 0x1141cd8031005e 0xd6401b80fb0586 0xc204823d0756 0x1ec0c280910646) (w 0x15c039808c808b 0x4bc02f8349042a 0x146c2908559025a 0x324132853b0f6e)) (q (w 0xf3c47788b90502 0x10fc3ce88b30ebe 0x614022816b055e 0x8f403d84090006) (w 0x1e41d58037099a 0x144254804307f2 0xb1c0ce89f6808b 0x2c407b8031005e))) (w 0x5ac336862b0a26 0x17942fe86710cc2 0x17c043008a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1040453574210543778),(3,119860593524871),(5,563003834994483255),(6,1097756),(21,139103723847767),(23,9335088454566929178711),(27,139096341880919),(33,9335137995262341881943),(34,9335088421578426081367),(35,123151745261621),(36,122059683528839),(37,53332488618013),(40,9335088452367905923159),(42,12684894256),(48,10256777048639016419346),(50,123151745212469),(52,123157516910645),(59,828759099802148880),(64,68723436593188),(69,1459221260218761286),(75,32040260759361126771572742),(76,10847144907794660253702),(77,139104932864183),(78,3689794720588882346055),(85,2150183035314890539879303909785666),(86,418865005472260125),(89,53332622827552),(90,9335025392079934619783),(93,10773348928149529100292),(95,11544101029),(97,2150098844510410864819219732676612),(101,56628540227631),(102,56630687752199),(103,10846928735012546469894),(104,3763559177234168586280),(105,24741763350557),(106,119860593524764),(109,139104395993248),(112,8389492796),(113,9335079445721628950732),(114,1035923583082487942),(116,5132024103121406214316544607436841),(117,17614319690372888063741565640026431525),(119,71939646596776409689276550),(121,67627347927078),(124,486445391383273513),(126,53332488675408),(127,8449433037410657386641),(128,1044936280432255139),(134,1769972931565568044),(137,55617339719571157677695046),(140,62128782958640),(142,110621214004751794283593791),(143,102266259734690),(145,3557138464),(146,68726255132717),(148,58829375463477),(152,3800452665381520195588),(153,9445872501804374491223),(154,614090803484090946724596883473),(156,1044961021792911528),(158,77380587633869427754893521),(164,30239925592079),(166,3691421732),(169,105015844151461),(174,1819512527466668073),(177,148569127168390504817866457094),(187,508963389520404559),(193,436900846740561952),(200,56628540252201),(201,1459221259950268420),(203,12483739827),(210,56631157776439),(213,828762944334258270),(215,16980517089),(216,104465954168998),(219,8389378110),(227,6308732987),(232,9335183030162929942732),(240,10847149437785720930344),(243,122105418761066291059302436),(247,1080956276055924776),(250,56631426162767),(256,62129319952471),(258,436899197472735261),(264,508940846780121105),(267,1097795),(268,1139547611433074913),(269,633901773859769369819923284136),(270,9335174030110769250472),(271,309519165997544756919495245870),(272,13221773446),(273,126457663250566),(274,14161297542),(275,1859718),(282,15302492357),(285,56631426146372),(288,68725785616455),(292,999917878962151559),(293,74357461319966529617059902),(295,56631426015279),(296,131957436039342),(298,238713322386726929),(306,15053020595190753755202),(308,13758644358),(310,1652879341253935148),(311,13892862086),(313,68725315878991),(314,14698168454),(315,68727664844845),(316,981900731069595782),(324,508962289404715020),(327,126450682748981),(328,1153060606586691772),(332,15906209933),(340,4058707082415199346758),(342,1842030525603495980),(343,7584014415),(347,9445872497405791338684),(348,88859848225856477404135430),(355,55529028624425),(386,68727060865077),(389,122060287959238),(392,68009087940328049544929415),(406,279256165937225769),(409,2292174759029886406545654354976791),(411,262472607989657012425069953053),(417,53331481591837),(421,262472305979671133941301526556),(429,1139547610023591988),(431,76170591758970140002713796),(434,14942340134597927993410),(448,68726724984891),(458,15101255878),(459,454896551404675113),(460,77380144799411771899838671),(467,11275386920),(475,139104932864184),(489,131407277514886),(492,1071984270166769830),(494,68726255394893),(509,8993038389),(510,55528894308381),(517,74357498236005667501957255),(518,2292174759332043925830588197822470),(522,279807395833728110513388732462),(528,13429734148748914294828),(530,454892702778335261),(533,1085493417432424617),(535,77380587593335930254500013),(538,1067479019526881445),(539,12214911029),(540,68727060865041),(541,76171182117838041390612644),(549,136901949841586),(551,633901773933556344464889684130),(552,1076487318427582624),(553,62129320009815),(554,131407076245678),(560,7584186415),(566,126457663250575),(568,56631157776435),(571,8486258940772507901992),(580,8560329635047307460663),(582,8560329682331609342039),(585,77380587588826834210062545),(597,77380587629369676418220217),(598,463926292795285545),(602,1139547611097129129),(603,140754200232119),(609,1035947774888738918),(618,279806487847956192647444668422),(627,74357498236005668575559814),(642,117661570228358),(643,277331515939669825596911108140),(644,1787965337157812228),(645,4501510013224797978668),(646,1823994134176776196),(647,3318039),(650,633901773527669425849100861600),(652,262470492037476332793191841836),(654,4027015221),(655,3318049),(657,3252517),(661,3350823),(662,14352044320389790793794),(663,14499618272979467206722),(664,1783483730447679532),(665,1819512527466643500),(670,7010591510953762545734),(672,3252549),(673,3318085),(674,14942340130748496445506),(675,3557138473),(676,14610298737421724516418),(679,1097835),(683,15301918820),(685,16912531580),(686,12950091770787864870978),(687,16107225200),(688,14362394710),(689,12214911030),(696,15436136550),(699,15033483360),(700,1097780),(701,9664774160),(703,1040435979876753580),(707,139104932913377),(708,1153060609002791128),(721,9445872497398072647721),(727,490917101146767368),(732,136904768684215),(735,999918976862781582),(737,454900949786730537),(743,16911933493),(750,8389361717),(756,243207025469734916),(762,32038969460250520712454150),(768,62128715710511),(772,1491011),(773,1117012568181407864),(783,68725986730013),(784,29140279623709),(786,72846303991414949198241954),(790,2048766033420227578026672261546020),(791,123709958054086),(792,16912310325),(793,126449676247092),(796,92368641335345),(798,16644096120),(799,2150158270771006118239627001348102),(800,1024061),(805,72846082459326185944285200),(812,7969822190138114252836),(818,563000536124137532),(830,43985162919943),(832,7674566190327542120583),(836,56631157776466),(838,56631157776406),(839,67077793439806),(840,109408991109221),(841,60477300727830),(843,123710025072692),(844,51682885394454),(845,34088551882774),(846,123709555146888),(847,60480052568134),(848,68727060832285),(849,119308286689320),(850,135255031472338),(852,125908712800453),(853,101712879058984),(854,8188051511),(856,101712878960668),(860,855785096552456327),(862,101708449873960),(863,1842001935952134150),(865,74357793388417197140197542),(866,562979093835227141),(868,116010826260646),(869,77380587521269540660576461),(870,1107986675685179443),(871,62129319952446),(872,118209849352246),(873,55529364168745),(874,563012082607030332),(875,4026982453),(876,6789226046583313539159),(877,8389361724),(879,136901613240372),(880,3691397158),(881,454896551270432809),(882,13540387581146570522690),(883,2271904730338006202848682145497134),(884,13221101638),(885,1013430876867526816),(887,76171182117838041390874820),(889,1026940575633997924),(890,53332153090118),(891,62126568210473),(892,34088551882790),(893,463926291520200745),(894,9187527987483609169974),(896,8389492828),(897,3691421734),(898,8389058613),(899,8855464076159572877366),(901,68723033899040),(902,68727664943149),(903,1819522976518586421),(905,4612235519708495314993),(906,135254628827351),(907,14832083004),(909,508962286787174438),(910,9335097462319832473764),(911,6308741171),(912,51681207705638),(913,68727664902197),(914,68725651243061),(915,963862685744357416),(917,1121527164670107874),(918,8892344050210917433480),(919,131957435981998),(920,136905708339384),(921,16712007863),(922,131948912025653),(923,100059652210741),(924,136905708339369),(925,136904768807081),(926,62126433837088),(927,118759605215377),(928,68723168157725),(929,563017031214735452),(930,53332622934045),(931,68725987065885),(932,14899929271),(933,16711925975),(934,13355991174),(935,8389378103),(936,68725987008567),(937,140754200477928),(938,1153058409308528856),(939,17181909175),(940,33551491928950896100589612),(942,563012082606710825),(943,495452589698629654),(944,9445746396616225054880),(946,127008694263970),(947,1121523316177813670),(948,1031445275444134093),(949,139104932995241),(950,60480052568102),(951,16040017982),(952,1130530513351917630),(953,56631157776422),(954,972878685790273671),(956,508967237945180222),(957,9445746394416664543327),(958,8389509214),(959,77380144799411771631329440),(960,9445746394417134698656),(961,77380144799408473029337248),(962,563017031214735420),(964,12818817118),(965,1121523316177961144),(967,1157564199972110388),(969,56630687973398),(970,1040432681274720391),(971,7584145425),(973,139104395993233),(974,62129655570480),(975,131951059410985),(977,56631627538470),(978,118209849516195),(979,8389509182),(980,1085497268072390852),(981,6308716599),(982,62128917086216),(983,140754200223928),(984,508963389520142377),(988,47832917008403),(989,53332421115933),(990,45633893752854),(992,108312768159887),(993,14966276158),(994,6912958551),(995,62129320009798),(996,3691388975),(997,16912310332),(998,62129655357488),(999,8389484636),(1000,119860593524788),(1001,118761685901510),(1002,68725651243067),(1003,8187682863),(1005,307042983687519092713074475052),(1006,307042983687519092713074475057),(1007,2271892347914856037619194541916176),(1009,56629546901545),(1010,68725651120160),(1011,8389361723),(1012,56631359103058),(1013,56631425687559),(1014,59380540940324),(1015,59380540940356),(1018,876638),(1019,770107),(1021,12684083232),(1023,53331615965216),(1024,8389091360),(1025,9076838520244908998791),(1027,13221798022),(1028,118761685827679),(1029,118761684983879),(1032,901179),(1034,2271899778577775274351287710793772),(1035,64683729919315521028153384),(1036,981902380337037398),(1037,999917878962176183),(1038,262471701406026817888745537580),(1039,8191327264451435749414),(1041,563003286043754525),(1042,68727664812061),(1043,6510329873),(1044,609136625549358428175966994566),(1045,68726255534157),(1046,2751758353),(1049,9150566960191495512184),(1050,2150187984051367929172342566387752),(1052,104465954168871),(1053,68727060881502),(1054,9335174032859279851704),(1055,563012083211083824),(1057,7969822194544147693608),(1060,62128917299232),(1061,9335174032860353593528),(1062,7969961814929762754695),(1063,9076834030941080535174),(1064,118759605018759),(1066,55617339674526364237086783),(1067,1139547610023649464),(1068,1085497268072390820),(1069,9335174032860353700024),(1070,1121526065091354820),(1071,135254427492550),(1072,91816133959767),(1073,9445818464107209556049),(1074,136905171460325),(1076,9224493560170953719986),(1078,1153045214564942040),(1079,968378385771675814),(1080,4026982432),(1081,53330005368861),(1082,12684025888),(1083,59928753053766),(1084,8302034753247350751377),(1086,8302034753247350358097),(1087,62129789739056),(1088,9194487876),(1089,68726859505751),(1090,3557179421),(1091,3691421725),(1092,999914030134444192),(1093,1040450275608510662),(1094,34088417493021),(1095,4026982448),(1096,1108004270019068111),(1097,75264155684703894810968198),(1098,1139547611097522392),(1099,8188182583),(1100,68727060881463),(1101,3691421718),(1102,17614360274996717775038350706438455300),(1103,463924093772029993),(1104,7382745143),(1106,1153060607324987597),(1107,1153045214430691536),(1108,136905372786872),(1109,32988570296337),(1111,1013431976714764496),(1112,1153045214564909264),(1113,7584202769),(1114,1108007568822436055),(1117,62129655382057),(1118,136904701567145),(1119,53329871110173),(1120,126457663250599),(1121,105010944245801),(1123,1107986125593821247),(1124,68725651185693),(1126,29140413874205),(1127,1139534415280095428),(1128,12012978229),(1129,67623992074276),(1130,68726724976693),(1131,118761685827767),(1133,55528894382121),(1134,14026326024),(1135,60480052543575),(1136,60480052568151),(1137,10846928735012546469897),(1138,131951059804241),(1139,62127776063527),(1140,139103322169540),(1141,68727664771117),(1142,999917878961578119),(1143,7382720599),(1144,262472003526792244406432153644),(1146,9335174030110970544343),(1147,1121522215793647785),(1148,14563606614),(1150,252559716987521837668862312452),(1153,9298172442926566744188),(1154,16711884886),(1155,8781695141205239062694),(1156,8855477612801408032937),(1158,1819512527668027438),(1159,262460819745340580137078677510),(1160,10805035056),(1161,60479649800254),(1162,1008926177124515936),(1163,262470492037476332790507159556),(1165,1153060608667254963),(1166,5839142991),(1167,1548463),(1168,55528894382125),(1169,119687567288493311217205314),(1172,68727060881470),(1173,92367365840936),(1175,139103053660212),(1176,8187772975),(1177,68723637968928),(1178,62126568210477),(1179,8191327264456402460838),(1180,463904850171043881),(1181,62129789599789),(1183,3691421741),(1185,1040435979809603750),(1186,15101255863),(1187,2292174755704676234238832587186220),(1188,262474118076930293647676858374),(1189,8707908163813707710632),(1190,1085469776657326242),(1191,51682885427219),(1192,2150187974379703077300932383662086),(1193,16510623959),(1194,62129319895102),(1195,563017031214809165),(1196,105015642783906),(1198,104465886945446),(1199,222108462866476),(1200,34088887230481),(1201,55531914371117),(1202,68723637919792),(1203,62129319977008),(1204,56631157776446),(1205,68723168157744),(1206,981897982156013608),(1207,981897982156128310),(1208,51132458647620),(1209,1130531065322324030),(1210,824253301151547554),(1211,490925348289396781),(1212,110621214004751793209720892),(1214,6789226038336976109631),(1215,8560329635047307403317),(1216,17614096554156082120619037040904036358),(1217,609139043437913678974176051366),(1219,9150598490336890331256),(1220,77380144799410672119316625),(1221,1117016417612955768),(1222,59928551669828),(1223,9335178533710396661980),(1224,1139536611148849264),(1225,136905372737705),(1226,138549807620220),(1228,62128917241885),(1229,8855446018328743379031),(1231,1108001519562055846),(1233,8389378095),(1234,2292164849161604518157858751168516),(1235,1139534415615606836),(1236,125355668086884),(1237,138550679928885),(1238,77380144799410672119685280),(1239,9076870067983295602854),(1240,9335169517714511872120),(1241,123151745196082),(1242,9187559539626888192174),(1243,9445854485756463677600),(1246,8264605263615945506857),(1247,127005942538412),(1248,1121515066753286280),(1250,32039854985043497655459884),(1251,20605326119331164229889256190315462700),(1252,9187509973085166886966),(1253,860244157368016937),(1254,2150158270771006118239079124811820),(1255,62129789739049),(1256,14905478176593488027680),(1257,6509985825),(1258,270245118056177705),(1259,1116992771199565877),(1260,12012920861),(1261,136349173751928),(1262,104465886945415),(1263,68917036323304627876847657),(1264,72544035688019551897182249),(1266,114906549305385),(1267,9445872500154771898528),(1268,8855085707814538289169),(1272,3959857202),(1274,633901772974231069892254367796),(1276,68010268698602297288294545),(1277,1139532215585407016),(1278,135252279746723),(1279,45633759518756),(1280,8188207151),(1281,1013423728363831441),(1283,139103053660188),(1286,508960087763918877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506578,get4 s2506578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc2fa81dd0b55 0x19b40b5832301d2 0x2fc1e040578c56 0x1aa4218829b007a) (w 0x163c1bd83750986 0x15c16182d30736 0x12a41fc85fd0122 0x1794338802f06b2)) (q (w 0x14402283230086 0x10e2298618805f 0x117c47384131301 0x139417d8484808b) (w 0x1461d288e112d2 0x14202bc7bd0f25 0x7dc3d180570346 0x96414087da80a3))) (q (q (w 0x243428e405f8fde 0x17c11585450eb2 0x7c4090896906da 0x111c060895d12ea) (w 0x8f447087a30296 0x133430785c70cae 0xdc329805108ae 0xc4cd80370bf2)) (q (w 0x17e01b8653005e 0x13c423c82ff0791 0x10fc0fb869309da 0x17c02881af0cce) (w 0x1ce0d7805e80a3 0x7c4021886112b9 0xd8443e80448087 0x2443b688ef048a)))) (q (q (q (w 0x10fc3e386cf02ee 0x157a022c6190c2a 0x244033803908a6 0x10c02281bb0646) (w 0x10e1ac832301ce 0x6ec04889a900cd 0x1cc19180430c22 0x17c001802f00a2)) (q (w 0xd64227898e8087 0x15da022c4571322 0xdc032405193ba 0x8a4440810680bf) (w 0x25644a6842b017a 0x183c0dd805103fe 0x8f42e383ef00be 0x7dc3074051806e))) (q (q (w 0x11e4060868f01fe 0x22cc46f83cf0b1a 0x8f4028865b087e 0x10c01780370b8e) (w 0x11627b804480a3 0x23c412c822d0a19 0xe6c09482c3121a 0x8f44b4836105f6)) (q (w 0x3340c480cb1136 0x27c40ed81f70f72 0x17e0c480910336 0xe6c48782c31275) (w 0x1d7c1e78361003a 0x186430a843f0402 0x19611e81f903e6 0x27742af843f0a79))))) (q (q (q (q (w 0x39c11e80650376 0x66a032c1f10646 0x17a40dd80590e6e 0xba43c9801700ce) (w 0xb41148011119e 0xe6c161825d04b2 0xd6411e896906c2 0x17c04880650646)) (q (w 0x11419183590006 0x46017804300a2 0x59c297841b0f39 0x74067890f0a4a) (w 0x8f4157875f079e 0x7e40f9843f11de 0xdc00885f8802f 0x7dc4aa860280a3))) (q (q (w 0x237c201801680b3 0x1643018955087e 0x114008800301ce 0x46017804300a2) (w 0x118200bc18b13e1 0x10e0848161138e 0x4401b81af0ca9 0x74199840c80a3)) (q (w 0x1c0c44d81f703b6 0xe42b840598dae 0x184c0dd809100ce 0xbc073805900bf) (w 0xdc32a83230cda 0x4433080510ce2 0x10a028c0110bfa 0x34441a836d088a)))) (q (q (q (w 0x17c36b81d503b6 0x18ac07384cd055e 0x19c41d583230cda 0x14401b8655008a) (w 0x442fe8011005e 0x26ba008c0370056 0x20c1cd402f84a2 0x19cc07c8604806f)) (q (w 0x166a021c5ed0cd2 0x1462f087270e8a 0x16aa02cc0f913bd 0x14402c8661084a) (w 0x175a02cc2f70312 0x17e2fe85f9113e 0x12ec255833900b2 0x4402183250ea6))) (q (q (w 0x17b425686728087 0x19600880598cd2 0x1982039c4ad13bd 0x62402880730dc6) (w 0xce40e9805f05ee 0x12ec24384ab09ba 0x103c03283250ea6 0x8042f540438086)) (q (w 0x17842f2872700a3 0x1c6c329406585ee 0x1e6063889f13c2 0x1ee07b80310185) (w 0x5ac02e805b0dae 0x198433880b11136 0x1e600180790cda 0x19403c89bd0bf9)))))) (q (q (q (q (q (w 0x44021805909e6 0x16641c87728087 0x2c40ee89ff0fd1 0x17b433986050b66) (w 0x196008865d0cd2 0x8540f981f90c59 0x22414e820f05d6 0x1cdc2cf896f0fd2)) (q (w 0x13cc2c485a306ba 0x2c41b482010c32 0x17c42ec8611074a 0xc94399860f0c26) (w 0x10e001804300ca 0xbdc2f088170bc9 0x1cc163866080cb 0x1f7202fc05f00ca))) (q (q (w 0x1fa414e821505d6 0x1cdc2cf896f0112 0x1fb411585a306ba 0x17c42ec80b10df6) (w 0x17c37e860f0c26 0x162422b8003099a 0xfd42798325096e 0x802021c04307ee)) (q (w 0x124c453405f86d2 0x1a0a032c32306b2 0x19427a866908a6 0x19602181af0022) (w 0x12ac10c81af07e9 0x19433984f5076e 0x10e02183590022 0xe42032c0890b65)))) (q (q (q (w 0x79c10a407386d2 0x16cc0ee87bb0a8a 0x19403982c50596 0x19a4058867b0c76) (w 0x181400885ed0022 0x1d4a032c0110cba 0x1ce24e84f307ce 0x1ea03cc04300ca)) (q (w 0x624371805d00b6 0x5ac001859f1136 0x1ee1b480b10fea 0x16a205ec9990b39) (w 0xac02140c3941a 0x3460fb85d8819f 0x1ec0df88510019 0xc9441389990afa))) (q (q (w 0x157a03dc0c306d2 0x25fc30c40c390a2 0x164c06184af037e 0xda4192807b104e) (w 0x1ec05e860280f7 0x1e4067804303de 0x10a032c0650266 0xaa03cc0650b0e)) (q (w 0x10e02180650706 0x2e408681d50331 0x248404c88fd0a4a 0x1be43dc81a900ba) (w 0xda40d240658312 0x26646081b080f7 0x1fd405cc3610e91 0xd8427840bd8c2a))))) (q (q (q (q (w 0x33e0d8893703e2 0x1b6a05ec0bd0c91 0x1bda074c1e5068a 0x17e427c860303ee) (w 0x175c36f81e501d2 0x3de0e0859d0c0e 0x3e60c485cf0335 0xd441cd40fb81ee)) (q (w 0x4e417a40ff86ea 0x4261bd89f8820f 0x4361bd88890735 0xe6c03f87c105cd) (w 0x8cc08686a906ea 0x48646185d8821b 0x1c5c048810d020d 0x1d7430885bd0b9e))) (q (q (w 0x4842ec861d0c32 0x3ec30784f90c32 0x6fc25784b10382 0xc0207dc0f70b9e) (w 0x41e0fa82a108fe 0x436187837f0445 0x21b2090c3450da9 0x21412a412986a6)) (q (w 0x28c052849a825f 0xa601481b88267 0x88a09cc4a7061d 0x4a209dc2b1000e) (w 0x75c478412986e6 0xd5c17a416183c6 0x7a44ea41678d52 0x12f43e1830c82db)))) (q (q (q (w 0x9920b9c4870922 0x23741cd41778676 0x134c106833901da 0x72c036834a82f3) (w 0x23c43a8836d06de 0xb4c09a406d836e 0x5f61b48968826b 0x241a0c2c3e30779)) (q (w 0x43c06e857f02b2 0x1cac21e888281bb 0xc9c27c84b682b3 0x67600885f68333) (w 0xf5c21e80b909e1 0x12940dc81f1044e 0x40205cc0a30142 0x5bc03b410187e6))) (q (q (w 0xf8c21d407782b6 0x444266875d0b92 0x4462e880a5013e 0x68e25f81f70edd) (w 0x242b181bf0da1 0x172c0d183d6834b 0x68e24f80a50142 0x704080815b12d5)) (q (w 0x157c38180c70b6e 0x15e40d281a31132 0x6441d341018012 0x2444c855f07e6) (w 0xfac08883a68347 0x240d185cb07ce 0x4060d281010b76 0xe9c0d1c9390ae1))))))) (q (q (q (q (q (q (w 0x7dc00483f10f16 0xfd403b887e8397 0x1de2e883c3087e 0xe9c0b588bf0b31) (w 0x72c03b85cb07d6 0x212c25c85c70ba2 0x15e418f849f10ae 0x166203bc1a50012)) (q (w 0x15e40c486e303ba 0x240e083a7034a 0x2844da87668397 0x7dc00481a3022a) (w 0x6942bc81cb0b92 0x72e00481c1074e 0xe9c0e588950345 0x17542bc80770382))) (q (q (w 0xc7c0d281f70202 0x1ec2e340778012 0x24e42db89930203 0x6fc4fe41a383ee) (w 0x69600485630942 0x15e403b85c50346 0x113428241a38012 0x12741f383db07ae)) (q (w 0x29405081a30b96 0x68e00485d300ee 0x17140e083b70201 0x69444c85d500ee) (w 0x4060d185d10ba6 0x7dc0808939074d 0x174c0048579034a 0x28400488928203)))) (q (q (q (w 0x260c3b341a5814a 0x4442ea807907c6 0x172c24e81a5074e 0x17142bc81a30202) (w 0x29405085d300ee 0x216203bc009022a 0x5342b14101884e 0x16ec00480b10172)) (q (w 0x1cbc0808557074e 0x128c1eb83db022a 0x28405280110ac2 0x1e9205cc009013e) (w 0xbbc09941018376 0x158c0fb89730223 0x158425180b90202 0x28400485d50022))) (q (q (w 0x4060fb85628173 0x28c099c1f10372 0x28425181a38012 0x128c1eb843d0f4e) (w 0x172c05c80a1014a 0x28400484e6834b 0x1ac03e41cb814a 0x3bc1ec8271057a)) (q (w 0x10f41b085c70122 0x2843d381b70912 0x7dc004811b014a 0x72c25285630406) (w 0x45405c81a50b8a 0x1ae00485cb0236 0x4d41d082d90af5 0xf841d385d109f6))))) (q (q (q (q (w 0x1b6a03ec00907ca 0xbd405cc3390c82 0x1754245807d046a 0x3203ec32304ce) (w 0xce436d80ef83ca 0x1f41ef82b10736 0xda42e380910646 0x29405081b706c2)) (q (w 0x2400885d50952 0xbac195830080fb 0x46e1418970822b 0x155c2e88125128d) (w 0x5742db83e507d2 0x17342e085450012 0x7dc4a18562824b 0x284051807d03e2))) (q (q (w 0x1f6004806b0b96 0xa1c092818f00d9 0xdb410787c9024e 0x7dc44784d106de) (w 0x158c25f86db0d5a 0x1f428283df094a 0x171400885d50c82 0x17342e080a50142)) (q (w 0x1b603580090b96 0x4cc18c81730221 0x1f600480a10146 0x1f2092c55d06e1) (w 0x1b603685cb0946 0x44203ec1330f4d 0x172c1e880a10ee2 0x24036806b07a6)))) (q (q (q (w 0x44405081a28223 0x1b403585cb07a2 0x4403e85d48223 0x10f41e881110b8a) (w 0x284051806b00da 0xeea035c5cb0012 0x5c2036c0a5013e 0x20c191808502f2)) (q (w 0x14dc2e3834b041a 0xd841b484e91266 0x111c40e87590a8a 0x114c3d1841f0892) (w 0x103c036855711c2 0x1b6c2688115050e 0x8f42e685c1097e 0x2400885d50c82))) (q (q (w 0x4407085d480db 0x834274813080fb 0xe9c06380ed0062 0x1b422c855f07de) (w 0x8a412d801904b2 0x190403e840f077e 0x8f42e480a5013e 0x1dc00885d500d6)) (q (w 0xc8c45740318012 0xce41c283610b8e 0x11e423f84d30602 0x8a412c82c30792) (w 0x190403e840f077e 0x17542e480a5013e 0x1f7a050c23d0022 0xc040198115070a)))))) (q (q (q (q (q (w 0x11e423f83a709a6 0xc42af83cd07de 0xa0408380a108b2 0xefc114825904b6) (w 0x27c2e4807d081e 0x8f42e685c1014a 0x1b400885d50c82 0xc6004807700d6)) (q (w 0x257c19180371265 0x107c2a285c70eb2 0x134419c8115070a 0x19042e685c109a6) (w 0xb0c1d2882b11c2 0x8f400885d5020e 0x107c40e403786c2 0x134c2688037022a))) (q (q (w 0x17342e08107097e 0xe944158641047a 0x175447087a30296 0x25c2bc40378022) (w 0x52c01b825d0032 0x190401888e10f46 0x170400885d5047a 0x1dc03580090b9a)) (q (w 0x129c08687488063 0x10dc01bc31905de 0x158403583c30012 0x1c82004c5bb0012) (w 0x31c0fb87e31016 0x1b60c8856280d7 0x2203ec2a50a31 0x32004c0770062)))) (q (q (q (w 0xa341ce403183d6 0x25e1a8839c80ef 0x12fc0fb8713111d 0x243a68394813f) (w 0x245404480d48143 0x9a413782750142 0x129c08040a18012 0x340ee85788147)) (q (w 0xc744248914814b 0x9d413782690142 0x29410741018012 0xd8408040a18142) (w 0x284051830f0626 0x28600482250e9a 0xf6c1ea815704a1 0x29618a82f48147))) (q (q (w 0x12da080c3f10ddd 0xfac39c4107864e 0xc84467410d893a 0x114c40c4111922a) (w 0x9d4134826f0142 0x89c08085570012 0x24134822108ae 0x40408685708203)) (q (w 0x43402f85708203 0x9a413780a11032 0x404088800904ea 0x9a4137822104ea) (w 0x156a080c009044a 0x233c00683391192 0x894110832105ea 0x156a088c5790012))))) (q (q (q (q (w 0xf8c2ab80430eba 0x17c2b8849d0146 0x15e43a6822708ae 0x28440c8101074e) (w 0x9a41378111122a 0xd7a051c00904ea 0xcfc06a4101864a 0x44407784d28223)) (q (w 0x2064008855b0982 0x9d4134826f0142 0x3be051863d0012 0x87c0af88e701e1) (w 0x12141f281c9074e 0x8f417c809d0ae2 0xefc2a080a70116 0x105c1b389230dde))) (q (q (w 0x133c1c586f3081e 0x89c22b874309a6 0x156c11082170a9e 0x9bc05088190022) (w 0x18f4004827504d2 0x27616780ef0146 0x156c04e834501a9 0x9bc05088190022)) (q (w 0x18f4004827504d2 0xc8c17a409d8146 0x9bc112809d122a 0x24110827504d2) (w 0xce401884d2813b 0x442ad8579013a 0x9a413780a11032 0x28c31e800904ea)))) (q (q (q (w 0x18f4008855b097e 0x9bc05088190146 0xc6004827504d2 0x1261bd80910091) (w 0x27608c84430ef9 0x28e4af86010a65 0x26b206ac16b12c9 0x49c10a40ef86ae)) (q (w 0x79445540f1825a 0x4b61b988b4822b 0x1aa2098c3a90309 0x13cc10d413386fa) (w 0x794438415787da 0x17bc4f4859682bf 0x6c401c803503e2 0x13e42da877500ce))) (q (q (w 0xedc2ad8327096e 0x21410541718122 0x16d40fb85cf02d2 0x265401a85ef0b2e) (w 0x24403386070ab6 0x18720bcc3b7064e 0x5c61db817902e2 0x1f420bcc3450095)) (q (w 0x61619a82b3051a 0x1f420d1c3450b39 0x26dc1ce82d706a2 0xd6a0d2c0ef0d2e) (w 0xc9427a835913ea 0xc9c0d241c98122 0x17ea0d2c4f90122 0x69430184bf0e86)))))))) (q (q (q (q (q (q (q (w 0x7260e486068397 0x17f40d289290c05 0x12dc2f881f70eaa 0x181a0e4c1c9064e) (w 0x13e430184f51132 0x18cc08941cd8392 0x1a92089c43f0786 0x6ce0f881b30932)) (q (w 0x20c033884d0141 0x44c2fb81b30426 0x16e41f885d702d6 0x7342f886df0942) (w 0x72427c8603064e 0x17f407b878a8143 0xc9c0e484f50142 0x3de0d286028143))) (q (q (w 0x72a089c5051051 0x181a0e4c3390142 0x1e120e4c1c906b2 0x17ec0e5c4bf0c82) (w 0x26220e7c0a1039b 0x73c07b41e7812a 0x229426487d081ef 0x18c1d18761027a)) (q (w 0x5c40e480a1064e 0x69407b860709ea 0x1aac3d886de8143 0x1dac30140f78952) (w 0x181c08685fd00be 0x12741f18730827b 0x10c44f81a58bfa 0x4f6303813d0bae)))) (q (q (q (w 0x216c301805f0349 0x17c2fe41a58c0e 0x1e425a810d0c06 0x1e630384a1034a) (w 0x1e603c813d0be1 0x17c301832502ad 0x1b7a09ec6070086 0x17f4432843d1142)) (q (w 0x181c1b48043027a 0x1e603c81c100f2 0x1d2a09ec3f311e9 0x4f430186cf06c2) (w 0x181c03c85f7062e 0x6f435c884e827b 0x4f40f881f70be2 0x17dc24f831705de))) (q (q (w 0x17f209ec3c300f2 0x1e42fb813d117a 0xa4443a86de827b 0x12e20abc4f31096) (w 0x55c30183f501ee 0xdf43e886a90bf6 0xbd42bc824d0bfa 0x1d2c1878891125e)) (q (w 0xc7c044813d05de 0x1e42fb849f0c0e 0x26b43e840798b3a 0x3de0948783134e) (w 0x1e409ec0a10bf1 0x55e12688d680f3 0xc3a0b3c1670fa1 0x6962518579049a))))) (q (q (q (q (w 0x17e427080890ff5 0x11449784c90b3a 0x7262538312808b 0xce416189d30725) (w 0x73c1ca85f8839f 0x17e20f7c19d0562 0x73e0f789a7039e 0x2e60e780b90c0d)) (q (w 0x4f605c813d0c09 0x73e24f831f1169 0x127c18b82ef0611 0xce416180fc83df) (w 0xac40f740fd827a 0x4f40e787d0827b 0x2e4302828d030a 0x22a05cc0fd0bee))) (q (q (w 0x9c417140fd8a82 0x10fc3bc413d84d6 0x17c411b81f7030b 0xbc41b9881b0616) (w 0x115c09e8315033a 0x3da09ec605033a 0x18140ce83230122 0x1f4207bc60700f2)) (q (w 0x13ba0f7c37d06fe 0xa9c12c411d823a 0x7d61b582c509d6 0x160c01ac0350d01) (w 0x1f6c3dd8083010e 0x1fbc11d83b30256 0xa2c14a85fd074a 0x8d40d2857904f6)))) (q (q (q (w 0x24bc17a859d0452 0x17ec2f982ef0632 0x1e43028457033a 0x1e3c07b4087899a) (w 0x115c26680870bf2 0xe8405c839c810f 0x3de126888a8173 0x235c2fe806b0be1)) (q (w 0xe401180f70bae 0x1ae18c82ef0af2 0x6961ae8769010d 0xdfc0d2874f0c0d) (w 0xc64177836103de 0x56c32541ff8be2 0x17e4107820d010a 0x9c2ce882503ca))) (q (q (w 0x9e0fb84bf0af2 0x21c3e884270089 0x181c2bc8249034a 0x7dc3f185d7004e) (w 0xc2c11b85f100d6 0x7fc18684a30bfa 0x7ba013c31905de 0x11618c82ef034a)) (q (w 0x11430380e90b39 0xc6417784a71122 0x17e2022c0270e92 0x9c25380450d4a) (w 0x24405c402785de 0x167435085f906f2 0x180c254831909f6 0xbd2022c4cd004e)))))) (q (q (q (q (q (w 0x202419c82370dd2 0x22416788490726 0x9c301831905de 0x4f409d406b8b3a) (w 0x128c1cd85fd0516 0xe5435283790122 0x23a41ac831905de 0x114303806b0bf2)) (q (w 0x9e25480270c06 0x16740f286db00f1 0x1e405085f90346 0x9e0138605008b) (w 0x17ba01fc03f009d 0xda40c1406b8382 0x71c0a7826c810f 0xdb447781b7023a))) (q (q (w 0xc42af40a1897e 0x1294126840a823b 0x60e1ae84e0827b 0xee20d1c4a51005) (w 0x10d409841a58d52 0xf8c1d486a9034a 0xaac19586e68263 0x13bc276814508b6)) (q (w 0xa1c26687cb041a 0x77c36d84bf0e46 0xd441ab896c838f 0x54e0ca815283df) (w 0x3fa0ffc1690229 0xa0428c40ff8122 0x85410784d70286 0x2542101c7e50fce)))) (q (q (q (w 0x6c0d681a901da 0xa0c12f811b05fe 0xa1c372401b84fe 0x12fc36d84d112f2) (w 0xaac25f84d30656 0xe52076c7a7036e 0xb3409241a9848e 0x81e2dd8764835b)) (q (w 0xb34380801b08c9 0x27c0eb8161043e 0xdb40fb84450e1a 0x6e25f86ad0556) (w 0x17fc00d864101d9 0x17dc2f881f70be6 0x263200dc19d0c0e 0x46c2868701045a))) (q (q (w 0x27e22487590a66 0x78c106812709a1 0x2c1e281a683af 0xdb404f82fb031e) (w 0x10040db87b900ae 0x33411e81a10c12 0x1a24175809e8017 0x2c0fd84e9129e)) (q (w 0x1824200823d019a 0x8bc12c400b8342 0x151415782a30842 0xa0443b40578802) (w 0x142204fc11b0e02 0x146402b82a30cfa 0xc1c18082eb05da 0x14c4478856b0efa))))) (q (q (q (q (w 0x270202bc533055a 0x73a066c091064e 0x24c501411b86fa 0x69e3e78202831f) (w 0x183209ac0e70269 0x7b41a541cf911e 0x158a0f1c70101c2 0x4e63a682250272)) (q (w 0xdb40708a01043d 0x134a0f6c4bf06de 0x1e020fdc4c10656 0x90203bc37900ee) (w 0xa843be4203854a 0x442f742098546 0x51c0a783ce8417 0x25e1ba8096828f))) (q (q (w 0x5c210cc04904dd 0x624371821b80d6 0x1d5449c8674844b 0x173c07d82250cd6) (w 0x181c0fb821b0706 0xe8a10dc32702e2 0x41c30e422586ae 0x3ec0b8421b8436)) (q (w 0x25a210dc3830436 0x8ae11e836910aa 0x18fa116c3691345 0x8f404f84470d5a) (w 0x8be17682eb08f6 0x672118c16f0229 0x1e43028233804e 0x3ac1d8423b8c0e)))) (q (q (q (w 0x83423c84c1029e 0x20fc15183810f0a 0x104445d83dd02d6 0x8ec2f985ff0c82) (w 0x4860f2812081d7 0x11430282070339 0xce4170839a8477 0x7940ff86db0b06)) (q (w 0x24405c84fb0b3a 0xc8c022823b0c0e 0x12640d185788173 0xdd40db816703e2) (w 0x181c05c836106f6 0x2e62fc83230476 0x37c0f883110371 0x7fc2bc80ed0b06))) (q (q (w 0x17fc048859d03ca 0x3ac25283c30be6 0x8ec30380b90bf6 0x1d1c2ce40b98bf2) (w 0x17dc0ce83690c0e 0x11430280b9004e 0xda43c481b08173 0x3ac01385f681d7)) (q (w 0x175c06c81a10d7a 0x8cc30340eb8172 0x3ae022860501d6 0x3ae07582070bf1) (w 0x189430189090399 0x68435e85bb0362 0x181c05c85d701b2 0x11430280eb033a))))))) (q (q (q (q (q (q (w 0x7b40f989548173 0x17dc2f986410402 0x1814013819d0c0e 0x3ae30185fd008a) (w 0xd2c045811505a9 0x23ac29f8551024e 0x27c478852d03c6 0xdbc0fc863311c2)) (q (w 0x20443be88ef09da 0x17dc2fe85f30bfe 0x9c0ce8607097e 0xe0c22b80450c0a) (w 0x8ba0b3c0b901d6 0x1a34344847f0fd6 0x238a0dcc5f30bfe 0x9742c187a30066))) (q (q (w 0xe6c16182e10116 0x14fc19c83230122 0x151429686db0a52 0x6e41b0836d02c2) (w 0x17cc2ff8633013e 0x18140ce86070342 0x112401385f7008a 0x59c05c85fd088e)) (q (w 0x8ba045c0b901d6 0x1a343b986f5003a 0x17cc05c85fd0c66 0x181c2fb83690bfe) (w 0x1143028027033a 0x181c2fb83690efa 0x1143028027033a 0x2e404585f88173)))) (q (q (q (w 0x2e60d383928117 0xd041c58281099d 0x4fe09f829881d7 0x75c44b800b0035) (w 0x17dc0ce8607097e 0x22c2f881f7004e 0x11b200dc0450c0a 0x13dc3654027857a)) (q (w 0x22e07b811c808b 0x3820a8c7c902a1 0x840d8416183d6 0x384095819e82cf) (w 0x44323412b83d2 0x69e0088642833b 0x1e2a0dcc0110c89 0x56430741cd8382))) (q (q (w 0x187430683e30752 0x5641c180fa82b3 0x158a0acc78b0eaa 0x5660ac82ef01ee) (w 0x27240e689cf0bb1 0x13d430784f30c32 0x56619281590eaa 0x736128810f1295)) (q (w 0x5660ac83e30e65 0x197a0f1c47d0e45 0x243b241ed8436 0xc9407b8138840f) (w 0x17c2117c00905de 0x1834021861d0eba 0x17640ac8611045e 0xba119c619021a))))) (q (q (q (q (w 0x37c3ca80230092 0x3344df810f0aae 0x56411981bf093a 0x78c0cd402f8396) (w 0x72e3ae85a8821f 0x8cc017809b0435 0x78e0618592805f 0x86c0ef86d30bd5)) (q (w 0xbc333801b0136 0xbe119810d02b2 0x7c411dc369036d 0xbc342865b0896) (w 0x56408680430466 0x61c0ef86e2847f 0x199c0218685047e 0x564086801b0bd6))) (q (q (w 0x8fc117864c847f 0x9060df8232847f 0x22c01880df0d91 0x8cc11f8241063e) (w 0x8ce0ee85a48063 0x2c432c80830e7a 0x916021890502d6 0x16d2126c75d0ca1)) (q (w 0xc4122875d141a 0x8fc0ac810d0482 0x19ac0bc85a88483 0xb3c12086450086) (w 0x8fc0ac810d0062 0x90602185de82f3 0x9042f781210b35 0x5e42f1823f0062)))) (q (q (q (w 0xc600d810d02b2 0x190c021875d03d9 0x194c00d85e1045e 0xbc0ac810d047e) (w 0xf9c399402f8062 0x4860ef86d28063 0x22a20acc1590c22 0x56601781590dbe)) (q (w 0x176401783e70e75 0x1cc017415982b2 0x15a039c1590c3a 0x5e628581598472) (w 0xbe017803100e5 0xbd2018ca0d0035 0xba039c2ef062e 0x190437b422f83ee))) (q (q (w 0x8bc196801a847f 0x1904017810d0bc2 0xc7c01586428483 0x11c00d4245912a) (w 0x146420a87cc84a7 0x1314222844312c6 0x1eac27784f108f2 0x83212ac1a10c12)) (q (w 0x91432d816b04a6 0x43412081ed0bc2 0x1cd4371420d845e 0x9062f586670312) (w 0x254122c6390425 0xd6428a42538106 0x1d5444a824104a6 0xc9c26684f500f2)))))) (q (q (q (q (q (w 0x77c1964079805e 0xbc382801a8483 0x83403c81ed04a7 0x88203cc10d045e) (w 0x836177807301ee 0xd2117c4a911f2 0x7dc1204035811e 0x95e02186448483)) (q (w 0x1144041808f0489 0x43401781a103ee 0xfc09b871c848b 0xfe0ad879f009e) (w 0x8401f891108a1 0xea41f187671052 0x91434285eb0cce 0x113416082bb056a))) (q (q (w 0x94c08681a1093a 0xfe133802f03ee 0x10c32282470fa5 0xfc432866b064a) (w 0x83201fc253021a 0xc94021864506ba 0x24086866b0de6 0x402027c03f04a6)) (q (w 0x69417784d9052e 0x1e41c1822f0d52 0xbdc1f183a90012 0x732080c31f0eaa) (w 0xfc080415b912a 0x4c40034101809e 0x68424e81010226 0xea401f810d005e)))) (q (q (q (w 0x56a01fc04f07c6 0xfa027c3e30752 0x43433582570236 0x65c434410184a6) (w 0x132412882f1022e 0x9c401781a1112a 0x44c48986508227 0x219421e81f704a6)) (q (w 0xbc01f810100f2 0x13641064113864a 0xfc1388009009e 0xc7c3aa810d10ca) (w 0x2172027c1010226 0x13fc23383bb100e 0xbcc3aa80f7009e 0xf8c4328113063e))) (q (q (w 0xe0c01f81010752 0x23342da403f80f2 0x6c058802f0312 0x94c08685ef007e) (w 0x2254177808a805f 0xc42d2404f805e 0xeac02185df0c9a 0x225401f8079021a)) (q (w 0xbe192804f005e 0x1692018c92b0bdd 0x1c08e403f83ca 0x1e61558124809f) (w 0x1692045c00704f1 0x40632880e981d2 0x13a086c443043d 0x1342027c35506ba))))) (q (q (q (q (w 0x66a089c1e912ee 0x1aa417a41178d9a 0x77c46987228263 0x200407888f082b7) (w 0xa1c1b7834b010a 0x3c40ac881c832f 0x65c3fb859b010a 0x1c8c49886db050e)) (q (w 0xca425f801b03be 0xb74170896d0b02 0x1a8c2f385db0736 0x24406d85ef03de) (w 0x44c00d40f18bc2 0x2474101848300ae 0x14940f04057897e 0x166a0acc52f0dce))) (q (q (w 0x179c2ed8159067e 0x24406d85ef08ae 0x1904070419784f6 0x1a24050405780ae) (w 0x65c17586db11d6 0x179c2ed805702b2 0x7dc13d84bf08ae 0x1df40db81f303f2)) (q (w 0x25b404880db0bde 0x1784078836106ea 0x28601886da80af 0x1ea2022c2dd0089) (w 0x187c2cd40f18d52 0x25b20acc5ef0bae 0x27340cd419786fe 0x83c10a81430246)))) (q (q (q (w 0x44e24181128287 0x2440df88430361 0x4433f41cd864e 0x214310801a83c3) (w 0x2062101c2df0b16 0xca42d282030432 0xd841ac839b0b8a 0x36c326816b0646)) (q (w 0x1942101c36d0122 0xdb432881fb007e 0x1e40db403f8406 0x158203cc4bf09da) (w 0xbbc09842038eea 0x2a42d7420d862a 0x8661438420842b 0x1692117c16b12cd))) (q (q (w 0x77c25f84d3068a 0x8ce1198396848b 0x26c12681990c99 0x19142ef82330c1a) (w 0x264c182864c8333 0x19140cc81c102e2 0x6a0b8c01b0c9e 0x41c30680c70e06)) (q (w 0x31e2ef802f0c8e 0x7c40d880910405 0x225c30681bf1252 0x194432684bf087e) (w 0x191c06384f509f2 0x31e3278327005e 0x183427a88990ca1 0xfc447b864d0976))))))))) (q (q (q (q (q (q (q (q (w 0x5c406389930382 0x193c0178647064e 0x31c0808642818f 0x5bc43f4101899a) (w 0x41c39f858a820f 0x70421f80c70c86 0x191c328876b0c9a 0x404482864f005e)) (q (w 0x241442541018c9e 0x41e32784a1037e 0x191c083822f0c99 0x177c0638643005e) (w 0x1832083c64f0202 0xbc32381070322 0x41e08085df0c9e 0x190c08382450ca1))) (q (q (w 0x1be2083c01b018e 0x8620a7c14b029e 0x42c04088d50162 0x22e178808a82df) (w 0xe9c47681c30d39 0xc54254894506f2 0x42419c80a082e3 0x5c42ef820b0022)) (q (w 0xcfc4e240a1812a 0x83c0b286db068e 0x179c0188085022a 0x442cd829d0bb6) (w 0x16040b885df0416 0xe0c02b40318142 0x15e01881710bbe 0x97c11c800f122d)))) (q (q (q (w 0x22c17a822904b2 0xcfc0c6858105be 0x67c0cd8231068e 0x6c2cd80150e4a) (w 0x176c2f3892b074e 0xc42f582c303de 0x5c42ef820b00ae 0x25427d83a28117)) (q (w 0x22c01881ef0952 0x166c11885810022 0x17ac0b885df0416 0x12fc0bc403180ae) (w 0xc6191803080af 0x50a045c37d032d 0x2243dd88850ffe 0x176c2f3801b03ba))) (q (q (w 0x17842cd80890686 0xc5c42f40318062 0x28601885ed093e 0x59601787c70bc9) (w 0x13bc2ec81f10051 0x246c26d84bd0d5a 0x178c0b285eb09e6 0x88c17a86a90526)) (q (w 0xdf41bf808b13f6 0x127c18b82ef06c2 0x17b401780a1046e 0xc5c177830d0062) (w 0xa601885ed093e 0xde4018874b0bd9 0xa601481590bc2 0x10fc25f88970bb1))))) (q (q (q (q (w 0xc42f6802f0bca 0x13b40f881cc8117 0xbc2f2843f097e 0x22e04580310bda) (w 0x17b427c832110d9 0xb5c45840a18062 0x17ac27c80a103de 0xc42f683210116)) (q (w 0x13d41ac886c8117 0x17b4190808b0436 0xc942f6408b8062 0xfb402140a18062) (w 0x17aa0b2c4f30966 0x284250816500be 0x17b401785e502b2 0x178401485df0062))) (q (q (w 0x223400d40a18116 0x178404480a101a2 0x11da045c59b0116 0xd8401885ed005e) (w 0x28601485df0116 0x27ec15982bf08dd 0x22c1f68427043a 0x17b405085eb09e6)) (q (w 0xa42ef80430062 0x1d5c3a785d88143 0x22c1b080310bda 0x142068c0a10bde) (w 0x5642f080d109f2 0x177c04583610142 0x17b401785e50052 0x7e430040298062)))) (q (q (q (w 0x127c18d812c8063 0x1f5c0a080f280a3 0x286013807e8117 0x257c29984490f4d) (w 0x1be400e869a81a3 0x182c01784c2803b 0x5060e083b681e7 0x1a0c01584530ce5)) (q (w 0x5040d786690706 0x22142d241018202 0x56600e89488283 0x4400d81890281) (w 0xa440e841018202 0x5061ac82b709be 0x10e0808043018d 0x5a4326879b0b15))) (q (q (w 0x1540a040c782d6 0x15619184f701b6 0x1c403782890249 0x84c01f81190b4a) (w 0x19340e781f704aa 0x4432480c700aa 0x6e41c181a10c12 0xfe02181010052)) (q (w 0x255c40881f911e1 0x1c3421f89291076 0x23c402b4043897e 0x15243ef80fc80ab) (w 0x111c1b782a880af 0x7dc0e3406f8412 0x193c100867280e3 0xfe01f860c818f)))))) (q (q (q (q (q (w 0xa201cc0390051 0xd5400340fd8206 0x44306410186ba 0x50600482208207) (w 0x4e20b2c4a7118d 0x4e6004831907f6 0x1dac3ab806d0051 0x4430580f309e6)) (q (w 0x9bc08e81390ac2 0x156c004826904ea 0xdfc124406d8036 0x24e049810881e7) (w 0x141a002c0090009 0xffc40a410987fe 0x22e0a2808a8273 0x43a086c4450219))) (q (q (w 0xca4088410f83be 0x51625f89308223 0xa2037c24300dd 0x5c625d81698382) (w 0xa20bcc3f30051 0xfc4014417b82f6 0x6661f78028832f 0xa20dcc3e50051)) (q (w 0x6f401441c187d2 0x5fe0bf8028837b 0xa20bac1750051 0x6ec014403b8076) (w 0x36606c80288377 0xa206bc0d70051 0x39c0724029820a 0x2fe07380be81cb)))) (q (q (q (w 0xfd2082c0e70301 0x39c0e1418181ce 0x4d622b813481cf 0x70e0f4821501c1) (w 0x736036861f0019 0x56e20780a702b5 0x127c18f81690971 0x7460cc83bc839f)) (q (w 0x6640e8815b0771 0x1b41138141023a 0x6663a0806c82b7 0x97c04282090285) (w 0x10741d681110af6 0x43c392802d0076 0x153c10b869d033e 0x6642b181bb03d6))) (q (q (w 0x15dc191800d00da 0x24134826f039a 0x43a006c15b0aae 0x67c05383bf081e) (w 0x5040ef86d30aae 0x6c006806d044e 0xa840fd80b8801b 0x6ec0da402d8726)) (q (w 0x5d408f406d894e 0xe400640a782f6 0x446003800c8173 0x2fa052c2ef0149) (w 0x47e1df829b026e 0x4de306868d0c25 0x87a0a0c0e10ca1 0x58436d815b867e))))) (q (q (q (q (w 0x19c0b3800c82eb 0x7c424b824a82cf 0x129406c81b1036a 0x5d60f5817482f7) (w 0xbbc42f88910131 0x76c49a4099894e 0x73601d80668333 0x207a0e8c197039d)) (q (w 0x6ac06783610182 0x28418540c1887e 0xa40ca80a68143 0x612067c1bb00da) (w 0x15da0cac6cf1016 0x65c2dc41ab90a2 0x127c348885e832f 0x7be177884e83b7))) (q (q (w 0xbbc427802310bd 0x15da0fdc49f005e 0x8442c640398072 0x6c40ee81f10356) (w 0x6c04180d70b4e 0xe40b480670aee 0x1a439981790cb6 0x54c01440398036)) (q (w 0xe2014c1b1036a 0x64432a4039864a 0x2bc44e40d7805e 0x67c240818d0316) (w 0x195c31185470336 0xe40178655047a 0x6120a9c01b03be 0x13cc32d843f12fa)))) (q (q (q (w 0x6fc0a9865f0eae 0x8f400d80d70c1e 0xe601786550072 0x35e3f3816f0035) (w 0x23ac02b81150695 0x35c068815d04ee 0x1f1404f85450ad2 0x10c03784bf047a)) (q (w 0x69c32f86570c46 0x34601c865d05ee 0x4e4093870b0035 0x29c43140d78c46) (w 0x1d6400c81c504ba 0x238413b82b9087a 0x6611e84bf0f46 0x6402b808501ad))) (q (q (w 0x171c0f280e1081e 0x99429581a109fa 0x8f404f806f0f8a 0x188c021865b01a2) (w 0x19740d3865f0cae 0x4e2053c2f70072 0x1c04475840f0032 0x99429580a70696)) (q (w 0x68411e87c5013e 0x13f403784bf0b8e 0x195c31180430cb6 0xe432e81a70cbe) (w 0x2a00cc0d105ee 0x183c0fb889703ae 0x69c32f84bf0032 0x2e01c865d05ee))))))) (q (q (q (q (q (q (w 0x71c0f881a30aed 0x2c32a86230036 0x197417b81a70cbe 0x6c0ef88d10072) (w 0xe432e81a70cbe 0x188c038401985ee 0x69c32f80190c1e 0x2c01c865d05ee)) (q (w 0x4c0a6400b8036 0x660ec851c8027 0x1f2014c02901f9 0x13b434f877d049e) (w 0xe625f83a50eb2 0x10e20f80b70761 0x11d203ec3770731 0x29e22a842f020a))) (q (q (w 0x2de04b837b0221 0x6ec068c0b900cd 0x3f60f889d081af 0x19a082c00b0c85) (w 0x3c0a641158376 0x43a007c0130f5a 0x812009c0190212 0x4f4006410f8112)) (q (w 0x2692093c1b90752 0x684304800f059e 0x940aa80e4801f 0x3960ec87d4804b) (w 0xa4c36b81d30305 0x26209ec35d05ea 0xb20a6c3190376 0x2240f28747068a)))) (q (q (q (w 0x1618c8004805b 0x54e085813911a9 0x6ec0a680d90361 0x36405c80ce82ab) (w 0x225c05e40cf8382 0x13c20aec4050802 0x1c7a0c1c1fd029e 0x4220b2c18702ca)) (q (w 0x7d2084c16d0dc6 0x2bc09c85430326 0x5bc04086e30ad2 0x42c0c588d503b2) (w 0x2be19d8341097e 0x23e2004c009019d 0x1d408a40cf85ee 0x1b5c30d81550217))) (q (q (w 0x45440d89d6822b 0x45617781dd0172 0x32067c5b3019e 0x23d209cc2ef01ee) (w 0x76c2d4415582f2 0xbc2d5831703a2 0x1b5c30c416d8b62 0x184c0ed861082df)) (q (w 0x5b40ee816f110e 0x2e40338075029a 0xc5c0aa81d102d2 0x33e067802f0e96) (w 0x33c34383450b65 0x16ac41d85b082ab 0xd143a58361005e 0x1ac27f87ae82db))))) (q (q (q (q (w 0x33c0aa838302da 0x33e0bc81ce80d7 0x4ca035c06b02aa 0x1bec2d4813386fe) (w 0x1d2c03982290b56 0xce41a285b3005e 0x64430d415580d6 0x19a417781331036)) (q (w 0x4e433982290df6 0xbdc17788f905ea 0x19820b6c06b0672 0x16ac0ee85c30266) (w 0xbc3a580730452 0x5be0b6806b0672 0xbc0c087330c21 0x1d2c0c887c70266))) (q (q (w 0x127c42f823700e6 0x199a0c2c3170672 0x8a40c286fb0266 0x1ac19c874b00e6) (w 0x1ca0c2c16f02da 0x62e335874b0266 0x23d425b81910df9 0x62c18f845709e6)) (q (w 0x1cc11486fa8317 0x55403583390316 0x1ae0c2816f02da 0x195437d81330ca5) (w 0x5b60fb819482ab 0x5be16c82df0221 0x556114802f02a9 0xc7c01781db0ca9)))) (q (q (q (w 0x5e432d81d10ca6 0x55424f81690e62 0x167a039c74b00e6 0x127c4a941558322) (w 0x6fc060407380e6 0x1ca0c2c1910c1e 0x442039c06b0672 0x13dc022812900fa)) (q (w 0x1f618e8379008b 0x19ca04ac0950399 0x1d2407b861b02da 0x1a0c18e82ef023a) (w 0x197419c807d06f2 0x197207bc06b00e6 0x476039806b06f2 0x2141cd82e10b29))) (q (q (w 0x1d2430d815f0106 0x197418e8339023a 0x16cc07b868700d6 0x20c0af411d80e6) (w 0xde43a4839d0c36 0x3dc343811d09f6 0x197418e85b30672 0x832035c06b00e6)) (q (w 0x542039c37306ee 0x3de0fe814911ce 0x72424c802510dd 0x1cc0224025804e) (w 0x4c2022c31506b2 0xbbc4488715009e 0x96012807e809f 0xb3c044806b0725)))))) (q (q (q (q (q (w 0x1fe2d986830cba 0x1fc18e816d0d05 0x1fc30d82070ce6 0x2442df8024823b) (w 0x9c18e84a7025a 0x472012c3790c5e 0x4e203fc07f128a 0x1e0a08ec2f711f2)) (q (w 0x13dc03e89b10122 0x16ca094c31d00fe 0x1bec334412d910e 0xbd411481150266) (w 0x23e417785b30202 0x187c2d9411585ee 0x23e444881150d0e 0x1d2425382ef05ee))) (q (q (w 0x19cc096861b006e 0x45609480378cba 0x16cc0ee806b0db5 0x45608a81298d0e) (w 0x26c201bc11d006d 0xdc03f807d0352 0x3d201bc129022a 0x44203ec0c50116)) (q (w 0x1ce1bb807306ae 0xd840338083071d 0x1d22033c31f0e96 0x19a03fc14d0216) (w 0x21cc2d84067859e 0x1ac03f80670c32 0x5a418f80b9005e 0x3043074067806e)))) (q (q (q (w 0x19c32a865b02da 0xdc0b4831f005e 0xe0c2ee81ec80cf 0x127c0b4883d00ff) (w 0xdc0358067063e 0x60402784fe80cf 0x16aa027c7330eae 0xb3c025822f005e)) (q (w 0x12c0c286548097 0x4ea025c02f063e 0x1de1ca878100ee 0x1da045c02f051d) (w 0xc7c01784f50122 0x272c050405180a2 0xbc04583790122 0x1de01b8067063e))) (q (q (w 0x92028c05100fd 0x1440254025805e 0x12e035803700ce 0x14601781910ce1) (w 0xbc028804f0c31 0x1862027c31f093e 0x12c0278077004a 0x262012c067006e)) (q (w 0x12e0df89c100ea 0xa5448f804d014d 0x229403182f509c6 0x13cc4258101085a) (w 0x1c944d5404d805e 0x1c026804b0b9e 0x7bc0fd8891004e 0xbc177874b10be))))) (q (q (q (q (w 0x46c067831f093e 0x184c1208674800f 0xdc0038024804f 0x262c43c400780d6) (w 0xde43985b2804b 0x16ca025c1bb02f5 0x1c32786831332 0x36405c8028809b)) (q (w 0xa60dd84a50382 0x162020c0410019 0x19cc0be81f10376 0x1c32783690052) (w 0xde01b861b009a 0x32424182ed02c5 0x7740448336809b 0x1c327867b0c76))) (q (q (w 0x3201bc5b3006e 0x104029404f90a2 0x261c1734051811e 0xd641d18761114a) (w 0x1d3c0b7877a80a7 0x1a1c0af80850b2a 0x16cc048809700a6 0x14e01b865d0646)) (q (w 0x13ec01589550ce5 0x1c327868300a6 0x14e30d81f7006e 0x25c1d187611065) (w 0xec020872c80b3 0x57c042859502fe 0x14c30d81af0d0e 0xee2d980370cba)))) (q (q (q (w 0x6ec020c09101a1 0x197401d80538646 0x24432e403b806e 0x4b430d4067806e) (w 0xd844f2839a80d7 0xac33980c7087e 0x1974191803b0c9e 0x1a0c0038067006e)) (q (w 0x37c0f8899e8057 0x8fc00682f5094a 0xe7402c8361018e 0xec015868709f6) (w 0xdc32e832300d6 0xae341800700ce 0xce41ac86db0d0d 0x77401b865d0056))) (q (q (w 0xc8c32e402b8b66 0x7fc3434059806e 0xac01b865d01b6 0x165401d85b300ce) (w 0xf04369866880d7 0xf414a846b017e 0x276c01a8051027e 0x940f3803b001a)) (q (w 0xdc32e802b05c2 0x1a1c0f5806b00b2 0x1974033802b01b6 0x7ac38b85b3006e) (w 0x16cc03380db0d0e 0x9601b865d0056 0x16aa015c08502bd 0x163201ac5b100be)))))))) (q (q (q (q (q (q (w 0x162c2c9858f00be 0x2c1b4808f104e 0x940178007020e 0x184c39e80d6806f) (w 0x94017805f10e6 0xee0ee8007020e 0x6fc06188e50721 0xc9401d88730c32)) (q (w 0x1c083802506d2 0x41c012802f006a 0x41c01a8089000e 0x2c012802f000e) (w 0xd60038037020e 0xde1d18357016d 0x1d84452816f05cd 0xedc03189e70746))) (q (q (w 0x9427a832706b2 0xee1c1802503da 0xf619081690081 0x10601782410c25) (w 0x25c0b78037136d 0x13a01bc0910642 0x2142c2803701f6 0x7741c188990e7a)) (q (w 0xf40208321099a 0xf601a80250076 0x3340068021022d 0x8625081dd037e) (w 0xf601a803d004a 0x164a015c02b03c5 0xac0b4803703fe 0xe0c01580fb064e)))) (q (q (q (w 0xec2668025064e 0x1862015c035007a 0x9401e802b0042 0x1ac41db4021806a) (w 0x552015c38303da 0xac01785ab0136 0xd4012838303da 0x22642d8402b8042)) (q (w 0x15f201bc02f0b56 0x65c2d48439012a 0xdc2cf81bd064e 0x16c401a802b004a) (w 0x87c3ce40358042 0x7e40f982af06da 0x16ac0b582011252 0xd42d885a1005e))) (q (q (w 0x1c01085a50056 0x1dfc0884021804a 0xc840778097016e 0x184c43985aa8057) (w 0x5e40178733006b 0x5c201bc0250042 0x940108179064a 0x187443985b48077)) (q (w 0x9427981790e66 0x1ec083403d8042 0xda43a3859f000e 0xec01e8007020e) (w 0x840bc8733006e 0x20c0b34037804a 0xee0db882303e2 0x1a3201ec4830de9))))) (q (q (q (q (w 0x106003810706d2 0x1dca028c6c50bd1 0x1bd417680510192 0x41c11e889f06d2) (w 0xd2020c041000e 0xbc01084f30eae 0xec2d54035804a 0xd40138675037e)) (q (w 0x41c1b48037005e 0x9e0128325000e 0x1dcc09b804d0de9 0x8f4012802f0e6e) (w 0x1c0838369113e 0x13cc0278596805f 0x840178757037e 0xda44138025064a))) (q (q (w 0x102017c007020e 0x9c11e802f007a 0x9e0038107006e 0xaa017c3850155) (w 0x9401084f90122 0x1e0038027020a 0x860c4814f01ed 0x1692012c19d0ce9)) (q (w 0x1e9a013c5b50022 0x4ac3ac8519028e 0x8f403787c5013e 0x13140d640198032) (w 0x280401081830232 0x75436b40218f92 0x66400e80211292 0x760c486e103ee)))) (q (q (q (w 0x7cc28f81750119 0xc157870f03f2 0xae06c848c8043 0xd60f4841f01c1) (w 0x151201bc1030c39 0xd0c3dd83650166 0x5cc09e403b8112 0x7dc022831501c6)) (q (w 0x257c107403d85de 0x10604481dd0076 0x11c2021c3a50085 0x8f4392819b005e) (w 0xd043328258805f 0x44c37a40458596 0x2bc072404d897e 0x7cc143805480a3))) (q (q (w 0x3b407086db028a 0x8b4028853280ab 0xcc03e851880a3 0x16604f805702a6) (w 0x16405880810071 0x1bc04f854500a2 0x15a01cc23d0f8a 0x10c0e1804d0066)) (q (w 0x1f14037809f0072 0x5643814033847a 0xd040bb403983ee 0x4e09580128087) (w 0x13608281af0ca1 0x1ca028c00300e1 0x191a02bc00506e6 0x183202cc64d0052)))))) (q (q (q (q (q (w 0x134001805900e2 0x17e10380598c9a 0x2582031c4a70365 0x163c03185ab03ba) (w 0x18e18e81bb012a 0x18e031828f0c25 0x1a202fc05900be 0x17c32d86550012)) (q (w 0x27640da400980b2 0x129406c85a50376 0x4141828651007e 0xfe00486470c8a) (w 0x16601f820700c5 0x26ca033c0030039 0x1ae06c806d030e 0xc035801d0c1d))) (q (q (w 0x195432b803f0012 0x374361400980b2 0x6e40dd84a501b2 0x1924033401d8752) (w 0x115c323801d0c1a 0x2201fc00900be 0xfc031803f00ae 0x19540938068807f)) (q (w 0x2601f8009020a 0x15201fc32301fd 0x77c0148611006a 0x2400886310006) (w 0x14c30e4057800e 0x44005805700b3 0x186202bc0070012 0x24005805700a6)))) (q (q (q (w 0x1c00880f880af 0x1c1a02bc0570012 0x2c0ef80e100a6 0x4402c84570012) (w 0x16600380090016 0xc416183611161 0x784032870311ce 0x1640fb80510cd6)) (q (w 0x115c00184a909f6 0x2c19180070022 0x4a018c0570012 0x71c0fc8723050e) (w 0xdc25f81df0db6 0x1c1d582f70006 0x4401480f908ae 0x14600380310012))) (q (q (w 0x24404b87610349 0x1b6c0708339081e 0xc8c17b803703be 0x1c254801109f6) (w 0x6e4028801d01f2 0xc400380110752 0x184a00ec0090016 0x74004800b00a6)) (q (w 0xbdc00e819d01f2 0x1932005c0070012 0x6c401d808901fa 0x6ec06c85a50052) (w 0x7605e80030c1a 0x2c00e83190271 0x187c2cf401d8786 0xbdc0dc802b006e))))) (w 0x1c00e83c30016 0x53 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,15503966423),(3,983093),(4,459419944321720360),(5,56081535901736),(6,134),(7,2292164854299133481697757454548998),(8,16979533911),(9,4612190476566335496238),(11,483381),(12,4612163456618577018933),(13,52),(14,1040378796546891816),(16,2535581006945413685433164730998800),(18,1035945570361876582),(19,117656066662428),(20,1040457411628277800),(22,68725986836509),(23,20771337624603172408525831337209724981),(25,309518863655467940562902360105),(26,68726255165485),(27,963870384137904182),(28,262474118076970830992528212008),(30,9335137992516716388405),(31,15101288656),(32,3911146629077720727581),(33,123315045764145496264917058),(34,563003284903215164),(35,123151745261621),(36,15101190279),(37,1040432125545472040),(38,1085485166262747222),(39,14497022097),(41,15100993576),(42,309518863655463436963275046956),(48,10256777048639016419346),(52,123157516910645),(55,68726389661775),(60,309517049897745089800708833342),(67,53332153065504),(73,1013430876934627473),(74,1013428675763380264),(75,1153045214363582624),(78,68727060684848),(81,14905478176595635552300),(82,123709823836356),(86,418865005472260125),(90,9335025392079934619783),(93,10773348928149529100292),(101,56628540227631),(104,118759605141544),(105,24741763350557),(106,563012079989465129),(112,8389492796),(115,136351858475049),(116,117656133574742),(117,563017030140936269),(120,8892393620049026040014),(121,118761685901447),(124,16911884341),(130,15034138720),(132,20771459333908819869865572055300554793),(134,37783101327077308130410554),(135,53332421566493),(136,14631420108),(143,584376917884791654870345613353),(144,68726255165481),(145,3557138464),(146,262472306053458114634320543810),(151,29139809837073),(153,125909048418501),(154,1117018609252900881),(156,15503917271),(158,76473782435555132066684981),(160,1135024761089998908),(161,262470492037476332793326116896),(162,8389099567),(166,1035946124547383336),(171,1040450275608289415),(173,2535581007851997329148947311476765),(174,876630),(176,68726724927517),(178,968374536339439667),(182,972895724596158519),(185,138003206561854),(199,123708951216273),(200,56628540252201),(219,8389378110),(221,12416639016),(224,132506789404712),(227,563006032944021557),(229,8412278309690940923932),(274,9445746394416664912032),(277,828762943663120471),(278,68725987008559),(282,15302492357),(285,68725987008574),(313,68725315878991),(386,68727060865077),(406,279256165937225769),(417,53331481591837),(421,262472305979671133941301526556),(458,15101255878),(510,55528894308381),(580,8560329635047307460663),(618,279806487847956192647444668422),(647,3318039),(652,262470492037476332793191841836),(657,3252517),(664,1783483730447679532),(674,14942340130748496445506),(743,16911933493),(792,16912310325),(844,51682885394454),(846,123709555146888),(852,125908712800453),(863,1842001935952134150),(873,55529364168745),(876,6789226046583313539159),(877,8389361724),(880,3691397158),(884,13221101638),(885,1013430876867526816),(890,53332153090118),(891,62126568210473),(898,8389058613),(912,51681207705638),(913,68727664902197),(926,62126433837088),(932,14899929271),(936,68725987008567),(971,7584145425),(994,6912958551),(1019,770107),(1046,2751758353),(1071,135254427492550),(1081,53330005368861),(1089,68726859505751),(1090,3557179421),(1091,3691421725),(1096,1108004270019068111),(1101,3691421718),(1120,126457663250599),(1133,55528894382121),(1153,9298172442926566744188),(1158,1819512527668027438),(1183,3691421741),(1186,15101255863),(1283,139103053660188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x77c01a830500a9 0xda40258611006e 0x18c417b80030052 0x7400883c30016) (w 0x9c003401d800e 0x13c41b080050053 0x66c0ea80390296 0x21cc49f86e102ba)) (q (w 0x7dc0c483c30016 0xf0c00181c7003a 0x1a12002c01d03ee 0x17439081c1001e) (w 0x1d441b4848900b6 0x7dc00280111136 0x7400383c30016 0x2c01685aa800b))) (q (q (w 0xba007c0050006 0x76001823d008a 0x190a015c0530209 0x1f1428c402f80a6) (w 0x1fdc00e806f083e 0x3ac0ef800f0e46 0xc1b48631045a 0x7625f80070022)) (q (w 0xdbc1b680ad0695 0x6dc10783ff050e 0x77c00180e10db6 0x185400c403183ee) (w 0xc00e800b0062 0x2c07c80368017 0x1b62005c0070022 0x2c007802b0376)))) (q (q (q (w 0x6ec115802a801f 0x1400780250016 0xe1c03c400b800e 0x1b6c0db82870656) (w 0x1924001820f01c2 0x3a2007c1f703be 0x3c306802f0016 0x221c013400f8016)) (q (w 0x10200cc007001e 0x169400ec0890246 0x9600586490006 0x25432687970b15) (w 0x94321804d0646 0x3c00c80370376 0x1c002800b0c8e 0x1c14016859e8017))) (q (q (w 0x3cc05a400f8006 0xeac18c800d046a 0x148c03080010176 0x32c48685310a1e) (w 0x75407c813d0b56 0x221c49f819b02e6 0xbbc18c818903ee 0x2c17b800502ba)) (q (w 0x400e859e8003 0x2c17b800302ba 0xb0c37480a48003 0xe5404886eb046e) (w 0x183c36d83390033 0x76005870503be 0x11c07c803d0b61 0x624443816d0336))))) (q (q (q (q (w 0x2c17b80090632 0x183c1ac80188013 0x400e80090c3a 0x1d43a440018016) (w 0x1418c80d1029a 0x600580010376 0x42cf81910b55 0x2240698040800b)) (q (w 0xc0ae80050013 0xc6409c800105ee 0x281c17a400580d2 0x22142d485cf0266) (w 0x23040b288db0336 0xbbc448885f0002 0x2e3a48361094e 0x1400581570019))) (q (q (w 0x40018008800b 0x1618c80048013 0x32005c12f0001 0x12a4073869d0046) (w 0x40028395063a 0x160028945000e 0x7dc19681dd004d 0xdc0028001000e)) (q (w 0x1c1400cc007000a 0x7c35f8042803b 0x63434c86f504e6 0xcec08681090906) (w 0x1b6c07080eb03e6 0x12fc11d888306d2 0x77c0008003045a 0x3e0078018803f)))) (q (q (q (w 0x167c005804f0b09 0x3c0828323003a 0x400284a901ce 0x134326400f800e) (w 0x140144019800a 0x143248008803b 0x14082801d0013 0x3400a84d48047)) (q (w 0x6432480010006 0x8c2d281dd0706 0x142d24015800a 0x4a004c0090033) (w 0x7ac36d8145068e 0x641d580150027 0x8c09086448047 0x8e00280150002))) (q (q (w 0x4942a280170145 0x27420b8419067e 0x192400181410db6 0x640f584cd000a) (w 0x8c000816b002a 0x7c08240098012 0x18c400781a1000a 0x7400380090022)) (q (w 0x2a40198054801f 0x43188003105a 0x77c00380090022 0xfc0784015803a) (w 0xce420785ab0126 0xb8436d80e10066 0xc2d880150afa 0x2400880010c62)))))) (q (q (q (w 0xc8c00e81df000e 0x409085a9001e 0x4d40104015803a 0x5406a873d0396) (w 0x740ef800f0706 0x4400084a90c62 0x50a007c0070012 0x2243188343010e)) (q (w 0x44001810f03ba 0x240028105001e 0x7cc0ad4005800e 0x58436d8145013a) (w 0x5ac06a81eb0006 0x125408f40038002 0x1aa41ab842905ea 0x5619180010222))) (q (q (w 0xfc00a80490019 0x3c005859705c2 0x1400380090022 0x341fe866a801b) (w 0x2400780110002 0x1c0088685000e 0x1b4c009400d8012 0x3c006800103d6)) (q (w 0x240c1128110801b 0x63c27d8323012e 0x1bdc2cb808303e2 0x12a400581dd0e7a) (w 0x1c00480110002 0x3422b8005001e 0x4001800c8003 0x1b001e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h52 h58 h59 h63 h64 h74 h75 h76 h79 h100 h106 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506578 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u79 Z1596 79),(R u37 (R u21 Z2716 21) 37),(R Z4045 u90 90)⟩,⟨(R u79 (R Z776 u75 75) 79),(R u37 Z1908 37),(R u57 Z2927 57),Z4159⟩,⟨Z1037,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3315 u96 96) u127 127),Z1037⟩,⟨(R Z1229 u96 96),(R Z2429 u127 127),Z3900,(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1692 65) 101),Z2776,Z4084⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),(R u121 Z3029 121),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1076,(R u106 Z2261 106),Z3475,Z1076⟩,⟨Z1341,Z2486,(R Z3947 u78 78),Z1341⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1775 36),Z2812,Z4100⟩,⟨Z936,(R u101 Z2000 101),(R u57 Z3111 57),Z936⟩,⟨(R u21 Z1130 21),Z2343,Z3635,(R u21 Z1130 21)⟩,⟨(R u76 Z1440 76),(R Z2593 u122 122),Z3991,(R u76 Z1440 76)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u37 Z1873 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4141⟩,⟨Z983,Z2057,(R Z3209 u122 122),Z983⟩,⟨(R u32 Z1191 32),Z2382,Z3773,(R u32 Z1191 32)⟩,⟨(R u32 Z1514 32),Z2674,Z4025,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1620 32),(R u101 (R u85 Z2742 85) 101),Z4051⟩,⟨(R u32 Z793 32),(R Z1931 u166 166),(R u121 Z2936 121),(R u32 Z793 32)⟩,⟨(R u21 Z1044 21),Z2217,Z3321,(R u21 Z1044 21)⟩,⟨(R u57 Z1239 57),Z2444,Z3905,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z130 65),Z1712,Z2791,Z4088⟩,⟨Z894,(R u37 Z1971 37),Z3052,Z894⟩,⟨(R u21 Z1081 21),Z2276,Z3505,(R u21 Z1081 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2516 121),(R Z3953 u78 78),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z344 79),Z1809,(R u63 Z2824 63),Z4127⟩,⟨Z946,Z2019,(R u121 Z3137 121),Z946⟩,⟨(R u21 Z1141 21),(R Z2350 u42 42),Z3665,(R u21 Z1141 21)⟩,⟨(R u21 Z1452 21),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4002,(R u21 Z1452 21)⟩⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R u101 Z1890 101),Z2902,Z4145⟩,⟨Z990,Z2064,(R u63 Z3231 63),Z990⟩,⟨(R u32 Z1199 32),(R u63 Z2388 63),Z3816,(R u32 Z1199 32)⟩,⟨Z1518,Z2680,Z4029,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2764,Z4057⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1936 101),(R u121 Z2940 121),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1061 85),(R Z2221 u75 75),Z3327,(R u85 Z1061 85)⟩,⟨(R u57 Z1251 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913,(R u57 Z1251 57)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1737 u42 42),Z2796,Z4092⟩,⟨Z898,(R u101 Z1985 101),Z3097,Z898⟩,⟨(R u85 Z1103 85),(R u37 Z2287 37),Z3521,(R u85 Z1103 85)⟩,⟨(R Z1388 u75 75),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3957 u78 78),(R Z1388 u75 75)⟩⟩,⟨⟨Z403,(R Z1814 u100 100),Z2851,Z4131⟩,⟨Z959,(R u36 Z2029 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z959⟩,⟨(R Z1154 u151 151),(R u106 Z2356 106),Z3689,(R Z1154 u151 151)⟩,⟨(R u85 Z1487 85),Z2625,Z4010,(R u85 Z1487 85)⟩⟩,⟨⟨Z687,(R u101 Z1895 101),Z2907,Z4150⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 (R u106 Z2096 106) 121),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1205,(R Z2404 u15 15),Z3823,Z1205⟩,⟨Z1553,Z2688,(R Z4034 u90 90),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u37 (R u1 Z1666 1) 37),Z2768,Z4061⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),(R u121 Z2944 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1068 85),(R u106 (R u76 Z2253 76) 106),Z3428,(R u85 Z1068 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2482,(R Z3942 u78 78),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z175 76),(R u36 Z1770 36),Z2802,Z4096⟩,⟨Z903,(R u101 Z1995 101),(R Z3102 u122 122),Z903⟩,⟨(R u85 Z1109 85),Z2329,Z3551,(R u85 Z1109 85)⟩,⟨(R Z1393 u75 75),(R Z2588 u122 122),(R Z3983 u90 90),(R Z1393 u75 75)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2862,Z4136⟩,⟨Z971,Z2046,Z3198,Z971⟩,⟨(R u85 Z1170 85),(R u106 Z2367 106),Z3746,(R u85 Z1170 85)⟩,⟨Z1507,Z2643,Z4018,Z1507⟩⟩,⟨⟨(R u79 (R Z772 u75 75) 79),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4155⟩,⟨Z1016,Z2181,Z3307,Z1016⟩,⟨Z1220,(R u79 Z2415 79),Z3866,Z1220⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z2698 u100 100),(R Z4041 u90 90),(R u63 (R u32 Z1562 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1601 u96 96) u127 127),(R u37 (R u21 Z2719 21) 37),(R Z4046 u90 90)⟩,⟨Z777,(R u37 Z1910 37),(R u57 Z2928 57),Z4162⟩,⟨Z1039,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317,Z1039⟩,⟨(R Z1230 u96 96),Z2435,(R Z3901 u90 90),(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1698 65) 101),Z2777,Z4085⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),(R u121 Z3039 121),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1077 21),(R u106 (R u76 Z2262 76) 106),Z3491,(R u21 Z1077 21)⟩,⟨Z1355,Z2487,(R Z3948 u78 78),Z1355⟩⟩,⟨⟨(R u79 Z334 79),Z1782,(R u63 Z2814 63),Z4124⟩,⟨Z941,Z2011,(R u57 Z3112 57),Z941⟩,⟨(R u21 Z1131 21),Z2344,Z3639,(R u21 Z1131 21)⟩,⟨(R (R Z1442 u90 90) u96 96),Z2594,Z3992,(R (R Z1442 u90 90) u96 96)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R u37 Z1879 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4142⟩,⟨Z984,(R Z2058 u100 100),(R Z3210 u122 122),Z984⟩,⟨(R u32 Z1193 32),Z2383,Z3774,(R u32 Z1193 32)⟩,⟨(R u32 Z1515 32),Z2675,Z4026,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u101 (R u85 Z2745 85) 101),Z4052⟩,⟨(R u32 Z797 32),(R u101 Z1932 101),(R u121 Z2937 121),(R u32 Z797 32)⟩,⟨(R u21 Z1046 21),(R Z2218 u75 75),Z3322,(R u21 Z1046 21)⟩,⟨(R u57 Z1242 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z139 u75 75),(R u36 Z1724 36),Z2792,Z4089⟩,⟨Z895,(R u37 Z1972 37),Z3088,Z895⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3506,(R u21 Z1083 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2541,(R Z3954 u78 78),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z353,Z1810,Z2829,Z4128⟩,⟨Z954,(R u36 Z2022 36),(R u121 Z3138 121),Z954⟩,⟨(R u21 Z1142 21),(R Z2351 u42 42),Z3666,(R u21 Z1142 21)⟩,⟨(R Z1470 u157 157),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4004,(R Z1470 u157 157)⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R u101 Z1891 101),Z2903,Z4146⟩,⟨Z992,(R u57 Z2076 57),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z992⟩,⟨(R u32 Z1200 32),(R u63 Z2390 63),Z3817,(R u32 Z1200 32)⟩,⟨Z1519,Z2682,Z4030,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2765,Z4058⟩,⟨(R u79 Z812 79),(R u101 Z1937 101),(R u121 Z2941 121),(R u79 Z812 79)⟩,⟨(R u85 Z1064 85),(R Z2222 u75 75),Z3328,(R u85 Z1064 85)⟩,⟨Z1256,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3914,Z1256⟩⟩,⟨⟨(R u36 Z160 36),(R u106 Z1755 106),Z2797,Z4093⟩,⟨Z899,(R u101 Z1986 101),(R Z3099 u122 122),Z899⟩,⟨(R u85 Z1104 85),(R Z2299 u173 173),Z3524,(R u85 Z1104 85)⟩,⟨(R Z1390 u75 75),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3958 u78 78),(R Z1390 u75 75)⟩⟩,⟨⟨Z404,(R u36 Z1819 36),(R Z2856 u127 127),Z4133⟩,⟨Z962,(R u36 Z2030 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z962⟩,⟨(R u85 Z1157 85),Z2358,Z3690,(R u85 Z1157 85)⟩,⟨Z1500,Z2626,Z4012,Z1500⟩⟩,⟨⟨(R (R Z696 u10 10) u142 142),(R u101 Z1896 101),Z2908,Z4151⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u121 Z2102 121),Z3301,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1214,Z2409,Z3824,Z1214⟩,⟨(R u63 (R u32 Z1557 32) 63),Z2691,(R Z4036 u90 90),(R u63 (R u32 Z1557 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1672 1) 37),Z2769,Z4062⟩,⟨(R u21 (R u1 Z847 1) 21),Z1957,(R (R u121 Z2945 121) u122 122),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1069 85),Z2255,Z3430,(R u85 Z1069 85)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2483,(R Z3943 u78 78),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z184 76),(R u36 Z1771 36),Z2803,Z4097⟩,⟨Z906,(R u101 Z1996 101),(R Z3104 u122 122),Z906⟩,⟨(R u85 Z1110 85),Z2332,Z3560,(R u85 Z1110 85)⟩,⟨(R u76 Z1428 76),(R Z2589 u122 122),(R Z3984 u90 90),(R u76 Z1428 76)⟩⟩,⟨⟨Z528,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2863,Z4137⟩,⟨Z972,Z2047,(R Z3205 u122 122),Z972⟩,⟨Z1182,Z2369,Z3747,Z1182⟩,⟨(R u32 Z1511 32),Z2644,Z4020,(R u32 Z1511 32)⟩⟩,⟨⟨(R u79 (R Z773 u75 75) 79),Z1905,(R u57 Z2924 57),Z4156⟩,⟨Z1022,Z2183,(R (R Z3312 u96 96) u127 127),Z1022⟩,⟨Z1221,(R u79 Z2417 79),Z3868,Z1221⟩,⟨(R u63 Z1566 63),(R Z2699 u100 100),(R Z4042 u90 90),(R u63 Z1566 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1609 32),(R u37 (R u21 Z2720 21) 37),(R Z4047 u90 90)⟩,⟨(R u32 Z791 32),(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4163⟩,⟨Z1040,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318,Z1040⟩,⟨(R Z1232 u96 96),Z2437,Z3902,(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1703 65) 101),Z2778,Z4086⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1969 37),(R u121 Z3040 121),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1078 21),(R u106 (R u76 Z2265 76) 106),Z3500,(R u21 Z1078 21)⟩,⟨Z1358,(R u57 Z2490 57),(R Z3951 u78 78),Z1358⟩⟩,⟨⟨(R u79 Z335 79),Z1785,(R u63 Z2815 63),Z4125⟩,⟨Z943,(R u36 Z2016 36),(R u63 (R u57 Z3117 57) 63),Z943⟩,⟨(R u21 Z1133 21),Z2345,Z3661,(R u21 Z1133 21)⟩,⟨Z1447,Z2607,Z3998,Z1447⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R u37 (R Z1888 u5 5) 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4143⟩,⟨Z985,(R Z2059 u100 100),(R u63 Z3225 63),Z985⟩,⟨(R u32 Z1196 32),(R u63 Z2385 63),Z3810,(R u32 Z1196 32)⟩,⟨(R u32 Z1516 32),Z2677,Z4027,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4055⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 Z1933 101),(R u121 Z2938 121),(R (R Z799 u12 12) u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2219 u75 75),Z3325,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1245 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909,(R u57 Z1245 57)⟩⟩,⟨⟨Z141,(R u36 Z1725 36),Z2793,Z4090⟩,⟨Z896,(R u37 Z1974 37),Z3095,Z896⟩,⟨(R u21 Z1085 21),(R u37 Z2281 37),Z3517,(R u21 Z1085 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2560,(R Z3955 u78 78),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z401,Z1811,Z2838,Z4129⟩,⟨Z956,(R u36 Z2023 36),Z3158,Z956⟩,⟨(R u21 Z1143 21),(R Z2354 u42 42),Z3668,(R u21 Z1143 21)⟩,⟨(R u85 Z1475 85),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4007,(R u85 Z1475 85)⟩⟩,⟨⟨Z675,(R u101 Z1892 101),Z2904,Z4148⟩,⟨Z995,(R u57 Z2080 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z995⟩,⟨Z1201,(R u63 Z2394 63),Z3820,Z1201⟩,⟨Z1520,Z2684,Z4031,Z1520⟩⟩⟩,⟨⟨⟨Z88,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2766,Z4059⟩,⟨(R u76 Z821 76),(R u101 Z1938 101),(R u121 Z2942 121),(R u76 Z821 76)⟩,⟨(R u85 Z1065 85),(R u106 Z2250 106),Z3424,(R u85 Z1065 85)⟩,⟨(R u121 Z1274 121),Z2467,Z3915,(R u121 Z1274 121)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1761 u66 66) u100 100),Z2798,Z4094⟩,⟨Z900,(R u101 Z1987 101),(R Z3100 u122 122),Z900⟩,⟨(R u85 Z1107 85),(R u101 Z2304 101),Z3525,(R u85 Z1107 85)⟩,⟨(R Z1391 u75 75),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3959 u78 78),(R Z1391 u75 75)⟩⟩,⟨⟨Z405,(R u36 Z1822 36),(R Z2858 u127 127),Z4134⟩,⟨Z968,Z2035,(R (R Z3183 u58 58) u190 190),Z968⟩,⟨(R u85 Z1167 85),(R u106 Z2361 106),Z3742,(R u85 Z1167 85)⟩,⟨(R u32 Z1501 32),Z2641,Z4014,(R u32 Z1501 32)⟩⟩,⟨⟨(R u79 Z760 79),(R u101 Z1898 101),Z2909,Z4152⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R u106 Z2164 106) u122 122),Z3302,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1215,(R u79 Z2412 79),Z3825,Z1215⟩,⟨(R u32 Z1558 32),(R Z2696 u100 100),(R Z4037 u90 90),(R u32 Z1558 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1677 1) 37),Z2770,Z4063⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,(R u121 Z3027 121),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1073 85),(R u76 Z2256 76),Z3447,(R u85 Z1073 85)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2484,(R (R Z3944 u78 78) u90 90),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z289,(R u36 Z1773 36),Z2806,Z4098⟩,⟨Z922,(R u101 Z1997 101),Z3105,Z922⟩,⟨(R u85 Z1111 85),Z2333,Z3613,(R u85 Z1111 85)⟩,⟨Z1429,(R Z2591 u122 122),Z3986,Z1429⟩⟩,⟨⟨Z532,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2869,Z4138⟩,⟨Z980,Z2051,(R Z3206 u122 122),Z980⟩,⟨(R u32 Z1187 32),(R u106 Z2372 106),Z3752,(R u32 Z1187 32)⟩,⟨(R u32 Z1512 32),Z2645,Z4021,(R u32 Z1512 32)⟩⟩,⟨⟨(R u79 Z774 79),(R u37 Z1906 37),(R u57 Z2925 57),Z4157⟩,⟨Z1033,Z2185,(R (R Z3313 u96 96) u127 127),Z1033⟩,⟨Z1224,(R u79 Z2421 79),(R Z3896 u78 78),Z1224⟩,⟨(R u63 Z1571 63),Z2700,(R Z4043 u90 90),(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1614 32),(R u101 (R u85 Z2736 85) 101),(R Z4048 u90 90)⟩,⟨Z792,(R u37 Z1913 37),(R u121 Z2935 121),Z4165⟩,⟨Z1041,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319,Z1041⟩,⟨Z1235,Z2439,Z3904,Z1235⟩⟩,⟨⟨(R u65 Z127 65),(R u101 (R u65 Z1704 65) 101),Z2790,Z4087⟩,⟨Z883,(R u37 Z1970 37),(R u121 Z3041 121),Z883⟩,⟨(R u21 Z1080 21),(R u76 Z2268 76),Z3501,(R u21 Z1080 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2511,(R Z3952 u78 78),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z343 79),Z1808,(R u63 Z2823 63),Z4126⟩,⟨Z945,(R u36 Z2017 36),(R u63 (R u57 Z3118 57) 63),Z945⟩,⟨(R u21 Z1140 21),Z2349,Z3663,(R u21 Z1140 21)⟩,⟨(R u21 Z1449 21),Z2613,Z4000,(R u21 Z1449 21)⟩⟩,⟨⟨(R u76 (R Z616 u75 75) 76),(R u101 Z1889 101),Z2887,Z4144⟩,⟨Z989,(R Z2060 u100 100),(R u63 Z3226 63),Z989⟩,⟨(R u32 Z1197 32),Z2387,Z3814,(R u32 Z1197 32)⟩,⟨Z1517,Z2678,Z4028,Z1517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2753,Z4056⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1934 101),(R u121 Z2939 121),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1060 85),(R Z2220 u75 75),Z3326,(R u85 Z1060 85)⟩,⟨(R u57 Z1248 57),(R (R Z2459 u64 64) u176 176),Z3911,(R u57 Z1248 57)⟩⟩,⟨⟨(R u36 Z151 36),(R u36 Z1728 36),Z2794,Z4091⟩,⟨Z897,(R Z1983 u167 167),Z3096,Z897⟩,⟨(R u21 Z1086 21),(R u37 Z2284 37),Z3519,(R u21 Z1086 21)⟩,⟨Z1368,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3956 u78 78),Z1368⟩⟩,⟨⟨Z402,(R Z1813 u100 100),Z2842,Z4130⟩,⟨Z957,(R u36 Z2028 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z957⟩,⟨(R u21 Z1144 21),(R Z2355 u42 42),Z3670,(R u21 Z1144 21)⟩,⟨(R u85 Z1481 85),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4008,(R u85 Z1481 85)⟩⟩,⟨⟨Z685,(R u101 Z1894 101),Z2906,Z4149⟩,⟨Z1001,(R u121 (R u106 Z2093 106) 121),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z1001⟩,⟨(R u32 Z1202 32),(R u63 Z2399 63),Z3821,(R u32 Z1202 32)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z2686,Z4032,(R (R (R Z1547 u78 78) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1659,Z2767,Z4060⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),(R u121 Z2943 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1066 85),(R u106 Z2252 106),Z3427,(R u85 Z1066 85)⟩,⟨(R (R Z1282 u73 73) u90 90),Z2480,Z3916,(R (R Z1282 u73 73) u90 90)⟩⟩,⟨⟨Z173,Z1765,Z2799,Z4095⟩,⟨Z901,(R u101 Z1988 101),(R Z3101 u122 122),Z901⟩,⟨(R u85 Z1108 85),(R u101 Z2320 101),Z3550,(R u85 Z1108 85)⟩,⟨(R Z1392 u75 75),Z2579,Z3982,(R Z1392 u75 75)⟩⟩,⟨⟨(R u1 Z417 1),(R u36 Z1825 36),Z2859,Z4135⟩,⟨Z970,Z2045,(R (R (R Z3184 u58 58) u64 64) u190 190),Z970⟩,⟨(R u85 Z1168 85),(R u106 Z2366 106),Z3743,(R u85 Z1168 85)⟩,⟨(R u32 Z1504 32),Z2642,(R Z4017 u90 90),(R u32 Z1504 32)⟩⟩,⟨⟨(R u79 (R Z771 u75 75) 79),(R u101 Z1901 101),Z2911,Z4154⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2170,Z3304,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1218,Z2413,Z3854,Z1218⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z2697 u100 100),(R Z4040 u90 90),(R u63 (R u32 Z1560 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1678 1) 37),Z2771,Z4083⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),(R u121 Z3028 121),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u76 Z2259 76),Z3473,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2485,(R Z3945 u78 78),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u36 Z1774 36),(R u63 Z2811 63),Z4099⟩,⟨(R (R Z930 u66 66) u90 90),(R u101 Z1998 101),(R u63 (R u57 Z3106 57) 63),(R (R Z930 u66 66) u90 90)⟩,⟨(R u85 Z1112 85),Z2339,Z3632,(R u85 Z1112 85)⟩,⟨(R u76 Z1430 76),(R Z2592 u122 122),Z3989,(R u76 Z1430 76)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4139⟩,⟨Z982,Z2052,(R Z3207 u122 122),Z982⟩,⟨Z1189,(R Z2379 u78 78),Z3756,Z1189⟩,⟨(R u32 Z1513 32),Z2646,Z4024,(R u32 Z1513 32)⟩⟩,⟨⟨(R u79 (R Z775 u75 75) 79),(R u37 Z1907 37),(R u57 Z2926 57),Z4158⟩,⟨Z1036,Z2188,(R (R Z3314 u96 96) u127 127),Z1036⟩,⟨Z1227,(R u79 Z2426 79),Z3899,Z1227⟩,⟨(R u79 Z1591 79),(R u37 (R u21 Z2710 21) 37),(R Z4044 u90 90),(R u79 Z1591 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
