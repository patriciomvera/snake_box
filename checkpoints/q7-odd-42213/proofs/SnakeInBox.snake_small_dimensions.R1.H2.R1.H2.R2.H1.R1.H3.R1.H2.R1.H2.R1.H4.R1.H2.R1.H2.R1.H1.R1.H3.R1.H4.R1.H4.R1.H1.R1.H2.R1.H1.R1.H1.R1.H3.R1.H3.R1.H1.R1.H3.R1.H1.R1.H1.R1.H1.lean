import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1179664) (lf 57349) (lf 57349)) (lf 96218610196615) (lf 7449747535) (lf 1135037413527748780)) (node (node (lf 1207006484530069517) (lf 139652339056726) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4228243471) (lf 50583239688212) (lf 17114783975)) (node (lf 10256777044238822162438) (lf 34638307680279) (lf 139103322218701) (lf 141304157569248)) (node (lf 12819030159) (lf 12819325111) (lf 1876069) (lf 3227955))) (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 26391030841380) (lf 1712209) (lf 140203907735759)) (node (lf 13892722831) (lf 62125695688745) (lf 9076770979996205891734) (lf 17114816731)) (node (lf 118209782145159) (lf 9076653868811560468630) (lf 12913153249393756520526) (lf 3326223)) (node (lf 15100813465) (lf 55531042021381) (lf 1062977070777794724) (lf 3227973))) (node (node (node (lf 11208302727) (lf 131953475846196) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034107016) (lf 132505178595473) (lf 62129789599792)) (node (lf 1204243) (lf 1466419) (lf 6376087635) (lf 139105067180221)) (node (lf 972878685320454294) (lf 8254906427) (lf 14967038159) (lf 3326235)) (node (lf 10773132750418941878276) (lf 5369266184) (lf 9076870067985174806694) (lf 3244381))) (node (node (node (lf 1677795333) (lf 1884262) (lf 1677795333) (lf 1677795333)) (lf 12685025453) (lf 12470404365078758055954) (lf 1007667)) (node (lf 46730922074117) (lf 33538661834773) (lf 53332555767885) (lf 140204578824415)) (node (lf 14832607393) (lf 12685107381) (lf 141302345490641) (lf 3260711)) (node (lf 1368103) (lf 6241755205) (lf 68726792429613) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 126453501706256) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 495447641426616334) (lf 62129856897071)) (node (node (lf 11611021453) (lf 138553498501216) (lf 11611021453) (lf 11611021453)) (lf 12819243183) (lf 118761551708356) (lf 16577781943)) (node (lf 10268893319) (lf 34088551858198) (lf 14832804045) (lf 3227907)) (node (lf 999903581619568782) (lf 140200551833775) (lf 59930162274341) (lf 3277117))) (node (node (node (lf 13221568645) (lf 100066832859176) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 53331750412305) (lf 140203773452463)) (node (lf 927837190414786694) (lf 62125695639569) (lf 119311441764505) (lf 2072701)) (node (lf 13745439023113) (lf 101716973658265) (lf 140202833862875) (lf 3277077)) (node (lf 15100813457) (lf 125907840311429) (lf 60480052543526) (lf 3195211))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (lf 163831125229612) (lf 132506252353681) (lf 141303419347177)) (node (lf 1812127763) (lf 3959873587) (lf 14832853203) (lf 1153060609606779068)) (node (lf 155037179535378) (lf 16845873339) (lf 1843297) (lf 3277089)) (node (lf 95119098552453) (lf 647245) (lf 132506789388457) (lf 3211615))) (node (node (node (lf 2751602697) (lf 117661971955796) (lf 2751602697) (lf 2751602697)) (lf 15906218149) (lf 14698602707) (lf 67076786634802)) (node (lf 10182981044251920580612) (lf 32988906012692) (lf 12839366271999406669900) (lf 9445881521099734106302)) (node (lf 990895282853200012) (lf 139100905971885) (lf 141302345441441) (lf 3195179)) (node (lf 30239321546759) (lf 14027432133) (lf 139104396091621) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 14027448463) (lf 69826438291503)) (node (node (lf 13758734477) (lf 138553766936676) (lf 13758734477) (lf 13758734477)) (lf 11745419407) (lf 52232641470487) (lf 8389615707)) (node (lf 118207768879239) (lf 105015777091751) (lf 1826911) (lf 3318163)) (node (lf 53328528744465) (lf 1613893) (lf 59380406452260) (lf 3211583))) (node (node (node (lf 882795696314450053) (lf 131952670539816) (lf 882795696314450053) (lf 882795696314450053)) (lf 128105521160357) (lf 62128917192781) (lf 1144046262788145326)) (node (lf 2951623176328392572936) (lf 132503030849705) (lf 119311374647448) (lf 68726792364093)) (node (lf 13745371906056) (lf 101716906541208) (lf 15101321431) (lf 3227927)) (node (lf 24741763391493) (lf 127008023109831) (lf 131407277777063) (lf 3342667))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 1080987069898653840) (lf 9445818464107210014928)) (node (lf 14161207443) (lf 12550840499) (lf 14967070875) (lf 69827243663455)) (node (lf 1794203) (lf 16845856923) (lf 53332555735073) (lf 3195173)) (node (lf 125905424130181) (lf 1695949) (lf 131957033566376) (lf 3162467))) (node (node (node (lf 92918464454791) (lf 131955623329876) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 1744981) (lf 2023603)) (node (lf 47830433718291) (lf 103916265447589) (lf 139103322218715) (lf 9408965512754617893054)) (node (lf 12819112087) (lf 1564735) (lf 9445746397716005126304) (lf 3326251)) (node (lf 56628540203047) (lf 14832738501) (lf 139104396091565) (lf 3309935)))) (node (node (node (node (lf 1409392645) (lf 117657945423896) (lf 1409392645) (lf 1409392645)) (lf 26940786663461) (lf 16040845519) (lf 13503584176538181550126)) (node (node (lf 9731956871) (lf 139653412798566) (lf 9731956871) (lf 9731956871)) (lf 16040452239) (lf 6308945942) (lf 13946306041455445753914)) (node (lf 118209782145171) (lf 9076653869361651925158) (lf 69825498701911) (lf 3178765)) (node (lf 1319065) (lf 6778691653) (lf 1062977070778040516) (lf 3326271))) (node (node (node (lf 1543626759) (lf 1474612) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123428) (lf 62128917192721) (lf 62129856946225)) (node (lf 7674566190327676371080) (lf 132503030833297) (lf 6376104027) (lf 563017030879117372)) (node (lf 119309428007063) (lf 4094124059) (lf 140202699612375) (lf 3162395)) (node (lf 55528088969221) (lf 117661570228358) (lf 9076870068535266394278) (lf 3227987))) (node (node (node (lf 1677795335) (lf 1736788) (lf 1677795335) (lf 1677795335)) (lf 4094009381) (lf 5704933395) (lf 9445818464106941382832)) (node (lf 29138736029715) (lf 12550824083) (lf 1810525) (lf 69827176546366)) (node (lf 12684894363) (lf 68723570810925) (lf 53332488618016) (lf 3326245)) (node (lf 125906229436549) (lf 1679437) (lf 62129722662957) (lf 3342691))) (node (node (node (lf 92919001325701) (lf 125358687682646) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 51132995510293) (lf 1859795)) (node (lf 47832446984211) (lf 103366241173668) (lf 16980353243) (lf 141304224686305)) (node (lf 12819062935) (lf 1432213954964701238) (lf 6913040483) (lf 3260721)) (node (lf 10847144912193109426215) (lf 15906480269) (lf 130307497500845) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 117657408552976) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 7449862223) (lf 1957999)) (node (node (lf 1207006484530044932) (lf 125359358771296) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449600047) (lf 121510599237829) (lf 17114783959)) (node (lf 10268893331) (lf 30239992635415) (lf 15101305037) (lf 3162371)) (node (lf 855771900466610318) (lf 140200551866551) (lf 59930162520133) (lf 3309875))) (node (node (node (lf 2508919334607006007301) (lf 138548666662936) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 22542538801160) (lf 6510223439) (lf 140203907735727)) (node (lf 11745222791) (lf 62125695688721) (lf 9076798002144061472918) (lf 17114816699)) (node (lf 7896026202252887867526) (lf 101717107974313) (lf 12913288357932669026382) (lf 3178773)) (node (lf 15100813457) (lf 11953940565911115702276) (lf 1892455) (lf 3293509))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 132506252353741) (lf 62129655382064)) (node (lf 1543675923) (lf 3691421747) (lf 8255168603) (lf 141304224653501)) (node (lf 972878684850667656) (lf 4501284810151336230938) (lf 17114587351) (lf 3178785)) (node (lf 10773348923201055662084) (lf 557064) (lf 132506789404901) (lf 3277149))) (node (node (node (lf 2751537157) (lf 1966192) (lf 2751537157) (lf 2751537157)) (lf 15906250925) (lf 14430150867) (lf 811091)) (node (lf 46732801155093) (lf 29140480991253) (lf 68725987057749) (lf 140204578824383)) (node (lf 103364831690892) (lf 139100906021045) (lf 141302345490593) (lf 3309863)) (node (lf 30239724216359) (lf 7315497029) (lf 13429734148748914294828) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 14027448519) (lf 69826572574799)) (node (node (lf 13758505101) (lf 139653010145376) (lf 13758505101) (lf 13758505101)) (lf 11879702671) (lf 120960574963908) (lf 16577650871)) (node (lf 12282175639) (lf 30239925518358) (lf 16980353237) (lf 3252619)) (node (lf 999903581619536014) (lf 17114325175) (lf 59380406698052) (lf 3309885))) (node (node (node (lf 11074117765) (lf 1376296) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 6510223437) (lf 131407143362735)) (node (lf 1187857) (lf 11215841098488869093392) (lf 123709622509721) (lf 68727732019293)) (node (lf 18143619768329) (lf 101717040857256) (lf 15101321435) (lf 3293461)) (node (lf 123705863905425) (lf 125908377182341) (lf 6913015846) (lf 3244363))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 1080987069898670284) (lf 132507057856721)) (node (lf 5570224147) (lf 3691405331) (lf 16846135515) (lf 1139548160517701820)) (node (lf 155037179789339) (lf 12819325083) (lf 53332690051153) (lf 3293473)) (node (lf 125905692598437) (lf 745549) (lf 131957033582820) (lf 3293535))) (node (node (node (lf 2751668233) (lf 123159530176596) (lf 2751668233) (lf 2751668233)) (lf 12684992653) (lf 14430134419) (lf 2056439)) (node (lf 10182981059645083369476) (lf 29140413874196) (lf 12839492374438441861196) (lf 9445881521099733975230)) (node (lf 120958896783500) (lf 16980091061) (lf 9445746397716005191888) (lf 3244331)) (node (lf 56628540153895) (lf 14832771277) (lf 132507057823949) (lf 3244399)))) (node (node (node (node (lf 1409359877) (lf 100065759117336) (lf 1409359877) (lf 1409359877)) (lf 819750800968704134) (lf 14966972615) (lf 13503584177088541540430)) (node (node (lf 918828891648401540) (lf 139653278580836) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 6308946002) (lf 8389615675)) (node (lf 118209782161559) (lf 101717107859607) (lf 53332690034775) (lf 3326211)) (node (lf 158331889188880) (lf 5704884293) (lf 130307766132933) (lf 3244351))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 128105521225897) (lf 7584096337) (lf 1144045712428351662)) (node (lf 2951695233922430500872) (lf 132503030849681) (lf 123159866687640) (lf 68727664902236)) (node (lf 17593863946248) (lf 1531963) (lf 140202833862863) (lf 3277079)) (node (lf 55528357437477) (lf 118211393151111) (lf 128108608413863) (lf 3178833))) (node (node (node (lf 22541129293831) (lf 131953610063926) (lf 22541129293831) (lf 22541129293831)) (lf 3288703013) (lf 1728595) (lf 9445818464107210014896)) (node (lf 12013756563) (lf 12148170899) (lf 14698569883) (lf 69827243532351)) (node (lf 12550627475) (lf 9224227824150620029082) (lf 53332622934096) (lf 3227941)) (node (lf 99517413499013) (lf 1794253) (lf 1941613) (lf 3195235))) (node (node (node (lf 92919001325703) (lf 138552693194836) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 51132995625029) (lf 2056419)) (node (lf 30238247673863) (lf 846777897163571364) (lf 15101305051) (lf 141304359002353)) (node (lf 14966595735) (lf 69823216705591) (lf 9445746397715736690848) (lf 3178801)) (node (lf 56628003266567) (lf 15906480325) (lf 132507057627309) (lf 3342703)))) (node (node (node (node (lf 4630618117) (lf 123155503644696) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 14966972559) (lf 140203907735783)) (node (node (lf 96216999387271) (lf 138554572243056) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 9076798002144061571270) (lf 17114833147)) (node (lf 12282159239) (lf 9076653869361651925142) (lf 69825498701903) (lf 3195149)) (node (lf 1319057) (lf 5704818693) (lf 1062977070778040484) (lf 3350935))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 101553901350691461298487312) (lf 62129789829200)) (node (lf 7674638256168252850316) (lf 132503030800529) (lf 6241869907) (lf 68726725247036)) (node (lf 119309428007049) (lf 8254890043) (lf 14967070935) (lf 3195163)) (node (lf 29140078338053) (lf 126457663250566) (lf 8781695141208057757862) (lf 3277139))) (node (node (node (lf 2751537159) (lf 1753174) (lf 2751537159) (lf 2751537159)) (lf 7315234853) (lf 6107619411) (lf 9445818463007429755056)) (node (lf 46730922074131) (lf 837769598330101906) (lf 53332555817045) (lf 69827176415294)) (node (lf 12684845197) (lf 1423171021246464044) (lf 123710025212065) (lf 3162407)) (node (lf 810742502202318980) (lf 5436448837) (lf 68727060930637) (lf 3178861))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 50583239802948) (lf 1859763)) (node (lf 47832446984199) (lf 103366442524836) (lf 123709890928845) (lf 141304291885296)) (node (lf 14966546583) (lf 1432213954964701230) (lf 194620404039779) (lf 3309873)) (node (lf 10847144907794660253702) (lf 8707854109071898083468) (lf 139104127393965) (lf 3342715))))) (node (node (node (node (node (lf 155655) (lf 123154966773776) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 6375989263) (lf 69826572574823)) (node (node (lf 9731940485) (lf 126458870415456) (lf 9731940485) (lf 9731940485)) (lf 4058562945784431820814) (lf 990910679573217476) (lf 17114783927)) (node (lf 100615582834835) (lf 34638307581975) (lf 16980386013) (lf 3187075)) (node (lf 999887088542466190) (lf 17114325179) (lf 59930162520101) (lf 3178813))) (node (node (node (lf 9463472261) (lf 139648178307096) (lf 9463472261) (lf 9463472261)) (lf 26391030841352) (lf 7583965263) (lf 132507191861423)) (node (lf 13892706439) (lf 26941055115281) (lf 9076798001593970114710) (lf 16846119099)) (node (lf 1253401) (lf 101717107974297) (lf 12913288357382577635406) (lf 3195157)) (node (lf 10805780625) (lf 125908377247941) (lf 61029808365607) (lf 3342661))) (node (node (node (lf 11208351879) (lf 139650057355316) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 123709085556881) (lf 141303419363565)) (node (lf 3422724115) (lf 3959857203) (lf 4501428942933745877018) (lf 1153060609606910172)) (node (lf 7969822190145161576584) (lf 12819341499) (lf 17114587343) (lf 3211553)) (node (lf 10773348927599370608644) (lf 655368) (lf 128108608659625) (lf 3293533))) (node (node (node (lf 22541666230281) (lf 2064508) (lf 22541666230281) (lf 22541666230281)) (lf 12684992677) (lf 14698586323) (lf 811059)) (node (lf 46732801122309) (lf 33538661720085) (lf 68725987057741) (lf 140203773386943)) (node (lf 120957017735308) (lf 16980091067) (lf 141302345474265) (lf 3326247)) (node (lf 25841275035655) (lf 7315628109) (lf 13429788193594314162220) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 14966989007) (lf 69826572574767)) (node (node (lf 112711552868493) (lf 126459138850916) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 120960776315076) (lf 2056315)) (node (lf 14429659287) (lf 34088551759894) (lf 16980353229) (lf 3260675)) (node (lf 999903581216882830) (lf 17114325167) (lf 59380406698020) (lf 3326269))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 7583965261) (lf 140203773255855)) (node (lf 26940249612297) (lf 11216124826914795126800) (lf 123709622493337) (lf 68727732019261)) (node (lf 18143619751945) (lf 101717040857240) (lf 123710025162959) (lf 3326229)) (node (lf 1351717) (lf 116561924366468) (lf 7382818854) (lf 3260747))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 1080978823360118928) (lf 132507057660081)) (node (lf 3025491222364862709779) (lf 11289668611578937106450) (lf 14832853147) (lf 1153060608667254972)) (node (lf 1269907) (lf 16845889723) (lf 53332690051105) (lf 3326241)) (node (lf 99517145063557) (lf 745551) (lf 128108541542568) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 125358553464916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906349229) (lf 14698569875) (lf 2023651)) (node (lf 1237015) (lf 32988905898004) (lf 12839492372788973043788) (lf 9445881521099197104318)) (node (lf 120958896832652) (lf 16980091053) (lf 8302034753247350751392) (lf 3260715)) (node (lf 56627600613383) (lf 15906513101) (lf 132507057823917) (lf 3260783)))) (node (node (node (node (lf 2483101701) (lf 1245208) (lf 2483101701) (lf 2483101701)) (lf 1035923583082487942) (lf 16040714439) (lf 13503521126143398363182)) (node (node (lf 1216014783430656015) (lf 131956831289446) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12819226767) (lf 51682885648406) (lf 8523833435)) (node (lf 12282159251) (lf 105015642742935) (lf 69825498701915) (lf 3350935)) (node (lf 158336117121048) (lf 6778626117) (lf 130307766132901) (lf 3277119))) (node (node (node (lf 1543577607) (lf 139649252048936) (lf 1543577607) (lf 1543577607)) (lf 128105521160329) (lf 6510223377) (lf 1974385)) (node (lf 97316511015053) (lf 97318390276241) (lf 123159866671256) (lf 68727664902204)) (node (lf 17593863929864) (lf 4228358203) (lf 15101321423) (lf 3293463)) (node (lf 29139809902597) (lf 127007486173319) (lf 131407143297191) (lf 3211601))) (node (node (node (lf 1140924423) (lf 138550679928886) (lf 1140924423) (lf 1140924423)) (lf 4094042157) (lf 5839167571) (lf 8892402629997261095088)) (node (lf 14161240211) (lf 12550856883) (lf 16846119067) (lf 69826438225983)) (node (lf 14698111123) (lf 1548349) (lf 53332622934048) (lf 3260709)) (node (lf 125906229502117) (lf 1794255) (lf 68727060930661) (lf 3228003))) (node (node (node (lf 84122371432581) (lf 139652204838996) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 51132995624981) (lf 2056403)) (node (lf 47830433718279) (lf 103366442524850) (lf 139103053766869) (lf 141304359002337)) (node (lf 14966841505) (lf 69823216672815) (lf 9445746396616225063072) (lf 3211569)) (node (lf 56628540137479) (lf 13758931085) (lf 139104127590605) (lf 3252619)))) (node (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 26940786663433) (lf 16040714383) (lf 132507192058063)) (node (node (lf 113809185431687) (lf 139654083887216) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 8191327264458147414166) (lf 16980599003)) (node (lf 14429642887) (lf 9076626847213796245654) (lf 69825364451415) (lf 3260685)) (node (lf 1843361) (lf 6778560517) (lf 1044961022799544484) (lf 3178821))) (node (node (node (lf 171148881407574023) (lf 125356405981236) (lf 171148881407574023) (lf 171148881407574023)) (lf 8560118005452542083208) (lf 132506252353743) (lf 62129789829168)) (node (lf 7674638256168252850312) (lf 1080961229026295952) (lf 8255152219) (lf 141304224768189)) (node (lf 828750302635278472) (lf 4228341811) (lf 17114587355) (lf 3244315)) (node (lf 55528894341157) (lf 5436383241) (lf 9076843046387410583718) (lf 3342675))) (node (node (node (lf 1140924421) (lf 1835104) (lf 1140924421) (lf 1140924421)) (lf 7315365933) (lf 5839151123) (lf 1007715)) (node (lf 46732801122323) (lf 1482805) (lf 68725987057755) (lf 69826371108926)) (node (lf 14832328845) (lf 1423205656064114732) (lf 141302345490649) (lf 3211559)) (node (lf 1026915284316102788) (lf 6241787981) (lf 68727060930605) (lf 3195245))) (node (node (node (lf 756688309946753158) (lf 131955757547606) (lf 756688309946753158) (lf 756688309946753158)) (lf 3154436111) (lf 50583239802900) (lf 1728691)) (node (lf 10256632912558071889926) (lf 1499191) (lf 139103322218709) (lf 141304291885280)) (node (lf 12819062927) (lf 1432213954964668462) (lf 15504023779) (lf 3326257)) (node (lf 10847144912193109417990) (lf 1695823) (lf 1080994217999302828) (lf 83572547584016))))) (node (node (node (node (node (lf 141838207991812) (lf 125353990062096) (lf 141838207991812) (lf 141838207991812)) (lf 127005875314855) (lf 7449731087) (lf 62129856897103)) (node (node (lf 95117487743109) (lf 131956428636256) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 120960776315090) (lf 16577781975)) (node (lf 118207768879251) (lf 34088551858214) (lf 139103053717709) (lf 3195139)) (node (lf 999903581619568790) (lf 12819292335) (lf 55531981545509) (lf 3244349))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 26391030824968) (lf 62128917192783) (lf 140203773452495)) (node (lf 13892968591) (lf 62125695672361) (lf 123709622509781) (lf 1144052860663316666)) (node (lf 18143619768341) (lf 101717107875993) (lf 123710025195735) (lf 3227925)) (node (lf 15100813465) (lf 117111747289221) (lf 7382818914) (lf 3162443))) (node (node (node (lf 13355835527) (lf 1490998) (lf 13355835527) (lf 13355835527)) (lf 483375) (lf 132505178579089) (lf 132507192107217)) (node (lf 5570207763) (lf 3557187603) (lf 14967087323) (lf 1153060609606910140)) (node (lf 972878685320454280) (lf 12685107355) (lf 9371954918371161194702) (lf 3244321)) (node (lf 99517413531813) (lf 5369266184) (lf 132506789404841) (lf 3342685))) (node (node (node (lf 1677860873) (lf 2080894) (lf 1677860873) (lf 1677860873)) (lf 11611185293) (lf 14295916691) (lf 679987)) (node (lf 10182836929063844724740) (lf 32988906012708) (lf 68725718556749) (lf 9445881521099734106334)) (node (lf 120958896832666) (lf 12685058221) (lf 141302345441489) (lf 3162411)) (node (lf 56628003282983) (lf 6241755149) (lf 13429788191944442740780) (lf 3162479)))) (node (node (node (node (lf 9798992004) (lf 139647641436176) (lf 9798992004) (lf 9798992004)) (lf 127005338427527) (lf 16040730831) (lf 69826438291535)) (node (node (lf 11610988677) (lf 131956697071716) (lf 11610988677) (lf 11610988677)) (lf 12819226791) (lf 1761367) (lf 8523849851)) (node (lf 100615582834823) (lf 101717107957927) (lf 9298167940976811344076) (lf 3293443)) (node (lf 1318945) (lf 1144019321196298414) (lf 55531914428452) (lf 3162431))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 128105521160359) (lf 5436448785) (lf 1080995317645164718)) (node (lf 44533509529617) (lf 97318524493969) (lf 123159866687700) (lf 68727731888189)) (node (lf 17593863946260) (lf 101717040758936) (lf 140202833862871) (lf 3211543)) (node (lf 29140078370853) (lf 125358017388676) (lf 131407277777095) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 125356540198966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12483674284) (lf 1080987069898670224) (lf 141303419314353)) (node (lf 12013723795) (lf 12282405043) (lf 14967070931) (lf 2089087)) (node (lf 1532059) (lf 12550824091) (lf 53332689952801) (lf 3178789)) (node (lf 125906229469349) (lf 181425459019852) (lf 131957033582760) (lf 3342687))) (node (node (node (lf 84122371432583) (lf 126458065109076) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 981902380739747986) (lf 2023635)) (node (lf 30238247673875) (lf 103916265447603) (lf 123709890978005) (lf 9445881518900173848766)) (node (lf 12819112091) (lf 1135011022429913260) (lf 9445746397716005191840) (lf 3309867)) (node (lf 30239724199943) (lf 14027432077) (lf 139104396091597) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 13893165199) (lf 13503584177088541343790)) (node (node (lf 1216014783430647814) (lf 138553901154406) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040583343) (lf 5839142934) (lf 8523833403)) (node (lf 14429642899) (lf 7010591510958326464662) (lf 53332690001999) (lf 3211529)) (node (lf 158336117121040) (lf 5167947781) (lf 130307497435301) (lf 3309887))) (node (node (node (lf 2617319431) (lf 100067638165556) (lf 2617319431) (lf 2617319431)) (lf 6789194545579406164104) (lf 7583965201) (lf 62129856946257)) (node (lf 6493974569610265067656) (lf 132503030833321) (lf 1794139) (lf 68727664771132)) (node (lf 119307280507017) (lf 4094124083) (lf 17114603743) (lf 3326231)) (node (lf 55528894308389) (lf 127008023044231) (lf 9076870068535266394310) (lf 3162451))) (node (node (node (lf 22541666164743) (lf 139650191573046) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 6107603027) (lf 9445818464107209818288)) (node (lf 945853788618670227) (lf 12282388627) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 14698373275) (lf 68723570860085) (lf 53332622835744) (lf 3309861)) (node (lf 125905692565637) (lf 14631420108) (lf 62129722662989) (lf 3309923))) (node (node (node (lf 92918464454789) (lf 123159664394326) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 46734814781461) (lf 2056371)) (node (lf 47832447000599) (lf 101167217918116) (lf 14832853205) (lf 141304358904033)) (node (lf 10403111055) (lf 1432179320012849198) (lf 1859683) (lf 3244337)) (node (lf 10846928735012546469894) (lf 15906611405) (lf 139104127590573) (lf 3187075)))) (node (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 8781650092566125265038) (lf 132507192058031)) (node (node (lf 11745239183) (lf 139654889193596) (lf 11745239183) (lf 11745239183)) (lf 26941189333009) (lf 9076798002144061571222) (lf 16980598971)) (node (lf 14429905047) (lf 9076653869361651826838) (lf 69825364418639) (lf 3211535)) (node (lf 10805780625) (lf 55531042086981) (lf 1062975421309026468) (lf 3195205))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 123709085573265) (lf 508967238280806448)) (node (lf 7674638256168252833928) (lf 1080961228892078224) (lf 6241869851) (lf 139105067180253)) (node (lf 972865490711134344) (lf 4228341787) (lf 140202699579599) (lf 3277083)) (node (lf 55528894275589) (lf 655428) (lf 9076870068535266164902) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 1867876) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 6107586579) (lf 1007699)) (node (lf 29138736029701) (lf 33538661834789) (lf 68725718605909) (lf 141304358887615)) (node (lf 14832607387) (lf 1423205656064065580) (lf 123710025179297) (lf 3227943)) (node (lf 1026919682631049348) (lf 7315529805) (lf 68726792429645) (lf 3244397))) (node (node (node (lf 756688309946753156) (lf 138552827412566) (lf 756688309946753156) (lf 756688309946753156)) (lf 7449468967) (lf 46734747664404) (lf 1126035161941164210)) (node (lf 10256777027746147745798) (lf 34638307680295) (lf 15101305045) (lf 141304291786976)) (node (lf 14966841499) (lf 11732696719070832541742) (lf 15436906723) (lf 3162419)) (node (lf 100617059377319) (lf 6376005711) (lf 1135039063399170220) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc5e18b8671063d 0xbea18fc0e3025d 0xc6a450c1d306ce 0x73417d48a3859e) (w 0x229e34786da914b 0x22a6359865f08f5 0x24a455c65f0db5 0x38c17448ad87ea)) (q (w 0x126a458c2c3115f 0xc2a459c6830a7e 0xc1a45ac5ab0cca 0x70c124837503c6) (w 0x1c14385874f0ed6 0x22de00387030e12 0x16e245cc2990151 0x4ba45dc6710cf6))) (q (q (w 0x181436c48bd81ee 0x19bc33a86e6917f 0x230e23284869183 0x1252462c6610611) (w 0x19d424348c78cce 0xc22465c6c51193 0x1a6c36248cd8586 0x234622a847c919f)) (q (w 0x434469c683093d 0x235e34786b691ab 0x23660818109001d 0x127624e866f0945) (w 0x20aa251c7ef0ec1 0x15e42d347618652 0x217c2f488ce91b7 0x2376432886710c6)))) (q (q (q (w 0x1f8246fc7f90f51 0x1b223f0c7c30fde 0x68409f48e18d36 0x23961c6824e91c7) (w 0xc5a473c1a110b9 0x198c2c748e98716 0x1a141c5831a91d7 0x20ac193884691db)) (q (w 0x211a478c81511df 0x1b5a479c86711da 0xb0c17548f58d1e 0x23e632f86d691ef) (w 0x1d8440a48fb8926 0x23fe34786d891fb 0x2382480c69b0d8d 0x1fe439d49038dea))) (q (q (w 0x241633882f48e77 0x4f2483c72f01fd 0x4c47b49098332 0x9f4183490b802a) (w 0x6640c2427d8502 0x243e2e986ca921b 0x17a4366491189b2 0x1c4638887349227)) (q (w 0x20e239ac6770d8d 0x1f343d749158ec2 0x245e12483cf0ede 0xbd248cc623049d) (w 0x101c47d491b85a6 0x92438a8770880f 0x247623184868ee3 0x163a48fc6850635))))) (q (q (q (q (w 0xdac36449218cca 0x23562a188d49247 0x121a398c7f50e61 0x1c5439b49258a16) (w 0x249e12f824e8e6f 0x1434494c5ef0d99 0x24b60a6800e9257 0x24be285869b1245)) (q (w 0xb5c498c14d01ad 0x81c34485be9267 0xb3c1b582f4926b 0xe0e1c1824e926f) (w 0x1b3249cc5790b1d 0x14c424e493b8ba6 0x24fe34a86da927b 0x2506337867d0639))) (q (q (w 0x15aa4a1c69d09ad 0x199c23f49458a02 0x1dbe3b78248928f 0x25260d085370ae5) (w 0x248a4a5c6050db9 0x55426b494d8a0a 0x18142d3415588da 0x196a4a7c57908db)) (q (w 0xc724a8c5f1056e 0x4340c549538d16 0x104c268854692ab 0x19fa268c18b0306) (w 0x199c17449578d4a 0xf3c46f87e892b3 0xefa4aec61512b7 0x1a6c373495f8722)))) (q (q (q (w 0x1ff603487fc92c3 0x1dac4b1c7f50e11 0x9a42ff4965800e 0x93a4b3c5990b3a) (w 0x1364245496986d2 0x25a61b1896892d7 0xf3c00389630f55 0x25b616182e692c7)) (q (w 0x1ad24b7c65d0b19 0x1464249497186aa 0x54427c84d692e7 0x25de2fa859a92eb) (w 0x2e24bcc2c3060d 0xdb4127497b8116 0xd2c1c7497d86ca 0x1c4a1c7c18b030a))) (q (q (w 0xb4c06b47138e2a 0x1c643fb87a68e2b 0x162a4bfc083079e 0x260e23d89818cc6) (w 0xbd41c08265049d 0x261616788a305ee 0x8824c3c2d50cfd 0xb541274989836e)) (q (w 0x263622a84929317 0x11fa4c7c68f0d65 0x1a7433f49918cc6 0x26560db858e9327) (w 0x15624cbc39910bd 0x17cc1eb49998866 0x266e32c86530816 0x267632c82630ca1)))))) (q (q (q (q (q (w 0x12624cfc6a3049d 0xe6423d49a181ee 0x26962e986b29347 0x1c263858709000d) (w 0x1c2e175866708f9 0x255a4d3c14f030d 0x1ac1e1495788d2 0x26ae1cc884e9353)) (q (w 0xc6a4d6c3e30d65 0x26c610689af9316 0x93a4d9c2cf05e5 0xdc436c49b58406) (w 0x26e621983c4936f 0x38c47b49bb80d6 0x25964b28248937b 0xba24dfc1d51365))) (q (q (w 0x10cc1df49c18cc2 0x1dae3b582489387 0x1aca4e2c665060d 0x162a4e3c47d0cbe) (w 0x63c09a49c98cba 0x1eae3d583ce9397 0x27361b38361049d 0x11ec4e7c65f0d6d)) (q (w 0x274e1cc83be93a3 0x14f44eac15109ad 0x17e42cd49d78d42 0x276e4a382ea93b3) (w 0xbaa4eec26505e9 0x34c16d49df81c6 0xb6e042816c81a7 0x1b6a4f0c5f70b35)))) (q (q (q (w 0x1c0c00349e38cc2 0x3b424c47038e0a 0x279607981328e0b 0x6b40db859d10bd) (w 0x27a634d86e893cf 0xc2a4f5c3710619 0x14409949ed8586 0x27c626c848693df)) (q (w 0x16724f9c6670615 0x199c24b49f58756 0x5660ac818c93ef 0x1bc24fcc5d50d65) (w 0x37c09a49fb8716 0x27fe0db822293fb 0x2ea500c14d02cd 0x198435b4a038112))) (q (q (w 0x1ce63fb8738940b 0x1232503c2b90175 0x3b40c54a098756 0x283603589fe9417) (w 0x20b641685191069 0x283e23382d70cfd 0x1bc2499c4671265 0x81c4154a11870a)) (q (w 0x112a50ac8471427 0x285e05b80bd0116 0x2f250cc0750171 0x5440b34a1b80f6) (w 0x287e0a68182943b 0x127a510c0510789 0xd3c33f4a2388c6 0xd6435a435186a2))))) (q (q (q (q (w 0x237c3e44a258bba 0x149629288df879e 0xdba50cc0851431 0x1a8c5084347868e) (w 0x289e14880a89423 0x123250dc2bb1435 0x102c2b64a298722 0x28b62e9859a9457)) (q (w 0x1632517c4630911 0x28ce1758a318cca 0x169a51ac06b0449 0x28e624b8a378cc6) (w 0x62251dc4370789 0x27c05e4a3d814e 0x290630286d6947f 0x93a521c08902d9))) (q (q (w 0x14b424d4a458c52 0x11a4293849a948f 0x46423584a09493 0x14dc3754a4b8d16) (w 0x293e1c8859e949b 0x16a2528c99708fd 0x1fe43cf4a538af2 0x23ce07688f28f3f)) (q (w 0x2956025804d0639 0x18c252bc1ad05f5 0x99c0b64a59882a 0x183c308891694b7) (w 0x297e33185aa94bb 0x15ca530c57d0b71 0x14c42b94a63887a 0x10f4296857294cb)))) (q (q (q (w 0x29a62ea86b494cf 0x1232535c5d50b21 0x10dc1e34a6d89b2 0xa6a538c06914df) (w 0x83418c4a73813e 0x29de2bc85aa94eb 0x235a53cca5f092d 0x53c1a94a7b89b2)) (q (w 0x29fe2538a2294fb 0x59a540c3910b1d 0x297c2494a83829e 0xc540248212950b) (w 0x17a43634049851e 0x21c4302886e862b 0x249e1448926950f 0x229a544c0430b79))) (q (q (w 0x181447a4a8b8a22 0x2a3e014859c951b 0x1a042e086730dd1 0x2a4e33d82f69523) (w 0xf1a389c713000d 0x10dc3214a9580d2 0x2a6604f818a952f 0xbda1c1c3890705)) (q (w 0xa4c18c4a9b83b2 0x1a6c1c486e9153b 0xa3c18e4a9f8d0a 0x29d2550c2cf1146) (w 0x1a244514aa38d12 0x27764ee82f6954b 0xc5a553c52f11a5 0x181431e4aa986e2))))))) (q (q (q (q (q (q (w 0x295e1aa8a569557 0x19fa556c1ab1001 0xa440c54aaf8692 0x228a558c387062e) (w 0x112405f4ab38706 0x2ade015816c956b 0x2aca4c2caa11309 0x2a7c4b44ab38d0a)) (q (w 0x13f42434ab9859e 0x2af6288856e9577 0x166a55fc57d0b6d 0xaa44314ac184c6) (w 0x188c4cf4ac39002 0x23b2562c6ef0dd6 0x2b12563c2cf0216 0x1a0430d8a1111ca))) (q (q (w 0x2b2e339859e9593 0xe143754acd8d8a 0x1bba567c99f049e 0x2242376c6ed0cd6) (w 0x99c0ee46ef8732 0x107445c4ad18056 0x22b601688ac9173 0x34a513c045144d)) (q (w 0xc9456340d3869e 0x2b1e2548a2e869f 0x26c250cc1a51431 0x3dc47949b18d12) (w 0x101e28f840691e7 0x1a387c70f000d 0x1c3400347078e0e 0x1c363b38248800f)))) (q (q (q (w 0x9223b3c7690491 0x1e0416642498eda 0x1db63c182cc8ed3 0xf3a166c77f0599) (w 0x1ea41e7477f8f4e 0x1e0e3d683ce8f03 0xf3a3d3c7af079d 0x1ee423043cf8f62)) (q (w 0x1eb63dd84608f53 0x11823d7c7bd08c1 0x1f542bd44618f6e 0x1ede3ec857a8f63) (w 0x15ea3dcc7d30af5 0x1f442bd47bb8fae 0x1a663fd86988af7 0x1d6a3c7c7f70f1d))) (q (q (w 0x1fdc3f3475b8fee 0x1c363fb870c8f7b 0x1dfa166c7f70599 0x1fdc230477f8fee) (w 0x15ee3fb857a88c3 0x1c9238dc7f90e35 0x1fe43a847258ff2 0x1f463fc87dc8ea3)) (q (w 0x1d9a383c7f90e0d 0x1fe43c047678ff2 0x1ee63fc87b88f03 0x1d4a393c7f50e4d) (w 0x1fd43af47538fea 0x1e863fa87a08ebf 0x1ea23b4c7f50ed1 0x1fd43d847a98fea))))) (q (q (q (q (w 0x1d563f787548f63 0x1c723e9c7ef0fd9 0x1fbc3bc471d8fde 0x1e3f780068ef3) (w 0x1e0a124c7ef0491 0x1f3439547838fde 0x1d2e3e6874a8e57 0x1f123d1c7cd0f45)) (q (w 0x1f343e547c58f9a 0x1c3e3e6870e8f97 0x1e623d3c7cd0f4d 0x1e6c39047998f36) (w 0x1d663cd87588e43 0x1d923a0c79b0e81 0x1e6c39647658f36 0x1e363cd878c8e5b))) (q (q (w 0x1df23a6c79b0e99 0x26c418b477d8f36 0x1f3633282ea8f37 0x3a3eac1b71465) (w 0x167a082c10f020a 0x19e43ebc6bb0ba6 0x1f66246848909b2 0xb9a3eec1b70b21)) (q (w 0x25923f3c1b71242 0x6d43f6c2c7058a 0x16f23f7c2ed05d2 0x1fde10387f58d12) (w 0x19462f584430ca1 0x17f43fcc26d0d91 0x12341f986750ff7 0x13f44d8c8cb090e)))) (q (q (q (w 0x2b4e16182e89467 0x245a48fc383123d 0x16342c7825707c6 0x171c30d865295ab) (w 0x2b661cc889295af 0x2b6e16781cd05ed 0x15aa3fdc7fb0d89 0x2b7e2998add887a)) (q (w 0x121c570c467001d 0x12141f987fa95c7 0xaa4032822695cb 0x2ba60db82e695cf) (w 0x2ba2575c3910915 0x1b62576ca690cc2 0x19cc34685c10c06 0x2bc6568816c95df))) (q (q (w 0x2bce2c6865d0d65 0x2bd622c845712c5 0x156257bc433078d 0x6b42c74af98862) (w 0x2bee23d866305f6 0x1ada4a3c94705d1 0x7b44b249c19382 0x1a6c3754afd83ce)) (q (w 0x6b40f0822095ff 0x2c0e16882f49603 0x2b441138051017d 0x1c22582c217035a) (w 0x1ac09a4b0781de 0x18140f585a89613 0x145449f4b0b8af2 0x109c21883ce927f)))))) (q (q (q (q (q (w 0x3260648148961b 0x17f4587c6770d95 0x2b44044808b05f2 0x175c31d4b1182da) (w 0x4c410e830c9627 0x2c5e0f58a52962b 0x2c6600387330201 0x24462ac89110c85)) (q (w 0x258a58dc2d114f9 0xb244b24b1d81de 0x2c8657a847c963f 0x1a7429d846912e9) (w 0x11ac08b80d692eb 0xf1a591c14d05a6 0x1f8c2f34b258b12 0x3cc3894b278f4e))) (q (q (w 0x4d409980e101b6 0x3bc06d812e9653 0x17c02b87129657 0xc22595cb2b1652) (w 0x2cbe0778b2d8596 0x11ea598c1490685 0x14542aa4b3389b6 0x150c57f4b3589b6)) (q (w 0x1a0c57f4b378d06 0x2cee26c893a9673 0xde61bc824706f9 0xc221bec5870cd1) (w 0x2bd423f4b3d8cce 0x2be62708af8967f 0x122c588826f1159 0x19dc28586cb02da)))) (q (q (q (w 0x118c0c78635042e 0x5b456882f8915b 0x63c10b88ad0a16 0x200c2858b10915b) (w 0x85c0c78191115a 0x1efc27648038c6a 0x2d0625c88ad8efe 0x1b2a5a1c19b1001)) (q (w 0x7ac2d54b458a16 0x89a5a4c579168f 0xfdc3644b4b80d6 0x2d3e2c48642969b) (w 0x1ac21983c7044e 0x2d4e330830696a3 0x2d560358399078d 0x2c7a5abc1e90615))) (q (q (w 0xc3418480e103d2 0x18ea58acb2f162a 0x10cc5aa4b598ba6 0x22405b4b5b90be) (w 0x2d6c42c4b5d8132 0x2d7e25a849c96b7 0x2c1a5b0c4030c75 0x2d8e1858b0781e6)) (q (w 0xc0416580eb0261 0x1c9c11181b916c6 0x200e4018b5a96cb 0x25aa5b3c06b0265) (w 0x10cc1e385590722 0x181431d4b6980d6 0x216c2318b6896d7 0x200e1b58b5b1006))))) (q (q (q (q (w 0x15625adc5d50b15 0x1a3c5344b6d89c6 0x2dc63c2835a96df 0x1acc19d8b738e1a) (w 0x17542718b758d76 0x17542718af296ef 0x217c5bb885896f3 0xb7415082a710ca)) (q (w 0x1dfc5b84b779006 0x109c21886910676 0x6cc32186bb0d66 0x109e2718b790baa) (w 0x2dee1bd82490f29 0x10cc3204b7d866a 0x2e06271899896ff 0xb74432842710bd))) (q (q (w 0x109e4018b7710b2 0xe442c8821f078d 0x2dde2ea84630916 0x2e0e1fa802d075d) (w 0x2dda5c2c16d0916 0x17545ba84d90aa2 0x219416e82a1054e 0x1b625b4c46316d2)) (q (w 0x1e9c292876f066a 0x200c5b4885e96ef 0xb243344427884e 0x2da62a0849c9007) (w 0x1d5a5c3c6930d6d 0x1a0c3784b898e1e 0x109c5a8885e9717 0xbe433e8b84884f)))) (q (q (q (w 0x216a568c16d15a2 0xdcc3b34427884e 0x95c1568b150eea 0x9dc13c86d8962b) (w 0x9dc13c86dc96a3 0xbe4167832e971b 0xec1114b8f85f6 0x1dd25c8c0570266)) (q (w 0x2e4e15685e50fa2 0x26a25cac25707be 0x1f6c2f24b97932e 0x115c4d14b998efe) (w 0x2e7602f82229737 0x118c285836b1709 0x2e625cfc18f10b2 0x6b41114ba184ae))) (q (q (w 0x9d45a98b509747 0x185436b4b5384ee 0x2e9e3868772974b 0x7c2c84ba9855a) (w 0x2e5c5cf88649757 0x1ece3bf87b2973f 0x17925d6c373060d 0xb245d64baf84ae)) (q (w 0x1c0c39180ea975b 0x29ce1c38a729763 0x2bfa5d9c6f312c1 0x8741854bb58716) (w 0x7c09a4bb78266 0x2eee1ce89a89773 0x30c07983cf0e26 0xffc03581350266)))))))) (q (q (q (q (q (q (q (w 0x1cdc1e74bbd8a2a 0xab25dfcb910202 0x1dfc127877304e6 0x94c5c7836906c6) (w 0x4cc0618bbf035a 0x494035842b026a 0x14541ff8427042e 0x2f042158bbc9783)) (q (w 0x19fc30d857e977b 0x1a0c3798961059e 0x2ce22bfc4630d36 0x15fc4334bc18de6) (w 0x15fe42c8863108e 0x1da619e87690ed5 0x15fa5e1c29312d1 0x10d45de8511084e))) (q (q (w 0x186c58b88608aff 0x1bcc34189610c06 0x1c1a58bc86310ce 0x2c5c2bf4bc5873a) (w 0x2e5c2138435177a 0x2e7c2ac85550a22 0x2e7e30a86d88aff 0x3a5dec6650b55)) (q (w 0x21925e3c1210232 0x1df41e7457f8afe 0x2d4412a85df055a 0x235c28a851b0d66) (w 0x9d41864bc98d1e 0x1ac1e24bcb84ee 0x3cc0118708979b 0x160c2c2812b024e)))) (q (q (q (w 0x1c6c33483090102 0x2cbc3ba8777066e 0x95c5be82ad1752 0x2f4613b8306979f) (w 0x6e41ad87090f0d 0x3cc33082230d6e 0x2cbc18683070256 0x2f4e123827704ea)) (q (w 0x18525eac54f1799 0xec5bb85850b56 0x4cc06d81011722 0x2d445e48065026a) (w 0x1e0c39988d704aa 0x177c28a87a70fe2 0x15641ff868f0d66 0x15641ff83cf1656))) (q (q (w 0x1a3c35985df0a2a 0x40400080ea9657 0x1dfc3c187230e66 0x19409a81330186) (w 0x15641ff82dd1792 0x1a3c35985df0a2a 0x15e43344bd79656 0x2ddc1648bd98c2a)) (q (w 0x1eb43d387f1122e 0x4d409980c30f06 0x2cac5eb8bc900ca 0x1acc5a882550bbe) (w 0x109c34788d70a2a 0x1aea595c55907fe 0x2f262f08b7784aa 0x15641ff8b9b0a49))))) (q (q (q (q (w 0x177c1cf89829737 0x3aa5cdcb9b17af 0x4d409980c31776 0xab43ba872500d6) (w 0x16244d44bbb9792 0x1a44359806b0446 0x2f6e2ac83ff0a4a 0x177c1ed89c90d65)) (q (w 0x2eec13a8bda97bb 0x2f542ac8bdd05ba 0x2f6e3d1877a9777 0x2cac5cd84351775) (w 0x15fc2138bd50ab2 0x2e3419a8ba89657 0x219a5cdc8d7114e 0x6b45c74bbb8a86))) (q (q (w 0x78404f8223139a 0xb3c08f83210316 0x211c1c586830a86 0x494035880110ce) (w 0x2f560c8818f042e 0x163a5e9cbc917a5 0xc1c10c81e9178a 0x1e045be866308be)) (q (w 0xb2421186b7179e 0x2dd45d487750d26 0x6445e48bd3055a 0x6445cd8bd517ba) (w 0x2f2459585550aa6 0x15fe21382dd0afe 0xb2438380f3176d 0x2cae1568ba90eea)))) (q (q (q (w 0x21925cdc61b112d 0x38409a4b17962e 0x15e42c64bc580be 0x2f3e20185a69793) (w 0x2c225e9c06b0445 0x17c5dc4bdf9762 0x4cc06187129773 0x2f8610f81b9026a)) (q (w 0x1baa5f1c03b0b55 0x1a6c1c586830a86 0x2f964328867108e 0x2194433892f10b1) (w 0x19945ca858c925f 0x4cc5db8bcb043e 0x2fa62a1889e97cf 0xdea5f5c371060d))) (q (q (w 0x186c32c4bed8682 0x2fc62bc858a97df 0x2eaa5f9c1fd17a5 0x2f845ce4bab8372) (w 0x2e763ed87e50e06 0x2f86432896905f1 0xe244f44bf5859e 0x219443188670c46)) (q (w 0x13840754bf797ea 0xab43ba87250f02 0x4cc09a82730186 0x94c10f81b917ea) (w 0x2e62392c2dd035a 0x16341228bf587ca 0xf942c84ad595aa 0x36c2764bf987c2)))))) (q (q (q (q (q (w 0x1eac3c187090f86 0x9141bb86d897f7 0x1fc45a882ad0c2a 0x1e9c32e87950efa) (w 0x2f242c68783079e 0x15343928bf91742 0x25fa392c51b0972 0x2c6401c80b107ce)) (q (w 0x2efa4bfc0c30372 0x4d4061897f17f2 0x1c9403282a50266 0x15342a584b90a36) (w 0x12ec06384608e4b 0xdac5c7497f88ea 0x6b45fec865177f 0x2e4a5ffc217024a))) (q (q (w 0x47c1904b9384ae 0x300e167868b1803 0xdc460181e117a5 0x2e4c2c6865d0db6) (w 0x109c0c88bff17f2 0x10045ec4bff971a 0x25fc36d86d70ed2 0x1dcc34b80c30f7a)) (q (w 0xab45d48133026a 0x2e3416e8253043e 0x1fcc3b28bf28ed3 0x197436b84010c2a) (w 0x1da45c88bc90b1a 0x1da62ab8b8d172a 0x2f6610b812517f9 0x24fc36d865d15a9)))) (q (q (q (w 0x88c0f0832106e2 0x4cc0768bd9035a 0x155c3b480650852 0xb3c3928b8d17fe) (w 0x109c2bf88470d16 0x3cc07787068e4b 0xab409987750ed3 0x2b56129821f0372)) (q (w 0x19945dc8b1d176d 0x2fe45d0858d0b22 0xf9c0414b1d9722 0x1c7c38c80970162) (w 0x3cc07787070e06 0x87c0dc8ad50266 0x12e428d8b1d04a6 0x162a04bc54d0a96))) (q (q (w 0x2d943328479162a 0x87c098830d0616 0x94c15687770432 0x6e415687750ed2) (w 0x8741e243e784a6 0xc1411147198616 0x197436d87190256 0x2fe45c9858d0cca)) (q (w 0x2d4c0c8855107ce 0x1fac200861487cf 0x19745dc87090dae 0x16342c88b9101de) (w 0x2e5456a8be71792 0xf9c2ab843516a6 0xb743928b53012e 0x1b2204bc57f084e))))) (q (q (q (q (w 0x1f921f3c2f90cee 0x1c7e5d787198ee2 0x1b6a392c4db01d5 0x1bcc4314ad58d2e) (w 0x1da41854b1590ce 0x2ea415682c90eea 0x2c5658a88648ed3 0x2d96185821d0261)) (q (w 0x15fc2a88b55125d 0x24be2138097162a 0x2fda5c9cb1517c9 0x2e5658a88470d16) (w 0x2ec25d0c3e50b15 0x1ca439283cf09c2 0x3bc0798713000e 0x2c5a392c133026a))) (q (q (w 0x6b45ca8b179776 0xd0c3c6835e972b 0x95c5d7871f0fca 0x2c745d584bf097a) (w 0x9d409a8bf90e4a 0x2d9c1118303060a 0x164423c8bde86bf 0xb7438487df175e)) (q (w 0x2d9c0778bf91722 0x1f84276471f826a 0x1c7c5e28bab175e 0xb7409a835f079a) (w 0x914595435f97f2 0x1994183827706f6 0x2e743ca8baf0b1a 0x17c032821d000e)))) (q (q (q (w 0x2fe45b380ef06be 0x24bc5ca8b931722 0x25e213857f012e 0xf9a1afc57917c5) (w 0x118c245471f86d6 0x1f862e986c48e4b 0x11844bf80cb0261 0xcd435a85850cd2)) (q (w 0x229c3b98ba9067a 0x138c0c8854d055a 0x94c3478b5109ba 0x152c2148ba4925f) (w 0x1de404182ad0162 0x1c8c39487bd0e3a 0x2ec4075803906be 0x24bc09981350186))) (q (q (w 0x138c129821f0372 0xe63478b5109ca 0x402214c5511799 0x15e40fe87630e22) (w 0x30c5d88bb90b1e 0x88c0998101826a 0x24be5c8868f16a2 0x146c2ab84010dad)) (q (w 0x178412a86b4963b 0x7ac1828b9e9657 0x1941118133125e 0x1e043b987e9055a) (w 0xe42148b1d0efe 0x137427284e305ba 0xe63478b2b16a2 0x1ad2497c46315d5))))))) (q (q (q (q (q (q (w 0x19843c4835b164a 0x2cbc18380f3000e 0x1da412382771796 0xb740c8855117aa) (w 0x86410f82530072 0x161433447698372 0x272435a4b258d56 0x2e5621183c49727)) (q (w 0x30c07587230efe 0xb743b48133026a 0x87c27184dd09ca 0x30c5d840eb8372) (w 0x2e76017800e8ed3 0x2c225cfc6b10b21 0x2ebe16e8ba58ed2 0x7f4156875f0eed))) (q (q (w 0x164413a857904ae 0x17c5dc82230b1e 0x4041114baf975e 0xb745d78065053e) (w 0x4065ea8b9116ce 0xd0c3ba873b0291 0x95c3588ba9055a 0x9d418183050cba)) (q (w 0x2ee4111858f0b22 0x2e960778ba500be 0x2ee45d7c435078d 0x2e9403281350ed2) (w 0x137416e8b9116ce 0x25bc5954b9189c6 0xe740114b2b8bc2 0x1dd438d87070102)))) (q (q (q (w 0x3cc1118275055a 0x8e095812701de 0x19a435a8583078d 0xc244bf812d16fa) (w 0x1a4c164877316ca 0x8c5e58ba9055a 0x2e440c885511656 0x139401c80eb0202)) (q (w 0x109c2bf809709c6 0xe610683208047 0x217a040c05713c9 0x7411140238046) (w 0x3ae12b8b76812f 0x1bac378861b0e01 0x6e402f82268203 0x1c6e10d830a8aff))) (q (q (w 0x4cc09a803b0ed1 0x6b41134b65844a 0x21941b58b77971e 0x1ac5b24b91842e) (w 0x15fe01182dd0afe 0x21941b5806b16ed 0x138c0118217024a 0x24bc1e34b658afe)) (q (w 0x136442c806b16ef 0x2e3a5d2cb650aa2 0xdc436d4af195e2 0x15445aa8ba4976f) (w 0xf7c4c14b5596ca 0xec57a4b6587b6 0x108c099822508f6 0x4d407083c716ca))))) (q (q (q (q (w 0x8c2bf806b0732 0x1a34378457f96aa 0x1adc3418623071a 0x273446b88671776) (w 0x218c5c88af106aa 0x63c0358217024a 0x2dd42c483c296cb 0x89c0d9822503c6)) (q (w 0x2d942bf4b9180d6 0x2d96213802316aa 0x1b6a5d2c3991351 0x1a5c36c4bb98a36) (w 0xda42f8890097ab 0x6b41f8803097b3 0x88400783d700a2 0x284266815d044a))) (q (q (w 0x62c0c381e1008a 0x2c8c08f838b1806 0x2c5a0aecbbb10ce 0xb740ae88471722) (w 0x5760c88801031e 0x2e3c1c089271609 0x28422083550316 0x21941eb88d70a82)) (q (w 0x85c28584f70a12 0x2e9442c4b17823e 0x63c0928b171723 0x2c5e0c8880110c6) (w 0x97c5efc2b3049d 0xd545818b8f160a 0x21941eb88d70882 0x85c28584f70a12)))) (q (q (q (w 0x57458b832f1722 0x2d540118217024a 0x109c431818f16ca 0x8e2bf81911002) (w 0x57605084410175 0x107a12fc603136d 0x284220861d0762 0x1bcc47044278a82)) (q (w 0x3b40f083208aff 0x8e011885e960b 0x2c5e1ed83df1151 0x2d563d387e30bc5) (w 0x1fcc30a4b6584ba 0x2f9e2f882709723 0x12637880490949 0x1ada5f9c69f14f9))) (q (q (w 0x8342dc4bf78d22 0x1bcc5ec4bfd8c3e 0x8e011885a97ff 0x1bc21bfc79506fd) (w 0xe0c3754c038ce6 0x301e23184a4980b 0x93a604c45708f5 0x1a7c36543818702)) (q (w 0x30361ce83c29817 0x16f42db8293049d 0x1b242f886730d3e 0x21405d4c0f8d9a) (w 0x12241f883ae9823 0x30560058c13890e 0x2ce44b08297159d 0x187c2df4bd997b2)))))) (q (q (q (q (q (w 0x25a42f886c6982f 0xe441e14c19849e 0x12241f883d69837 0x19cc2db4c1d890e) (w 0xe345624c1f8dce 0x146c28a87a69843 0x146c28a87aa9847 0x2cce22b8b32984b)) (q (w 0x14ec613c54107ad 0x30ae08f88ec9853 0x1bc2616c5d50c85 0x102c2254c2f882a) (w 0x30ce21a85569863 0x16f261ac67705ed 0x274261bc4a50cf2 0x260a61ccafb06aa))) (q (q (w 0x1aca61dc4e30baa 0x1a443594c3d8d1a 0x310614b862e987f 0x3a59ccb3912c2) (w 0xe143744c4388d6 0xae4159899f049e 0x311e045816c988b 0x31262f78507119d)) (q (w 0x312e159809f0175 0x3136311838d0dd1 0xbd253ac38714e9 0x26405b4c4f939a) (w 0x3116622865898a3 0xefa5d7c067175d 0x1640994c538846 0xe542ef858a98ab)))) (q (q (q (w 0x31661f983ae98af 0x1f8a62dcbcf0aad 0x7d41854c5d8f46 0x1dac3878b0718bf) (w 0x10042d34c618ede 0x3a62dcc5b18c7 0x2f405f8099010a 0x1c403b800e98cb)) (q (w 0x31a63f4861698cf 0x126a635c1ff0631 0x96c0e04c6d8a72 0xe84070848098df) (w 0x1bc430185a898e3 0x31ce35b868d0cba 0x31d627d84ef07ad 0x31de003873301f9))) (q (q (w 0x2a2619c1911865 0x2a60c38185052a 0x27a263cc5d50c79 0x1be43624c7b8d0a) (w 0x31fe288849298fb 0x1b12640c4fd0919 0xe6461c4c838bd2 0xe642ea8b929873)) (q (w 0x321e20583b8990b 0x2a22644c3990785 0x17ac2d04a898082 0xc7402081429917) (w 0x323e2e9858a991b 0x155a648c113093d 0x10e42ac4c938866 0x127c20983ba992b))))) (q (q (q (q (w 0x326630385a6992f 0x51a64dc1f114a5 0x167264ec141007e 0x22e43784c9f9526) (w 0x328604480be9173 0x22e2651c4650915 0x288409e48b98cee 0x7845424ca581da)) (q (w 0x12641b880ed062e 0x180c5084ca7914e 0x17b40ea859a9953 0x32b621985529957) (w 0x4f2657c57d0b35 0xa5c54e4cb180ea 0x32ce23184a0953b 0x11f265ac1e1062d))) (q (q (w 0x182c36b4cb781c6 0x32ee12d8b989973 0x32f607880f50e25 0x102265fc3cf0932) (w 0x33063058407880e 0x1212661c7530f55 0x129c48e4cc58722 0x33260338a6e998f)) (q (w 0x28ea665c4fd0d99 0xd9c4df4ccd80ce 0x333e0908cb2937f 0x592668c3990901) (w 0x11f20b9c17302f6 0x125a0bdc4b90982 0xb4c5ce4cd381ee 0x122c66ac2fb05ea)))) (q (q (q (w 0x3366161866899af 0x62a66dc6230dd9 0x337e3768cdd8532 0x15b2670c4ad090d) (w 0x29c0c54ce38346 0xca40e782fa99cb 0x1a0430d86e699cf 0x33ae19d880299d3)) (q (w 0x235623184a911a9 0x1bb2515c52d1455 0x33be3108ced8a66 0x4fc678c0510785) (w 0x33d634384a099e7 0x339267bc5970915 0x15143764ce58a6a 0x17d43654cf98c42))) (q (q (w 0x127c20984a099f7 0x67c03d813c99fb 0x121c1f8848899ff 0x340e27d848c9a03) (w 0x341624d804b093d 0x341e08e83b30939 0x166a684c11d0949 0x6742b74d0b8bd2)) (q (w 0x343e03381329a1b 0x31063738c410dd5 0x24921d9c3b30949 0x1b22688c4630952) (w 0x42409f4d138cea 0x19d46824d158332 0x181447f4d178cd6 0xb4c23580d69a33))))))))) (q (q (q (q (q (q (q (q (w 0x14bc2b54d1b820e 0x347e23384869a3b 0x17fa690c2890cad 0x15f42ce4d2384de) (w 0x349e29a856c9a4b 0x121a4a1c5271285 0x103c3764d2989fe 0x9b42ff4d2b881a)) (q (w 0x34be2348d049a5b 0x34c6223808b017d 0x1e1a699c36b1225 0x1bcc5ec4d358e4e) (w 0x34de0d685a097b3 0x173269cc6250ca5 0x43409f4d3b842e 0x34fe1dd849a9a7b))) (q (q (w 0x24726a0c4e308f5 0x11a424f491d8952 0x11a429d849e9a87 0x32360878c8c9a8b) (w 0xc826a3c1a70281 0x1a1433e8d498716 0x353637c89129a97 0x1b126a7c68b0641)) (q (w 0x354634d85e90de6 0x27ea6a9c27f0c2d 0x13f424249fb8d0a 0x13f437a88ce9aab) (w 0x3566103831c9aaf 0x288a6adc0290285 0xb3c17b4a238d16 0x1a1430189e89abb)))) (q (q (q (w 0x358613381da9abf 0xbd26a4c6851a91 0x73c6ae4d638646 0xe1458d4d658646) (w 0x2c6e127899f139a 0x310a6b3c2b90566 0x1a1c24e849f076e 0x35a614686309887)) (q (w 0x25f430f82b10ca5 0x1a2418c4d6b8d9a 0x35be22a84969adb 0xee26b8c6810b6d) (w 0x35ce2dc85bb0d0e 0x35d61f284b9079d 0x16fa4c3c689130d 0x245a6bbc61b0d02))) (q (q (w 0x76a6bcc37306ea 0x9fc0fb4d7b805e 0x1fda6bec5a70b56 0x4ac2ab4d7f8afa) (w 0x25f46054d81878a 0x3943894d83849e 0x138c4e84d8581ba 0x362623387149b0f)) (q (w 0x250e27884691285 0x19d433786f51499 0x31ee1c18c7a9b17 0x363607b88c70611) (w 0x9b46c7c345049d 0x35d26c8c6c90d8a 0xba435a801d0e26 0xc5a6c9c2e70d6e))))) (q (q (q (q (w 0x9411b4d958216 0x1fb417440258056 0x1a0c2348c6c8fdb 0x365e1ac86b698db) (w 0x31da6ccc4af0281 0xbb416182c70042 0x12726cdc47905d2 0x167a6cec1130956)) (q (w 0x75c1d48d9f8bf2 0x3686350899f07ae 0x70a6bfc5c51afd 0x1c3c3a980fb16ae) (w 0x1aea6d1c76f0ed6 0x10743174da584b6 0x36941734da78532 0x3ec24b4da586b2))) (q (q (w 0x36ae1f486549b53 0x24da6d6c9dd1565 0x1a2453a4daf8646 0x36c62ea8af294eb) (w 0x12526d9c387062d 0x36de3788db58a22 0x1252530c20d14c1 0x19f417b48f991f2)) (q (w 0x36ee0ea89e09b73 0x36f630d868113d1 0xefa6dfc3550d95 0x13642a94dc187c6) (w 0x37163c187ac9b87 0x12926e3c3f30759 0x127a6e4c6f10cea 0x146436b4dcb8cea)))) (q (q (q (w 0x178c35a4dcd8d1e 0x305e1018c169b9f 0x35ce2dd840b1ae5 0xee24adc95b0c2d) (w 0x374e2dc8dd1882a 0x375608780730279 0x24ea6e9cdd30fed 0x9bc2fe4dd786aa)) (q (w 0x142c3644dd987f2 0x377633a848a9bb7 0x28fa6edc69b1bb5 0x10342ba4ddf855e) (w 0x37861ee84ec881b 0x62a6f1c11b0315 0x25ca6f2c09b070e 0x29826f3cb1d0cbe))) (q (q (w 0xf743214a618d12 0xb5453e4de987ca 0x1464382831694fb 0x37b627189c09bd7) (w 0xeb259dc3551675 0x110c32d4def805e 0x129c55d465b8bde 0x1a9c33f4df188c6)) (q (w 0x6444cc4df382a2 0x37de0d2813e9beb 0x36f2691c3f91a45 0xc8c56d4dbd8de6) (w 0x2b7e37b8ade95b7 0x305a667c68b199d 0xc9c6ea4c178b8e 0x230e27a88c29bab)))))) (q (q (q (q (q (w 0x23725ebc4e717ad 0x1a0c59c48dd962a 0x36863398da09673 0x2caa577c66b15dd) (w 0x1a0c0244b2b84a6 0x31960cd8c648093 0x402660c51f1981 0x171c6b541018d02)) (q (w 0x1f4004807e9ad7 0xaf412582be80fb 0x11441e8844e80ff 0x16ec33685be857b) (w 0x113e2338c14857f 0x2c5a228c3dd17b9 0x109466045bb89ce 0x2c5e3418bd88b7f))) (q (q (w 0xf3a5ecc1b711ed 0x26525eec4db09c2 0x14146994c158af2 0xf9c33a8cf69983) (w 0xdac28586c90d9a 0x122c0178c5899ef 0x248c1f386cd0cea 0x1ff2699c50b06d6)) (q (w 0x47c42347fd80d6 0x268c59d87dc9bf3 0x37640b64b3b8fce 0x25926fdc6cd1bb3) (w 0x9dc19a80c317c6 0xc2c11082eb05ce 0x37f60f582c312f2 0x37f4110825505cd)))) (q (q (q (w 0xbaa6fec1eb0586 0x88c1618dfd0026 0x37fe0df82ea9bfb 0x38060f680570445) (w 0xc2a701c6f512c1 0x13e44914e0583d6 0xfcc36649238d3a 0x382621083c49c0f)) (q (w 0x125a705c3f11bdd 0x383e22e8e0d81e2 0x2ed2708c4b10add 0xcdc1834bb58d0a) (w 0x27142d44e13866a 0x385613c8277138b 0xefc70bc45315d5 0x3dc0984e198926))) (q (q (w 0x1a6c342867e9c37 0x125c01d85ac9c3b 0x1e9c38987bb0c0a 0x387e33185bf079e) (w 0x7da710c66308f9 0xd3c44f4e23806e 0x210e421882310aa 0x389603982050479)) (q (w 0x389e3c087c90a45 0x198c1ca85d70b15 0x1a0c23484a49c53 0x38b60cc818a9c57) (w 0x3e4717c2cb0615 0x139c4d6847a9c63 0x38d613f86189c67 0x38de381872301cd))))) (q (q (q (q (w 0xf126ccc3291b31 0x71271cc98d07fe 0x41c0a04e3b84a6 0x10cc21a880a9c7b) (w 0x38fe31486f09017 0x29a2720c1090279 0x29142e0496f92de 0x10342b74a458d02)) (q (w 0x390e2718552881b 0x3dc07c80fb1c6d 0x391e28286ca9c8b 0x3926341852f0949) (w 0x392e22185030ae1 0x393625d84c10aa5 0x393e13a827f0c81 0x355265cc65f1971))) (q (q (w 0x95c5934e51894e 0x1eb2729c63b0c82 0xb3c6b147ad8982 0x28f61c68a3c9ac7) (w 0x59c14a826b1b1d 0xa560c3890d02ca 0xc24183803b01fd 0xfc021849c81ff)) (q (w 0x1a5428e86d6921b 0x39560d181849b1f 0x395e28e851f122d 0xf5a457c2c5115d) (w 0x2ed2222c445087e 0x17dc3624e598dea 0x19e42454e5b8ff6 0x155c1ee85549cbb)))) (q (q (q (w 0x398621189169cbf 0x398e40f807b1011 0x3996387876303f5 0x37866f087830f85) (w 0x15f410385c50b71 0x2e265c481c29ccf 0x39a63b5875f03ed 0x39ae28684f907ad)) (q (w 0x7ac18586650b51 0x1a2c08c849e9cdb 0xfc47034e6f88d6 0x39c60db82ea9c0f) (w 0x39ce11f80270471 0x5b273ac6770d89 0x2a8273bc26f04da 0x243409f4e79864a))) (q (q (w 0x44c511490d8222 0x1dfc3df84e89447 0x2e2225fc4bf1cf7 0x39f617382e9003a) (w 0x182c36b83ff0c75 0x7cc30885ac9cff 0xf3c3d58d850f62 0x147c24941f3922e)) (q (w 0xdfe124837e9d03 0x16f24d9c3231365 0x3a0e3438209076e 0x1eaa742c0c31c6d) (w 0x1852743c5170a26 0x7fc4c54e8984f2 0x2a6a4c5c317123e 0xe0c3784e8b864a))))))) (q (q (q (q (q (q (w 0x3a3e1c989629d1b 0xc226acc6891ab1 0x399a748c2c301ee 0x138c23e4e938d12) (w 0x3a5e28c88a69d2b 0x16e274cc0430771 0x6dc1134e9b8b86 0x16e402685b69d3b)) (q (w 0x3a860358e1a9d3f 0x1702684c3b71a11 0x44c18e4ea38772 0x3a9e2d283069d4b) (w 0x892754c1eb060d 0xb0c7544eab83d6 0x3ab607181309d53 0x892757c5dd122d))) (q (q (w 0x1a043744eb180ca 0x3ad638283209d67 0x199c6694eb78d12 0x3aee07b8eb98616) (w 0x35ee2cd8d7b0b31 0x19a275ec7b10cd1 0x3e424a4ebf8da6 0x3b0e57a847a9d83)) (q (w 0x15c2762cc77092d 0x2cf46694ec789fe 0x118c7284ec981ee 0x3b2e4a0849e9ca3) (w 0x3b363ae82590ecd 0x181445f865d0b4d 0x36561938d94917f 0x1202540ca810915)))) (q (q (q (w 0x318c1df4ecf85ca 0x3b4e16783189da3 0x70276ac0ed092d 0x9742c64ed7803a) (w 0xb1c57e4ed984b2 0xe6460a4edb858a 0x241e38389069dbb 0x2a1253cc0fb14f1)) (q (w 0x1d4c3b54edf83d6 0x1a4426f86b29dc3 0x7ac5de83069dc7 0x3b455488aa977b) (w 0x3b963b887f29553 0x1341dd4ee78c2e 0x3bae30489169dd3 0x1754776c1b71791))) (q (q (w 0x3bc634786b49ddf 0x36062198d810931 0x3bce6be870f0ec5 0xbb277ac4dd14b9) (w 0x14642a94ef7835a 0x38c4a34ef98866 0x68408681409df7 0x3bfe02383ba9dfb)) (q (w 0x3182780c39908fd 0x2682781c0df01b2 0x13742a94f058a32 0x3c26077812e9e0f) (w 0x329a61cc4e31871 0x1c4c3d74ca78a32 0x163c637858a8f5f 0xe4c1cd8b2098df))))) (q (q (q (q (w 0x3c2e16282e69643 0x1b5a5d6cbad1751 0x1da2786c51b0c1e 0xe644a34f0f803e) (w 0x129c2b64f1181c6 0x2cac4b24f138a62 0x3c5e27f8f129e2b 0xe6478cc4df1811)) (q (w 0x116c28e84929e37 0x3c7e1638b189e3b 0x24c23d9c7b30875 0x3c8623382d7022a) (w 0x163a791c0db0261 0x29da792c1b90742 0xf842ac4f2783da 0x1562794c42b078e))) (q (q (w 0x3cae21583951742 0x65a796cb07025d 0x8645e44f2f8e96 0xd5c4574a5394a6) (w 0x3cce03581309e63 0x2f4a79ac4e70d65 0x182c3204bd383d6 0x3ce603583c69e6f)) (q (w 0x1c2279dc27b0449 0x245a79ec76b03d2 0x1aca79fc6950d2e 0x1ad27a0c6910972) (w 0x1b327a1c69306ae 0xc8c4514f4586aa 0x3d2612a89169e8f 0x2d6a7a5c04b0771)))) (q (q (q (w 0x5f405b4f4d8732 0x3d362bc8f4c82fb 0x19047a7c2570c75 0x1e0c3e184ea9ea3) (w 0x315607a8c548f87 0x1f0a7a9c395077d 0x13842ac4f5587c2 0x3dc01b8eb89eaf)) (q (w 0x3d6e19f814a9eb3 0x39ea7aec7670eb9 0xf7431d4f5f8bb6 0xefa7b0c5db0d66) (w 0x3d961c88f6387fe 0x7ea7b3c11f14fd 0x1a2c7b34f5d9eba 0x3da622a8e329ecf))) (q (q (w 0x393a7b5c39b0e25 0x7842d64f6d886e 0x3dc627f848c9edf 0x124a7b9c4d91df1) (w 0x19742d44f759156 0x3de63028a411eef 0x3dee386878506b9 0xf127bec1eb1c61)) (q (w 0x144476f4f7f80d2 0x398626e8e609f03 0x3e0e272842b0ab1 0x1c227c2c2830c81) (w 0x7d453c4f8781f6 0x9ec14185a89f13 0x3fc00387329f17 0x3e360288c1a8e67)))))) (q (q (q (q (q (w 0x6dc1cc87cd1329 0x3e3e1cd8480932b 0x37f27c8c25d0c85 0x23aa6fec1b70af2) (w 0x39438448eb8732 0x15c07a81309f27 0x100c1ff86409f2b 0x4c0dc82269f2f)) (q (w 0x3e6e7a08e269f33 0x89a72cc5371cb1 0x7a43834f9d8042 0x3e8637a8afe9f3f) (w 0x30227d1ccbd092d 0xd46b74c098972 0x8527d2c1ed044a 0xe2c0c580450522))) (q (q (w 0x11ea7d3c19d1a92 0x1c7a7d4c39f1742 0x19a238fc6f90a0a 0x2f3c24944bd897a) (w 0x3e9e29b8fa69f57 0x11543848fab0f55 0x5ec3e384ea9f5b 0xf8424b8493197a)) (q (w 0x3ebe22a847d08fe 0x3ec630d868112c1 0x3c027d9c3cd09d5 0x1bdc3764fb588aa) (w 0x3ede30d85370716 0x1b627dcc38b1b79 0xf3c7448fa90cba 0x3ea43c04fbb8fe6)))) (q (q (q (w 0x18541a187e90cca 0x1dc40a48bd50d2e 0x2fda7ddcfbb0e82 0x3eec7134fbd89be) (w 0x3efe1cf847a9f77 0x15fc3658b5910c5 0x219a7e0c8670d36 0x3f0e42e88471cb2)) (q (w 0x88c113827503f9 0x13cc28183d69f8b 0x5ec7068fac8a07 0x3ea47928f27131a) (w 0x2192706c4550af2 0x1db419b8fc31f7a 0x144c261851d0cd2 0x383406d8fad0e1e))) (q (q (w 0x15e47938f251f52 0x1db64c682dd08aa 0x145c0978cbd17b9 0x383622a847d0a9a) (w 0x125a7d6c51f1f85 0x4a47e24fc781ea 0x3f1c38384970eba 0x3f1e06d80e108aa)) (q (w 0x19a419b82cd16e1 0x11ec2c485870d72 0xf3a5b8c4b90986 0x2dc45eb80e11f46) (w 0x3ed406d8fc70366 0x2f325b8c45505ba 0x2efc4328b7107fe 0x3ed47e381ad024a))))) (q (q (q (q (w 0x334a3b6c98d0eda 0x20ac3b68b7188aa 0x330637c8cc08edb 0x245c3ed86931b9d) (w 0x35226e7c4df0efe 0x1a4c35a4fb5859e 0x89412181fc9f8f 0x3f267e28e3b038a)) (q (w 0x32f45e683ff079d 0x1efc7d6877e9f97 0x3eb62a686a909d6 0xcdc5ea85a50cd1) (w 0xa946e78e57066a 0xf3c3a681970552 0x3e9c433851f0d1e 0x211c42e8865059e))) (q (q (w 0x168c13a854d08aa 0x88c07b80ed1f5a 0x2f1400b8021044e 0x11fc0bd83e11f96) (w 0x263422a847d0eda 0x211c7da88669b9f 0x1d743c0851f1f5b 0x3dc0768dcf1f8a)) (q (w 0x5c010822303c2 0x3e5423e83e11f96 0x115423f898d02f6 0x11e41e14dcf9e66) (w 0x37940494fb58252 0x5340a7800f049e 0x2efc0b3802b04ce 0x21940ce836b02da)))) (q (q (q (w 0x373a5dfc84710ba 0xb3c7d34de59f6a 0x1474423885d10ce 0x1c240768fcb1d0e) (w 0x1c3c3ab8fc90b46 0x3dc07a87070eba 0x14144324fa785ba 0x148c4c7885d177e)) (q (w 0x1f240768511024a 0x2efe07b80f50e0e 0x3ed64238bb510cd 0xf6c1f18559177d) (w 0x3e9c1e483cb07b2 0x1db422a8de508f6 0x49c06d80e1131a 0x115424b8dcf0252))) (q (q (w 0x2efe1c983ce8edb 0x373e1118e3b0449 0x38342a680170269 0x379622a847f08fa) (w 0xdea3b6c76d1055 0x1e443c5835b0486 0xbb2706c7070e1e 0x9243c44fa78d62)) (q (w 0x3f2612a8f7a8f13 0x11fa7e6c0e31071 0x35ba7e7c0e10736 0x11fc1f0817b1f96) (w 0x3f2e4c6845508fa 0x147c3478f69079d 0x1db47e64fd18a3a 0x11547e7476d9f96)))))))) (q (q (q (q (q (q (q (w 0x169c7e2476d8eda 0x245c3b384030eba 0x3f2e111822704ea 0x204a7e6c76d1055) (w 0xe344f44fcf9cb2 0x38424f4c6810c52 0x3d5423e4e118dee 0xb243b74fd388fe)) (q (w 0x3f5e19289369fab 0x3f663b1871101f9 0x211c19282cf1b59 0x211a6d6c83910ce) (w 0x3f027edc8651fae 0x3f764328fc186d6 0x20527cec0171f39 0x8442de4fdb9fb6))) (q (q (w 0x1a345db831a9fbf 0x4c04b4fe18cd6 0x4c00e8226812f 0x3f9637a894c9fc7) (w 0x1daa7f3c75d1f89 0x3f3440a4fe9853e 0x3fb612b82269fd7 0x1e6c1c0c3870701)) (q (w 0xbb412e85e48f37 0x2cea2f2c1b70faa 0xdcc56a4fef8732 0xb0c0d788b695ab) (w 0x26402748b7836e 0x3f6e7ed88389fe3 0x3fce34b83350db5 0xa84112827f0c7d)))) (q (q (q (w 0x186c2be8d708c7f 0x1e9c3dd4ff58b86 0x3fe634283209fef 0x3fee15382a10ed5) (w 0x3ff627384df0f55 0x3fa27ffc3831ff1 0x141444142a5854a 0xc564be83149fd3)) (q (w 0x3c2a800c50510b9 0xf247d94f0b86ae 0x400e05882ac9f67 0xab2802c0c318ed) (w 0x87c2c280b10c76 0x401e19d86988b0b 0x40267098ffb0441 0x23da805c1e30441))) (q (q (w 0x11ea806c0e5036a 0xf8c35d500f977e 0x404e33086b2a023 0x2bfa5f0cbe11071) (w 0x214c2fb86850706 0x405634d8c830d8a 0x405e37a86f3110d 0x213c44786f31769)) (q (w 0xf5c4be8cfaa033 0x54420e8da70c52 0x6640c3818b0de2 0x208442986850716) (w 0x1a6c80c90150de6 0x2084085885299f7 0x406467d90150de6 0xd5477b8acc99f7))))) (q (q (q (q (w 0xf12566c5e91226 0x188c18a4ef7806a 0xf1414e84210cae 0x31dc01d8035044a) (w 0x1bcc24b85e90d36 0x2ed4426431588aa 0x406e5da885298ef 0x405e22a90171fdd)) (q (w 0x3c9c5da8fb110a1 0x2cec1cf8e870e12 0x2cee28884550de6 0xf5c286809102d9) (w 0x18a420e897d049e 0x1bc40a8814f1b4e 0xe2c0cc81870316 0x208442986850216))) (q (q (w 0x144434d90171676 0x88a59dc0dd01ca 0x3ec624b803b006a 0x405e1e78bf91f7d) (w 0x226c44790151139 0x2b3467d8892a02b 0x13641c8901510ca 0x144422a847d08fe)) (q (w 0xc5480d4cfb962a 0x219c43285112032 0x2c5467d80e501ba 0x33ee37c885c862b) (w 0x10f480ac69d07ad 0x217c2b88c830886 0x400442e88150342 0x1464432886319f6)))) (q (q (q (w 0x1f7a18ac511062a 0xe8416385e50e12 0x11f423f82eb17f2 0x2cec43245e5836e) (w 0x6dc7d885e510ce 0x11547e6898d062a 0x147428f90169677 0x3ec42f28d851676)) (q (w 0x3f3422a8315036e 0xf8c3214315931a 0x2cee6f487c28bcb 0x222a6f4cfcf1049) (w 0xac6b04c7798ee 0x1b2c0b686730b3e 0x3e5c25c8b3a9ac3 0x2c342f283ce9677))) (q (q (w 0x3f3e1f18b268bcb 0x405e43386f510b9 0x211a80ccfc310c9 0x219c80dc69b13f6) (w 0x219472986030a22 0x211a80ec4e10a96 0x14346b0501f976a 0x25f412783d70bee)) (q (w 0x5440a78299083a 0x42c0cc81870316 0x406c36f8847102a 0x1444433885f203e) (w 0x407423d839110ca 0x115480c85170a26 0xc5416e898d1f9a 0x147c22a8fd29ac3)))))) (q (q (q (q (q (w 0x35844c685190a3a 0xa8434b8e56a033 0x6bc17182250cd2 0x125c7d8805b0076) (w 0x115470f83cf1b0a 0x374072851f0a3a 0x1bc007501d8726 0x2846328c112043)) (q (w 0xaa41eb8801087e 0x1f0c59d83d9053a 0x5440a6901d08f6 0x40040d0810b052a) (w 0x115442e8847102a 0x147c28e85190a22 0x35844c68fcd2032 0x1c4a18ac865062a))) (q (q (w 0xb1c7624d61858e 0x11fc17583a12033 0x13aa80ec1b708aa 0x11ec5fc84b91d0e) (w 0x361438487c70732 0x3ec480e80e501ba 0x3f3422a8315036e 0x3e43814315931a)) (q (w 0xf8427587bf092e 0x409607c80cca047 0x1c24813c0f9092d 0x5ec1f090231d0e) (w 0x36a4806847d08fe 0xa0c30b502388aa 0x1eec0f58ea90b5a 0xb0c1e684c30cd2)))) (q (q (q (w 0x1a62814c7f308aa 0x16b43db86690682 0x19a234cc2c312f2 0x86c3db82e7200e) (w 0x100c1e2869903d6 0x1f3c161852307fe 0x1bb42ce88928d33 0xb9c0d68865202e)) (q (w 0x180c304837b1c26 0x3aa42e785ad06e2 0x15dc3dd85a303d6 0x130c81486690c6a) (w 0x1c3c6c285110d32 0xe4406e80070f2a 0x2efa34cc4550586 0x361434c851d0a3e))) (q (q (w 0x401e1ee83be8d33 0x1a6423d84b909d6 0x26348118d850f8e 0xc5422a8da9201a) (w 0x2f741c9847a8d33 0x1c2434c85171d0e 0x263481180dd1b0a 0xc5422a8da9201a)) (q (w 0x1b2428288848d33 0x408e34d86eb0d02 0x268c5fc84b909d5 0x36143e381b708aa) (w 0x3a1c5ee8fbe89d7 0x361438484eb0a2e 0x1a640db88f701ba 0x115418a900d1b52))))) (q (q (q (q (w 0x3e5c2f14315931a 0x1a6622a901889d7 0x79c2918a5d0b59 0x1e0448b87b10f92) (w 0x86c1e24fbf8f56 0xa1280cc7b70b5a 0xde41e2821f0436 0x147c80c87990ee2)) (q (w 0x3efc1ff84050806 0x6bc1ab86af0cd2 0x138c34c82eb05d2 0x11540bd847d09ce) (w 0xa8414f843a8d33 0x1ed40f283c5044a 0x10ee3c0891700b6 0x1ed61ff8ef7092d))) (q (q (w 0x6bc162843b8876 0xd5c21d4ef79f62 0x3ec40d78ef705d2 0x11f427384e30d32) (w 0x3f2a21dc45502f6 0xbb433282c506b2 0x40da801705d6 0x11fc0bd84e70876)) (q (w 0x3b1221dc45508fa 0x37407284551f62 0x3740728ec48d33 0x186c74d4ef788aa) (w 0x10ea74dc6810afa 0x1ed47134fcb9dee 0x235c7de901108aa 0x11e47e58fb105ca)))) (q (q (q (w 0x263418a843b08aa 0x26e42f1502b9f9a 0xf8c3d3805b0fc6 0x40ac28b85130d76) (w 0x3f2c7d881af05ca 0x263418a843b08f2 0x125a7e5c4551f9a 0x115476240fd81fa)) (q (w 0x40ae02d83c29d8b 0x3bda598c3791661 0x3f3421d8fcb2056 0x407221dc315131a) (w 0x10ec0db8fb10d32 0x406221dcfcd08aa 0x3e41ff84030e26 0x1abc33484971f7e))) (q (q (w 0x138c27381af06ae 0x11f447b817b05d2 0x11541618da9201a 0x3efe0f585ac8d33) (w 0x1c2423c8f631ff9 0x11546d4869901ba 0xb948044fcba01a 0x19a43db8fbd03d6)) (q (w 0x1c2438784c32052 0x36147e8900d01ba 0x11541618da90d32 0xa94805876ea013) (w 0x1aec0c982e506ae 0xf6c1f185591b4a 0x1f3c16183cf0a46 0x87c27586ba854b))))))) (q (q (q (q (q (q (w 0xf2416182e7035e 0x25e413b8220843f 0xb941ac876f03c6 0x1edc3348693043e) (w 0xffc20183c51f7e 0x3f2c23d9009054a 0x1c243f28fd10e86 0x3746c287030e1e)) (q (w 0xc544c68fcd0d32 0x11541618da9201a 0x9dc4bc421f8876 0x1c3c3b781e31312) (w 0xb9c06e835706b2 0x36a410f81b711ee 0xc5421d82c3201a 0x405c63b421f88aa))) (q (q (w 0x144428b851f1112 0xc563d18756854b 0x16c6e7803b092d 0x1ed43d387570877) (w 0x30c24b44eb8002 0x1a6400f8ec48d33 0x1ed622a839309d6 0x214a762c6730b31)) (q (w 0x3f6a7e5c84d0df2 0x219a7e6c21f1f9a 0x20e44238815069e 0x1a043148e02869f) (w 0x170c2cc500992d2 0x2cb607c8b2ca017 0x219c481900910c1 0x100c7df885d2013)))) (q (q (q (w 0x2cb280cc5111c4e 0x3dac75fc2cb1d7e 0x88a7b5c4550f76 0x38c43898021002e) (w 0x40740f58f6aa03b 0x13ac3d383cf1ed7 0x20e480c851f08aa 0x11fc1f084d902f6)) (q (w 0x4066432845508fa 0x1c1a814c013078d 0x17dc0ed502d9b52 0x19945f586eca05f) (w 0x7ac7df85ab0c06 0x40ce7228496a063 0x206c2578df71009 0x40d60f487129bef))) (q (q (w 0x408c340836b107d 0x1154819502395fe 0xf5a81cc01f206f 0x402a81dc4f10a02) (w 0x40a4816500b8afa 0x1f248118371165a 0x1444713852307ba 0x11ec25c8867202e)) (q (w 0x3f344c690192072 0x85c10f86a908aa 0x87c80c90391ec6 0x85c3548fcd131a) (w 0x144480b88672062 0x85c4c686a91f9a 0x147480387c2a047 0x11ec4c690230a3e))))) (q (q (q (q (w 0x40ca811c4550d52 0x406422a9023003e 0x2634354821f1f9a 0x25c71b5019842e) (w 0x7ac7188a792047 0x190c13c8618a05b 0x7c71b50398c76 0x36a410b876d043e)) (q (w 0x85c3548fcd08aa 0x2fb65f68668a07b 0x3f3422a90272079 0x39a81ec2170d52) (w 0x20e281fce31012e 0x38d60f58e351f82 0x1dfc3f88723207e 0x13642a584e10f4e))) (q (q (w 0x87c22a903d08f6 0x145c3548fcd0eda 0x263480c85130a32 0x38d480e4fc1842e) (w 0x1e9c2758bdd0fe2 0x11fc26c854b09c2 0x87c22a8fc108fa 0x146428b86a91f9a)) (q (w 0x85c4c690190a26 0x3145f68b2c9c6b 0x7c80e871303c6 0x3a1c3d884eb0f32) (w 0x144c28c8517079e 0x87c4c684550726 0x87c3b687b5042e 0x31610b898d0a26)))) (q (q (q (w 0x11540628d4110c9 0x401424b40c59c6a 0x1ca43aa843a97db 0x10ee002800101ce) (w 0x3f143b1871101f9 0x2fb40018013003a 0x2a6c08240fd8876 0x205416783251b5a)) (q (w 0xa84321443b908e 0x3f2388c63b0c32 0x85c3b6821f08aa 0x112437b8c4481fb) (w 0x218c340861b0b86 0x217c43388611002 0x87c81b47639bee 0x2a6e00f80fd042e))) (q (q (w 0x12e471384e710c9 0x1b641538e8897db 0xb2417f8fe31cae 0x1fc475f86691c6e) (w 0x1e9c3d881e903c6 0x139c7fe872d207e 0x87c22a8fd10d1e 0x85c4c684b90eda)) (q (w 0x38d44c68bed10ca 0x3f454d847b018a 0x2a6c1df40c588aa 0x3164c680c507fe) (w 0x217a07ec6931005 0x1d5471d42ff8876 0x38dc3948fb11f4a 0x1db410f845501ce)))))) (q (q (q (q (q (w 0xbfc41c443b842e 0x7c21d8f7d0eab 0x87c3b684551a82 0x85c4c68519018a) (w 0x10ec8168fcc8877 0x31410b876d043e 0x684678813c8877 0x205442e83250216)) (q (w 0x1ed441c8803908e 0x87c3b687550a3a 0x10ee21d8217131a 0x408a3aaced50279) (w 0x29e410b821f0eda 0x10ec06281eb1c62 0x20e43b682fe818b 0x88a17fc217043e))) (q (q (w 0x27340288387196a 0x357417a813d035a 0xbfc28c885d0342 0xb3c1928e8b020a) (w 0x1db440a898d108e 0x85c10f883910be 0x3f47fd864085ff 0x14403487b70ec6)) (q (w 0xe6c71c87090e26 0x11fc275848f08e2 0x100c7df83ff043e 0x389c24b80f901da) (w 0x11f427184e702f6 0x1db471a8865018a 0xbfc22a8217131a 0x3f443d38f6a8877)))) (q (q (q (w 0x139c275843b0a3e 0xbfc23e847f02f6 0x87c4c6845510ca 0x3160628e35042e) (w 0x1aea17fc11b062d 0x10ee2ea8af314ae 0x314275c4551345 0x1ed625c8e268ec7)) (q (w 0x20c0ca82472005 0x1c743bc8747059a 0x1c8c3948727164a 0xd40738fb1044a) (w 0x125c06190050076 0x17843da83ff080a 0x1e4c59842cd8baa 0x1d743af873b0ece))) (q (q (w 0x19942bc82751f8a 0x747cc8f25012e 0xb3400180010026 0x11545c986ab0bc2) (w 0x138c273898d0972 0x85c3b6821f018a 0x1a62166c76308f2 0xd4112473b88aa)) (q (w 0x91c2c2803b0f6b 0x20c1ad8195092e 0x1d1c1ff84050806 0x1dfc38e87790f16) (w 0x1c8c394872b0e4e 0x6cc39d80e71c6e 0x1ac45d5858b0b22 0x263425c8455059a))))) (q (q (q (q (w 0x87c06284e309ce 0x1d8c23c82170eda 0x9fc13d88fe8107 0x3c942bc8fc4859b) (w 0x39c0008013003a 0x3f443b2872d0d32 0x3144c684550106 0x3c0410b876d043e)) (q (w 0x312041c0c508aa 0x35e471345858732 0x20c22a90268d33 0x1ca633086b48e3b) (w 0x263422a86991f75 0x1cae062808317ae 0x1d2c058c1950161 0xab20cac76f1752))) (q (q (w 0x1ce43bc87430162 0x6541a180c90e7e 0xffc2028497060a 0x3e6404b81e30e56) (w 0x15e471b80130032 0x17842ea86b10cca 0x16442c78fb10d56 0x12e4271876d043e)) (q (w 0x1d8c38e8217131a 0x20c22a858508fe 0x748194019818a 0x11542c2847f0032) (w 0x660418217043e 0x20e00c82171f99 0x186430982a11221 0x219c7ee836b0d36)))) (q (q (q (w 0x1fc45a4883910ca 0x152c2a684e10f4e 0x6410f85170a32 0x26343b184b909b2) (w 0x2c60628083042e 0x2192064cb490189 0x87c42e88392012 0x2c426c80190a22)) (q (w 0x26343b180830192 0x643e140c9842e 0x147c05887630972 0x2cea064c98d0192) (w 0x391418588630432 0x6b400e86650e3e 0x11fc0648bf91f52 0x20e4432885d0b0a))) (q (q (w 0x11543b180830162 0x31410b821f131a 0x39dc2fe40198032 0x5b42bf86cb07f2) (w 0xacc30f8a728107 0x1a6c04140b1841a 0x2052041c19906d6 0x32641c80c5996e)) (q (w 0x65671383ff16c1 0x361210fc5d51e82 0x172464f45859b52 0xa8c3b74613839e) (w 0x15602a83c48d57 0x17943a68d850326 0xa8e15181928e3b 0xf8c1e789170e9a)))))))))) (q (q (q (q (q (w 0x1adc35d80eb0d26 0x115423d89990e3a 0x72c2f685a08e3f 0xd543eb472b8b92) (w 0x211a396c2fb1526 0x20546b2873999a6 0x115406480191056 0x1cb239dc4eb10be)) (q (w 0x262a396c761039e 0x1d8e08587618716 0x1db66d48d85177d 0x20e422a8763108e) (w 0x20ac42f83910e5a 0x1d8c3b688f08ec7 0x1cb441c812508aa 0x1d8e415885f0722))) (q (q (w 0xe2c47686770dd5 0x1daa3b6c6850216 0x1db2151c7470546 0x1c246d4884711e2) (w 0x1c7438f83570546 0x218c38089990a9e 0x3743b182510e56 0xe4400f872d1072)) (q (w 0x152428b85131a82 0x64415851108aa 0x1c76092885f10ca 0x61c0b1834506dd) (w 0x3b40078093029a 0x125c03c807b00e6 0x184c0cc8e4b0eaa 0x217437b851108aa)))) (q (q (q (w 0x389a049c3910e56 0x184e32e84c3179e 0xb9c73e825b0d71 0xe1433883528d73) (w 0x93c4cf8acf029e 0xd5c1ac876b04e6 0x218430986b906aa 0x36a438483931592)) (q (w 0x245447880dd0586 0xe4400f872b0126 0x20ac288845508f6 0x49442f88650032) (w 0x1c7442e88630dee 0x24e43384eb0e76 0x23b467f88b90315 0x1a146ea810b0716))) (q (q (w 0x7c430485ac8c27 0x1ab40ca46b98f76 0x65635c86690986 0x1c3c73e83570ed6) (w 0xb0c6d48da50e12 0x14441c98613108e 0x20e447380dd003e 0x115423d83910e5a)) (q (w 0x20ac432885f0126 0x13ac433871d0032 0xf2c29144c38e76 0x1c3c16181950792) (w 0x36143e780dd003e 0xd5c3b584551b52 0x36a46d287091cfa 0x37426188f10586))))) (q (q (q (w 0xe4400f872d1072 0x115438e809308f6 0x217c43280191056 0x1cec092886709d6) (w 0xe7c743409391a2 0x217c6d4870915f6 0x24dc17d8847039e 0x20ac07080db06d6)) (q (w 0x115406488150032 0x6541918738832b 0x205400c882b11a2 0x21720cac4550192) (w 0x3240ca9017129a 0x24c433869b08aa 0x65664a8b148193 0x336a1cfcc4d159d))) (w 0x13ae4b484c3871a 0x2ffc1cf867105ea 0x39f8d36 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,5839167529),(17,8412530502476195242009),(18,6789194545579405975685),(28,74357461157846294518423702),(36,5172633490890096238072543470485671),(42,5368848391),(62,92369178460297),(63,131953274978448),(64,247720521641435143),(65,9408979013656687059097),(73,9297726518935639744597),(75,22542538678277),(84,67102983767830900373586054),(88,1085494516071653521),(98,684597726600118325),(100,5608377704193729421397),(105,100067639189659),(117,68725651152941),(126,563003834994483255),(127,84023517582450822507331602),(128,77078319285472674971369662),(130,100615582834820),(170,1126021967399051411),(172,8191210156570895892622),(174,8892262985418631422092),(185,122610311684236),(189,52232909922324),(190,57732701861173651116753032),(202,77678133048246185564045329),(249,172880059753965456548944039775681202454549),(271,38085775512841536064446540),(292,220455974060076),(303,131404458352762),(318,30239925592079),(330,8191345248616328667286),(337,119687825367244666030006296),(338,8264699843608314503222),(350,131956429430928),(351,1071984270166769830),(358,69827377356839),(365,990895282853126277),(383,855785096552431751),(394,2662693),(395,855785096552431766),(399,382835107532316694),(419,1135011022027194523),(423,69272856854552),(424,1108009767241474203),(431,56631627014151),(444,174830805049398),(446,4501460462632102674469),(447,4648863265240792809516),(448,12819292332),(449,140200551833772),(455,76774980719648480066453646),(463,77380661434357070828077237),(473,74357129229057803783684231),(487,224306412503116),(499,9445872497403912167588),(515,4685968442364122497103),(518,9445746396616225054880),(531,1085494518219399313),(532,436900293897363481),(541,6789217039384729919580),(546,123709689569425),(551,125358822826131),(552,68726255394893),(560,14351972260597132320786),(566,69826572509282),(590,999917878962077846),(593,3285287),(606,441403896880578610),(607,3542193743102302847003),(609,1153061708514443439),(616,628941247698974383220416757902),(629,77380661434357070828118197),(641,15101305038),(658,4649007398023202455628),(701,213861857525859),(703,1148557009375428796),(706,123615875171915710570340373),(733,68725181653069),(735,69826572378191),(754,123314603001751481291939888),(777,77077212183564285021257881),(799,4169450593401734242312),(808,77380144857964065217847501),(813,77380587593332632860598448),(844,237713202851774116047855476780),(853,14905478150204336472081),(886,1153061708313116862),(887,1135032458745126981),(897,213856219611140),(898,10134208599),(899,216055242866692),(900,218254266122244),(901,414377898519330836),(902,213858904293420),(903,222652312633348),(904,906210194089666827543739220009),(905,224851335888900),(906,945855437886111891),(908,200664764760108),(909,2029367050631890780169),(912,3350799),(914,120960709206212),(915,3252501),(916,68726724984883),(917,1085493417432424617),(920,3252503),(921,212944427136656475319624056836),(922,1153060608666992819),(923,3350807),(928,3350811),(933,3318049),(934,3350817),(936,3219749),(937,3252517),(938,6789122479187261317202),(940,3350821),(941,3186983),(943,3252519),(944,9408668240540165546134),(946,3350823),(947,216057927548972),(948,3099287204209620992004),(949,217707194990636),(951,222105241501740),(952,224854020571180),(956,3285297),(958,3350833),(959,213861052039244),(960,216060075294796),(961,220458121805900),(964,174276485693484),(966,3350845),(967,3187007),(972,3350847),(973,1040432681274671254),(975,3219781),(976,3252549),(977,3318085),(979,222657145061452),(980,14647120165776485146642),(981,217709342736460),(982,14757823148216879308818),(983,27204004159657834113449988),(984,218259904036963),(985,33853465129440271045066768),(986,216195324652478471),(987,224307217989731),(988,216060880781411),(989,222108194734179),(990,3187055),(993,4575224926977527496780),(994,3318109),(997,3318111),(998,54429382639636),(1000,3219821),(1001,3285359),(1002,486444288650321940),(1004,69218973125751846554542140),(1006,486444289657053225),(1008,1153060609606778989),(1011,454900949786730537),(1014,18135842856281024290144260),(1015,18135842856281025699545094),(1018,8560329705973257527462),(1019,8560329705973257527465),(1020,9445872513899875238061),(1021,77380587633869427754893516),(1022,83572547723273),(1025,815204313676038168),(1029,131951059804241),(1046,9371909852130196578344),(1057,9297726534876007923736),(1104,101167217877125),(1105,9076653869361651949718),(1106,846777897163497605),(1107,69827377741886),(1108,563009333223923780),(1109,69825297276990),(1110,4575211414528975290444),(1111,382838957635182617),(1112,382838957366747161),(1113,9408812373322977894598),(1114,56628540129302),(1115,2576009637333004807194080471728132),(1117,1071984270166614182),(1118,391843406298685460),(1119,69826572509246),(1120,1153061708313116883),(1121,139102919524565),(1122,67624126308374),(1123,51682885394454),(1124,138003475005653),(1125,9445872506202152960213),(1126,34088551882774),(1127,1153061709319864540),(1128,50583374045204),(1129,9408839395470833500310),(1130,140202162692249),(1131,69827377725500),(1132,10268893316),(1133,7382818917),(1134,990861195576475748),(1135,192970331111500),(1136,1153061709319733436),(1137,1013428673683046536),(1138,140200551858348),(1139,10805780576),(1140,1148519072331514006),(1141,55531042136100),(1142,1148519072331612310),(1143,101715093667880),(1144,101708449775640),(1145,6789203529133858168855),(1146,69827377872990),(1147,30240126828564),(1148,572017632124526614),(1149,69826371108951),(1150,101716972601368),(1151,69827377872958),(1152,1153061709319864508),(1153,1148557008301686972),(1154,135802304004277),(1155,3172948079714691497988),(1156,101165338640520),(1157,30240126607365),(1158,8191327264454791602311),(1159,1139548159443697773),(1160,626473224678613065226743316512),(1161,9445872508951536042172),(1162,101715093651496),(1163,3320765255823988736044),(1164,1148550412171165868),(1165,103366442524819),(1166,120960709206169),(1167,9408668240540568223894),(1168,55529901023268),(1169,140754468692149),(1170,139102718173394),(1171,105015844151461),(1172,9445872508950931939516),(1173,1153060609002676412),(1174,10402971780),(1175,120960709206085),(1176,115460667523219),(1177,117110270509203),(1178,8781695141206178586793),(1180,56631627382820),(1181,1153060607593250925),(1182,1013428677844189334),(1183,69825498669118),(1184,950360688727212182),(1185,1139534415481462938),(1186,77380587521269540660576461),(1187,382843355748802580),(1188,9445881507353825247385),(1189,572019281996005438),(1191,69826572509285),(1192,77380587593332631719485609),(1193,7932928714643804045462),(1194,8191322747111268884622),(1195,9076816018191838306482),(1196,45633759518740),(1197,38085295888482371839295534),(1198,33854018585810625662386222),(1199,1613904),(1200,9445881522749001547998),(1201,3320765255821304053764),(1202,2140029502323630850052),(1203,76171182117838041390874820),(1204,139100905971886),(1205,117112082825309),(1206,32989040255012),(1207,4612194984565687156772),(1208,103912238432364),(1209,69825498636370),(1210,16980336855),(1211,9335097462319832735908),(1212,34088551882790),(1213,7674768860557446594696),(1214,16980091054),(1215,1751951388109856789),(1216,59380406575172),(1217,486444291267928132),(1218,1107986675685302422),(1219,9224412492627606724791),(1220,454892702644117542),(1222,6308946005),(1223,69827377856604),(1224,54431530385428),(1225,9335160511064878760114),(1226,454910295165706260),(1227,15301517381),(1228,62128917282848),(1229,633898146676441616215547707565),(1230,9445818464106941382829),(1231,140204578291884),(1232,51682885427225),(1233,55531511914578),(1234,130300517498972),(1235,999903583431557270),(1236,4563738649),(1237,1026920776303419446),(1238,563017029805252677),(1239,74355948497810652302508182),(1240,77380587588826833874518229),(1241,846777347407683748),(1242,1040433780048076967),(1243,105011884277870),(1244,7584096264),(1245,62128916865049),(1246,382836208453320729),(1247,1031425482020004013),(1248,563000534983155732),(1249,7584096324),(1250,495452588020785190),(1251,563009333223923732),(1252,67627213692996),(1253,88512363921416),(1254,12685058222),(1255,68725651431484),(1256,563000536661000252),(1257,6778691664),(1258,1126021967399051474),(1259,140202498285778),(1260,8560320698774472466596),(1261,382843355278901268),(1262,101167217918125),(1263,382835108740366361),(1264,9335097462319832473764),(1265,69825297104947),(1266,247715573369208839),(1267,8560307171472714309669),(1268,1153061709319823535),(1269,105007051751446),(1270,30240126844950),(1271,75318694191126),(1272,118761551708253),(1273,45633423851542),(1274,8560320698775009263749),(1275,5838888982),(1276,563017031214735452),(1277,1148555359906676919),(1278,238708374114467845),(1279,454892702174330888),(1280,120958896832659),(1281,7674638263316085088398),(1282,68725651243059),(1283,72845455256526777146785932),(1284,1031445275444158597),(1285,999903581619470359),(1286,454892702174330905),(1287,9224480046622218576019),(1288,1148553160883421371),(1289,127005875298344),(1290,127004800630824),(1291,594278926303732231058777817224),(1292,936832844864536709),(1293,72845455238512379174199438),(1294,120960977436832),(1295,855771900198150286),(1296,1122384),(1297,8191327264458348617881),(1298,563017031214342189),(1299,113260906021007),(1300,120960776314949),(1301,68010194893611054185111712),(1302,1044961022799282285),(1303,118761685950660),(1304,59380406312996),(1305,77380587588826834210062549),(1306,26391030841369),(1307,7382818899),(1308,60480052453398),(1309,7583440904),(1310,9408839390520346411162),(1311,7674638264415596716168),(1312,572024230469492830),(1313,990895283725664401),(1314,77077544414117043620905126),(1315,74357239914028594649227462),(1316,9076811514592278274246),(1317,972895730301067411),(1318,9445881521099733999806),(1319,1062975421308764229),(1320,125350030491668),(1321,4058770141607484596265),(1322,9076694401758298259591),(1323,101167216959525),(1324,1144046262788087982),(1325,990895283725705376),(1326,38387490413869084560539692),(1327,6912892966),(1328,8781695141208258961583),(1329,77380144799411771631329440),(1330,9445746394417134698656),(1331,77380144799408473029337248),(1332,563017031214735420),(1333,563012082606833700),(1334,118761551593565),(1335,62126970511368),(1336,62126970707985),(1337,8781474434586324025489),(1338,1040432681274720431),(1339,6913040422),(1341,121504558719036),(1342,1126004373065261239),(1343,9076811516241478590614),(1344,8117526774608332341284),(1345,120958897053856),(1346,56631157776422),(1347,8855473099851636269140),(1348,9076843046387410083975),(1349,122604070346814),(1350,572025879736934494),(1351,8560320698771720708229),(1352,77380661366797577248817318),(1353,124806919266468),(1354,43985028849681),(1355,62129655119889),(1356,8191210148874247389329),(1358,9076874545743393079471),(1359,77380661434325732129390767),(1360,9076626847213997645974),(1361,8523251547150365376687),(1362,8523251547150365401238),(1363,9408852906269715611798),(1364,55617339958271283173154839),(1365,572019282331623472),(1366,123705863905296),(1367,9076816013242291151026),(1368,8191183131675536392342),(1369,9408668240540769550486),(1370,72846082459336082153635976),(1371,990895283188793477),(1372,77380661434328480975610037),(1373,1139534415280120018),(1374,9445746396616224669791),(1375,9076870068535266418886),(1376,8560320698772593418404),(1377,131951059410985),(1378,77380661402831873436532908),(1379,118211795779737),(1380,9445881516150925017260),(1381,1130533264211607716),(1382,633901773564567414845756317716),(1383,9445881518899099713708),(1384,68916889244796382031970464),(1385,32989040254996),(1386,69825297080375),(1387,77380661380311127124476073),(1388,1144039658134085701),(1389,100617462030469),(1390,77380144799411771899838671),(1391,9408924968811891458255),(1392,117112149426308),(1393,990910679572594820),(1394,42540427933789595742189732397735125202),(1395,508929300297359377),(1396,454896551270432809),(1397,120960574963781),(1398,4612194980714644938793),(1399,9261305965378909757502),(1400,68916889132202542184530072),(1401,563009333827960868),(1402,3136320334185749331972),(1403,62128917086216),(1404,508960089911697440),(1405,56826302738913760392159300),(1406,31131979875570177766735876),(1407,9445881522749001416894),(1408,91820294275113),(1409,103366643876021),(1410,9076653868811559428119),(1411,1787959290313760772),(1412,22542136057876),(1413,4685981958111746252841),(1414,1837530776884428881),(1415,1139540462862303411),(1416,5132043909859618731993148339519633),(1417,508967237811044429),(1418,141295700902000),(1419,9408979020803647135925),(1420,3173083187703512612868),(1421,140199880671404),(1422,572024229395554336),(1423,16624611794786442849337348),(1424,3394583758416468148230),(1425,14429888659),(1426,37782953708079925550268453),(1427,37480722248671019093557292),(1428,15089819488501457166344),(1429,68726255132717),(1430,47832917008403),(1431,34088551653395),(1433,53332421550148),(1434,572010485097603104),(1435,1153061709319692478),(1436,633902378470248625024578281678),(1438,45633893752854),(1439,25692551701197325070286852),(1440,4575220423377497473100),(1441,1318928),(1442,1139548160517644476),(1443,56631425949737),(1444,56631627276329),(1445,26391030824985),(1446,9445872513899875115196),(1447,4169419068205819101221),(1448,69827176046639),(1449,69822679752751),(1450,33853944789827131569438764),(1451,247725470047715335),(1452,130299712094288),(1453,563012082607079492),(1454,6494033124651959386247),(1455,67708037221178442230464662),(1457,14646962519995230396420),(1458,33853944789827131569438781),(1459,22542136057878),(1460,972895730905170070),(1461,572019282331623504),(1462,563003285440167968),(1463,572025879736918076),(1464,47834460512281),(1465,274751466596843564),(1466,4612172457768168833068),(1467,990910129816338440),(1468,4612194980717128228900),(1469,567488191557648428),(1470,567488191758975020),(1471,62129789739056),(1472,563012082338537504),(1473,15302434957),(1474,8412706206641659805856),(1475,68725651243067),(1476,30224768984008543076139012),(1477,9408965508355497582782),(1478,69825296998447),(1479,846776247023599768),(1480,15053047628335000698926),(1481,563009333827764284),(1482,6510206984),(1483,125350030155801),(1484,37480832969667857997201452),(1485,9408974517205159870566),(1486,108312969494662),(1487,4612140933121606918180),(1488,454917444675936324),(1489,90712461066248),(1490,55531041792025),(1491,167679415926828),(1492,4132331908230449299472),(1493,486444287844851717),(1494,314470621930798349222781698064),(1495,53330877554705),(1496,3099287203109908037636),(1497,9408979023553701462238),(1498,1153061709319749815),(1499,105011884277854),(1500,572024229395554366),(1501,14967038078),(1502,56629010030633),(1504,9408979020803647135934),(1505,1139542110049312935),(1506,382828510462550021),(1507,118209782145156),(1508,59380540940324),(1509,30239858483222),(1510,5369045017),(1511,56631426277455),(1512,247725470584791078),(1513,463901000940683289),(1514,69826370846779),(1515,68726255427661),(1516,454893802491289620),(1517,2662705),(1518,1837521980522930254),(1519,1085469776657350801),(1520,801736402190434356),(1521,56631425687559),(1522,1153039710563565622),(1523,76473450268042321884119180),(1524,1135029716073300092),(1525,105007051849766),(1527,77380661380308928101482672),(1528,59380540940356),(1529,1139515171947372722),(1530,37480832969669508069965868),(1531,68725651497020),(1532,55531578957860),(1533,2515249074903823188992562502352900),(1534,74357830281905344559374511),(1535,1148557009375109293),(1536,9076766462650871070886),(1537,9408947493957323702462),(1538,77380661420849020725026988),(1539,9076798001594171441302),(1540,52232909922372),(1541,1139540462862303419),(1542,6778060805),(1543,5192923330552536312854939442921660),(1544,7674638256168252850309),(1545,1026939476592181380),(1546,463926291520200745),(1547,9076883578782177681577),(1548,77380587633869974691815598),(1549,1613832),(1550,981903480318476494),(1551,633902378211985201893505482950),(1552,77380661402831873436410028),(1553,1824027674583752780),(1554,1783495277937418316),(1555,122610177990860),(1556,14967038156),(1557,1148536114828992690),(1558,563012082606932016),(1559,77078245480477032680317118),(1560,1080987069898653895),(1561,53332622385169),(1562,138001058799780),(1563,609136625549340423124380074134),(1564,6789217039383924580437),(1565,4612194980717128228932),(1566,137997098778716),(1567,68726725247067),(1568,633902378359595187678180262094),(1569,8523395679932774531204),(1571,990904630581133457),(1572,9445881522748665798861),(1573,8892267488468502978700),(1575,101167217918126),(1576,6493974569610130817159),(1577,6510207044),(1578,47830903496711),(1579,68726255534157),(1580,130307430326404),(1581,463924644199129120),(1582,2990405),(1583,463901001544548359),(1584,2089231806845254059076751080964100),(1585,56631426162767),(1586,936845489315389576),(1587,92918531629193),(1588,14462814868921438027822),(1589,74355948497810652570968233),(1590,1148538315999994054),(1591,88255311515560969450618884),(1592,454914145603756037),(1593,5172623582532897679568312717508646),(1594,123709890928846),(1595,77380587516765934992490550),(1596,563012083211083824),(1597,9445881522748464226476),(1598,9335178533710866424028),(1599,14965989458),(1600,1139534415280120004),(1601,9445872513900143747292),(1602,563012082606972988),(1603,117661771554950),(1604,6778691592),(1605,8892375604549394137252),(1606,74356907728502485467472007),(1607,130298906689604),(1608,74357129233564152391721113),(1609,62128917299232),(1610,508960090381090833),(1611,609136020532996765652402487430),(1612,62129319985231),(1613,495452590638030895),(1614,972878685320454279),(1616,7674638263316085088392),(1617,120960977641668),(1618,828750302634704919),(1619,55617339782629798798172247),(1620,1148553159809392751),(1621,8892375604550803300525),(1622,62128917299292),(1623,1062977070912282788),(1624,6789122479188201316485),(1625,9076770979996407218326),(1627,414377900465627161),(1628,572019281391935567),(1629,37480832969667857997201445),(1630,1842020078028251140),(1631,28413077566733106960080900),(1632,1139543212245655733),(1633,161084493905996),(1634,990910679573217349),(1635,123709823836373),(1636,62126970576913),(1637,9445872506202488479932),(1638,7583506449),(1639,7969961830873688367239),(1640,55531511914516),(1641,47834259185689),(1642,887312493034512518),(1643,66498779337639293068157062),(1644,549493036112338997),(1646,8818543570815791923350),(1647,77380661294717441678770326),(1648,1013430876733325465),(1649,8302034753247350751377),(1650,8301967182757513920662),(1651,1031427680908943513),(1652,9445881521099398504670),(1653,441397847553171511),(1654,9445881514501254799550),(1655,9445881516150522241214),(1657,972865490711134276),(1658,8523368657784919343254),(1659,1153060608197435573),(1660,1153061708514320574),(1661,141304224686176),(1662,9076770979996205965462),(1663,828755250437603473),(1664,118761551708365),(1665,1013428677710028996),(1666,9076798002144061571207),(1667,999917878962151559),(1668,9076838537839242788999),(1669,9335137996365948010660),(1670,1153045214564942040),(1671,17593863946257),(1672,139102651064473),(1673,1153060607593439420),(1674,118757524570247),(1675,1130525566757953671),(1676,572025879736934462),(1677,968373436022988947),(1678,77380661308244735987212496),(1679,120960776315027),(1680,77380144857966262831538351),(1681,138554573168781),(1682,1044962122512498852),(1683,8302025743848535875744),(1684,123709555384530),(1685,1153061706366836926),(1686,1135039063399170237),(1687,9076798003793396162695),(1688,8892253978219376681096),(1689,1153060608130326709),(1690,2597141),(1691,1062977070777794597),(1692,77380144848956864486310063),(1693,128108541542441),(1694,972895727750684808),(1695,609136020754362200886062203014),(1697,9076798003793396162710),(1698,1108005919353659542),(1699,1013428675763445910),(1700,1148518522240155798),(1701,1148533915738488982),(1702,9335137994716412084412),(1703,7932955736241568268438),(1704,1148557009375502556),(1705,13503584177088541343783),(1706,9335065929974743187652),(1707,1148557009039925461),(1708,8523224525002509721750),(1709,7969880750134456926341),(1710,101167352160420),(1711,9445881522745243000943),(1712,1842001388075270148),(1713,103366375415977),(1714,125906363785385),(1715,1148550408278778001),(1716,1144046262788145329),(1717,77380587593334832286630057),(1718,8523251547150365376678),(1719,5839167510),(1720,9408911461862038323398),(1721,71939646596776409890603142),(1722,1837528577726980174),(1723,9408924972660920205478),(1724,38386715538020300621275180),(1725,71335183677961894102401192),(1726,10847149439982529478662),(1727,1040457421293019305),(1728,508960090515759129),(1729,1139540462862188716),(1730,1842018980395655174),(1731,563003285440069692),(1732,959366236768223379),(1733,1148557008301613246),(1734,423386197889835033),(1735,69826371084375),(1736,9445872513898734149806),(1737,2535603286540910613948541442342918),(1738,855784545857093785),(1739,563017029805056045),(1740,554661822953434477520529596566),(1741,230282539526668469289428901894),(1742,8302034750497363517593),(1743,8449626711987856973988),(1744,9408970007006248550533),(1745,16617114660564635238629881849370001412),(1746,563000534513369133),(1747,131957436235919),(1748,47834259185671),(1749,72846562344937562689806512),(1751,139100503318697),(1752,563012082607030308),(1753,828762948495523990),(1754,122601385639958),(1755,631424986976139899957829845014),(1756,116010826244260),(1757,9335097462319832539309),(1758,1148557009375518910),(1759,1139548160517701693),(1760,7315521613),(1761,121502545199184),(1762,27204004159657838140555282),(1763,130306356584580),(1764,631423777755100336306609701014),(1765,9261373532570816012438),(1766,572025879535558743),(1767,88255274414892394825711620),(1768,131406002446470),(1769,4990047236500344315675665480597638),(1770,824251651280019591),(1771,1153060607592603709),(1772,8855504633851362640032),(1773,1153061709319676092),(1774,138003474981060),(1775,7674633757517434462344),(1776,37480131907821365780660300),(1777,8191210153272293834887),(1778,3579096240098713477140),(1779,572010484829118496),(1780,9335065894784531349528),(1781,57430765657764010711064663),(1782,4612122914324513988628),(1783,116561924366501),(1784,139103322169557),(1785,628949711360424914528851345563),(1786,508960090381033489),(1788,14429642806),(1789,77380587588826833874288800),(1790,3800484172986658922534),(1791,454892702778163205),(1792,463893304023654407),(1793,9408979023553500029150),(1794,463901001544704022),(1795,1153060606586691772),(1796,1712136),(1797,121510263562405),(1798,311979932732338774043544043524),(1799,5838675987),(1800,5172611204040380210000248568021144),(1801,33539064520742),(1802,463901001477644326),(1803,120960573923397),(1804,990909022318813264),(1805,391843405828882440),(1806,9408979012556504359090),(1807,2576145824339438990847552293847044),(1808,54432000286740),(1809,10846928735012546469897),(1810,70124486763719268796407943),(1811,4649011904371877331020),(1812,62129185644621),(1813,9408839397120100843670),(1814,999903581149773966),(1815,30239120080915),(1816,47832447107091),(1817,563017029335531597),(1819,1918569481602930360324),(1822,7969961814928219381907),(1823,77078245480481981489201327),(1824,828750302635163783),(1825,563003286044188752),(1827,1139548160517742780),(1828,9408852905719624155286),(1829,9445818456959444689056),(1830,53332421533776),(1831,62127776063527),(1832,1139534415213011140),(1833,307043285955912527111399260236),(1834,8302034716959037333646),(1835,38386900045993434027507756),(1836,140204712927415),(1837,77380587633869427217891501),(1838,124809335447748),(1839,53332622811168),(1840,309514329703929954547395837996),(1841,8486263457566811160592),(1842,30829305680793252013326340),(1843,9076870067985376010409),(1844,17531416839961858464342022),(1845,16980353230),(1846,495452587550908438),(1847,999917878961954963),(1848,454892702778335252),(1849,8560118009301034123397),(1850,1153060608667254963),(1851,130306893258912),(1852,9076622342514455814294),(1853,3542193746401240399948),(1854,247606143699950350403966746630),(1855,572024230469533775),(1856,69824827506767),(1857,8560329705974398263431),(1858,1918569482702643314692),(1859,1783478785128718412),(1861,8449433044008532385925),(1862,77078245480485829779841196),(1863,27203967239140392348729348),(1864,391847256133115929),(1865,1071983720276615337),(1866,563003285440184340),(1867,572025878663061566),(1868,117661570228361),(1869,1148550411634647206),(1870,454892702644117512),(1871,9076870068535266394247),(1872,391843406902665236),(1873,609138438938087858917432672390),(1874,74356870835014338048475289),(1875,4095641109555126394930),(1876,463904850171043881),(1877,463901001410486280),(1878,382835107062530056),(1879,309519165997544756920166334510),(1880,216195324652494865),(1881,9445881521099197178046),(1882,74355948493304303358558295),(1883,69822476669749443953410135),(1884,391843406701338646),(1885,47832447107097),(1886,14647264289761727758386),(1888,423386199232012307),(1889,27808430148951558582222852),(1890,1130533264413204676),(1891,9445746397715535364256),(1892,47832917008409),(1893,609133602681357522099328303254),(1894,1328595429071634469),(1895,3394583752918373408805),(1896,56631426146372),(1897,9076653869361651949734),(1898,10134151250),(1899,10773132750418941878293),(1900,55531914371117),(1901,31131795439656287464644612),(1902,463926292661051433),(1903,463922444504588329),(1904,161082346160172),(1905,68726725238869),(1906,201764276387884),(1907,38085295888475773427105836),(1908,126457663250599),(1909,279808000370424894123485380652),(1910,486445391383273513),(1911,4612194981816908029993),(1912,69827377856572),(1913,31133455660131519639371780),(1914,2576175538225075449395465706487852),(1915,26297272766334233720561670),(1916,572019281593335895),(1917,382843355748802585),(1918,1013428677844074649),(1919,126457663250575),(1920,55531042127892),(1921,2089231806845364757556692634509333),(1922,572010484828921881),(1923,563003286044237904),(1924,247715573369307155),(1925,68723436593188),(1926,572024229798355023),(1927,3099363781346339233798),(1928,454910295635566617),(1929,8302025743299115614368),(1930,309515537338333352333466976260),(1931,1013428127954239648),(1932,68725584339012),(1933,68726255476821),(1934,8523571287),(1935,25993897608793307228454916),(1936,14295687315),(1937,382819713698390024),(1938,454917444138770437),(1939,56631627161607),(1940,53331481591816),(1941,454917444944371744),(1942,14646962510098753290244),(1943,222657547345936),(1944,562996686625349657),(1945,22541666271252),(1946,563017030879060045),(1947,572019280452378672),(1948,43985028849689),(1949,283753167957860360),(1950,143617668984422448746939432964),(1951,4686026980362446815276),(1952,68726725271643),(1953,68726724976693),(1954,1153060608667254845),(1955,9076653868811761819798),(1956,27203708975711765798461486),(1957,117661570228375),(1958,563012082741321813),(1959,508967236401504301),(1960,62129789599789),(1961,6778650701),(1962,4575224926977527496773),(1963,436895898468458528),(1964,391843405828792327),(1965,155037179830299),(1966,30829748429675369062522886),(1967,309519165997571786765207502926),(1968,563017031214809165),(1969,6375989316),(1970,13221224527),(1971,1013431976379195575),(1972,563017029469773901),(1974,62125561405457),(1975,11208081511),(1976,123709555384516),(1977,995365344221339735),(1978,69825297309758),(1979,67627347927078),(1980,572019281996005414),(1981,558479892791279660),(1983,5369045009),(1984,1004359347591372841),(1985,68725986926624),(1986,508950742586228783),(1987,14647106637931078631428),(1988,56630687752199),(1989,56631426015279),(1990,1613961),(1991,50583239294981),(1992,508950742452011053),(1993,14647097629632178044934),(1994,391835709247488007),(1995,62128782958640),(1997,38085775490320789081276492),(1998,37936372719621),(1999,14499388562457818710020),(2000,9408979023552627589310),(2001,1842020081853472772),(2003,4612176961917619044372),(2005,463924643528065103),(2006,815242802086527030),(2007,37480242574775555153100804),(2008,391858250309730311),(2009,1567320846489067599),(2010,1153060607726960694),(2011,1148550411634614455),(2012,1148557009375518903),(2014,68725584339004),(2015,60480052191273),(2017,139096677417014),(2018,88859811120683203371794438),(2019,68726724984891),(2020,558479892791304238),(2021,9482765964655509372982),(2023,37480722248671019093499948),(2024,15053115190025522962517),(2025,37480242588286357860892692),(2026,1819484489450373164),(2027,139100503318681),(2028,10883822211064196644870),(2029,68173345226776),(2031,74357498236005667501957255),(2032,75866884406893704238850142),(2033,26391030702085),(2034,1148557009979449525),(2035,118478493701241618152095750),(2036,1139536064882180192),(2037,92369177993301),(2038,490917101146767368),(2039,77380586962747861326274601),(2040,7305658333200229924999),(2041,69825297096763),(2042,1148550411634647238),(2043,3763586205431351590988),(2044,9408695262138332397718),(2045,1783487578738401321),(2046,1783494178157273166),(2047,9408663734191759081622),(2048,16980353120),(2050,1992356458997481521156),(2051,6241755204),(2053,1085497268072390852),(2054,382836208453361669),(2055,15052957544796440379470),(2056,563000536124137532),(2057,68726725247027),(2058,139105066926284),(2059,141304223744096),(2061,1148557009174118454),(2063,1153061709319749686),(2064,689131017068421252),(2066,26297162090371741957390355),(2067,47834259185683),(2068,43985028685829),(2069,4563738631),(2071,76473302878739515617616004),(2072,9445881505696973250601),(2074,15089684372816524361732),(2076,110621361583211282659147854),(2077,139103322218702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6541cf8c9510c5 0x1aa40c7819f1002 0x2f0c11b419590ce 0x19c41c68db7051a) (w 0x73417d82f712d2 0x40c084800f00f2 0x123c0ca8d9901da 0x6562a488670d36)) (q (w 0x36a41cfcd85201d 0x20e40cc8613108e 0x20ac22a8471032a 0x65646888670032) (w 0x23c46d4839f08f9 0x145c2898195122a 0x24c288801908aa 0x1b120cac0c9024a))) (q (q (w 0x34ac4eb83d707da 0xe7e34d838d1b16 0x25f235cc6851809 0x239c2b888e1073e) (w 0x219c42e85112002 0x65404990170192 0xb4448c86f08127 0x38c40940c98cee)) (q (w 0x11542c24195906e 0x16165f18d7c873f 0x184a38ec0850061 0x1984173471f8332) (w 0xc941918fea8e5b 0x1cee2e28d248e73 0x1d8e40d80e31075 0x22923b6c72d0d6d)))) (q (q (q (w 0x4540ff800f139a 0xe2c47683190236 0x62a3ebc2cf0d0a 0xe1437688b99b4e) (w 0x2466567824f0d02 0x210249bc38d19bd 0x15c24a6c82101c6 0x1b143fd83ed033a)) (q (w 0x22404585fc9317 0x38fa2fec16d0d96 0x1bb253cc681071a 0x24dc48c4a9b8c06) (w 0x1c7e193871e9233 0x3840998f5917f5 0x12e4423881501ee 0x145c270854d09c6))) (q (q (w 0x339c0414b318126 0x219459dc36b1056 0x136400c8b3116c3 0x2052598c09309c6) (w 0x289c0124bbf9bca 0xe3451e81890516 0xc44e6815b010a 0x3c03c81cd114a)) (q (w 0x6646cc81030212 0x15fa012c8330652 0x92145c6f309d6 0x11fc1c88bbf1676) (w 0x115424784711662 0x152426c85110032 0x3faa012c09309c6 0x210a275c7390fae))))) (q (q (q (q (w 0xbf427581251fae 0x9604984e3004a 0x13ae40a8b71108d 0x2d823ebcca5092d) (w 0x136400c8e2709ce 0x13ac01280930972 0x66422a87d6804b 0x20ce1ff8019122a)) (q (w 0x92421c39b077d 0x29aa012c4eb1066 0x339c17d885f035a 0x73c39d43298652) (w 0x23b40768d6e89d7 0x31aa419c2cf0e72 0x20cc01248a58706 0xabc05b40259072))) (q (q (w 0x5940b6817712fa 0x27c05b4833810a 0x1bd44be88e0947b 0x2cc61038da691c3) (w 0x2cee04984e310b9 0x2d8615882b7049d 0x1c245968f5b2049 0xe7c175847f0042)) (q (w 0x1d0422a8da90586 0x1d060718814873f 0x1f0a5dfc025177e 0x11fc1f084b9054a) (w 0x206c3b18b7108aa 0x9416e8093177e 0x184c41542a59676 0x93a309c8ef0332)))) (q (q (q (w 0x5b40b38089029e 0xe7c4234bbf92fa 0x145c5ee84e10f56 0x2fb601280930972) (w 0x23a40c58b310de1 0x42c0cc838b0de6 0x1a6c3428bb51663 0x184c5f64bfb864e)) (q (w 0x13843d5839f0032 0x24c25c851717ba 0x184e0128511054a 0x1a1434d8b3118ed) (w 0xa94288884d064e 0x184c4448019105e 0x361423f42a59676 0x389c29183e10f9e))) (q (q (w 0xe7c3e047cf8972 0x12e43e78fb30f8e 0xa941cfc4551b52 0x940498b3b0c26) (w 0x352411785a0854b 0xbb416081ad11da 0x217c2e986b105d2 0xffc431821f0c76)) (q (w 0x152425c8e270806 0x11fc1c8819d1c22 0x123c238881501c6 0x9426c851108aa) (w 0x24c2738feb054a 0x115424b80ed108e 0x184e3a781c2843f 0xb14059825506b9)))))) (q (q (q (q (q (w 0xbb43c6874d032e 0x6c3e3813505d6 0x10147d980170042 0x43e7847f07fe) (w 0x24c22a80e31f5e 0x6e1528549004a 0x87c00d8de91045 0x1c7c415401b854a)) (q (w 0x35fc43040b3908e 0x6428880b2843f 0xd64309401b8036 0xe6c6cd88f70e06) (w 0xffc1df84790732 0x3e427384b91c4e 0x36a42a48019092e 0x9400d8b7108aa))) (q (q (w 0x24c1cf82a50126 0x9400d82a50a92 0x960e789b28037 0x219a049c5791af9) (w 0x1ce4423401b8036 0x6c4c640b39072 0xa960c888008037 0x24a1cfc0191055)) (q (w 0x10e440040938eba 0x14f42a283d6880b 0x1c7e73b86ca8c27 0x23ca39cc2650d99) (w 0xa523e7c815059e 0xadc3294295829a 0x1902479c5c70c36 0xb3c6ac49b38c12)))) (q (q (q (w 0x2a0e541824e9663 0x19ec3fb4b3b92fa 0x9ec0fd4bed9ab2 0x31167188b2d180b) (w 0x1632626c39b0785 0x32f47e84c6b8ba6 0x3f440708fa298ef 0x325600d8455102a)) (q (w 0x359442f83a11f45 0x20545b8884708aa 0x115464a847f1fa2 0x325641c801b073e) (w 0x327e00c8b7111f9 0x46c652c115001d 0x7fc1c38317196b 0x211c56d8d6312d2))) (q (q (w 0xe7c40a886516e2 0x20e25b8c839192a 0x2ce5b880b3193e 0x26325b8c353049d) (w 0x265c40140b38166 0x200e09288471aca 0x53c30189b50b71 0x21840b386d90b8e)) (q (w 0x17842bb85791af2 0x16442c784d910c6 0x217c4cb89a30652 0x241467381ad038e) (w 0x3902194c68f05f6 0x40c14a4c9580e6 0x3c03c87548207 0x235c26c8c950206))))) (q (q (q (q (w 0x144422a832906aa 0x21740d0851f0a3a 0x1464401868f1ed2 0xb4c00742958036) (w 0xbec17a81cd0653 0x21740d08c9506d6 0xa54432801b0a32 0x2cc00c8915073e)) (q (w 0x1c4a059c98d1072 0x4c1e142958022 0x40a1cfc39b08fe 0x3a3a3aac1a10a0a) (w 0x46c00748038736 0x36c0708712992b 0x336e30686d8993f 0x337e24b80350785))) (q (q (w 0x399a673c3dd078d 0x33c63448d7f14b2 0x115466f8ef708fd 0x11fa692c1250166) (w 0x1d0605984550e82 0x1d02695c647057d 0x96c17347419a4a 0x350621e85709a4b)) (q (w 0x269c1274d638df2 0x29443958d6f8702 0x10843eb4d7d9562 0x1aa46be86fb0ae2) (w 0xe4400d86cf08aa 0x684085847909b2 0x1be443247d7864e 0x14643eb87c29afb)))) (q (q (q (w 0x6c28f851d07c2 0x7ca3ebc5110e82 0x19a47b4898f0b06 0x2344170835906ae) (w 0x6c22a868f11ae 0x40c00741f38166 0xe040c345838342 0x1bbc007872b029a)) (q (w 0x42c1c885830a0a 0x3a2c1c1a11baa 0x37542c1889b0eaa 0x398a2c1c0790342) (w 0x10dc5f1880719e2 0xf142c186351c3e 0x361467f8051092e 0x115446880dd1212))) (q (q (w 0x494059801b0d9e 0xc9c0d0810b1562 0xf3c1cc83930736 0x1f5c0f985110726) (w 0x6c28e851f0e82 0x7ce00d851910ba 0x146428f851d1ea9 0x7cc42345838036)) (q (w 0x125c63b881483e7 0x18f2377c4550736 0x7cc377472b8c1a 0x1d02377c01b0e82) (w 0x38222c1c6ef0b06 0x12c424b856d006a 0x3bdc22a848f08e2 0x23444118505033a))))))) (q (q (q (q (q (q (w 0x1bbc22a8cb71036 0x6c28c81f30b06 0x1c7a0f9c0b30a22 0xc841c3838112fa) (w 0x33722c1c6730cf6 0x1fdc2dc8a59070e 0x640f9882a8ddf 0x7ce2e38bec8033)) (q (w 0x3b1200cc0191319 0x1c7e64185c90bd2 0x1d063b3879106ed 0x70a3aac269049d) (w 0xbac17487d784b2 0x200c80383ce900f 0x125c1cf80f90e26 0x147400c84551b52))) (q (q (w 0xe7e4c6801b0a3e 0x6c28e851f1005 0x11f406e8da908f6 0x2cc00c8455073e) (w 0x3b46a44019931a 0x42c6a3401b825e 0xe7e52c85b88167 0xc62d08d230061)) (q (w 0xa0c22ac25d16e5 0x2426047816291a3 0x27824c6ce99047d 0x187c2dc4bed8396) (w 0x32de29a8d6298ef 0x2d7266ec3df077d 0x1be46414b5d80e2 0x362e1b582fa99ff)))) (q (q (q (w 0x62a6ccc5f7049d 0xfc41d64d9b8512 0x27264e489f89b5b 0x36de2ce8dc70b35) (w 0x3a1a6e3c9cd05f5 0x10ac65d4dd58e12 0x1cae5a8872a9bcb 0x93a6f4cc9f079d)) (q (w 0xbd417d82d1038e 0x2d7615a8b5c9bef 0x1824704c1f10b51 0x387e2ed8eae9c23) (w 0x2d6271ac00903bd 0x393c7324e398c06 0x38fe1b382f89c77 0x25f2316c62d0de1))) (q (q (w 0x30845674e41852e 0x391621083be9843 0x398e31386811c05 0x22ec20a8b611319) (w 0x81c6ac81f305aa 0x263602c813083e7 0x1bc26acc6270771 0xc5a733c18b1b4e)) (q (w 0x3a261038e930dbe 0x2b060e58ac10475 0x245a4a3c021128d 0x11fa747c4e709be) (w 0x9ec5be4eaf8b0e 0x3a44762c30b1d7f 0x1c6638c85e29def 0xc824d3c385134d))))) (q (q (q (q (w 0x81c6788f55870e 0x3da622185749eb7 0x3432463c511118d 0x5440b24f6b8a6e) (w 0x3e663af8e869efb 0x25927d2c43d0c65 0x10e43204fa983ea 0x3ece21683ce9f5f)) (q (w 0x3d6a7ddcee10385 0xdd43c44f5b8d12 0x25f46fd478986ba 0x238628288e09f83) (w 0x24027e6c35502d9 0x31dc1274fd18bee 0xe04190867b05aa 0x9647bd4fd78d12))) (q (q (w 0xf127f5c3351fbb 0x25f46075003886a 0x10b43e14c0f982e 0x305e07a8a388f87) (w 0x7ea804c97d0d91 0x6d445b4ecd9d9a 0x403e21a8a94916f 0x1a6c374841915fd)) (q (w 0x89c3af8ffaa033 0x14ac1eb501d9f8a 0x40961498316a047 0x375e1768dd70fa9) (w 0xe344b48fd1159d 0x9940ed4acf95fe 0x134614c84d09fa3 0x40b62cc902f0b39)))) (q (q (q (w 0x16f2817c6290b71 0x13442de5033873e 0xb5418788bb049e 0x26f43eb88b0861f) (w 0x23ce2f888f289a3 0x1a0412789b5205d 0x40de3098ce8a05f 0x93c4da862b0b71)) (q (w 0x19ac34e869f07ae 0x40fe30e83d6a07b 0x1b34820c5f1049d 0x1b24339869f17fa) (w 0x17c41308652a087 0xace1598a3ea08b 0x3f5c51fc11b0771 0x6741068cb7057e))) (q (q (w 0x55c26b504792fa 0x412e1438652a093 0x412a53eca7d049d 0x13e4365504b8526) (w 0xe14472504d8d3a 0x1a7c5fe824e91cb 0x187c823504f8ce6 0x62a823c97d06da)) (q (w 0x42c09f50518702 0x32be2e18caea0a7 0x31ea82ac3810071 0x19ec18750578c52) (w 0x512187c79b0702 0x1a7c6cc50598216 0x17dc1c08a7c9b33 0x14343624a7d8d96)))))) (q (q (q (q (q (w 0x22dc173505b8bea 0x29361b88a4ca0bb 0x1fea82fc0570265 0x3664366506187da) (w 0x1b126ccc97d0d92 0x8347aa5061a0c2 0x418e1c8902a9eab 0x1ce62fb873913c1)) (q (w 0x26e24f0c1a71579 0x14146cc4abd80b6 0x419e3148a60a0cb 0x27ea775c6071dd5) (w 0x22e61c5810b1172 0x4152834c1af05cd 0x15f439c8d99061e 0xe46c1430f8d12))) (q (q (w 0x3d5201cc6890702 0x134c2374f558d12 0x19dc7aa40d581aa 0x261c06a835289a7) (w 0x16c112435385aa 0x28c14c8ea2a0ab 0x14e471540a3814e 0x288e2548a229c57)) (q (w 0x2cc2745c2cf1d15 0xc9c7124b318646 0x196e37c865a9c4b 0x2ff2751c19d1e2d) (w 0x150c58b4bfd8d12 0x3a363428e8c962f 0x3b2a61bc687186d 0x19c40644ecb8d16)))) (q (q (q (w 0x1f3e36787ce8193 0x3852051c2910145 0x19dc7f04e1583e2 0x160028c449e2f) (w 0x40f20f9c5c703e5 0xcd47064c458ce6 0x160e33685829c1b 0x246a607c5c7181d)) (q (w 0x2462c491b86d6 0x19f4245859719ae 0x142c17a86770d96 0x34ca66bc36b05f6) (w 0x66c5ae4cf799ee 0x34ce2558efc96bb 0x20ca53ec97d14f9 0xe1460c48338336))) (q (q (w 0x3f8634d838d1dfb 0x16da567c537159d 0x18c4b1503d8816 0x1a7c820506b885a) (w 0x41064be86c90d9a 0x1bba836c0670269 0xc82377c2070d12 0x3d2a837c66b0cee)) (q (w 0x3a4c6bf81f3082a 0x41c612e863c83e7 0x41ce1c08a991add 0x41ae1df906b0785) (w 0x1d525a6cb4d1201 0x2ae417989011606 0x18623aac325153e 0x5440c346199dca))))) (q (q (q (q (w 0x2ae60da82ea953f 0x2c423aac2cf0ea9 0xe343164b0386d6 0x1d409f462d8a8a) (w 0x41d621f85709623 0x37da6cdcd9b071d 0x18ac1dc4df792d2 0x41e61f483aca0ef)) (q (w 0x15f465782651af5 0x36f447983829af7 0x266c81748f38de6 0xc9c3b0507b96c2) (w 0x3a6c1148ad68ec3 0x8a62f48caf0de6 0x1be42f485051ad5 0x41f633986c895af))) (q (q (w 0x41fe33d82d5205d 0x410a840c29719e1 0x6dc6eb5083a08e 0x421616382ea9baf) (w 0x1252498c4671261 0xdc0fe508781ea 0x17a46bd8d4c83fb 0x28fc2de4d4d8b86)) (q (w 0x834530862b0f36 0x1a242be90650e72 0x13d428383d6947f 0x422e2338924a113) (w 0x3ee64388fb910e9 0x233a846c5191e2d 0x20aa3fcc69b0ff2 0x37ac433508f9612)))) (q (q (q (w 0x366410689e9070e 0xcc42858dd710be 0x37ae00c88591072 0x20aa848c0ed1e65) (w 0x121a6f5c8471bd6 0x1a2418d867d0966 0x17c436550938662 0x219c846879b12fa)) (q (w 0x424c125838b0dfe 0xcc42a4848f0f36 0x424400c88590a16 0x407416282eaa11b) (w 0x20ac8468deaa123 0x8341274deb908e 0x37ae6f58814a11b 0x1b3443685d30fa9))) (q (q (w 0x92c282836d1b32 0x336a3eac86b0f36 0xc6c34687ef06e2 0x332c73a86c506aa) (w 0x217c6a685f710c6 0x13f43cd8dd704a2 0xcc43ea885d1f86 0x6d47e247d58d12)) (q (w 0x17dc60d859e90db 0x6b40db885f0afa 0x33ec3cd88632122 0x168c7ca8deb0faa) (w 0x3b4847812b0032 0x25f23eac8390662 0x1f547994dd794ea 0x5dc22280b88fab)))))))) (q (q (q (q (q (q (q (w 0x1f54415417782a2 0x2840c547d5908e 0x167a799c5351bd7 0x190a847c5f5074a) (w 0x2052848c25b04a6 0x9a40ef47d58faa 0x8ea0efc2391ce6 0xa2412742699ad2)) (q (w 0x1fdc7aa8a588513 0x1b2483e86770b72 0x374a739c2070d12 0x18ea6e9c2070d12) (w 0xb46ee5093885a 0x6746ec816d0d96 0x6442c509589fa 0x1a242859042a12f))) (q (q (w 0x25644b95099a12e 0x426e41c885d10ce 0x4266479909906aa 0x16e45868dc320f9) (w 0x964301860d0ee2 0x197c22d82eb0dae 0x14644b98ff30cce 0x217434488672136)) (q (w 0x2c3684b8ddb1072 0x3ffc37580ed118d 0xb0428587f90706 0xd5484d82e90d36) (w 0x426441c8863161a 0x231e1038689212e 0x1a34837825f0b71 0x3f5c2f886cb0ce6)))) (q (q (q (w 0x98c5a24b0d8d12 0xbac81781ad0476 0x81c160867b05aa 0x41f61038d490d36) (w 0x42662be81d113e9 0xdc430188bb1d69 0x197c45586d71d6b 0x426e344851912e6)) (q (w 0xa7415a84051221 0xbac81781ad0476 0x3524160867b05aa 0x4bc09a80ed00a2) (w 0x219c34d86a9162a 0x41f2202c2072136 0x20ca83ec93318ce 0x46c08a800f18ce))) (q (q (w 0x2004285907d213b 0x6442c84050322 0x1016103909b10ce 0x25f431482af14e5) (w 0xb0400d81911002 0x219c202835505d2 0x231c41c885d2136 0x9a200dc7d5040e)) (q (w 0xbac3fb81ad082a 0x81c160867b1176 0x16341f18e5684d3 0xb7c4f18cdb0b1e) (w 0x374a16fc6610cca 0x1a2433d82691512 0x10168408e9284d3 0x3f5c190825f2089))))) (q (q (q (q (w 0x3b44fb425f8d12 0xba4160866104be 0x1a2437c904306aa 0xe7c577425f840e) (w 0xbac16282de873f 0x19cc1cf42df85da 0x180c21b863a873f 0x42540078043057e)) (q (w 0x152410381971266 0x2841eb47f790c6 0x1c1c3a287f6918f 0x4d409880f101ea) (w 0x174c131823b00a2 0x216427e82070d96 0x3d43f647f78032 0x19840288cdb0262))) (q (q (w 0xd5413082e90476 0x6b40df839f0fee 0xdc41c0825105be 0x3d6c1908f5510be) (w 0x9a443182070d12 0x6442c84fd04be 0xba2134c48f1cb2 0x426484a835513ee)) (q (w 0x3b408d8115001e 0x15247e1825f04d2 0x97e00c885909fa 0x1bd447087f920ad) (w 0x97c41c426989fa 0x39d200dc01b0faa 0x97e33b867d15ca 0x25f4044817d02d1)))) (q (q (q (w 0x3d541c08233046a 0x81c3448321063a 0x2140ce817682d3 0x35542ae907282ef) (w 0x1b2462c800f16ba 0xba41aa90951c8e 0x5a416086770cfa 0x67427e85c50b8e)) (q (w 0x3334400417d9266 0x171c431817d05bf 0x20020bec01910b2 0x3c02880671066) (w 0x3b408d81150262 0x6442c84fd02fa 0xf3c2eb909282fb 0xe74490439f9b1e))) (q (q (w 0x12623fbc1bf1bfe 0x19f424348e18a32 0x24ce28581691243 0x24cc08d8833001d) (w 0x63c0c880511002 0x422c285812f0262 0x2002419c01910b2 0x30cc12f818f02d2)) (q (w 0x1b3c28c86ff1926 0x21742e388630b8a 0x5a600c88590a16 0x5a443389211a91) (w 0x81c285883301da 0x12cc42e801910b2 0x123c00d883902fa 0xc8200dc8470faa)))))) (q (q (q (q (q (w 0xba20b4c38305aa 0x6c40a417d858a 0x9ec02c8ecc8037 0xc2c70d8ad3066a) (w 0x3dc16188f70612 0x85c2d1883904bf 0x1c6c12f47d58036 0x1c6e07b82c311ee)) (q (w 0x386c38d8ea1104d 0x205400d85a30faa 0x1c6e07d84988037 0x11323eac50b2011) (w 0x11361f4840b088a 0xafa419c2032081 0x1934323823b1d32 0x19362e385711ac6))) (q (q (w 0x18741eb8b610cb5 0x19cc34f869d0b72 0x1702490c5c70cd6 0x11344da83d7081e) (w 0x37ec2b8836d07d2 0x1a74245819d089b 0x19ac33986750d3e 0x262c2c084fd0a22)) (q (w 0x24ce2c084fd0a22 0x358c3268e350771 0x19362e385711a56 0x1b24362826d033a) (w 0x123c49988331242 0x24ce2c084fd0a22 0x19d434e844d0915 0x37ec83083650ce6)))) (q (q (q (w 0x11360ce84fd0ae2 0xf5a4fbc84f0d12 0x26d41d285bd0816 0x19d434f869d0916) (w 0x2b962e2857d0cd6 0x35fc6e9804b0ddd 0x214c377c5c50afa 0xcb4021823e95df)) (q (w 0xa7474982bf1ae6 0x2bbc31d86430c06 0x1b142e98365136a 0x15c42108ae50d92) (w 0x13f42be87390d9e 0x10541eb4ae58b8a 0x26d41d285bd0b72 0x19d434f869d0916))) (q (q (w 0x2bbe2e2857d0cd6 0x27de4fb819d15c9 0x2b9642786892105 0x123c4fb85c715ae) (w 0x24ce49984fd0a22 0x123c259850b1361 0x196408d8c869363 0xdb4158861f1fae)) (q (w 0x171c8218c0f2082 0x196628582070d12 0xa647398159061d 0x3a4c6788405196a) (w 0x19644d885c52132 0x1444499884d0a16 0x3ada0acc6cf091e 0x19ac22642998cee))))) (q (q (q (q (w 0xa62187c4fd1316 0x124a14cc68d176e 0xf6465f844d88b6 0x214c29a83d70b7e) (w 0x211a429c69d0532 0x19bc33e817f0642 0xfe4245817302ca 0x214c36287fb07e6)) (q (w 0x37ec1b68365136a 0x13f406f830f0abe 0xc3e2c0817f9466 0xd96749860311f5) (w 0x2bbc82d85352045 0x13f42be873913ee 0x6c187817f0b8a 0x408c326417f891e))) (q (q (w 0x1b241b6819d196e 0x13f449086c50bde 0x5fc4198ad7091e 0xd944d8417f89fa) (w 0x123c0bf884d0cb2 0x6746fd415982b2 0x375c414417f89fa 0x5fe0bf83550fce)) (q (w 0x213c53a819d1f81 0x19dc245839102fe 0xc3e27e898b0cea 0x19664148a7520c9) (w 0x6742b884211e72 0x19d433b848b0722 0x2f3432c473989fa 0x28fc41446598cfa)))) (q (q (q (w 0x122c1c885931e72 0x1ce4362848f0cb2 0x14440ce85710842 0x164e288830f09fa) (w 0xb9a32cd0471051 0x1964429c1b71462 0xd542e9864b15ca 0x15c480a86c90d8a)) (q (w 0x13f40ce8e4b196e 0x164c325c4fd1a9a 0x164e198848f0a22 0xdb441487050f35) (w 0x5cc01c884e8cb3 0x122c1c883f502fe 0x19d433b90150d82 0x28cc2af8dfb06da))) (q (q (w 0x211a01cc53509fa 0xfe40b9817f8f36 0xdb401c86c50ff6 0x13f4519855f1bf6) (w 0x3b40bf4039861e 0xe442458453092a 0x19642b884211e72 0x416c72d84fd033a)) (q (w 0x5fe27e87390d92 0xf5a187c3a507ad 0xc3c245867520b6 0x5fc27e85350a56) (w 0x196449540398072 0xfd40b9417f87ae 0x19d480a8f170916 0x213c1c887e68abf))))))) (q (q (q (q (q (q (w 0xd5433a855f0916 0xf5c2f7892b0d8a 0x13f429a852b02fe 0x13f46a6848f0c96) (w 0x157e106904082ff 0xcc42c9817f0071 0x6442c815910ba 0x426c2e289b08073)) (q (w 0x5664238549040e 0x77a0bfc2072135 0x410441985e90562 0x171c196850b1ad6) (w 0xe40ac85c702fe 0x77e2a489b082b3 0x19d433e8a7514f9 0x77c259850b124a))) (q (q (w 0x77e4238549091e 0x1b24076836d0f35 0x14642af82990932 0x17a43ee884e8533) (w 0x123446583910ba6 0x142c14c88290966 0xcc40ef8549091e 0x5fa01cc03902b2)) (q (w 0xe442c41598b8e 0xe4472e40398032 0x385c1e1417f8786 0x391c1d78ddc83bf) (w 0x42546ec816d0122 0xa660ce897d1676 0x1c4c04a81f90079 0x10b41e787210eca)))) (q (q (q (w 0xa6410b8273078a 0x49c0968a3b0b46 0x25628280d901be 0xabc5398603073d) (w 0x19c02c88010e26 0xf1465e8fb283f3 0xa6404a81f90266 0x123c377886310be)) (q (w 0x141406c80df0d9e 0x1474288819d040e 0x157455d40958a3e 0x3d54051867d0316) (w 0xe1c24c80ed0b06 0x123c04a83650532 0x67410386890a0a 0xe436786ff108e))) (q (q (w 0x41dc2de40958036 0x2ac433d88bb0236 0x28e344820d14ea 0x294108811b009d) (w 0xc3c007807d076a 0x2804245808f0112 0x2cec33a869d02da 0x3a027ca7d12fa)) (q (w 0xb5c08d848b0756 0x13c53a8ab10cfa 0x17440518298809f 0xa62027c19d009e) (w 0x123433e830f14ea 0x157429a852b124a 0x1bfc282848f009e 0xe442383310d9e))))) (q (q (q (q (w 0x13e00c8859012a 0x374c4be811b1619 0x12cc492867918ee 0x81c2e3850b0d12) (w 0x1f600c886b091e 0x1d7444181b71f89 0x337c53a870714fa 0xe4433a867d08a6)) (q (w 0x12cc035848d124a 0x21ac28585a3091e 0x1f4198882f0032 0x13c31a86f91f96) (w 0xe400d80d901be 0x249422989728073 0x21642a4848f0966 0x3f9a01cc0190072))) (q (q (w 0x6746b1404f8e0e 0x25609683c680fb 0xf0a051c79d0745 0x3d482f41f987b6) (w 0xe601c88388533 0x142c7ac81df1b51 0xc2c1ba88591cca 0xb0c07b80191d22)) (q (w 0x1a7423289d483bf 0x4b45b343658a16 0x22dc3848ffb044e 0xc2c1b9886303d2) (w 0xb0c07b81df1d22 0x77e2d180d901be 0x35ac288824b0c99 0x126456b819d2082)))) (q (q (q (w 0x123c782885d19f6 0x216428581e101ee 0x32dc80a439f8032 0x33ec0ce86c91256) (w 0xd54470850b10ba 0x20ac0f488b705ce 0xc2c1b98859073e 0xb0c07b80191d22)) (q (w 0x6c41c80d903be 0x6bc6d140398072 0x9a443341df836e 0x9a601c884710ba) (w 0x3a420efc2c303bd 0x1a0434d86f5149a 0x9a401c885d10ce 0x1bd42828f6a84d3))) (q (q (w 0x9a443a886b0962 0x9a601c8019091e 0xe7e34d89e90fa9 0x40e20aac15507ad) (w 0x12544cc87e91aea 0x4a409687070e26 0xe4457b8c5319be 0x12cc492848d08a6)) (q (w 0x36406f848f0866 0x168c431850b0a92 0x216400d803904d2 0xe4433401b8032) (w 0x157e379839e84d3 0x2122134c01b04d2 0xdc42888d8d1f72 0x1a6c3798dbd19d2)))))) (q (q (q (q (q (w 0x6c31a826910ea 0x6e41c80390032 0xe601680290171 0x125202ac43700a9) (w 0x160e28e826988b6 0x3a200dc01b1029 0xb9a2c9c7030e46 0x3b02325c593003a)) (q (w 0x66c5df464d88ba 0x401422e84948cb3 0x78c4bc46ef8b26 0x10642b6470586ea) (w 0x17442e08421061e 0x1445448043078e 0x1a240878211027e 0x43e256848d0722))) (q (q (w 0x43a390c02920a5 0x23bc4318a71155a 0x1a2417e8c8d064e 0x29c4400410f895a) (w 0x23bc0d588630e47 0x3c0148d5b027e 0x19f427e82fd021e 0x2aec23284670cf2)) (q (w 0x42c2568c810722 0x2e2087c85d0036 0x1e447147398132 0x1cc4714829895a) (w 0x2aec2338829001e 0x43c195801b095a 0x43e00d84ad1a8e 0x12b455d84531da9)))) (q (q (q (w 0x2d5a087c10f0036 0x43c42e482981f6 0x20ce22183d6821f 0x13f42ba840d1186) (w 0x15d60d086f9095a 0x4102087c01b021e 0x2ba2269c6c909a6 0x174c42948cb9462)) (q (w 0x238664186c51106 0x258a47dcaeb0fcd 0xe5478e8e811f62 0xbb433382c7003e) (w 0x24860db8ae90fce 0x2e42495ca290fcd 0x192c56949338ee2 0x21724c5c2c30c97))) (q (q (w 0x174c52749b1821e 0x644d8885893d3 0x27de1618ae89363 0x3812514c10b11d1) (w 0x130c3ea4a318586 0x1f5634d8c490c26 0x28ce2f485c31af5 0x28fe337867d0631)) (q (w 0x28c2526c6630925 0x2bac3ee4a4f81ee 0x2ab62158f5294e3 0x2a0622986631501) (w 0x33e255dc4351efd 0x119433f4ad7870a 0x2bae333849295cb 0xc3a577c2751751))))) (q (q (q (q (w 0x1c7e641871f0d3a 0x1232586c0672005 0x1a6c46787fb07e6 0x220c77688849677) (w 0x23825abc83b105e 0x1f72470c8fb0cea 0x174c5384b5d8722 0x1b243668b918cea)) (q (w 0x31f2470c8e106aa 0x2ba433a866518d6 0x2ede0db84fd11f6 0xd546658b910d91) (w 0x33a25c8c4fd176e 0xe742c74bb78a52 0x180c46d458f8372 0x2d8469c824e981f))) (q (q (w 0x17a4339869f17da 0x14ac4ea4c338b92 0x316627e869d08ca 0x2182635ce650615) (w 0x171c3018c8791b6 0x1a7c5b0865b0cae 0xf5c2f7844318fa 0x316642f84fd18b2)) (q (w 0x1f627e853500f9 0x2c7a38fcc330e3d 0xc2c7188f891c22 0x7ac2bc8bc90372) (w 0x30ce51b8492963f 0x230a58fc0f7163d 0x7ac75d4c7d895a 0x12b40d3840c991b)))) (q (q (q (w 0x83c1da85c0881b 0x36d457f4cb78c56 0xdc4245866f08a6 0x125a57fc0f71d22) (w 0x1fec1f9848b08a6 0x332e6ab869b09fa 0x2a6a66fc6cf1f85 0x3b2454dca3906e2)) (q (w 0x114c6624cf181ee 0x34e622984929a57 0x2f241ca8ed91731 0x15e40db8c1515d2) (w 0x35362998e629a8f 0x33c46aac5110931 0x7ac6fe4cf181ee 0x35ce1b9876e9ad7))) (q (q (w 0x31ea41dccf71075 0x174c3018901208a 0x2f2446d85cd108e 0x217c0db85a31ad6) (w 0x40dc43045cd9056 0x1736624869b0b9a 0x31ee1c58d5f11b5 0x3bf2413ccf7104d)) (q (w 0x209a6afc6ed0986 0x2b5c1eb48279692 0xa2c26184f51832 0x312434d883f0c26) (w 0x157e41384c38abe 0xf5c27a853d0515 0x157c41e8fe119f2 0x31ec41b428b9892))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c3098d5e8abf 0xa2c624855f181e 0x157e2e684c30b9a 0xe0c461901907ad) (w 0x1a143aa8bff0966 0xa2c2af884f107a 0xa2e2478c490b9a 0x126424983051155)) (q (w 0x20d4416855f950a 0x17366b5882f091e 0x19342c98fc91fc5 0x20a428c87051fe6) (w 0x2f6457488670586 0x218400d81251056 0xb0c16e80190d52 0x1d544d888848eab))) (q (q (w 0x351a2e6c2dd0b9a 0x236c333845b0c1e 0x219c28c87558926 0x209e41586350d52) (w 0x24841aa850b09a5 0x2184423801b0216 0x209c16e88671056 0xf3c6b08d4689a7)) (q (w 0x1d541f1839d0a3a 0x22145ab8c151e4e 0x422444589b107fa 0x1734269882f11c2) (w 0xb7414586350d52 0x33dc41c428b90be 0x2182145c28b09a7 0x232a2e6c69b19d2)))) (q (q (q (w 0x1b2446783550ba6 0x23723aac69b036e 0x142c2c086350d52 0x19341b9905c904f) (w 0x1262416c2c31052 0x211c4308a85160a 0x39d416e8a33105a 0x244c1aa866b0bd2)) (q (w 0x320c34686db06e2 0x20e2413c8270a32 0x244c413882d86d6 0x209e145882b0a16) (w 0x67c05e826117bd 0x1a440d88050142 0xf0c210805100d6 0x122c1c8830f077e))) (q (q (w 0x1a7c33a8827105e 0x142c1458c830d3a 0x209c2858912904f 0x214c42f428b8516) (w 0x20ac41c85d306aa 0xd5447d885e904f 0x1b1433a882b1072 0x18145294827904e)) (q (w 0xdac413482f9556 0x29c426948278a16 0x1b3436485d30cea 0x209c415850b10be) (w 0x211c30986b8904f 0x7ac71885928d73 0x20f61618829149e 0x20f21cfc39f10c1))))) (q (q (q (q (w 0xe7c0f58ad3012e 0x164a1cfc3550032 0xe7c35c483d8c9a 0x233c2fa87f90d36) (w 0x209c2858867105a 0xe7e4338ddb1056 0x252c520834106ed 0x1ae634687e08683)) (q (w 0x218c28584331c31 0xa2c1cf85190fc3 0x290432f84928517 0x10e41548642873f) (w 0x1fe60f58f788873 0x1ae652086b91555 0x39b2145c28b10b9 0x2b4441c48278c0a))) (q (q (w 0x116c4b9483f905a 0x15542ab8de71bc2 0x2c5428c80191cbe 0x152414586a90c6a) (w 0x20fe285883e90a7 0x20fc0db8a8112e5 0x2c542858853031e 0x217c41586a90c6a)) (q (w 0x20e241fc5490516 0x214e285882d15e2 0x2bda461c06f0279 0x2d12465c063073a) (w 0x20fc3f048cf9bb2 0x233e28588ce8fc3 0x2ba417682c70b25 0x2a047d888cf06aa)))) (q (q (q (w 0x20c41c81b71196 0x1bfc34d850b0332 0x217c3f08519162a 0xa2c00c86a9024a) (w 0x20e41f882b0a92 0x27f2465c05f1979 0x181c46d48e180be 0x24862858b0291f7)) (q (w 0x406a4d8c0991bc5 0x6c4308d6b181e 0x20045a1892110a6 0x144400c88ad1bea) (w 0x1bfc40a85130a2e 0x1f843548519162a 0xa2c41f882b0106 0x6c43048538a92))) (q (q (w 0x2d0c58f89211467 0xa9c154901b1002 0x175c31d86430c06 0x1bfc40a88530862) (w 0x1444415883f0106 0x1aa43f08519162a 0x20e42f85490516 0x125a2ebc66715d1)) (q (w 0x9ec1a047e188ba 0x37821a0cf791296 0x15546f38019089a 0x18d458a85190aae) (w 0x11362a4828b0d52 0x20fe36b82830c29 0xe8a429c65f1156 0x10cc4dc83bf00c6)))))) (q (q (q (q (q (w 0x2c52490c77f0f3a 0x1bfa527c6a91926 0xa2c2268a4f0d9e 0x248458a444d8a92) (w 0x113428c85170a26 0x152414580190d52 0x113641580830b02 0x1564527c3e1077d)) (q (w 0x146458a8a538862 0xa2c22686a91cbe 0x15f42e7444d8a92 0x174c0d6859f0b42) (w 0x2a5432182270722 0x1c42538c2a900d2 0x190c3f4821d0b56 0x18c02d83e30e0e))) (q (q (w 0x198c22e89b9077e 0x214a540c5170a32 0x64a54ac7a70fe2 0x10ac568c77f0e86) (w 0xe44629900f1c32 0x124c229845b0916 0x20ac092844d0a16 0x154c26c8e1895af)) (q (w 0x32a41274af18866 0x1a042e985f70c76 0x62a581c69b14f2 0xf5c1c680a71daa) (w 0x200428583650cb2 0x18d41ec8a8114e2 0x153c58a88671242 0x144428c85170a26)))) (q (q (q (w 0x64354882b15ae 0x20c2c085490516 0xf0a041c44d031e 0xd962498453198a) (w 0x142c3548b150a32 0x20ac40a806b1376 0xa2c24780830966 0x161424c40838a92)) (q (w 0x38b2226c4930cc6 0x11041eb49218142 0x27ae0f089ea9503 0x169a56bc3251309) (w 0x7c4331845b12b6 0x192a582ca850926 0xb0c00c86c906aa 0x184c2e6464b8d36))) (q (q (w 0x142c32545cd9892 0x1bcc38d864d024a 0x108c582464b90ce 0x142c2618e190856) (w 0x130e325863510ce 0x130e26186f310cd 0x10ac211845b1529 0x157c2858e190926)) (q (w 0x20e2261c4c30c6a 0x11747ec455f99ae 0x124c22684990076 0x211c4798861150a) (w 0x494041821710ce 0x784554464b8986 0x23ce54284930932 0x23bc423815910c2))))) (q (q (q (q (w 0x3c343d54159842e 0x113432f845b0ebe 0x564325444d8926 0x218a0acc4c30106) (w 0x18ca0acc15915e2 0x1ec50d8ddf0142 0x211a261c655033e 0x324c431421f843e)) (q (w 0x130e15d84c28c97 0x1c2250dc0f91f0d 0x29e44304a95806e 0x3cac4be85791553) (w 0x6435488ad119e 0x10cc2ac869b10be 0x256a578c19910c6 0x236c2bc81f11e56))) (q (q (w 0x18d437985cd14ee 0x146443385130a2e 0x217c4338af102b2 0x144c28b85190a22) (w 0x9fc63445cd82b2 0x256e46d8a770f02 0x1464354850b11b9 0x56446ec6350b02)) (q (w 0x5c1d14af18b9a 0x1e84582c3c5077e 0x10cc5abce87163f 0x10cc2ac8a4f17ff) (w 0x2bc42c0801910c6 0x407a2e6c5cd02b2 0x321a527c5110de6 0x27ec6ca8603142a)))) (q (q (q (w 0x1a6c42f88470716 0x14440418867042e 0x388a578c1590a32 0x18241e28f2b1f32) (w 0x10cc46d8a770af2 0x30662e68af0981f 0x31a61df83e116ad 0x5642888bfb108d)) (q (w 0x15625fdc0830b9a 0x130c4074c6998d2 0x7cc6348421086a 0x160400c85c90bd2) (w 0x123c28c8857064e 0x31a4219889c83e7 0x14642c0801903e6 0x20c2e68c1917f6))) (q (q (w 0x3d4c4ad41f382b2 0x1c2450d87e08987 0xefc1ce83951d0e 0x2a5418545cd9f12) (w 0x3a1c3af8a1b000a 0xefc1e2839d072a 0x153c04182170b9a 0x217c161815903e6)) (q (w 0x17345548df68fc3 0x85c48a885f1072 0x1f8434d854f0a22 0x1736041815903e6) (w 0x1f866d4803713e5 0x1c5c383845d204d 0x190c056806d80da 0x23744318bff07c6))))))) (q (q (q (q (q (q (w 0x3e241df83c5002e 0x49404182170032 0x16040ac81f30a9e 0x2c0c2cc47178b9a) (w 0x8a443183bf0722 0x1c5c430857d0b8a 0x7cc2a785110106 0x1b2114c5cd02b2)) (q (w 0x3e241df83c5002e 0x1464114886680db 0x19cc2e0422982b2 0x2ed40858e888b9b) (w 0x2bc452788471172 0x1444041821711de 0x8a40f9818f02b2 0x56428c88670d36))) (q (q (w 0x2c543ea886282b3 0xefa0f9c6cf0d52 0x3dc28584971a56 0x12cc0f98433102a) (w 0x8a60ac8549091e 0x1c5e31d83e51159 0x1f5606f80d90e25 0x219a38bc7170ab1)) (q (w 0x56440a48dd8a32 0x8a446e89a111df 0xda445289688453 0x229634282cf0646) (w 0x23762198c0f18d1 0x219a4d0cc9303e5 0x8a40418217089a 0x28ca226c9a11cbe)))) (q (q (q (w 0x1612226c44d02b2 0x4d465e80150f9a 0x145c38b4585825e 0x1d942c247cd8a26) (w 0x161406f8fa28b0b 0x28dc6a985aa8b0b 0xf3c3f485850cc6 0x130c63445858f02)) (q (w 0x6428985170a32 0x85c2c2842b089a 0x145c28c82290106 0x2374477844d0a26) (w 0x20c10b8229089a 0x10cc3e644c38032 0x1bc437986031082 0x1a141c58bb50d36))) (q (q (w 0x1aa42618837108a 0x146428882290032 0x10cc38b44c3889a 0x1bc43798603112a) (w 0x1a141c58bb50d36 0x144c26188511132 0x113428885190a2e 0x56400c86a90036)) (q (w 0x142c32c444d8452 0x161611488468987 0x1136041844d1b5e 0x7ce4778d8103e5) (w 0x12cc47c812b06c9 0x123c0ff8a730c06 0x218c2858bbf0576 0x20c2a488671002))))) (q (q (q (q (w 0x11340c8818f02b2 0xd960f9858511de 0x1e5401d84a303ed 0xd047bc88f9171a) (w 0x1bfc28586050d72 0x7cc1b2863510ce 0x8a404182170a92 0x1aa458a8fb483e7)) (q (w 0x200484e8e668683 0x1a6c342838b0a16 0xd0431a8867031e 0x21821a0c5110a32) (w 0x20c00d834103e6 0x11340c8822902b2 0x16146d7858511de 0x15d440a40838106))) (q (q (w 0x217c5c8883882b3 0x211c646886083e7 0xd0637c8cf68453 0xa2e0418cfb0515) (w 0x7ca1b2c3911351 0x7ce145882b0df2 0x11360358c1b0915 0x20ac0f98cff0cea)) (q (w 0xa2c27e8575102a 0x21720f9c28b0682 0x1d54433428b8106 0x218c42f8839129e) (w 0xa2c0f9886109fa 0xa5481645759056 0x16b42bb81ed079e 0xe441ed85bf0b4e)))) (q (q (q (w 0x363c4d48e0f179a 0x31f41eb42958c0a 0x13f46ab85f5081a 0x219c4f0839e881b) (w 0x161627e84ad081a 0x205464682951f85 0x218404188630b0a 0xa2c0f985cf0aea)) (q (w 0x257c81645759056 0x6842b68a090842 0x15dc14a8815095a 0x14444a785a710be) (w 0x21844318605073e 0x20c4158575202e 0xa2c27e81f30b9e 0x20522baccf7052b))) (q (q (w 0xc84192866f089a 0x78436c8371062e 0x169c2d680ed0cba 0x3efc42382cf1472) (w 0x20ac43088630c0a 0x20c14a8575202e 0x7ce14584fd03e6 0x2cea14accbd0f49)) (q (w 0x275a226c4fd0dea 0x103440a457588ca 0x161608d8320881b 0x316235cc0410641) (w 0x1f60418cfb00fa 0x219a0acc1590515 0x217c2268717929e 0xa2c256815910c6)))))) (q (q (q (q (q (w 0x1f40f94159902a 0x2bfc66f407d8516 0x1136041885d09fa 0x229442380f71995) (w 0x1fec1f9844d1072 0x13f434d8d571206 0x218c38b808310ba 0x253c80b444d90be)) (q (w 0x1f4431885f089a 0x1f60f9808302b2 0x2aaa0accb3d092d 0x184606444d84a6) (w 0x1d5600f83c28e2f 0x3bca3b2c0f50931 0x1c7c67f47cd9c1e 0x1034433471f89fa))) (q (q (w 0x1f404190170516 0x28e418285ac881b 0x1c7a41bc6050ff7 0x20dc431484199f6) (w 0x20c0f9807d1082 0x365241bc28b081a 0x211c30285ad03c2 0x7cc03e884110c6)) (q (w 0xdc441b88150106 0x218a41bc28b081a 0x7cc03e8841117e 0x103414588370106) (w 0x1c7e37c871e881b 0x219a012c8a50049 0x20c7e1483799e2 0x21060419017106e)))) (q (q (q (w 0x211624c86d51471 0xf12452c0f71d22 0x1e04383842d00c2 0x1b6413d81f70eba) (w 0x363c2d385ad0cba 0x218c30285bf182e 0x85c7078841114a 0x211a0fbc28b0e3e)) (q (w 0x20e44338025106e 0x10340fb8083202e 0x3b22012c1f300fa 0x211a38fc0f7108a) (w 0x7dc38f88391aca 0x7cc03e840d004a 0x1f603083c2804b 0x389c3e48707072e))) (q (q (w 0x126422d84030a46 0x3dc7c48cd31472 0x9443041f39c1e 0x233c33a8b84804b) (w 0xcbc66b41f7833a 0x94041810e881b 0xd0414540838516 0x8442c2410f8106)) (q (w 0xdac27e81f68683 0x43e08780830516 0x81c19186891da5 0x148e061859283ef) (w 0x1616365859705f1 0x25a45f085970d95 0xeac00783d7196e 0x19f42338465074a))))) (q (q (q (q (w 0x3384640866f0cea 0x13f42be86a9095a 0x20c206883785ba 0xbf4012810f0516) (w 0x210667b8082881b 0x3c422c3ab0b3d 0x3d5453a811b05e2 0x1b0c35e8969141e)) (q (w 0x94344810f0afa 0x32547aa46c3859e 0x20040d484c31402 0xbe40d681d915ce) (w 0x211c43182cf0d86 0x205442086f91056 0xa2c041883709fa 0x10362068025021e))) (q (q (w 0x8ea261c1d91089 0x93c54488bb051a 0xb4c168800f136a 0xdac2c2428d8ce2) (w 0x4264622828d09d6 0x73c84784fd17da 0x103404185c50afa 0x96012810f0516)) (q (w 0x18ba041c0b10cb1 0x129414985b5082a 0x1bac376867520de 0xe6461d40b18d0a) (w 0xa2e266850e821f 0x30aa146cee9062d 0x138c35b42938cfa 0x118c253849a881b)))) (q (q (q (w 0x143e30e8abe899b 0x1c222c2c95908f9 0x78c79e462f81be 0x1c247fe85928d87) (w 0x21060898320906f 0x2932422c3e30bc5 0x2d8a452cc6307fe 0xb0c06c80df0d86)) (q (w 0x16dc0268212919f 0x1bd459c48dd8b72 0x13c62788d0c91df 0x23e642c802510b5) (w 0xd403082c31e3d 0x2566097813505d2 0x89a4d0c04d0641 0x6dc03589ff04ea))) (q (q (w 0x27861cc8bf0936b 0x27ce2be908d0b81 0x380a4ffc6790b81 0x14c42b74a0f8d06) (w 0x13c629384f09467 0x28de28d860b0db9 0x35c22bac4f70ae9 0xfa42258c31081e)) (q (w 0x189c1d88d7087d3 0x293e0fa8eba949b 0xc6a325c64b10b9 0xe0408f8d4f045a) (w 0x14bc7d0422d8d16 0x1a6c37f4a738d06 0x8ea53ac6cd0d96 0x2a260e8859d0052)))))))) (q (q (q (q (q (q (q (w 0x2a567fa804d1d35 0x1bba554c35920d1 0x174c35d46ef907a 0x2afe26e83ce907b) (w 0x11f401a801715e9 0x2bc609781350902 0xd7c09980370b55 0xb5c08c80d686bf)) (q (w 0x644244aff88d6 0x6442d4b039096 0x29c259dc8f91673 0x1f942f34b3d886e) (w 0x10c45894b638ee2 0xe7e28c839e8863 0x2c4e34986911c3d 0x2e4600c802510d5))) (q (q (w 0x124a5dac5e9195d 0x401a5dfc45b0972 0xf9473d4bfb87c2 0x237e46f852097ff) (w 0x1aea507c52f141d 0xe442c4848d09b2 0x303e2fa859e981b 0x15fc36585f51bb1)) (q (w 0x394399457f8a1a 0x3722399c2c301ba 0x62c3418417083a 0x306606e8f92883b) (w 0x11f2618c1f50b59 0x105c0c24c4588b2 0x62a054c49d0152 0x1448014c59882e)))) (q (q (q (w 0x31a620583ba98c7 0x183c2d3865d1e19 0x2dde0968b7698f7 0x2f525d3cba70555) (w 0x38c4ca4c7d86e6 0xe4c2ed88a89903 0x32a626e8c3e990f 0x1abe33086af05d1)) (q (w 0x29fa4e3c4e3138d 0xfac2b74cc58a5e 0x335e277856e9997 0x2bd266fc11f1a91) (w 0x198c5ad4cf7884a 0x331a67dc3991e02 0x418c5d84cc789fe 0x33fe229845d0916))) (q (q (w 0x1c3c22d851d210d 0x37c07180d909d2 0xb9453547c58f8a 0x2d6c64286631e02) (w 0x162a695c3991a1b 0x1ad249dc4d91276 0x351e2e98d231f9a 0x24f26a4c11f20e5)) (q (w 0x129249ec4ab021a 0x139c6434d578a86 0x36c070870e990f 0x358634789f89abf) (w 0x12126bdc06b1d59 0x2240b14d8d894e 0xd640de872c9b2b 0x99452d472d944a))))) (q (q (q (q (w 0x124a132ce770b3e 0x154a52dc45b1e82 0x3dc26d1c4330a26 0x149c6824daf895a) (w 0x1a8c83d8d709b6b 0x186c2e386730d42 0x125a6e9c6f719d2 0x13541eb4dd78cbe)) (q (w 0x37662be83b10cfe 0x2e3c2ce85c31a59 0x35941d581d90986 0x119c1a84b8f8afa) (w 0x3643834d659b12 0x28165028ae89bb7 0x1af633b86bd05e9 0x1f32475c8eb08f5))) (q (q (w 0x143a3e6c06100b2 0xbc246450f8762 0x2fc20880b69bbf 0x37862f585988823) (w 0xc3a6f1c5170931 0x310c25084c70826 0x126a6f3c68708c6 0x37de34385b70832)) (q (w 0x37f620a84190939 0x380e02c803b0265 0xf5a317c0d90c5d 0x291a702c50909ee) (w 0x3b9a523c6870762 0x15e42d588db04fe 0x385e27d8f689c23 0x1fd24f2c05913c9)))) (q (q (q (w 0xd5c3614e1b8afa 0x2aa406c80df1c47 0xb0c18588f712da 0x40e0cc81029c6b) (w 0xd1e0b2834702d9 0xe8a72ccec50611 0x10943e14e5b87b6 0x398e2938d428f87)) (q (w 0x121a739c53b061d 0x94c1764e7789ee 0xa45704e8984aa 0x36bc64e8147090e) (w 0x2fba75bc1a709fe 0x41c2504bef8dee 0x340e1d28d028943 0x18ca625c4471895))) (q (q (w 0x45c007463382ba 0x3b066218ebb823a 0x3bfa762c43d1065 0x94c5e44ecd882e) (w 0x333a769c5d91556 0xb243614ccf876e 0x3ac61548eb09dab 0x3b9e1b9837516e5)) (q (w 0x18ea774c5e11af1 0xa9c3214eed8866 0x37ce1a88df29de7 0x35a77ec14f02c5) (w 0x33c33f40d785b2 0x121c24484cb1bce 0x33e2be868708c6 0x402a16cc6870a1d)))))) (q (q (q (q (q (w 0x379e187850f8bd6 0x1212067c00b019d 0x34bc1dd4eff8a12 0x1a2c2524c6d98da) (w 0x1643844f1f823e 0x1a2c6484f3d80c2 0x3fd454a83b89923 0xc243ae8c049ea7)) (q (w 0x23044594f598616 0x2d6a459c40f0816 0x2f8c62f48c18af2 0x1b2c32286c898bf) (w 0xadc16a822c9eb7 0x2c042cd422d96c2 0x27be07689ee9603 0xd0a477c52f11dd))) (q (q (w 0x1a0c5d94b618592 0x3da6310853f1767 0x7141cd801d08fd 0xb662e182d89ed7) (w 0x352241fc83f0db5 0x108c2a94d498336 0x23d27c9c51b1f0f 0x235c19a86b311a2)) (q (w 0x3a0a468c68f114e 0x3b0a741c57d0b8a 0xedc67a4ec381c2 0xb5c08c831c99eb) (w 0x1a1c24f4f998d16 0x3ece12c85909f43 0x23d41418ff306ed 0x1e9c3cb868f0db6)))) (q (q (q (w 0x275627b89d49f6b 0x343a7bec4f71ef9 0x26405d4d0f8322 0x31063508c408177) (w 0x31227dcc3ab0e49 0xa5c4b04c498de6 0x364634d86eb1b22 0x4741d94fc18de6)) (q (w 0x3f0e79e87aa8767 0x18c27e2c0690325 0x17145f64fcd852e 0xfd41d64bed8afa) (w 0x37c6ed4fd9805a 0xd1413082889bb7 0x37c00a88f684c3 0x296c73d428993fa))) (q (q (w 0x211462e8e5a93fb 0x3176010825b0b12 0x20fc7f982831dc9 0x1a3c28e8d8f114e) (w 0x19f47b78c009b1f 0x30ba772c11f093e 0x21fa617c3b90826 0x1c527b7c8730032)) (q (w 0xc4e16782f50626 0x29847f0c2970641 0x1fd27f3c689041a 0x11ac006857d1ba2) (w 0xd1418882f49ba3 0xbc46db4345859e 0x2c2be8353154a 0x34423584670cea))))) (q (q (q (q (w 0xd146e885b88017 0x2e2be86890016 0xc8420a81190771 0xd3400687f50b72) (w 0x15f4167800b0cfe 0xd441a483130d12 0x15f4344800b0cfe 0x9b417c400b859e)) (q (w 0x3f9a068c1d50b36 0x2c068824f022a 0x2aba005c2cf0afa 0xf5417c824f08de) (w 0x7642cd83b90bda 0x36b42cc43138012 0x25a42f4904f1eb6 0x12c1da8fe70c62))) (q (q (w 0x1a2410887f50b72 0x3c2be8dbb059e 0x6443543458016 0x21d21a9c85b1b9a) (w 0xd4c1dac8810032 0x18ac1dc87f486a7 0xbe44b4820d14c2 0x15f41a2800903b2)) (q (w 0xd4c4328345859e 0x17fc1b1824e86a7 0x166c1d480d105f2 0x3c0ec83130b3a) (w 0x16e42db8a610422 0x2c167857d0d12 0x3544b48b708627 0x387434d86290706)))) (q (q (q (w 0xb3c2be8dbb068a 0x7641d640d58626 0xf4c2ff89670b36 0x1a244cf867f08de) (w 0x35400582cf0afa 0x3421a2c3130c36 0x15aa530c2cf0afa 0xeb42cc86450c8e)) (q (w 0x11bc26784c907a6 0x12c41a9834d0cfe 0x12c52c83250642 0x1a2410887f514aa) (w 0x180c00582cf0afa 0x93c005800f0626 0x15aa52aca61068a 0x19fc1eb84cf0992))) (q (q (w 0xd2430e86450c8e 0xbe41a984b10bfe 0x7642ce859b0752 0x93c1a28a551d16) (w 0x180c167857d0d12 0x35653080d50626 0x18ac7f38f4b0fe9 0xb3c2be80d5041a)) (q (w 0x37841eb40d58626 0xd3433f8465061e 0x16d41dc804b0642 0x2ff4655824f059e) (w 0x187434480d50afa 0xd160ec800e8627 0x27d400743538422 0xd4e10883530963))))))) (q (q (q (q (q (w 0x15f400583130b7a 0x12c2189c68901aa 0x16e2258c00f03b2 0x354005857d06a6) (w 0x3441c143538d12 0x12c7f3832114b2 0x15f425882110fea 0x1a2406a800b059e)) (q (w 0x3561a9831306a6 0xc4e34483b71fbd 0xf5c1b1861d0bfd 0x2e741d482f90b36) (w 0x16721a9c57d001e 0x93c4ab8353068a 0x16f42db820d14c2 0xc4c00582cf0d12))) (q (q (w 0x17fa1a9c57d01aa 0x19fc1068c770d82 0xf5c4ab8469049e 0x16742cd83a905f2) (w 0x1a24530800f03b2 0x15f4189800b059e 0x2e06a83530762 0x3c2358dd915fd)) (q (w 0x1a2416783b701ab 0x17d41c186a686a7 0x13261e9834d0bf2 0x133e2cf81d50701) (w 0x15ae34e83d70992 0x167a1a9c3d306a5 0x13241c4899f03aa 0x15ac1a983d70d4e)))) (q (q (q (w 0x20841a689a90722 0x11ac1928d4f0cfe 0x1a240078f990232 0xedc2d982cf0afa) (w 0x170c2e288310762 0x11a41eb43538016 0xe0c6d085f90cfe 0xe442cf8c010712)) (q (w 0xb3c2be86891352 0x20840ec83b10b66 0x17142e188311d16 0xd5417c456b8016) (w 0xe442cf85d31de2 0x226c2b5889d1352 0x20840ec82cf0afa 0x17142e188311d16))) (q (q (w 0x11a44c9456b8016 0xf5c1d48c0e8c8f 0x7642b586470d83 0xb3c2be868906a6) (w 0x76436043538762 0x1b064d488148ad7 0x3cf436d8c090f55 0x10943608811106a)) (q (w 0x3041c883c3077e 0x17d41b8868d099e 0x353c33f8e1d07b2 0x46423583d7064a) (w 0x191c2b5800f1f32 0x1714167857d0d12 0xec41db800b0b66 0x75471f40c186a6))))) (q (w 0x54c353838306a7 0x11ac38a8d4f0cfe 0xb3c2be86890232 0xd9c1c08c00899f) (w 0x3c38ac1d905f2 0x16cc1678689099e 0x3041e983b70016 0x183))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,220453289377796),(5,1044962122512392373),(12,712789),(13,1139537711398584407),(17,8412530502476195242009),(18,16980287575),(24,623994323909329218578687262853),(28,7674732831760427630725),(36,5172633490890096238072543470485671),(39,252556090025577527100190015492),(42,7583440903),(54,31133049948863736154619920),(62,4563607557),(63,131953274978448),(64,247720521641435143),(65,9335137995815587864721),(73,14462711280078869037062),(74,360325355799781397),(75,22542538678277),(81,14315123807345938309124),(84,549710667369788644338594611334),(88,633902377990552206066352316566),(89,1013428675763691673),(93,7674638256168252833927),(96,571997517086041923556054835285),(98,684597726600118325),(100,77077913330979720920457388),(103,69823915677937673894011027),(104,8560320698772861894829),(105,100067639189659),(106,40878446674046131910336350157211222148),(107,945858736420995219),(117,68725651152941),(126,563003834994483255),(127,84023517582450822507331602),(128,77078319285472674971369662),(129,122060555886739),(130,100615582834820),(135,563012082607071317),(170,9224371956932157210771),(172,47832917008406),(174,8892262985418631422092),(180,77078097640790622163222678),(185,122610311684236),(187,8301732974134400450693),(189,52232909922324),(190,32989308690452),(191,124809335447560),(202,6715425574331791884309),(239,1764713253186938012756388855562244),(249,4649043430118823223321),(251,1040435979809628329),(252,5436448776),(254,10847144912193109417993),(271,1031433177661227062),(276,1035927975692148761),(278,1085485719978647721),(292,220455974060076),(303,30830818381368988665061396),(304,12819341489),(306,8449626720234194182304),(308,51683154124822),(318,30239925592079),(324,247727118711201797),(325,9298167940976408625307),(326,69520835582720337681768598),(329,1148536116640940215),(330,1463717709329129476),(332,391835709717291015),(337,119687825367244666030006296),(338,79171347030041),(345,8892267488468502978696),(350,131956429430928),(351,1071984270166769830),(358,69827377356839),(364,1085494519158989007),(365,990895282853126277),(367,9664602137),(383,855785096552431751),(391,1031444175731146949),(393,8560329705974398378119),(394,2662693),(395,855785096552431766),(399,382835107532316694),(404,99517815898244),(416,9076838520244908998791),(418,1031423831544316038),(419,9298149904035226058892),(423,69272856854552),(424,1108009767241474203),(425,125906229543085),(431,3800484196624749502471),(434,13220782105),(444,174830805049398),(446,4501460462632102674469),(447,4648863265240792809516),(448,12819292332),(449,140200551833772),(455,76774980719648480066453646),(463,572019281996030039),(473,9076798001593970188423),(474,139652339761278),(487,224306412503116),(499,9445872497403912167588),(500,631421964145050523924038295749),(514,76775645023141754001875113),(515,4685968442364122497103),(518,563017030140862524),(520,7637744768020833730696),(526,77077212323189069018562710),(531,1085494518219399313),(532,436900293897363481),(536,508967237811183693),(540,508966138030661649),(541,6789217039384729919580),(546,123709689569425),(550,4685981960860659458085),(551,125358822826131),(552,68726255394893),(554,490925898380771374),(560,14351972260597132320786),(566,69826572509282),(590,999917878962077846),(592,74356907868128918665109651),(593,3285287),(600,70126147164364877029589126),(606,441403896880578610),(607,3542193743102302847003),(609,8707894651364685815941),(612,9261333004021721981111),(614,9076811516241478590662),(616,722987209224346665920328048644),(617,140754468642868),(629,1040457421158785193),(632,9445872500154771898583),(641,15101305038),(647,1085494519158907076),(657,3099161103420054618116),(658,4649007398023202455628),(687,139102516609076),(693,76473007717344430653874309),(698,17114554581),(701,213861857525859),(703,9408979025750308389024),(705,69825095983126),(706,414377898989232148),(711,55531914207237),(713,3099161102320341663748),(733,68725181653069),(735,69826572378191),(742,9261373541367915528358),(747,454909196123938857),(754,123314603001751481291939888),(766,626473226597592430476898074769),(777,17114587340),(780,38085258954455229361668140),(790,1148555360443424943),(791,1787958190802116614),(793,5152328798668263857952305454391436),(799,4169450593401734242312),(803,9335160511064878801074),(805,131956428488736),(806,51682885427219),(808,77380144857964065217847501),(812,139102986289297),(813,9335137996365679403184),(844,237713202851774116047855476780),(853,14905478150204336472081),(855,563017579627978772),(860,74355948493304302285168775),(862,1157564209300963509),(864,10201104425),(865,17531453724441157293981700),(886,1153061708313116862),(887,28412966872728175315566596),(897,213856219611140),(898,571987392802971689),(899,216055242866692),(900,218254266122244),(901,414377898519330836),(902,213858904293420),(903,222652312633348),(904,906210194089666827543739220009),(905,224851335888900),(906,609135718264504242715286093957),(907,6778200069),(908,33853944789819433645621292),(909,51682885427207),(910,882795696649994373),(911,572013783363805209),(912,7969880749585170899077),(913,79172421058601),(914,120960709206212),(915,3252501),(916,68726724984883),(917,572024230469533743),(918,563012082606710829),(920,3252503),(921,212951378718396210410770571270),(922,1153060608666992819),(923,3350807),(924,7674566190327542120583),(925,1040457421158686884),(928,283758665985802284),(933,3318049),(934,3350817),(936,3219749),(937,3252517),(938,1409351685),(940,3350821),(941,3186983),(943,3252519),(944,9408663730893022765206),(945,8264952076524132671509),(946,51682885181447),(947,216057927548972),(948,3099287204209620992004),(949,217707194990636),(950,563000534983155748),(951,222105241501740),(952,224854020571180),(956,3285297),(958,3350833),(959,213861052039244),(960,216060075294796),(961,220458121805900),(964,38387969849055071787474988),(966,3350845),(967,3187007),(972,3350847),(973,1040432681274671254),(975,3219781),(976,3252549),(977,3318085),(979,222657145061452),(980,14647120165776485146642),(981,217709342736460),(982,14757823148216879308818),(983,27204004159657834113449988),(984,218259904036963),(985,33853465129440271045066768),(986,216195324652478471),(987,224307217989731),(988,216060880781411),(989,222108194734179),(990,3187055),(993,4575301489820661661777),(994,8214690355266556165292223898001429),(997,3318111),(998,31133455808758005400543241),(999,77075810226509982814887959),(1000,3219821),(1001,3285359),(1002,1842001386330562566),(1003,10773348932546904498180),(1004,69218973125751846554542140),(1006,486444289657053225),(1008,391843405627465735),(1011,454900949786730537),(1014,18135842856281024290144260),(1015,18135842856281025699545094),(1019,55528894136325),(1020,4685981958111276490793),(1021,495452589698572343),(1022,83572547723273),(1025,3320796782121629925382),(1027,88255274419400942389723140),(1029,131951059804241),(1043,4685981958108659130390),(1044,391843407506776071),(1046,16980090932),(1047,4685981960860659916841),(1049,1085491219885859022),(1051,309513120224451282288920018948),(1053,9445872499604612448308),(1054,130300517253180),(1055,110621398517234025747955790),(1056,74356870862035935812698265),(1057,5704908805),(1058,13429734148748914237484),(1065,110621398472192531379150926),(1078,727939572700690847966047551493),(1104,101167217877125),(1105,9076653869361651949718),(1106,56630687965263),(1107,69827377741886),(1108,563009333223923780),(1109,69825297276990),(1110,4575211414528975290444),(1111,382838957635182617),(1112,382838957366747161),(1113,77380661294731738014687439),(1114,56628540129302),(1115,314454301432251563378183651334),(1116,631424986754742959874925396121),(1117,1071984270166614182),(1118,391843406298685460),(1119,69826572509246),(1120,563012082741321796),(1121,6789122479188201316487),(1122,67624126308374),(1123,119860458823823),(1124,138003475005653),(1125,15089828488003660734473),(1126,34088551882774),(1127,982941922646356913473246666773),(1128,572025878461775924),(1129,9408839395470833500310),(1130,140202162692249),(1131,69827377725500),(1132,10268893316),(1133,7382818917),(1134,609138438975003871658447847592),(1135,3542202753600629358668),(1136,238713322386694149),(1137,1013428673683046536),(1138,17114325164),(1139,10805780576),(1140,1148519072331514006),(1141,454914145604108324),(1142,1148519072331612310),(1143,77078356133924276428005582),(1144,101708449775640),(1145,6789226047682825142359),(1146,69827377872990),(1147,30240126828564),(1148,16980295764),(1149,62129320009807),(1150,101716972601368),(1151,69827377872958),(1152,1153061709319864508),(1153,1148557008301686972),(1154,135802304004277),(1155,3172948079714691497988),(1156,846771848440135813),(1157,30240126607365),(1158,8191327264454791602311),(1159,1139548159443697773),(1160,626473224678613065226743316512),(1161,9445872508951536042172),(1162,101715093651496),(1163,3320765255823988736044),(1164,77380661375799826956157078),(1165,139100570427539),(1166,120960709206169),(1167,9408668240540568223894),(1168,8191286718313780134033),(1169,140754468692149),(1170,139102718173394),(1171,105015844151461),(1172,9445872508950931939516),(1173,66498890031566697129222185),(1174,10402971780),(1175,120960709206085),(1176,117109934964883),(1177,33854018585804027250196524),(1178,8781695141206178586793),(1179,9445881505701805949078),(1180,56631627382820),(1181,77380587354569826074599492),(1182,123709488152729),(1183,69825498669118),(1184,950360688727212182),(1185,1139534415481462938),(1186,77380587521269540660576461),(1187,3136216737647807332357),(1188,9445881507353825247385),(1189,572019281996005438),(1190,8855247886883912065045),(1191,69826572509285),(1192,77380587593332631719485609),(1193,7932928714643804045462),(1194,8191322747111268884622),(1195,9076816018191838306482),(1196,3173110225794890932244),(1197,38085295852459622939607116),(1198,33854018585810625662386222),(1199,1613904),(1200,9445881522749001547998),(1201,3320765255821304053764),(1202,2140029502323630850052),(1203,76171182117838041390874820),(1204,139100905971886),(1205,117112082825309),(1206,32989040255012),(1207,4612194984565687156772),(1208,103912238432364),(1209,69825498636370),(1210,16980336855),(1211,9335097462319832735908),(1212,34088551882790),(1213,7674768860557446594696),(1214,16980091054),(1215,1751951388109856789),(1216,59380406575172),(1217,486444291267928132),(1218,1107986675685302422),(1219,9224412492627606724791),(1220,454892702644117542),(1221,25389656068923175989297158),(1222,13745371906055),(1223,69827377856604),(1224,54431530385428),(1226,454910295165706260),(1227,15301517381),(1228,62128917282848),(1229,633898146676441616215547707565),(1230,9445818464106941382829),(1231,140204578291884),(1232,74356280566225577106915463),(1233,55531511914578),(1234,130300517498972),(1235,1148539963320828054),(1236,4563738649),(1237,1026920776303419446),(1238,563017029805252677),(1239,74355948497810652302508182),(1240,8191210153272293859463),(1241,508963388110798895),(1242,454892702577008665),(1243,105011884277870),(1244,7584096264),(1245,62128916865049),(1246,382836208453320729),(1247,1031425482020004013),(1248,563000534983155732),(1249,7584096324),(1250,495452588020785190),(1251,563009333559468052),(1252,4612194984565687418948),(1253,88512363921416),(1254,12685058222),(1255,68725651431484),(1256,563000536661000252),(1257,6778691664),(1258,1126021967331893458),(1259,140202498285778),(1260,8560320698774472466596),(1261,382843355278901268),(1262,101167217918125),(1263,382835108740366361),(1264,59380540940373),(1265,69825297104947),(1266,30238717452295),(1267,8560307171472714309669),(1268,1031448570488528965),(1269,105014568083478),(1270,30240126844950),(1271,83022322073625),(1272,118761551708253),(1273,609138438938101360918879723692),(1274,8560320698775009263749),(1275,454896551404675113),(1276,563017031214735452),(1277,1148555359906676919),(1278,309517654360668408464471081036),(1279,9076870067984168173734),(1280,120958896832659),(1281,7674638263316085088398),(1282,4612140932571314167849),(1283,72845455256526777146785932),(1284,1031445275444158597),(1285,999903581619470359),(1286,454892702174330905),(1287,1148557009174143191),(1288,1148553160883421371),(1289,127005875298344),(1290,127004800630824),(1291,594278926303732231058777817224),(1292,936832844864536709),(1293,1787976884513071108),(1294,120960977436832),(1295,855771900198150286),(1296,1122384),(1297,999917329071923353),(1298,563017031214342189),(1299,113260906021007),(1300,1148519072331514009),(1301,68010194893611054185111712),(1302,1044961022799282285),(1303,118761685950660),(1304,463901001746030614),(1305,9445746396616225120416),(1306,26391030841369),(1307,572019281593229374),(1308,60480052453398),(1309,7583440904),(1310,6494042131851214160008),(1311,950363987329343654),(1312,572024230469492830),(1313,990895283725664401),(1314,77077544414117043620905126),(1315,8523409190731657134287),(1316,9076811514592278274246),(1317,972895730301067411),(1318,9408884439714182652111),(1319,463918594066161671),(1320,125350030491668),(1321,62128917159968),(1323,101167216959525),(1325,68726725238871),(1326,38387490413869084560539692),(1327,6912892966),(1329,77380144799411771631329440),(1330,9445746394417134698656),(1331,77380144799408473029337248),(1332,563017031214735420),(1333,563012082606833700),(1334,118761551593565),(1335,62126970511368),(1336,72543998542330374631268369),(1337,1148557008301646014),(1338,9335133494965008302268),(1339,6913040422),(1340,1148555359436914863),(1341,121504558719036),(1342,9335178527112722571438),(1343,9076811516241478590614),(1344,1085487370991141009),(1345,990895283792871584),(1346,56631157776422),(1347,8855473099851636269140),(1348,70126147164344535259332741),(1349,122604070346814),(1350,572025879736934494),(1351,8560320698771720708229),(1352,77380661366797577248817318),(1353,124806919266468),(1354,1148550411634647175),(1355,62129655119889),(1356,8191210148874247389329),(1357,77380661294669607016587286),(1358,9076874545743393079471),(1359,999919526551486614),(1360,9076626847213997645974),(1361,8523251547150365376687),(1363,9408852906269715611798),(1364,562979093835259945),(1365,572019282331623472),(1366,6778789965),(1368,8191183131675536392342),(1369,9408668240540769550486),(1370,72846082459336082153635976),(1371,990895283188793477),(1372,238718270792957957),(1373,6509895697),(1374,62128916865031),(1375,15053106167432971141196),(1376,70126147164342885991891080),(1377,131951059410985),(1378,77380661402831873436532908),(1379,118211795779737),(1380,9445881516150925017260),(1381,1130533264211607716),(1382,633901773564567414845756317716),(1383,77380661434359820077244597),(1384,3320765255822310834192),(1385,32989040254996),(1386,69825297080375),(1387,1107986125795041430),(1388,1144039658134085701),(1389,100617462030469),(1390,77380144799411771899838671),(1391,9408924968811891458255),(1392,117112149426308),(1393,990910679572594820),(1394,9224480046622621474994),(1395,508929300297359377),(1396,454896551270432809),(1397,6308945971),(1398,4612194980714644938793),(1399,4132331908230315040784),(1400,27808430148951556166459412),(1401,563009333827960868),(1402,3136320334185749331972),(1403,62128917086216),(1404,508960089911697440),(1405,56826302738913760392159300),(1406,31131979875570177766735876),(1407,118209782169747),(1408,71335183677961893228970025),(1409,117661972742198),(1410,1459221260487229516),(1411,1787959290313760772),(1412,22542136057876),(1413,4685981958111746252841),(1414,6509764625),(1415,1139540462862303411),(1416,7969714099905612619909),(1417,4612240023311276949550),(1418,141295700902000),(1419,1148557009375387829),(1420,3173083187703512612868),(1421,140199880671404),(1422,572024229395554336),(1423,1787984033285275724),(1424,3394583758416468148230),(1425,14429888659),(1426,37782953708079925550268453),(1427,37480722248671019093557292),(1428,15089819488501457166344),(1429,68726255132717),(1430,47832917008403),(1431,34088551653395),(1432,1040432131384615062),(1433,53332421550148),(1434,572010485097603104),(1435,1153061709319692478),(1436,1753173),(1437,2072790),(1438,8855468572061812989969),(1439,25692551701197325070286852),(1440,4575220423377497473100),(1441,1318928),(1442,1139548160517644476),(1443,56631425949737),(1444,56631627276329),(1445,26391030824985),(1446,9445881522749269713084),(1447,4169419068205819101221),(1448,69827176046639),(1449,69822679752751),(1450,33853944789827131569438764),(1451,30226724586605828014473292),(1452,130299712094288),(1453,563012082607079492),(1454,887268506998317097),(1455,67708037221178442230464662),(1456,4501284810151336271898),(1457,37480722248663321169739820),(1458,33853944789827131569438781),(1459,22542136057878),(1460,972895730905170070),(1461,572019282331623504),(1462,563003285440167968),(1463,572025879736918076),(1465,274751466596843564),(1466,4612172457768168833068),(1467,66498853138067003025858581),(1468,4612194980717128228900),(1469,567488191557648428),(1470,567488191758975020),(1471,62129789739056),(1472,563012082338537504),(1473,15302434957),(1474,8412706206641659805856),(1475,68725651243067),(1476,30224768984008543076139012),(1477,9408965508355497582782),(1478,69825296998447),(1479,5111739217637233197269572685856901),(1480,139103254085719),(1481,563009333827764284),(1482,6510206984),(1483,125350030155801),(1484,37480832969667857997201452),(1485,9408974517205159870566),(1487,4612140933121606918180),(1488,454917444675936324),(1489,90712461066248),(1490,55531041792025),(1491,2140043014223769698320),(1492,4132331908230449299472),(1493,486444287844851717),(1494,314470621930798349222781698064),(1495,53330877554705),(1496,3099287203109908037636),(1497,9408979020804720935127),(1498,1139543212379906212),(1499,77380661420846272550281435),(1500,572024229395554366),(1501,14967038078),(1502,56629010030633),(1503,6241869911),(1504,9408979020803647135934),(1505,1139542110049312935),(1506,382828510462550021),(1507,118209782145156),(1508,59380540940324),(1509,30239858483222),(1510,5369045017),(1511,56631426277455),(1512,247725470584791078),(1513,463901000940683289),(1514,69826370846779),(1515,68726255427661),(1516,454893802491289620),(1517,2662705),(1518,1837521980522930254),(1519,1085469776657350801),(1520,801736402190434356),(1521,56631425687559),(1522,1153039710563565622),(1523,76473450268042321884119180),(1524,1135029716073300092),(1525,105007051849766),(1526,1139537714687090857),(1527,77077913376038260135559344),(1528,59380540940356),(1529,1139515171947372722),(1530,37480832969669508069965868),(1531,68725651497020),(1532,55531578957860),(1533,761933),(1534,8892375605650314944687),(1535,4021822604766240997454),(1537,9408947493957323702462),(1538,10847144917140509089798),(1539,9076798001594171441302),(1541,1139540462862303419),(1542,65289853135170859092639781),(1544,7674638256168252850309),(1545,1026939476592181380),(1546,463926291520200745),(1547,495452589698260999),(1548,1787975784867209222),(1549,1613832),(1550,981903480318476494),(1551,633902378211985201893505482950),(1552,9445881518900375175340),(1553,1824027674583752780),(1554,1783495277937418316),(1555,122610177990860),(1556,14967038156),(1557,1148536114828992690),(1558,563012082606932016),(1559,77078245480472634096861318),(1560,60480052191239),(1561,60480052510807),(1562,138001058799780),(1563,70126220933327874010955926),(1564,6789217039383924580437),(1565,4612194980717128228932),(1566,137997098778716),(1567,68726725247067),(1568,633902378211994207992644591822),(1569,8523395679932774531204),(1570,50583239294995),(1571,990904630581133457),(1572,1148557009375371469),(1573,8892253977669620867212),(1574,5704318981),(1575,101167217918126),(1576,6493974569610130817159),(1577,6510207044),(1578,47830903496711),(1579,68726255534157),(1580,8191286723264065568918),(1581,463924644199129120),(1582,4132561611055247695909),(1583,463924641380319239),(1584,2089231806845254059076751080964100),(1585,9194709009),(1586,936845489315389576),(1587,92918531629193),(1588,126457864577158),(1589,2068941968090061800866585428148228),(1590,631423777459952433327488295118),(1591,88255311515560969450618884),(1592,454914145603756037),(1593,5172623582532897679568312717508646),(1594,123709890928846),(1595,74357830281905344559308966),(1596,563012083211083824),(1597,69825901371471),(1598,69826370822199),(1599,14965989458),(1600,454910295165706265),(1601,9445872513900143747292),(1602,563012082606972988),(1603,68727060734029),(1604,6778691592),(1605,8892375604549394137252),(1606,463918594066292761),(1607,130298906689604),(1608,8191327264458147291289),(1609,62128917299232),(1610,100615448576132),(1611,609136020532996765652402487430),(1612,62129319985231),(1613,495452590638030895),(1614,972878685320454279),(1615,1842018978516606982),(1616,7674638263316085088392),(1617,120960977641668),(1618,100615448477828),(1619,55617339782629798798172247),(1620,68726725288027),(1621,8892375604550803300525),(1622,62128917299292),(1623,1085497268072390820),(1624,6789122479188201316485),(1625,9076770979996407218326),(1626,12282159236),(1627,9076838540037728886919),(1628,572019281391935567),(1629,37480832969667857997201445),(1630,1842020078028251140),(1631,28413077566733106960080900),(1632,1139543212245655733),(1633,161084493905996),(1634,9408947486809692741782),(1635,15101255893),(1636,62126970576913),(1637,77379554490087315038904480),(1638,7583506449),(1639,8523368657785120546951),(1640,55531511914516),(1641,47834259185689),(1642,887312493034512518),(1643,77379554490088964776173728),(1644,549493036112338997),(1645,572024230469156911),(1646,7315497028),(1647,1148536114761842854),(1648,1013430876733325465),(1649,8302034753247350751377),(1650,8301967182757513920662),(1651,51132458631176),(1652,9445881521099398504670),(1653,441397847553171511),(1654,9445881514501254799550),(1655,9445881516150522241214),(1656,9445881440274957656089),(1657,972865490711134276),(1658,8523368657784918950023),(1659,34155290724449109202223108),(1660,1153061708514320574),(1661,563012082606972948),(1662,9076770979996205965462),(1663,4462657501557339068715429190082564),(1664,118761551708365),(1665,1031448024223228109),(1666,9076798002144061571207),(1667,999917878962151559),(1668,9076838537839242788999),(1669,9335137996365948010660),(1670,4612194980716322783285),(1671,53327991848977),(1672,139102651064473),(1673,1153060607593439420),(1674,118757524570247),(1675,1130525566757953671),(1676,572025879736934462),(1677,968373436022988947),(1678,77380661308244735987212496),(1679,120960776315027),(1680,77380144857966262831538351),(1681,138554573168781),(1682,490925348289396781),(1683,8302025743848535875744),(1684,123709555384530),(1685,563012082606972981),(1686,1135039063399170237),(1687,9076798003793396162695),(1688,8892253978219376681096),(1689,123709488038041),(1690,2597141),(1691,1062977070777794597),(1692,14160740439),(1693,128108541542441),(1694,972895727750684808),(1695,609136020754362200886062203014),(1696,77380144799411771899764896),(1697,9076798003793396162710),(1698,1108005919353659542),(1699,76171182140351087295570042),(1700,999917327058567313),(1701,1148533915738488982),(1702,1148557008704381135),(1703,7932955736241568268438),(1704,1148557009375502556),(1705,13503584177088541343783),(1706,14965989398),(1707,9408947481311798935702),(1708,9408915964910768808070),(1709,7969880750134456926341),(1710,101167352160420),(1711,1824004580007124998),(1712,572025879736918108),(1713,76473450434700800018735264),(1714,74357276793990548076806291),(1715,1148550408278778001),(1716,1144046262788145329),(1717,463926290647785513),(1718,8523251547150365376678),(1719,8191178623127905370262),(1720,9408911461862038323398),(1721,14905541203348301398060),(1722,1837528577726980174),(1723,9408924972660920205478),(1724,38386715538020300621275180),(1725,382835108136296470),(1726,141303419248764),(1727,1040457421293019305),(1728,508960090515759129),(1729,1139540462862188716),(1730,1842018980395655174),(1731,563003285440069692),(1732,959366236768223379),(1733,139100570427556),(1734,8302025743299115630788),(1735,2576175538527269983786079416197164),(1736,9445881522749001416924),(1737,2535603286540910613948541442342918),(1738,846771848440135825),(1739,563017029805056045),(1740,1153060608197492910),(1741,76774980719650129333895310),(1742,8302034750497363517593),(1743,8449626711987856973988),(1745,508960090381574231),(1746,563000534513369133),(1747,131957436235919),(1748,47834259185671),(1749,72846562344937562689806512),(1751,123709353918617),(1752,563012082607030308),(1753,828762948495523990),(1754,74357239927539943622721671),(1756,116010826244260),(1758,1148557009375518910),(1759,1139548160517701693),(1760,7315521613),(1761,121502545199184),(1762,27204004159657838140555282),(1763,101167217885348),(1764,631423777755100336306609701014),(1765,9261373532570816012438),(1766,572025879535558743),(1767,88255274414892394825711620),(1769,9408924972110761935017),(1770,29319956398883712532529156),(1771,8255102998),(1772,4990044760015396988735327860834459),(1773,1769943792292634630),(1774,138003474981060),(1775,990910679572848773),(1777,53332153065494),(1778,307042983687550624507871477797),(1779,72846304058987637320040653),(1780,27203967239144241109311494),(1781,8191286718314249896081),(1782,4612122914324513988628),(1783,116561924366501),(1784,139103322169557),(1785,76776087812551869449257115),(1786,508960090381033489),(1787,574474002033400409435856822470),(1788,14429642806),(1789,77380587588826833874288800),(1790,1076479072627450006),(1791,454892702778163205),(1792,463893304023654407),(1793,21442624430087),(1794,14832804046),(1795,1153060606586691772),(1796,495452590436704303),(1797,121510263562405),(1798,38083487882362272186679300),(1799,5838675987),(1800,38085295852459622134136876),(1801,33539064520742),(1802,56628540219439),(1803,77380144799408472895103136),(1804,990909022318813264),(1805,8560329707622524969126),(1807,37783101318059662709833774),(1808,54432000286740),(1809,2535452245765937192140834678652932),(1810,8560113501852780404871),(1811,4649011904371877331020),(1812,62129185644621),(1813,1148538315932745878),(1814,999903581149773966),(1815,30239120080915),(1816,47832447107091),(1817,563017029335531597),(1818,37780961243518592415375382),(1819,1918569481602930360324),(1820,131407545245776),(1821,279805279438555332391464910852),(1822,7969961814928219381907),(1824,139104261497021),(1825,563003286044188752),(1826,1712196),(1827,1139548160517742780),(1828,9408852905719624155286),(1829,9445818456959444689056),(1830,53332421533776),(1831,62127776063527),(1832,1139534415213011140),(1833,307043285955912527111399260236),(1834,8302034716959037333646),(1835,38386900045993434027507756),(1836,4648854256392002174998),(1837,11953940565911451246596),(1838,124809335447748),(1839,53332622811168),(1840,309514329703929954547395837996),(1841,9076811514592278274198),(1842,30829305680793252013326340),(1843,5172633493308612027649046307143830),(1844,17531416839961858464342022),(1845,16980353230),(1846,495452587550908438),(1847,999917878961954963),(1848,454892702778335252),(1849,8449613206687674122437),(1850,1153060608667254963),(1851,120411020501202),(1852,9076622342514455814294),(1853,3542193746401240399948),(1854,247606143699950350403966746630),(1855,572024230469533775),(1856,69824827506767),(1857,1040457422433755271),(1858,1918569482702643314692),(1859,1783478785128718412),(1860,29140346839060),(1861,1031424932129742981),(1862,9408965508355497320620),(1863,37782363340203724858834988),(1864,391847256133115929),(1865,1071983720276615337),(1866,563003285440184340),(1867,572025878663061566),(1868,117661570228361),(1869,1148550411634647206),(1870,454892702644117512),(1871,9076870068535266394247),(1872,391843406902665236),(1873,123709488275664),(1874,74356870835014338048475289),(1875,4095641109555126394930),(1876,463904850171043881),(1877,463901001410486280),(1878,382835107062530056),(1879,3726688205987186515988),(1880,508929300431577105),(1881,9445881521099197178046),(1882,4990047236498757679472956892962879),(1883,1013428677709856921),(1884,391843406701338646),(1885,14429642884),(1886,14647264289761727758386),(1887,567488191758958631),(1888,1040453574210543748),(1889,227806659780211167906844811270),(1890,132506252427473),(1891,9445746397715535364256),(1892,47832917008409),(1893,67103352950426848959185046),(1894,15436669071),(1895,3394583752918373408805),(1896,56631426146372),(1897,572019281996062765),(1898,16624611785777595736539140),(1899,10773132750418941878293),(1900,55531914371117),(1901,31131795439656287464644612),(1902,463926292661051433),(1903,463922444504588329),(1904,161082346160172),(1905,68726725238869),(1906,609133602681357525397862727783),(1907,4685756755037546512428),(1908,2576175537620538721078412552167479),(1909,34156250045217882449068076),(1910,62129789829217),(1911,4612194981816908029993),(1912,69827377856572),(1913,508966136889843753),(1914,2576175538225075449395465706487852),(1915,2555799030065094259274660068925462),(1916,572019281593335895),(1917,382843355748802585),(1918,103366643679372),(1919,972894631594926276),(1920,55531042127892),(1921,2089231806845364757556692634509333),(1922,572010484828921881),(1923,563003286044237904),(1924,247715573369307155),(1925,68723436593188),(1926,572024229798355023),(1927,3099363781346339233798),(1928,454910295635566617),(1929,8302025743299115614368),(1930,309515537338333352333466976260),(1931,9261094287949012394078),(1932,68725584339012),(1933,68726255476821),(1934,8523571287),(1935,999917328870719671),(1936,14295687315),(1937,382819713698390024),(1938,454917444138770437),(1939,56631627161607),(1940,53331481591816),(1941,454917444944371744),(1942,14646962510098753290244),(1943,222657547345936),(1944,562996686625349657),(1945,8301967182756507205777),(1946,563017030879060045),(1947,572019280452378672),(1948,43985028849689),(1949,283753167957860360),(1950,218254735982601),(1951,4686026980362446815276),(1952,68726725271643),(1953,68726724976693),(1954,1153060608667254845),(1955,9076653868811761819798),(1956,27203708975711765798461486),(1958,563012082741321813),(1959,508967236401504301),(1960,62129789599789),(1961,9408924972111030304974),(1962,1040432131183337622),(1963,436895898468458528),(1964,118478493705750165850341382),(1965,9335178533711067709628),(1966,30829748429675369062522886),(1967,309519165997571786765207502926),(1968,563017031214809165),(1969,6375989316),(1970,13221224527),(1971,1013431976379195575),(1972,1148557009375387855),(1973,88255274563533723457126437),(1974,62125561405457),(1975,138552828133500),(1976,123709555384516),(1977,995365344221339735),(1978,69825297309758),(1979,67627347927078),(1980,572019281996005414),(1981,558479892791279660),(1982,120410818740364),(1983,5369045009),(1984,1004359347591372841),(1985,68725986926624),(1986,508950742586228783),(1987,53332622934095),(1988,56630687752199),(1989,56631426015279),(1990,1613961),(1991,50583239294981),(1992,508950742452011053),(1993,69825498677327),(1994,391835709247488007),(1995,62128782958640),(1996,968375087236694163),(1997,38085775490320789081276492),(1998,37936372719621),(1999,14499388562457818710020),(2000,8523395679932775022742),(2001,1842020081853472772),(2002,76775681952659250477670574),(2003,4612176961917619044372),(2004,255033179546521786635035754500),(2005,463924643528065103),(2006,815242802086527030),(2007,508967237542346769),(2008,391858250309730311),(2009,486444289657118765),(2010,314474552378742799696000426038),(2011,1148550411634614455),(2012,1031445275377049733),(2013,30225285519868054475153412),(2014,68725584339004),(2015,60480052191273),(2016,9408979023553701331164),(2017,3320765255821773914121),(2018,1297059234885861385),(2019,68726724984891),(2020,558479892791304238),(2021,9482765964655509372982),(2022,1144046262788145343),(2023,37480722248671019093499948),(2024,851279296895164548),(2025,37480242588286357860892692),(2026,1819484489450373164),(2027,72846340961463739788607638),(2028,14228693133),(2029,68173345226776),(2030,558479892791279653),(2032,74357756274223527499186326),(2033,26391030702085),(2034,1148557009979449525),(2036,1139536064882180192),(2037,558480992504234021),(2038,490917101146767368),(2039,77380586962747861326274601),(2040,7305658333200229924999),(2041,69825297096763),(2042,1148550411634647238),(2043,3763586205431351590988),(2044,9408695262138332397718),(2045,1783487578738401321),(2046,1783494178157273166),(2047,9408663734191759081622),(2048,16980353120),(2049,6509699080),(2053,1085497268072390852),(2054,382836208453361669),(2055,53330877685777),(2056,563000536124137532),(2057,68726725247027),(2059,141304223744096),(2062,279805278626961644643747430406),(2064,689131017068421252),(2066,8818399452329718177942),(2067,47834259185683),(2068,43985028685829),(2069,4563738631),(2071,77077581330138582339649705),(2072,9445881505696973250601),(2073,628947897750361596845895303334),(2074,15089684372816524361732),(2077,139103322218702),(2078,74357719601440902302277839),(2079,1085498917339742412),(2084,9224371956933029675195),(2085,9445818463007429484711),(2086,139104060399804),(2088,8191178622027588354190),(2090,26391030841351),(2092,7969822202790015082632),(2093,1153060609606852813),(2099,9408884439714383716527),(2101,34155475169364698986594310),(2102,17593863929873),(2103,1130507972356915350),(2104,508967235126427693),(2105,8191178622027588354193),(2106,77379554490089513927573649),(2108,116562259910788),(2111,77077581330114942369890473),(2114,29139474219027),(2116,139103053717710),(2119,9335083949870810767524),(2120,62127776047141),(2121,62129789829197),(2123,1736791),(2125,70126220757660545743331415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c52267cd2d0b3d 0x2c2d982cf0d12 0xedc167868901aa 0x272c2b840c18182) (w 0x3a06ac421077a 0x30442c47159f32 0xbc41b584ce8183 0x21640608b38899f)) (q (w 0x5442958e548183 0x204659c88588feb 0xe04190804b1949 0x208616781d903aa) (w 0x45400783ab099d 0xc8402583b907a2 0xb3c2be83870632 0x170c2d986890182))) (q (q (w 0xbe2267c9cd0016 0x2c2d982cf1042 0x167a267c4cf0d12 0xfdc1eb48219042) (w 0x132e7dc84c30996 0x37641d284c91041 0x3c08c8d891a9e 0xec4231867f0996)) (q (w 0x16cc06084cf076e 0x2c167857d0d12 0x141c2a186a68183 0x135423183a50916) (w 0x359425284d5184e 0x19fc06081191b12 0x1a242be82cf08c6 0x1afc1fb8d2c8993)))) (q (q (q (w 0x3ee40ec84c305f2 0x10643708fcc87ef 0x84425285c11a9e 0x3a265c6890242) (w 0x19fc26583f70992 0xb3c2be868908c6 0xfde060800b0b86 0x13260ea836905f1)) (q (w 0x93c4f9820d1fc1 0x132e06082cf0d12 0x1a241678d6506a6 0x2a744f944cf8afa) (w 0x133a35fc349049e 0x1a8c52244cf822a 0xd4e16783528dc3 0x1a9c1e98b8f1929))) (q (q (w 0xb3c33f84cf0996 0x32521e9c6890afa 0xbe4190882183b2 0x1b841e98349069a) (w 0xb3c33f84cf0182 0xbe21a6c6890afa 0x27cc1a48345868a 0xd4c1a685b10422)) (q (w 0x19fc26780c10016 0xc94344857d059e 0xf5c283848a869b 0x27cc127862b061e) (w 0xd3434e869f0992 0x15f4167867f0182 0x1afc17a434d8d12 0x1a2433f834d13ba))))) (q (q (q (q (w 0xd3606082cf0afa 0x12cc0b9819d1d8d 0x348c28483ed091a 0xf5a0b9c6fb1a5a) (w 0xbc42cf8173211e 0xbe20b9c465061e 0x18ac19281731042 0x132c1278629153a)) (q (w 0xb3c2be868913e6 0xfdc060800b0b86 0xd020b9c34d099e 0x7546cf43418d12) (w 0x18c41c18340869b 0xb3c34482110b82 0xf44060800b0b86 0xe941a68173049a))) (q (q (w 0xd8417c424d8afa 0x5cc126800f03b2 0xe941a684cf059e 0x2b941eb424d8afa) (w 0x23fc43386270dc6 0xdc43018b3b10ca 0x8442e0824d059e 0xfdc060857d0d12)) (q (w 0x5ca1a9c2cf0682 0x2e3c17c85f706c6 0x3c74581d90986 0xb3c2be824d06a6) (w 0x170c4314173899e 0x3924353424d8016 0x19fc25a835109aa 0xd462358a4b15fe)))) (q (q (q (w 0xd4e1b083670995 0x1a2408c8ad706a1 0x5cc06082cf0afa 0x6408f885a86a3) (w 0x40721b1c17310b2 0x3c26580330666 0xbf40d681d903aa 0xb3c1a882f90b46)) (q (w 0x5cc42c801910b6 0x1714415835300d6 0x93612683630016 0xd8c1268ad71029) (w 0x1a2456b424d8d12 0x381c1a6433386c6 0x14b426583d706d2 0x129425a869f0aba))) (q (q (w 0x191c2358a4b0cfe 0x5cc1b183331676 0x15f4167824d0182 0x3f3419043518d12) (w 0x15ac00782110b82 0x3041b18b3b0c8e 0xb3c126800b0b86 0xd4e1a886890afa)) (q (w 0xf4e36385650d95 0x25a41e985f70701 0xb3c2d8862b0642 0x127434484a50cea) (w 0xd8c59d83530a5a 0x2e00580c1049a 0xf4e3fe8ac30449 0x83410889690689)))))) (q (q (q (q (q (w 0x30400583458b82 0x1a242be82cf049a 0x37f41a2400b86a2 0x2cec1a9800b096a) (w 0x3040b983630666 0x1a242be82cf049a 0x1b94190400b86a2 0x15ac00782110b82)) (q (w 0xd8c59d86470a7e 0x15f4167824d0182 0xd1600583510d12 0xd1424e8fe50969) (w 0xccc59d800b0d36 0x3040b9824d06c6 0x19fc37183208017 0x5ce18785988183))) (q (q (w 0x72c0b4c169049d 0x1a242e2873b20ce 0x1d840e58e24849b 0x14dc71643338b8a) (w 0x5cc40843458716 0x3c1db83d70bf2 0x1a2483381690afa 0x5a6007804b0422)) (q (w 0xd462b1856112f5 0x167c7ec90790171 0x1c042fa908f033e 0x93c14d807f06a2) (w 0xc8437886e905aa 0x1a240ed838320de 0x10c1eb800b0afa 0x8440258333008e)))) (q (q (q (w 0x1fe0b485af001e 0x2e612583f114f9 0x167c7e8850d0d95 0xccc005857d0172) (w 0x41bc1eb807f0bf2 0x1fe007804b0422 0x1ba403f83450e01 0x12c023868920de)) (q (w 0x3c0b485af0422 0x2c198407f8716 0x3c025821111d2 0x19f477f407f80fe) (w 0x5a6187824c8173 0xb542cd81cb205d 0x1a2412680c107e6 0x11bc74985c50afa))) (q (q (w 0xedc025807f02d2 0x1fe00783d70422 0x249a060c3991305 0xcd422a416985aa) (w 0x402c7058bb4849b 0x42446143338bd2 0x76419482f4868b 0x199c6d4432985f6)) (q (w 0x218c6e9882a86a3 0x354c46d435390ba 0x1a0c662436394ee 0x1554730855687ef) (w 0x301418544559cbe 0x1164780446f8612 0x1d3c3ab87031abe 0x3642261c05900c2))))) (q (q (q (q (w 0x1202265c5050dea 0x398c22244cf9d86 0x263c1cb8cdc89ab 0x29743b78bfb0e1e) (w 0x3a9c07e43978c22 0x14741cb84910592 0x3e244538b2d02b2 0x124c22d839681fb)) (q (w 0x3f41b986d50c9a 0xf7c6e040fd9f12 0x23d21cbcbfb131e 0x141e45384918506) (w 0x3d9a2aec14f0311 0x69416d45618a62 0x16c60d18f328ac7 0x36d2315c68b1081))) (q (q (w 0x11ac250463188d2 0x191e29f88b28943 0x275234ec4ad11c5 0x151420e469f88ca) (w 0x1a9e1d88df6883b 0x41ca35fc6730dc1 0x1a6c2bf46e18336 0x1b8e1cc88ea8aff)) (q (w 0x1f32372c0d92109 0x85c59e473b80d6 0x1f362388cfe8ec3 0x19542dc828711b9) (w 0x1bdc3508bb68ffb 0x1a141c18ac49043 0x267c14385b89063 0x16e2143c6810ce6)))) (q (q (q (w 0x20d634086ed13d6 0x25b2420cff70cd1 0x22ce1ac8ef104b6 0x1efc70f84e9131d) (w 0x12e435b48c38efe 0x10ac7ab48dd8d22 0x1c4c64f8f0891c7 0x23ae594806100b2)) (q (w 0xdae282836b02d9 0xc22493cbd10441 0x34124bdc337066a 0x1ff24c1c6830a5e) (w 0x1a1c0ec81cf20f2 0x170c8058caf0afa 0x14c46658a648ffb 0x64012886e9327))) (q (q (w 0x275634588509397 0x237a4f5cb630c75 0x14b42b649f382f6 0x272c43d4a4b887e) (w 0x10041ff88f49397 0x29564be8b448803 0x296613d82830b59 0x29861e28e5b0785)) (q (w 0x14f454ec199153d 0x2abe2958cd6954b 0x22d2562c0e31e01 0x13cc26b4ae583d6) (w 0x14f437544d782a2 0x11c14d44f38d42 0x11e2e1820f057e 0x33823f0c0350fc1))))))) (q (q (q (q (q (q (w 0x23ca57fc46509de 0x67c1a248f38a32 0x2c865908480868b 0x2a9a4a9c2cf12a5) (w 0x2ca6255810708d6 0x2cf626f84e70f65 0xf3c6bc873701fd 0x1cde333845708b2)) (q (w 0x232e09788cb0269 0x9be13783f90c01 0xfe62f08ed91de1 0xf12300c5190a0d) (w 0x1fac3c08f3d03f2 0x29220fcc6170fd2 0x150c3734a498776 0x2e3e52d896296e3))) (q (q (w 0x11461ca8451078d 0x2f7a5cec3a70919 0x31543894bb78572 0x263c12686b697a3) (w 0x2245034bdf8d1e 0x30065ff8ef0940f 0x19d42298c7f0de1 0x93c4cf8986980b)) (q (w 0x5ce2fc8172930f 0x1bc2058c11f0161 0x1c02604c4a50b6a 0x3f641384c0f8d36) (w 0x315645283ce984f 0x31fe13a82790b59 0x13942a983df0d65 0x1a5c1b98b60992b)))) (q (q (q (w 0x32962ee8ef296c3 0x1952662cbe31005 0x145470f4ccb8bd6 0x33761d883d699af) (w 0x263267fc061078d 0x13fc671498d81e6 0x1f840308c6a99c7 0x2f341e28bcb0cce)) (q (w 0x3dc7cb84971c1e 0xcac03c813e98d7 0x354e699810d1d82 0x2e9a620c3d51881) (w 0x95e31d864104ae 0x2e9e0868c592075 0x228e74581051145 0x298a493c1e3124d))) (q (q (w 0x14cc6a04a638a66 0x26b61f089ac98b3 0x3506294853307ad 0x29126b2c1290445) (w 0x1a5441f4d89876e 0x15f42e18caa9b3f 0x1a0435086ea9957 0xd461a888289b43)) (q (w 0x2b5a4a2c6f91289 0x1ec1954ad78cde 0x1bba6d6c13f0282 0x13dc50e4db58e36) (w 0x28764d6891689ef 0x32e64558cb91af1 0xc826dbc4331c85 0x3a0c00782d70232))))) (q (q (q (q (w 0x379c1eb4dbb8d12 0x33d60888cf49ba3 0x3b526e9c7730555 0xc9417b4dd98596) (w 0x14e46204de1859e 0x379e0718dec9883 0x30926f6c8450901 0x3e943294df7960e)) (q (w 0x22dc6b288f69c0f 0x28c41b980ef01e6 0x135a6b2c1eb12f2 0x385414244d78a56) (w 0xdd413e861103e2 0x382e1448b068a57 0x2e1a70ecb530509 0x6dc71a4b8786ae))) (q (q (w 0x25ec13d8fdc9c4b 0x2812716c30b0612 0x2d742464a0589b2 0x1bc25aec4d90d62) (w 0x9ec7d445cd8b9a 0x38d616188cd0616 0x60a66accd5145d 0x11f220dc1870836)) (q (w 0x3ab443a4e3f9d1e 0x38c3854e43904a 0x174c1c88d369cab 0x39867a189169a6f) (w 0x3bc4731c25b05d9 0x2e4443b4e8386b2 0x3a9e2728ef49d17 0x39f2761c741114d)))) (q (q (q (w 0x112a73ec2e901b2 0x5cc1eb4ed5881e 0x2a7a0b9c99f0d42 0xea41eb4a9f8a7a) (w 0xb6c500800e9de7 0x37c06c8bd09403 0x6544d5847e97a3 0x65642789ab1302)) (q (w 0x26060db8b5d15e5 0x15b21f7c3ef1da9 0x2d76298811f09aa 0x320642f8c8110b1) (w 0x232a495ca051255 0x108c1e788cb97a2 0x15542ab8e5f09ba 0x8e0118838940b))) (q (q (w 0x20524b7c5d512dd 0x380c0274bd19902 0x18741d882be9903 0xa2e14581629dab) (w 0x408277ac2d305f1 0x9a2588c13f1622 0x17544e442698a26 0xf5c7028b9c9393)) (q (w 0x5b40b7816a973b 0x3a20b7c5090122 0x150c7604eff800a 0x39865128e609e13) (w 0xc24183803b0e65 0x44400747338586 0xc246ec830c9e67 0x33b63138cec9e97)))))) (q (q (q (q (q (w 0x15ba799cf331885 0x20e22b7c1a70a06 0xd647114cd599aa 0x310a7abc2e71c47) (w 0x27fa621cf33020e 0x4345b449ff8082 0x2bee57d883896d3 0x25ba73bc4651ced)) (q (w 0x30362ea8b93181a 0x155a799c20f1489 0xe340c44b419682 0x27346ca4189813e) (w 0x36560a681891636 0x6240b180891635 0xd9c1b08f3282c7 0x377c6dc4f33939a))) (q (q (w 0x2b9c4004f67890e 0x3e9634a88de95cf 0xe646428a5714d5 0x189c29f896094af) (w 0x387e3058e1e92c3 0x2045e28c9f1e59 0x3cb66128ad4978b 0x3d5e1618f570615)) (q (w 0x78c3b588cf1d41 0x233e16180f70616 0x1ad2051c77f0145 0x233a3bfc3591a4a) (w 0x21e2467c2c31552 0xf747754d258a62 0x15ca1eec63d0c86 0x13fc68f4fa9834e)))) (q (q (q (w 0x11a429d90489a3f 0x121618784849f9b 0x3f462ea85db1609 0x3f7e387875709a1) (w 0x1b9c32b868d1349 0x2f2e5e58f848caf 0x20e27c2c4a90281 0x15146f542f585ea)) (q (w 0x18406f81309bd7 0x23f647e88389fc3 0x154a7f2c5890901 0x35827f3c4010a36) (w 0x3abc4ef4ff79cf6 0x3abe07186650cc6 0x2e363068b8d0c81 0x280c05b804318d1))) (q (q (w 0x263a634cecd0112 0x138c1cb840d16ca 0x2d9628d85150d1e 0x152c3c087e9107d) (w 0x3df41eb50058846 0x38140428725074e 0x110c4a250078336 0x188c69086e8928b)) (q (w 0x30862a18c208dd3 0x31b2690ce0f1f85 0x20e2636c3d50a72 0x199c3bf42d385a6) (w 0x40561c584f2a013 0x40663068b510c81 0xd5c1628b6f1cf9 0x2aaa80dc68f144a))))) (q (q (q (q (w 0x10cc6524aab84b6 0x26b421683c6a03b 0xd9e1b38838a03f 0x20e20e9c1d31071) (w 0xbcc41c41c7838e 0xbde17b883885e7 0x20e2450c8a11071 0xbec41c42f985f2)) (q (w 0x7360e6883885f7 0x20e2191c3231071 0xb3c41c4325864a 0xbbe1778838859f) (w 0x20e2168c2d11071 0x73c41c436186c2 0x7560ea8838839f 0xcc20ecc1d91071))) (q (q (w 0xb74196433185ba 0xcae16e832a865b 0xdba0edc2dd03b5 0xbc441c436f85ba) (w 0xda61b4883885e3 0x20e24c2c9851071 0xb7406949cd939a 0x27764ee883881a7)) (q (w 0x20e24b4c9691071 0x2a8441c4ab39566 0x2a4e54988389543 0x20e2591cb231071) (w 0x2c5c41c4adb95b6 0xf9e1f38838962f 0x20e25e1cbc31071 0x26fc41c4c4f989e)))) (q (q (q (w 0x346e68d8838937f 0x20e26aecd5d1071 0x330441c4d679ace 0x248e49188389983) (w 0x20e273cce791071 0x3d1c41c4c399872 0x3eb67d688389e8f 0x1d8a21dc43b1071)) (q (w 0x32441c476385ba 0x1f3e3e788388193 0x20e2598cb311071 0x2c6c41c44eb89d6) (w 0x253616e894c9637 0x20e2482c9051071 0x362c41c4dc79b8e 0x2b3e56788389b17))) (q (q (w 0x20e248dc91b1071 0xb7400d41f783ee 0xd1e16e83468037 0x20e235ec6bd1071) (w 0xd3441c44b18962 0x15ae2b58838869b 0x20e2068c0d11071 0xca441c44c98992)) (q (w 0x2e00588388653 0x20e23fec7fd1071 0x254c41c436b86d6 0x30d661a883892a7) (w 0x20e26dccdb91071 0x378441c48a39146 0x354e16e8d529bc3 0x36b256bcad71071)))))))) (q (q (q (q (q (q (q (w 0x3bd441c4dad85ba 0x32ae65588389deb 0x20e20cac2dd0329 0x58c41c42dd9b2a) (w 0x3656799883882c7 0x20e2799cf671071 0x199c4ef483994ae 0x5e00b801508fe)) (q (w 0x31b252bc447017d 0x100c46f4f678956 0x408e34786d9114e 0x4c2816c4010789) (w 0x251c176502f960e 0x1094320494781ca 0x1d8631a8760a06f 0x22da81cc1af05d9))) (q (q (w 0x37c55c48b786e6 0xcd45a88f489573 0x3bc473f863d1e82 0x1a3c7b088f511fe) (w 0x1bc460786ec9e93 0x12415f4c0f8d02 0x189c49a86730cf2 0x1261d8853f149a)) (q (w 0xafe35182d10cfd 0x14fe4e68a431635 0xd86168836105f1 0x121625384630909) (w 0x3ada49aca930b39 0x1a0c6034a43895a 0x58c0c489cc980f 0x6260ce8e4a82c7)))) (q (q (q (w 0x1b9a725cd7911fd 0x1b9e34186a10a72 0x49c3848e5f0f55 0x123c47c4e5f81be) (w 0x21fc2b088549d6f 0x23e2820c8731112 0x217442388590ac2 0x3adc4325043a082)) (q (w 0x40ea822d0431d6f 0x10dc2b888010b62 0x411e43186410842 0x2044298811f1add) (w 0x8bc7038950a093 0x1a2c6a7831b142a 0x8be2f88217108e 0x39d425284172075))) (q (q (w 0x41242f8822f0cfa 0x1a2c3679047045a 0x204408f85310316 0x36fc174422d908e) (w 0x3de2117c2c10cee 0x353c50a886113e6 0x12ac40a80e3045e 0x20042d8903b0ada)) (q (w 0x108421283df086e 0x218c31e86410ba6 0x14c400c822d1afa 0x1a2c7a3821710ba) (w 0x11c44328811023e 0x8b642e819d108e 0x24f42558ba716b9 0x1a440a88010342))))) (q (q (q (q (w 0x8b4415822500d6 0x2044345885d0a62 0x4114423847110ca 0xdd413b827b0506) (w 0x8a116c37104e6 0x31d424345b18016 0x18f623184a7148e 0x2342fc850307f5)) (q (w 0xfee23484d6811b 0x3c5c3cd808d07ae 0xcc46bd80ed13e6 0x10dc005880101c6) (w 0xe441c98421084a 0x32241e18bcd10be 0x1524247882b00d6 0x218c31e8859024a))) (q (q (w 0x35a45448dba811b 0x15f42e28e93080a 0x18dc4db4405840e 0x8bc6fc89d30642) (w 0x219432f84d90ba6 0x343452884810b16 0xbf434380e31d5e 0xbd2117c99710be)) (q (w 0x319c0e6823704c2 0x2cc41918119178e 0x200411782cf03ee 0x81c20289971992) (w 0x18f442c86cf011a 0x26a4415408d90c6 0x2164005899715b6 0xc4c00741f78c7a)))) (q (q (q (w 0x12942e8867908d6 0x2c0fb8bc71662 0x2341d885310d0e 0x18341538f3e83ef) (w 0xdc436e8a350db6 0x250418d89f303c2 0x35fc1f0882b0662 0x114c528847d08fe)) (q (w 0x1a1c24784a50cfa 0x8ba103c0e3024a 0x35ec4158a15043e 0xec40fb820701da) (w 0x15242d1808d07fa 0xbf4298863d10b2 0x2e5c42c408d90c6 0xd944f341f78c7a))) (q (q (w 0x219c61582c113be 0xcc431e8859011a 0x15f410b81250016 0xa4c724420783ee) (w 0xcc408f808d10ce 0x85c09281f70016 0x87c2d988e8843f 0xcc408f808d10ce)) (q (w 0x85c09281f70016 0x2a3c56041f7840e 0xb5c83f800f0396 0x10947e142078afa) (w 0xefc26f8459043f 0x8be240847f0786 0xe4406a8b590b41 0x21946438503045e)))))) (q (q (q (q (q (w 0x3ffc36f8bed0396 0x3a4c30182070642 0x87a103cb3101c6 0x322422c84571c52) (w 0x81c42f8a5113a6 0x1a1c0248c37076e 0x216459880e30a62 0x16bc50740498c7a)) (q (w 0x33ec2298865094a 0x1242e2885f14a2 0x20ac50a8b3101c6 0x234433811f03ee) (w 0x18f442c868705fa 0x33da024c8630a62 0x294438b89d31c52 0x200c03e408d90be))) (q (q (w 0x1164212842d15ea 0x3f7c275407d88ae 0x1f41df83910736 0x11ba03ec58108b2) (w 0x1d3c3ad870301de 0xe6c27582c309a2 0x20ac03e847f0722 0x1f62c0898d0b46)) (q (w 0x7de3848747032d 0xf0c21b80ef0736 0x1ac5e681350262 0x1f64c6808d00fa) (w 0x20b44018bf710c9 0x2f34194842506aa 0x11e4275882b065e 0x4941db8391132e)))) (q (q (q (w 0x23606d80e310c6 0x21941eb808b06d5 0x133c1e78ffd096e 0x2004212842d0352) (w 0x1c240468cc9077e 0x38407183b1193e 0x218c2a4807d01b6 0x23631e8859108e)) (q (w 0x9dc19e82a71dc1 0xc3418582251b9e 0xe44275882b03d2 0x16464483c310be) (w 0x38c070808d01e6 0x211c31e885900fa 0x354a03ec54910c6 0x2b5a046c4ab0a62))) (q (q (w 0xbda103cc910226 0x317c483421f8ce2 0x8be33384590616 0x1b8a130c1af1fd9) (w 0x1292149c399173e 0xf8c39b433d821a 0x178a1f0c47d0902 0x308c22a440587ca)) (q (w 0x16ce80c8cd689d7 0xbd2233c4671825 0xa0c4bc46df905a 0xa84320895184fe) (w 0x24c61698930936f 0x3c2c7a181b70809 0x2bd45624405848a 0x26ce15089b293cf))))) (q (q (q (q (w 0xf5a4ebc9d707ad 0x12c4d04a8988ca 0x17b40ea85a09343 0x2b063368c02951f) (w 0x3ed241ec83d0b41 0x181c6194ac5992a 0x330c0e14adb8a2e 0x2d7637b8cee9663)) (q (w 0xbe25cbc3551819 0xbe20e9c36703a6 0x2140ae4b9f83aa 0x124449f4ba79ace) (w 0x1f8c5aa870d1846 0x1ac42f18f930fb6 0x2fb64a886d88923 0x1a2c19281131309))) (q (q (w 0x319e2848c469807 0x124263ac5d316d5 0x263c64a833504ba 0x1a3c453840d09c6) (w 0x245c7478bf68923 0xfee35083fa97ef 0x335e77885dd17ed 0x3d542a186ff1ce9)) (q (w 0x29d41b6897d0dc2 0x33de212863a99df 0x3952648c4ab1921 0x4f26a9c0e31f4e) (w 0x1cca6b4c06f0222 0x393c7bb4d7f81c6 0xefa6ddc6052032 0x3b926dfc3930856)))) (q (q (q (w 0x9d47bb4e078d16 0x3d3c7cb427596a2 0x138429243ff87fe 0x3a4e2ac84db1ceb) (w 0x70c22b83931985 0x395423e84810042 0x7bc5b94cc381c6 0x7be079897b061a)) (q (w 0x3b864bc803b1199 0xa2e7ec83f10515 0x1f0a1f8cc191641 0x314c3d547c38866) (w 0x29cc72086cc9dcb 0x390628286f5141e 0x1b2a79fcf631f0d 0x323e346865d191e))) (q (q (w 0x1b8a7a3c25d1f65 0x314c5cc4ecf9d9e 0x40141df4f4f8b22 0x2e644f0858b0cba) (w 0x12025cccc5309c2 0x14044944f778d62 0x24a629a90748a03 0x6fc7678ba113cd)) (q (w 0x40f25d0c3991d5e 0x3b445d04f79881e 0x317c1cc8f11137a 0x32225d0c2c30af2) (w 0x41456b4f87806e 0x2b5e6f08ce11bbe 0x4e624d81390949 0x29c224dc37517d9))))))) (q (q (q (q (q (q (w 0x1ecc58f4a71842e 0x147c20347b38f56 0x353a203c4010c1e 0x82e090820b070e) (w 0x1ada58fc3971845 0x136432b4bed93e2 0x3bc07987028caf 0x3ab401b846e9bbf)) (q (w 0x1d3c3ad8ddf13da 0x22cc6b9403789a2 0x35642de446f86ea 0xa2c0b645bd8b72) (w 0x1d6e03e885c8517 0xd4e42e852f06a5 0x322e1eb8ef31915 0x35662b683911c89))) (q (q (w 0x20aa6b9c2c3006d 0x19ec17a42418482 0x73e0e7882a9c8b 0x1cda756c2d305ed) (w 0x2a1c5bf47379fce 0xbca7d3c87510e2 0x14942aa42f38cfa 0x328458d4fb391c6)) (q (w 0xbd2650c2b31ace 0x9c0074fb58cee 0x386264ecc9d028e 0x20aa70cc51f0802) (w 0x8f4415407380e6 0x109472d906a847b 0x77c38189b70f3a 0xb0c41481b5036e)))) (q (q (q (w 0x3f0e1ab845b08ba 0x23dc2c980630ea9 0x20a422e898b1f86 0x78475c498b8586) (w 0x3b2275cc0f70b72 0x186c75c8ac106e2 0xcd45ea4fc38d02 0x11d476787e69fbf)) (q (w 0x11d67f78399132a 0x2ace08983251565 0x2dc634d868316e1 0x336a767c4031265) (w 0x176c5b54fe7845a 0x148e00e85229fdb 0x22c39c4fef9dc2 0x177c4d68bf09fff))) (q (q (w 0x40f604c8182a00b 0x1402822c17b0a41 0x1a6c5a645018df2 0x212c0128b02969b) (w 0x2c845f18d7a9607 0x388412c8c991986 0x38c72a858519a2 0x3cf45f18130a08f)) (q (w 0x11641c987ab1642 0x11f4240817b1932 0x2b2c36550499c42 0x1ccc7708b20a09f) (w 0x347637b8d1c8e67 0x414e6c3835505f1 0x155a82bc50b0915 0x4346ab505d877a))))) (q (q (q (q (w 0x1a947e64d578d06 0x341e2a08d069f9b 0x32c280ac6852029 0x1a0c6204cb1834a) (w 0x316637b8c589883 0x31b24b0c68112c1 0x68c4944c6d8d06 0x11e30f80469253)) (q (w 0x3d9a451c3251145 0x1a0c6104f678d06 0x2b3e37a8ace9843 0x280264dc6111935) (w 0x9e413a4a018336 0x387e3068e1e84eb 0x30222dec6810b79 0x138c59e4c098d02))) (q (q (w 0x30163378c04967b 0x58a82fc1a51621 0x66c29f41638336 0x77e0da81de8a7f) (w 0xd7a00bc0e1002d 0x1aa46a3435f8af2 0x363e1e68d8e9a8f 0x20aa495c9811255)) (q (w 0xadc41542b5856a 0x7260e4882a856f 0x20aa0e3c1c71055 0x171441545c98b92) (w 0x171e2e3882a8b8b 0x20aa15dc2bb1055 0xabc41542b18562 0x8ce119882a855f)))) (q (q (q (w 0x20aa03dc07b1055 0x1dc415407980f2 0x1c6038882a80ef 0x20aa0e6c1cd1055) (w 0xc8c4154327864e 0x8d611a882a8647 0x20aa118c2311055 0x80441541ff83fe)) (q (w 0x80e101882a8403 0x20aa104c2091055 0x74441541cb8396 0x8ae115882a83a3) (w 0x20aa102c2051055 0x8dc41542398472 0x8fe11f882a846f 0x84a11dc23b1055))) (q (q (w 0x85c10a4213842e 0x77610b81dc842b 0xcba0edc21703b5 0x85c2e8432f842e) (w 0x173e10b85ce8ba3 0xcaa198c2170661 0x18d45384217842e 0xd641308ef08657)) (q (w 0x26060e7859c9057 0x1d6407180230381 0xa4c7a38c7119a2 0x2f5c6c384e3079e) (w 0x164a538c5811e32 0x254470440c7818e 0x145c5be8d929c13 0x2aa432e8e3112a2)))))) (q (q (q (q (q (w 0x7ac7df8edf1d52 0x38c61618f89168e 0xb1c00f8fb10b25 0x2ba43f382ed0cce) (w 0x84a7d8c125036e 0xc9417a428f851e 0xb946685061859e 0xe6427186e31b0e)) (q (w 0x27847bb8f10a0c7 0x3bea832c0e30732 0x38c6a985891eee 0x3c2c01d8f149aa7) (w 0x6dc50689b51d3a 0x2cac5774f1580d6 0x1fca577c2270446 0x256c1b1845b1f46))) (q (q (w 0x3c742c7896286c7 0xaec0d48ab48b1f 0x4c400a82ea92c7 0x171c11d4ab581be) (w 0x72c11d4f779426 0x1c52835c2b720d3 0x3a9238ac32700f2 0x3132752c68b064e)) (q (w 0x377c7165073802e 0xad403b80bea0eb 0x16d46ce5077810e 0x16d634481010de2) (w 0x74a52bc2bb14ad 0x18a460741d38cee 0xd9c4844d9d871a 0x5e60b888e502f2)))) (q (q (q (w 0x228461a862d1635 0x357c622870e9213 0x41ee2e48654a0f3 0x15642ab851b17b9) (w 0x152c80c8916a0fb 0x41fe34784e50a36 0x305423984770e15 0xac41274c15836e)) (q (w 0x3b3419e5081856e 0x150c733818b0cea 0xcf60cc810d0d06 0x8526c6c4631b19) (w 0x1e9453050838132 0x33de3038cf6a10b 0x1eac3d284251609 0x18402c8f3d0e26))) (q (q (w 0xae01581daa10f 0x1ec20edc66319a5 0x114c1d786690b02 0x121c3b583f5005a) (w 0xb61aa835702da 0x6e247801b1395 0x3b418b83711ee9 0x70a1d7ca130932)) (q (w 0xb1478582e9003a 0xfd63a8876706ae 0xa32495c5d51255 0x1a2c2318cb319fa) (w 0x272e31e8860851b 0xb1c76d803b009d 0x6dc73887f70262 0x35a027ca0d00d6))))) (q (q (q (q (w 0x15c11240d782a6 0x14241d2848c80af 0xa36089828c9ce3 0x180c3328beb1715) (w 0x2fae0f58fbf168e 0x27d264bcc971965 0x27d62e2857d03a2 0x3b6e24e8ecd0315)) (q (w 0x395a7bac3ab158d 0x73417d508b87ca 0x325e2318c96a11b 0x28ba659c0431965) (w 0xfc659508f8052 0x1c565098714807f 0x113c16981cf05ed 0x2e4444442d3922a))) (q (q (w 0xc740b4823e9723 0x7fc1274169862e 0x247c1c182d5062e 0xc5e15b824085ab) (w 0x2622659c1cf1ab9 0x31e61508c7904fe 0x3576010801f11ed 0x17543968f4316f5)) (q (w 0x2b4c1ab81dea12b 0x424c1e741df91ee 0x5f61ab817ca127 0x186665286190c75) (w 0x42662ed8bfb0d65 0x3d94713509d8d32 0x7845d1859c9ecb 0x2e8e74d857d0b86)))) (q (q (q (w 0x386a84fc3e50e31 0x314270dca130b8a 0x5a411e4c5180e2 0x8f67078f3c82d3) (w 0x163246dca5d11b5 0x1d92850c5e1037a 0xfac37447658a32 0x17bc5a686c512d2)) (q (w 0x188c37343eb8d36 0x1a0c1f5896907ae 0x39ac6a846c59ed2 0x301c5af46e99ed2) (w 0x3b4465d4b5f8776 0x32ee2bc89e11272 0x2dc25f2c2fd17c9 0xedc35f50a38c36))) (q (q (w 0xe6c5c4420f841e 0x93c0e382408d7f 0x40c2020c2010082 0x14243924b899f02) (w 0x80c63b4f81861e 0x7ac4e24c778b8e 0x342c32d8dee938b 0xd2433990810b32)) (q (w 0x17242f489131906 0x196e2968adc8693 0x258456ed03b1b21 0x3bea641c52f0d06) (w 0x244c56683550722 0x3d1c5fa4acd81c6 0x278424084571da2 0x265c52885791e22))))))))) (q (q (q (q (q (q (q (q (w 0x1aa40718acd10be 0x3d147884bf58c6a 0x2b340ca884f0ba6 0x2c3fe41959026) (w 0x2b7c4194acd8bd2 0x3c462558f671a3a 0x16827a2c43d1f51 0x34fa7b3c5c9039e)) (q (w 0x34fe341852f1306 0x3b442678f8714ed 0x265c42f857917ae 0xf14452836294ef) (w 0x15e439d8c570e2e 0x19462e186508e2f 0x186c5f7899d050d 0x93c0e589d897df))) (q (q (w 0x1bb435183d70c52 0x1a8e2be86eb1b42 0x17e40eb83a91595 0x1bb420a8d3e83af) (w 0x14bc23184a7099a 0x17e629790308753 0x15c2020c0410471 0x2922277c4ef0a52)) (q (w 0x299c1eb45298c62 0x420a318c993155e 0x129c3184993813e 0x116c55c8cbe8c63) (w 0xf5a4ecc4930cce 0x32ba524caaf0a6a 0x2da533c1cb0bda 0x190414e80bd07de)))) (q (q (q (w 0x1b2a1f7c6031b4e 0x3312557c4d912fa 0x1204622817b179e 0x10cc55785531c42) (w 0x2b2e80b885910c6 0x166a45cc5431171 0x3a662c5f70396 0x3ea60398da180f2)) (q (w 0x211c380869b1171 0xb5c7d448b98332 0x42c4768145202f 0x12bc5818199064e) (w 0x399a0a2c7011172 0x12be34285430716 0x19f420a89a116bd 0xe2c24f89fb093a))) (q (q (w 0x1a6c20ac6850a86 0x211c380811f096a 0x5163808b3b028a 0xc8c102812112a5) (w 0x150c1c580b08243 0x204442381450163 0x81623c83be828b 0x2aba45cc2551f21)) (q (w 0x33dc19e85d3071a 0x238c2ac84b90a4a 0x1a6c24786cf0c96 0x23b6431843310c2) (w 0x217c2fb8acb1201 0x35fc56989d306aa 0xdc4472838d119a 0x434476818f1cce))))) (q (q (q (q (w 0x218443184331776 0x123c367869b10b2 0xcf2480c1450d06 0x388464c495386e2) (w 0xcf41b88d7f0e66 0x2164430886309c6 0x514092890110ca 0x1f0c1e3433d891e)) (q (w 0x120423f801508ae 0x24060728d5d11ee 0xcf6408833d10b9 0x8dc11f81cf0b95) (w 0x172e0e38dc6846f 0x217a49bc9371b8d 0x71c17d4acb93c2 0x63c73388e506d2))) (q (q (w 0x1a0c48a869b11da 0xda608686cf1776 0x217c0c781cf126d 0x21942718c390ab2) (w 0x2eec08683690e02 0x216443188110866 0x217419e89150d9e 0x399c4f783ee867b)) (q (w 0x41d43a743698de2 0x138c48084d189a2 0x22c482389df1742 0x21644308863102a) (w 0x21740a282c3067a 0x27be63488e4926f 0x150c341849d1cce 0xb040e682f89743)))) (q (q (q (w 0x3b408e8309001e 0x31a424e4f919646 0xdc44728f91056a 0x33dc1cc85e69f23) (w 0x1f94629840307fe 0x15645b684b90a4a 0x218432588e311d6 0x420e43184330032)) (q (w 0xfbc852c0771d75 0x1a0c43186f11cce 0x1a6c4168f91214f 0x412409683c49f23) (w 0x3e4443284e31b6e 0x420c0c781911002 0x205440884331776 0x1b3c42c886110c6))) (q (q (w 0x24dc19e84b5028a 0x34c41eb414590ba 0x107454f83d6867b 0x23943228b8a926f) (w 0x3d9c54786731842 0x19162e485431302 0x3f646c383550515 0x12ec25e428b8722)) (q (w 0x1046d082408977 0x17246e383610562 0x1060e789151d5a 0x322c22380bb001d) (w 0x19147ec815d07ae 0x57615d85c9039e 0x217c5998dbf1975 0x18d435486e9132e)))))) (q (q (q (q (q (w 0x21644308811028a 0x9040e582d4897b 0x49442388f10226 0x1acc32e8c5e8483) (w 0x36943d58b5507e2 0x12dc46342d58586 0x34c405e82d5096f 0xaec03d8241034a)) (q (w 0x108421184351002 0x138c31a88e30ab2 0x906831885f0b92 0x17b40e5828b0b41) (w 0x188c6e4428b8b92 0x269c0c5824f1d9a 0x1b3c5dd810d11ca 0x9040c7828b0d06))) (q (q (w 0x20440a2906310be 0x216425e886510c2 0x30e4020885e8483 0x21640a28241122a) (w 0x1202120c4bd10ca 0x38c72a89c71a6e 0x2d0c0ae428b89c6 0xa2c58688011646)) (q (w 0x20546368a770b92 0x21942718241096a 0x21644308811097a 0xb2407f4145828a) (w 0x5160a2885c82bb 0x1bd447786471291 0x132c82d8d408483 0x902145c69b0dea)))) (q (q (q (w 0x12ac69e42418956 0x204459481a71f52 0x114c72442d5828a 0x15c225ec0ed08fe) (w 0x23bc5078505081e 0x2b2a207c52f0dea 0x1a0c720828b0ba6 0x3264598428b90c2)) (q (w 0xbb43308665144a 0x321c4a38fbd05d2 0x33dc3588e208997 0x31fc1ee45719932) (w 0x330c26f86b11d1e 0x5f426583590ae2 0x38c14588651e9a 0x20444308863102a))) (q (q (w 0x2192145c14505aa 0x2b3c7f442418482 0x240c36385d313c2 0x1a0c2a486f50d36) (w 0x24346d0814687bb 0x2ca448a84ab034e 0x22c04e83d68997 0x111404ec0bb017a)) (q (w 0x19d47668e488ae3 0x1a0c2978e670316 0x22404d824e8c8b 0x14a42b380bb017a) (w 0x1c42b883d51882 0x1dc0bb409b8d06 0x14bc08e800f02c6 0x47432240bb9646))))) (q (q (q (q (w 0x3bac81b8bf682c7 0x19120bbcc871f7a 0x41da1eac19d0176 0x5b40078503087e) (w 0xad404d45298112 0xf5447283850a52 0x205204dc19d1646 0xf721c2c52f0996)) (q (w 0x29cc507829712d2 0xf561918cb2852f 0x5de3868dd302ed 0x67432280bb05bd) (w 0x2ee1c2886306e2 0x1e0c00384251085 0xc240a480f30e7e 0x2cbc34982c90686))) (q (q (w 0x26c13989cc800f 0x1c666880102ee 0x217c1ea88470176 0x21946438fbd1e9a) (w 0x21844318385052e 0x191407688c4800f 0x9442ee88e50d6a 0x211c05d819d000e)) (q (w 0x21947a6885f07aa 0x1e4308863052e 0x217c4c181cf05e5 0x9048468839001e) (w 0x205447e8b290956 0x2ee003835510c6 0x2ec666809b1001 0x2044431800706aa)))) (q (q (q (w 0x1e42c828b028a 0x3da42f8903b0d99 0xd2c4a1409b8dee 0x26c31183d7049e) (w 0x29cc5078f690a02 0x2d7427983d68137 0x195c62c40bb8dee 0xfec1eb843d0c42)) (q (w 0x14bc37b819d0312 0x308415b81778d06 0xa2e13f8e688483 0xa5e48a85cb1635) (w 0x3da458b903b17e9 0xbce42c88110dee 0x2054179824110c9 0x1bdc408886105aa))) (q (q (w 0x1342003c145000e 0x5164de88b10586 0x2bda120c05d14dd 0x2e8216acd5d1216) (w 0x3482179c6831b96 0x2b6c1df83c5135a 0x2c545f2434b8866 0x4ba1c2c6350d9e)) (q (w 0x3da481d43dd9c16 0x134622c80cc8997 0xf5a058c7010161 0x13ce0cf8aa51bd6) (w 0x29d218bc1c7062d 0x136c292840316b2 0x13642fe450189b2 0x81a294c18f0c6a))))))) (q (q (q (q (q (q (w 0x19ec17c42078a5e 0x15c62e985678b36 0x172e4e883911079 0x15c22fec5771459) (w 0xd647dd457186aa 0x188e56988f702fa 0x191e0cc807b0279 0x2be42ab85010ab1)) (q (w 0x195e4e9885e8a03 0x43432386cd9016 0x201421b89d28dd3 0x220c443810d0c8e) (w 0xfb422546478dd2 0x22405f841104e2 0x269c12786cd07db 0x150c086819912fa))) (q (q (w 0x112e34d854314f2 0x2172374c6791aad 0x191c11882350896 0x2d32118c5c50e02) (w 0x38ac56983d706aa 0x2dc41b885af1afe 0x4342478961166e 0x217c83188648897)) (q (w 0x21742e2844b0b5f 0xad412742318462 0x4340cc89a70d9a 0x8c440a85431b3a) (w 0x211c42e85c5102a 0x2ccc6df8b268463 0x16642a983911ec6 0x3d4431d85d3155e)))) (q (q (q (w 0x33144728c0f0c06 0x15f42c086a90d36 0x188a225c4331b3a 0xdc46bf89791c9e) (w 0x112c38088650d46 0x1604340843305aa 0x2934423848f0a86 0x218c00382310afa)) (q (w 0x112e21989d28463 0x8c6118886310be 0x191e52683b10dd1 0x3c22118c23110b9) (w 0x112c42e46a38022 0x211c3518d7310c6 0x168c1188125096a 0x5a2118c811000e))) (q (q (w 0x284c08983270e2a 0x195c2e2857d0626 0x218c42e88150866 0xc4e00382310d02) (w 0x127a225c2b507d9 0x12d45dd8df91a96 0x1a043678313024a 0x1c1188a1305fa)) (q (w 0x1bd464142319022 0x140c6ac80308627 0xc4c7d481d1034e 0x14bc59484ab1886) (w 0xc62be85c5149a 0x35cc01084bd1569 0x205403e80e313be 0xb0c2d185810062))))) (q (q (q (q (w 0x353456e4031908e 0x217c68688650dea 0x14bc4318031132e 0x204411880070d02) (w 0x44c1938eca8063 0x12440a407d8956 0x8c4297807d0093 0x204400380311426)) (q (w 0x284c45d8cde8063 0x2e2c533899e80fb 0xb0c18383711776 0x3a6c63b81e1142a) (w 0x186c34086cf0afa 0x428a0e8c0070062 0x18d43678865162a 0x74442f90630463))) (q (q (w 0x2044003803110ba 0x2fbc526883283a3 0x1bdc2978ce90ce6 0x195e40884bd9042) (w 0x1c01885c703a2 0xb542198e3a8063 0x17546ae803683a3 0x138c07189c70902)) (q (w 0xde43e88190586 0x3a351c0e3138d 0xb440e3822b1b12 0x246c6c5908d1c8a) (w 0x1c48a882d0dbe 0x18a474f422b8062 0xb440e3800f049e 0x246c6c5908d1c8a)))) (q (q (q (w 0x2454340882d0dbe 0xc400388650456 0x1b3645083828457 0x16741f98d2d05f5) (w 0x15f42e281cf0b36 0x35b4366800e8dbf 0xc8c5098f990242 0xc40038847059e)) (q (w 0x174c1c888a88d9b 0x15f40e7859b0b3a 0xfac37383d68dd3 0x2c6a1f5cf690de6) (w 0x36740e680770896 0x112e416819b1e12 0x31bc294812d1c41 0x200403084c30a02))) (q (q (w 0x2ebc2198af7105a 0x218c40a885f132e 0x1714294c48f0d9e 0x150c22546e78d36) (w 0x220c1cc8cc9100a 0x1b9c225c8871036 0x93a373c8650b8a 0x14e423482bf1b3a)) (q (w 0x3314526897707ae 0x1bce340857d039e 0x1bcc225869b0a51 0xc411584b50dce) (w 0xf5a115c865000e 0xad405f444b92ea 0x1ba2294c19b0112 0x1d4c3c346e78b8a)))))) (q (q (q (q (q (w 0x3b6476b86e986b6 0x161c35d89c70d26 0x2de461d85d513f2 0x138c43186e710be) (w 0x21741158031000e 0x161e3408c1e8457 0x1bce30d83eb10c9 0x19cc53c46f58d02)) (q (w 0x29c23c3c68118ee 0x265c61c88fd1e7e 0x1bd427186e710be 0x1c115848f0062) (w 0x31dc1b0824e8deb 0xc42be8cab039e 0x3912402c0070d02 0x35dc6b88203139a))) (q (q (w 0x8fa405c5c70c36 0x8fe2e382b10406 0x73400781531a35 0xc5c11f8dc7049e) (w 0x202c1db8c8900a2 0x33720a9c5c7122a 0x17cc0bc849d1a86 0x23c0e982710202)) (q (w 0x3c244e681c7056e 0x12d42a187871636 0xfac402888302a6 0x1a04018822b0c36) (w 0x54e59c86f5000e 0x15f40058eb91099 0x1c408e8ff08457 0x2192138c3b70412)))) (q (q (q (w 0xfae00381530626 0x740e084c31911 0xdc40768c088987 0x19f40f083070616) (w 0xbe411d82c10cee 0x98c13683ad0052 0x166c2ce83f30bfe 0x1c2be85c5039e)) (q (w 0x1bd648a8d3284db 0x33ec5358f470985 0x217c4cb8815190a 0x9b437a854906a6) (w 0x14bc18983eb0d9a 0x20440a98031000e 0xc42e386568063 0xaaa003c153000e))) (q (q (w 0x30b4396863b04f2 0x1dec1df83a30baa 0x10cc3d587a70f42 0x1d7c00287088063) (w 0x3e0c7438c9282a7 0x70c1518c2c84db 0x2b4c0be875704b2 0x1934377870f11ee)) (q (w 0x2f2c84a862286a7 0x286c00288cd01d2 0x1f2002c7270ebe 0x266a03ec5c70c36) (w 0x284456485872102 0x171c30d86810a6e 0xa6a074c6f71042 0x80c1c6809f055e))))) (q (q (q (q (w 0xfcc69643eb8c52 0x1e00388588987 0x92c1c490251d19 0x195e0f690548b0f) (w 0x12d2366ceeb13d5 0x63c3018e0711da 0x211c25789fb0716 0x218434d85431bf2)) (q (w 0x2eec5a18e668ddf 0x1a0c34d86cf0ec2 0x35ac42f801910b6 0x28c40768ea906e2) (w 0x6442d86ef10c2 0x211a377c863000e 0x1bbc42d86f58162 0x36dc5f448058032))) (q (q (w 0x264c513480b8a22 0x12bc20e818b20de 0x254c75444af823e 0x127c33a8bea9067) (w 0x202c25a883d8d06 0x3b441980070d9e 0x201400386ef1462 0x374622480b90c2)) (q (w 0x2af416a89069067 0x138c41980191462 0x3dbc43d84e3208e 0x1c00c88051016) (w 0x2d7a377c8630dde 0x19f44d086f11bfa 0x1a0c469849d0cea 0x1bbe377885c8de3)))) (q (q (q (w 0x674257c38b095d 0x1bbc003852f108e 0x20f42b48644900b 0x28c4818837101da) (w 0x1bbc29788051d52 0x8522b4c861000e 0x15a442d46458522 0x39ac32c45698032)) (q (w 0x180c31386411586 0x217421989fb1b3a 0x211c34d80070ad2 0x20160d28c468ddf) (w 0x1bbe43285430ddd 0x1fb2405c6a90161 0x202c37747ed9832 0x17ec36546ef908e))) (q (q (w 0x1cca405ce6b07ae 0x17441b885f7155e 0x202c1fe8647083a 0x25d44d3897d049e) (w 0x15a40cc810d1b3a 0x1a6c0928007091e 0x22e45be480b8dde 0x202e40588649087)) (q (w 0xd5c462c6930819 0x241c15087b491a7 0x1b0c4bc89ed16f6 0x2aa4271883311a6) (w 0x49424786cf1016 0x1c377900d0586 0x3022377c54310ba 0x20523dac8e90cfa)))))))) (q (q (q (q (q (q (q (w 0x1bbe37780071376 0x388a405c2a116fd 0x23b66bd8a3501de 0x1bbe43186ef10b9) (w 0x34ca2dac5b50c55 0xe2c2da462b842e 0x14bc64886750cfa 0x1bbc2b483130c56)) (q (w 0xc4c2b445b5800e 0x1ed2315c8650dde 0x1ed6615811f0cee 0x15a4024c049108d) (w 0x3fea2b4c5b50dde 0x1bbe6bd88ed160e 0x38c4588ab902fa 0x15a431582c3102a))) (q (q (w 0x216c43180070b6a 0x19f426445698032 0xec43238d570ba2 0x25d42bf8b1b07ae) (w 0xd3c5dd8bea8aff 0x1a6c09286cf10c2 0x16d62b4800710ca 0x93a2bfc9690afd)) (q (w 0x63c2bf42bf857e 0x36744b484330a02 0x2174003848f0d9e 0x2eec2b488650b6a) (w 0x47c20a457f8d9e 0x16d65f486ec882b 0x12d420a8beb108d 0x1a6c43080070afe)))) (q (q (q (w 0x28d220ac6cf1776 0x105443245d183d6 0x228425a8f08882b 0x16c41978d9d1636) (w 0x123c2b48007102a 0x21742a184150afe 0x15fe7428e94882b 0x494315c6cf069d)) (q (w 0x38dc7428e2e8c8f 0x1c04818864691db 0x1aa4003856910c2 0x18e45ba4647882a) (w 0x49c15082a71cda 0x7ac52f8e950ba2 0x1aa443088150dea 0x10543238b8109c6))) (q (q (w 0x17462a180070ad2 0x3b8a323cb810829 0x18ea477cf1913d2 0x14942018f6313d2) (w 0x15f40ea88ef91de 0x24640878c8710be 0x123c3678553021a 0x1c0421984e3031e)) (q (w 0x174420a86a90ad2 0x16c4423410f8c8e 0x7644774647902a 0x1b3c64384b51e12) (w 0x23be2a9857d091e 0x138c2b485d1021e 0xa845b94903882a 0x30b435d81b30d26))))) (q (q (q (q (w 0x20742ea8db113f2 0x105408784e31206 0x240e21980070ad2 0x43c20a84e311dd) (w 0x123c48180230ba2 0x150c2198569000e 0x105655b82f8821f 0x174600784b51a09)) (q (w 0x28ea087c10f10b9 0x4fc3ff88ef80a2 0x2ca40d0810d20be 0x15a408784ab040e) (w 0x1ffe02d8222840f 0x417c09f88ef1011 0x1c103810d107a 0x43c594852f0956))) (q (q (w 0xbe453c89cc840f 0x4fc33a867d004e 0x12ac486800f154e 0x81c0868b290a5e) (w 0x43c0d0810f0ad2 0x20f61b38b9e840f 0x3c49a89091de5 0x1c257884691df)) (q (w 0x43c024810f0a5e 0x81c40a44af840e 0x17e42b2853e9207 0x58c08e82f3071a) (w 0xf4c42f88ef053a 0x7ac7a681ad146a 0x21841fd8b2317a6 0x15a4197890310ca)))) (q (q (q (w 0xbf4103852f0d06 0x173c087840f095e 0x7640074163800e 0x273453c8c35041e) (w 0xbd2107cb2306ce 0x88c0f08a4505a2 0x1ac17d81ad03aa 0xb444ab42f38afa)) (q (w 0x217c10782f286cf 0x240c432875b1072 0xbf42978549065e 0x58c1898007095e) (w 0x58e1038569021e 0x58a103c4371799 0x2c22087c10f033a 0x218a0b1c0811abe))) (q (q (w 0x3e3a087cb39021e 0x12d4378420f9fc6 0x4a43a78dce85e7 0x216204bc0971bbe) (w 0x18fc30c410f821e 0x20a42c981de8627 0x117442041df8586 0x78c6ec83e31626)) (q (w 0x190c7f18bb1172a 0x28d479c8ca5185a 0x10cc750806b06a2 0x19121f1c0f704d2) (w 0x3e744ed4045808a 0x211a1fdc1b501ca 0x43c00c885b070a 0x267c0eb800e870b)))))) (q (q (q (q (q (w 0x40454a85c320ce 0x6bc7c5837e83af 0x103e35b876d0cba 0x88433182e51d29) (w 0xd641bf8afd1f16 0x20cc1fd88d3081e 0x228c42f437f89c6 0x61c0a681d6881f)) (q (w 0x37e45dd8199126e 0x211c367881510be 0x89c13d81fc83af 0x21820fec1b71312) (w 0xd646f641d783ae 0x75c6f386a301c6 0x43c31a837f03fa 0x1f4427186a906e2))) (q (q (w 0xde43ca84a30f22 0x75e1c280070d9e 0x31cc12c805f0389 0x16040f08221044a) (w 0x16c40118fad10c2 0x211c1a78df91776 0x1a0c24780070d9e 0x1e443a881d700bf)) (q (w 0x138c1b886cf06f2 0x75e42e8b39070a 0x138c6c388450d75 0x2c5459b886483fb) (w 0xdc41bfc6350d9e 0x1176087801910b6 0x403401a806b120d 0x1b0c4f682251066)))) (q (q (q (w 0xb0c46988331552 0x249a251c4e3201a 0x1f9438687591ed6 0x273c33086930fb6) (w 0x12be27186b703fa 0x15962718ded138d 0x3afc11086e90389 0x2dea0e2c4af066a)) (q (w 0x19843498589124e 0x138c35b8d870d76 0x138c7f289c6895f 0xb2c061830a8ad3) (w 0xd6c69a80e68b27 0x3afc11085690b26 0x160401184af066a 0x138c10784a3038a))) (q (q (w 0x1a40c98558838b 0x1d2c83c84af877a 0x89c0f4837b0f2e 0x361c35d825b0442) (w 0x90c12284e3041e 0x36c3a584ae8ad3 0x7a41bd8e0d0f2e 0x88411389c71152)) (q (w 0x83c2b4825904ba 0x714121824509c6 0x18d4367848f0946 0x11740eb8007021e) (w 0xf5a06dc85d1672 0x1bac35081c58312 0x2d7437b86830a5e 0xdc408780db03af))))) (q (q (q (q (w 0x128e0c480ba844f 0x43c37b83710a6e 0x89c425868501b6 0x75c08742278032) (w 0x15a6818886083af 0x14bc376861b000e 0x43c37b801910b6 0xdc406d82270b27)) (q (w 0x89e1bf810e81b7 0x31cc1728a5f08f9 0xfec4698afd0442 0x41e21bfc4e31066) (w 0x3eb43ab81e100ae 0x83c1a78df900be 0x1a0c00386cf06fe 0x174c580405789c6))) (q (q (w 0x16bc35985c31d36 0x138c354810f000e 0x17c2d8834e80bf 0x186c0808ac10d1a) (w 0x2174423805710c2 0x6408780070d9e 0x15e2a182270d52 0x7ac01a8a5f0afd)) (q (w 0xd6271820f1d56 0x2f045de8b9b0dd9 0x18d43678b150a86 0x1b0a02fc007021e) (w 0x138c4bc88d31066 0xa4c0d69052844f 0x174c3fe885f132e 0x19dc34686b70d66)))) (q (q (q (w 0x89c430861b0202 0x2ef442e84e3041e 0x1aa400382fd021e 0x15e06d805700be) (w 0x17e806822710b9 0x215202bc54300ad 0xe2c423434f8716 0xfee02d880286ff)) (q (w 0xa3a2bfc37f00ad 0x2182147ce9b152a 0x43c11880071d52 0x2ecc30189c48463) (w 0x43c003886510c2 0x1a0c08782310de6 0x297c74a42318a86 0x3aac0f580350252))) (q (q (w 0xc1c7cf872e806b 0x11ec061866701fe 0xa3c01189970902 0x64087803510c2) (w 0x8c4271820f05fa 0x83c7a5800701b6 0x36c11884e300be 0x21742bf800700ae)) (q (w 0x15e1c6853e806b 0xd600c803510b5 0xe1427183590ed9 0x31ca02fc007035e) (w 0x3eb40f0822104b2 0x191c6fc8bbb10c2 0x1c36788471566 0xe1402f84e30d06))))))) (q (q (q (q (q (w 0x94400c885b10ba 0x216a02fc37f006a 0x2aa2107c0190462 0x97435942318586) (w 0x404430457f8d6e 0x216c2a185af8d52 0x1a3418381eb11ca 0x83c271857f0cc2)) (q (w 0x6401a825101b6 0xd642e805f000e 0x2d7437586a107ad 0x17e29786830dee) (w 0x35447888bd10d89 0x1a6c265809b19d2 0x216a04dc52f0dee 0xdfc01a801903ae))) (q (q (w 0x12ac7a2856e81b7 0x1b04087852f0dee 0x218417e828f132e 0x36c00385f90b26) (w 0xd437b801910b6 0x38cc38c4035821e 0x14c11140dba026 0xb9460c886115fa)) (q (w 0x1f6c2b281fd01ca 0x18d43b5870d1752 0xd40758833021e 0x14e2718007170e) (w 0xd40298c7f10c1 0x2eec6fc82f280a7 0x1a0c3678847081e 0xdfc1c2858100a6)))) (q (q (q (w 0x305433440e590ba 0x1ab417088610af2 0x6dc579876d0e16 0x14e271800700a6) (w 0x14c0ebc0230c55 0xe1442e8019000e 0x14e00c885b01ca 0x396029845d041d)) (q (w 0x234c113827716f5 0x7f627180eb201a 0x198433382c901b5 0x2dec5be88c481b7) (w 0x7ac70a80db060e 0x268a06dc4e301d6 0x15e40118f25045e 0x21840f580db0b02))) (q (q (w 0x18d436784e303fa 0x640038035021e 0x14e02980e510ba 0x216c1b88dbd0b69) (w 0x18d43678b15041e 0x6408780530c36 0x143c1eb40db870a 0x108466540e58d42)) (q (w 0x144429c855307ae 0xf5c2f68daa841f 0x404350899f01ca 0x83c354884720ce) (w 0x186c27185c305b2 0x43c01a829d00a6 0x3941c5828e81cb 0x6400380db10b6))))) (q (q (q (q (w 0x217a072c10f00a6 0x75c07280db20c6 0x39600c800701ca 0x83c2e98c3d0b5d) (w 0x170c16c828f0ffa 0x14c30d85a3053a 0x7f442d82fd09c6 0xd406d80e50d9e)) (q (w 0x14e00c810f000e 0x384c18382771751 0x361c80782190cce 0x138c1cc86e31346) (w 0x394075805310be 0x43c31a800709c6 0x1daa029c0db006a 0x14c42e40dba05e))) (q (q (w 0x216c04d886480a7 0x14c00c810f000e 0xd414e8176800f 0x14c00c885b000e) (w 0x1d40074007821e 0x2edc04c814d017e 0x1b840c38091088e 0x42c27989a70316)) (q (w 0x42c27940358336 0x2e9c03a833c80a7 0x1bdc1c584a280eb 0x19441eb40918d0a) (w 0x26e30d86f71042 0x2354003c00710b1 0x25f41d98a00817f 0x1a6c23186830c5a)))) (q (q (q (w 0x2d0c1b440e58a16 0x13b2075c43306e2 0x233458387c117f6 0x12e4033880101d6) (w 0x11c43258999078a 0xb5421986a9000e 0x1a0c34d886310ba 0x23942fd8a5481d7)) (q (w 0x39485383d7071a 0x63c0c888010aea 0x205434d800701d6 0x211c42e88630866) (w 0x3963678bbb017e 0x8dc2bb82ef0cfd 0x29d42928bc31932 0x18ec14e85d307ca))) (w 0x1364219860316fe 0xeb8972 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,36264914493380496962117746860115997359175792525316),(3,2089172),(5,127008962437172),(11,382835107062423557),(12,712789),(13,1139494275454263349),(17,8412152194057900466201),(18,16980287575),(21,774709855079800873),(22,20098056283734668534130785201677281010266885439532),(24,170159960773526279819995715848398564360196),(26,77077913330979721054462097),(27,326706632176223947020502505361711456231464),(28,7674732831760427630725),(31,9076770979996406718599),(32,1085493414545752104),(34,126455045546025),(35,72846304058972241673969799),(36,8855477610603995136054),(39,30527369432344319551021076),(41,9408758316381741719697),(42,7583440903),(43,1148538864077512756),(47,9408924968811555815614),(54,31133049948863736154619920),(56,79723788034088),(57,84121834545192),(58,5172611201923062654970348990144564),(59,79723788017704),(60,84121834528808),(61,84122371432488),(62,9408924972110090526760),(63,42374010715946587046437488984683856004),(64,247720521641435143),(65,9335137995815587864721),(70,69823768085951990318964789),(72,1148550411231936695),(73,14462711280078869037062),(74,360325355799781397),(75,247604632505741808273891450901),(77,9408924972111030395086),(78,65894131807253458274287751),(81,30226466282644251840389124),(84,549710667369788644338594611334),(88,9408974516654398169271),(89,1013428675763691673),(92,972894631259308211),(93,9408947495606456778942),(95,17114521753),(96,59380406648917),(98,684597726600118325),(99,3099426816347825291268),(100,77077913330979720786182196),(103,69823915677937673894011027),(104,8560320698772660527156),(105,100067571884085),(106,633893310382813228819342893076),(107,115461271502995),(109,143617668984422439949571260420),(114,5172640919135090048601831156129832),(116,1148550411634614312),(117,852711169738279148706241975147645299751943416878502817642362752630824),(126,38388006958739093010702380),(127,84023517582450822507331602),(128,77078319285472674971369662),(129,122060555886739),(130,100615582834820),(135,17114726612),(144,968374534258720808),(156,74357129229057803179991193),(162,307039356024458893554222309380),(169,119989651124386389173518340),(170,9224371956932157210771),(172,47832917008406),(174,84023517582453021866131474),(177,14942245535912384790553),(180,609136623815170812868958421032),(183,959379433391095981),(185,631425288691045456954275774638),(188,1148522918474457140),(189,52232909922324),(190,68723436593172),(191,124809335447560),(196,1153054010859307213),(202,5192923329040604049862136034672693),(226,9445818456959444795598),(227,95118829191208),(228,95118829854760),(229,125905692565544),(230,90718635196456),(231,125905154768936),(232,2292164854299133481697757454548998),(233,138000320208948),(234,125905692565556),(236,125905155432500),(237,54431664496665),(238,1026915284114505769),(239,20770952211765379494974515999617990660),(247,18740600954530314533937159),(249,4649043430118823223321),(251,3541923490836615577604),(252,311994743918447590105495576594),(255,100617059360808),(256,96218475716648),(257,127005338427432),(258,51132995600405),(259,62125158637585),(260,127004801294376),(261,968374537145409671),(265,819750800901324841),(266,1035923583015108649),(267,101717039816745),(271,135802035404852),(276,1035927975692148761),(277,40878588658345834333469803795362250777),(278,572025328839942191),(280,562980193548214313),(281,128105521225768),(282,128105520898088),(284,8560118009300832780328),(285,8560081975006121230376),(286,218258896789513),(287,8892371076208741384232),(288,62126970511365),(292,220455974060076),(294,490926998093725742),(299,34156213048129349400985616),(303,30830818381368988665061396),(304,490921499461754888),(306,8449626720234194182304),(308,53332421566486),(310,14610384318460303433760),(311,138554371768461),(312,1040449721154461736),(314,69825900978223),(318,30239925592079),(323,77078282337941882249027756),(324,247727118711201797),(325,33549831559837081724575750),(326,569517707998593439310722556057),(327,77077913371533558714646569),(329,563005484463267876),(330,1463717709329129476),(331,1148513572759175208),(332,391835709717291015),(337,119687825367244666030006296),(338,79171347030041),(343,97318524297256),(344,132503030849576),(345,8892267488468502978696),(346,97318390079528),(347,132503030833192),(349,132503030603816),(350,131956429430928),(351,77078097816445851171913780),(358,69827377356839),(359,12282388532),(360,12550823988),(361,7969952790685661167656),(362,508960087898234885),(364,1085494519158989007),(365,990895282853126277),(366,9408839364679943987252),(367,9664602137),(376,103916265316404),(378,103366442500148),(379,101167016476724),(380,103366039732276),(381,103366442385460),(383,855785096552431751),(391,1031444175731146949),(393,20937876514619975096159613612529623048),(394,2662693),(395,72846340749789057327202344),(399,382835107532316694),(401,101717106917416),(402,101717107744820),(403,101717107744808),(404,1031427681109983284),(405,1031386442443857937),(406,101717040627765),(407,101717040627753),(408,101715026550825),(409,9335137995816192155860),(416,1040435979809603719),(418,101165338599559),(419,9298149899636374077493),(420,633901773564567417596147302440),(421,309521886228271399666941878297),(422,8449626711987856973876),(423,1148556456263385142),(424,47832447131655),(425,296333799213776940494682828504375551379489893390532612),(431,463926289104052231),(432,12550701108),(433,2555860939762476887834575279169540),(434,13220782105),(435,9076816018191838306356),(436,190836492476324349070129459939123933038485408634372121),(437,1139534411521425460),(439,1135011022429847605),(444,174830805049398),(446,4501460462632102674469),(448,12819292332),(449,140200551833772),(455,76774980719648480066453646),(459,8523849805),(463,572019281996030039),(468,633902378211949169247122006206),(471,69822255308792517060386856),(473,9076798001593970188423),(474,139652339761278),(487,224306412503116),(489,1080947483116642342),(490,125906362728488),(494,14646962521644095184916),(496,21103705443539299784353635982117109780),(497,170159960874955659905719694355698410659865),(499,9445872497403912028212),(500,631421964145050523924038295749),(501,1148544910317723688),(502,4868332958840008307124918316834952),(503,4868370109736678803360605614776400),(504,14647129172425581174790),(506,118781573913544846685339688),(507,1148541614467752086),(508,572025878931587117),(509,27203967239140393892331529),(511,508967237408383021),(512,69827377635407),(514,110016861775403971802210345),(515,572025879065714767),(518,563017030140862524),(520,7637744768020833730696),(522,8117414167029421744180),(525,932349587209011350),(526,9408807865323961450646),(531,1085494518219399313),(532,436900293897363481),(536,508967237811183693),(540,508966138030661649),(541,6788964831207722025012),(546,123709689569425),(549,139102651007180),(550,4685981960860659458085),(551,125358822826131),(552,68726255362056),(554,37782510954677715259981856),(560,14351972260597132320786),(563,1026939476591665284),(566,69826572509282),(567,14905541237433698803765),(570,9445872431976057053225),(578,69219305198682468769243342),(584,38388006963241044042039381),(589,572024226576769071),(590,999917878962077846),(592,9076770979995400216723),(599,87046238094972701852762121),(600,70126147164364874680680500),(603,112159917989979),(605,53882311630898),(606,9408924972660920426711),(607,3542193743102302847003),(609,1135039063399112893),(612,1139536611752910900),(614,9076811516241478590662),(615,27808430148951558582378502),(616,3136171686807120019475),(617,140754468642868),(618,74357239914028594581651601),(619,137454054760658),(629,8214690364031415881901383115702304),(631,77380661308244186030014624),(632,9445872500154771898583),(635,120410818969760),(640,344405636707588527259200413798230120857632),(641,15101305038),(643,69827377741871),(647,1085494519158907076),(657,3099219650765100589062),(658,4649007398023202455628),(660,936843839980765224),(661,572013781216280623),(671,1148538862936662068),(686,999903583431557262),(687,139102516609076),(688,123709488275639),(689,990895282383364229),(691,8707908163811157508148),(692,9445881510103005716521),(693,76473007717344430653481012),(696,8560320664683168636980),(698,17114554581),(701,213861857525859),(703,68727664771117),(705,69825095983126),(706,414377898989232148),(707,77078245372369749291688086),(711,2576116113173590456006625907064838),(728,69822218027972258880102425),(729,21104030036377521703014940302641840186),(733,68725181653069),(734,77077581330138584218648710),(735,69826572378191),(738,128108608659496),(739,132506789404712),(740,132506789388328),(741,70126146885093315647807548),(742,631423777755140872551546732710),(743,131957033582633),(744,4990027426739226818096372852605060),(747,454909196123938857),(754,123314603001751481291939888),(766,1044961018638082147),(768,572025878663061551),(777,17114587340),(780,20937876514619975096159613612529664041),(785,309515234996215998633901981700),(790,1148555360443424943),(791,1787958190802116614),(792,9445818456958974992544),(793,5152328798668263857952305454391436),(798,127008694264021),(806,51682885427219),(811,56628070391815),(812,139102986289297),(813,77380144799410672119767247),(844,237713202851774116047855476780),(846,1013427024415604872),(847,137453853434069),(851,70126220951342823417462991),(853,14905478150204336472081),(855,563017579627978772),(860,74355948493304302285168775),(862,1157564209300963380),(863,247613700076591728398025506822),(870,20605326101997283227819880855571382316),(879,76171182113334438943686696),(880,999899734134145169),(881,55531511914532),(882,29139474259987),(883,69823915254531130474790952),(886,1153061708313116862),(887,20771479556892768090213700853664260100),(890,9408974516654398169142),(897,213856219611140),(898,571987392802971689),(899,216055242866692),(900,218254266122244),(902,213858904293420),(903,222652312633348),(904,906210194089666827543739220009),(905,224851335888900),(906,69823399006939383589814312),(907,311998672964313385240023711769),(908,33853944789819433645621292),(909,51682885427207),(910,882795696649994373),(911,572013783363805209),(912,7969880749585170899077),(913,79172421058601),(914,120960709206212),(915,3252501),(916,68726724984883),(917,572024230469533743),(918,563012082606710829),(920,3252503),(921,227806962269929492498805596184),(922,1153060608666992819),(923,172884213550892417266390405701732030316568),(924,7674566190327542120583),(925,3800470679780029833225),(928,283758665985802284),(933,3318049),(934,3350817),(937,3252517),(938,1409351685),(940,3350821),(943,3252519),(944,125901665017873),(945,8264825944947502260245),(946,572010484828676103),(947,216057927548972),(948,3099287204209620992004),(949,217707194990636),(951,222105241501740),(952,224854020571180),(956,3285297),(958,3350833),(959,563017027187785773),(960,216060075294796),(961,220458121805900),(963,9408924972110560223272),(964,38387969849055071787474988),(966,3350845),(967,3187007),(972,3350847),(973,1040432681274671254),(975,3219781),(976,3252549),(977,3318085),(979,222657145061452),(980,14647120165776485146642),(981,217709342736460),(982,14757823148216879308818),(983,27204004159657834113449988),(984,218259904036963),(985,277328795487595779610192216080),(986,77077544396111991228793015),(987,224307217989731),(988,216060880781411),(989,222108194734179),(990,3187055),(993,558508482442772561),(994,8214690355266556165292223898001429),(997,3318111),(998,544757995795569096143755452420),(999,77075810226494035533922327),(1001,3285359),(1002,1842001386330562566),(1003,10773348932546904498180),(1004,69218973125751846554542140),(1006,486444289657053225),(1008,47832446869511),(1011,454900949786730537),(1014,982950083080106754056984248324),(1015,18135842856281025699545094),(1018,1013430322749120654),(1019,55528894136325),(1020,4685981958111276490793),(1021,495452589698572343),(1022,4888650045273899197649841059971124),(1023,22542538801159),(1026,990904630581076113),(1027,88255274419400942389723140),(1029,508967237542338601),(1032,1753300),(1040,1148550411634614491),(1043,4685981958108659130390),(1045,4686035973815725793288),(1046,16980090932),(1047,4685981960860659916841),(1048,9445881516150320717996),(1049,50583239565331),(1050,5192928279894509769247105644683286),(1051,309513120224451282288920018948),(1053,9445872499604612448308),(1054,125906028175412),(1055,110621398517234025747955790),(1056,302088200883787143912926838834),(1057,4649088457317393342510),(1058,13429734148748914237484),(1065,110621398472192531379150926),(1078,727939572700690847966047551493),(1104,101166680678452),(1106,56630687965263),(1107,69827377741886),(1109,69825297276990),(1110,4575211414528975290444),(1111,382838957635182617),(1112,382838957366747161),(1113,572025875844210733),(1114,56628540129302),(1115,314455812589526081664652034054),(1116,62127776178221),(1117,1071984270166614182),(1118,391843406298685460),(1119,69826572509246),(1120,563012082741321796),(1121,21104030014089462360109902238228889646),(1123,119860458823823),(1124,138003475005653),(1125,15089828494601804316697),(1126,34088551882774),(1127,37782141857665005685907481),(1128,572025878461775924),(1129,563003285439995957),(1130,140202162692249),(1131,69827377725500),(1132,10268893316),(1133,38387195256956705952972844),(1134,68725852823612),(1135,3542202753600629358668),(1136,238713322386694149),(1137,53332018831392),(1138,17114325164),(1139,10805780576),(1140,1148519072331514006),(1141,1842018980529963033),(1142,16624648652234798334525444),(1144,101708449775640),(1145,6789226047682825166935),(1146,69827377872990),(1147,30240126828564),(1148,16980295764),(1149,62129320009807),(1150,101708315557912),(1151,69827377872958),(1152,4575301483770797268997),(1154,135802304004148),(1156,77078097730863163929305140),(1158,8191327264454791602311),(1159,1139548159443697773),(1160,626473224678613065226743316512),(1161,9445872508951536042172),(1162,101715093651496),(1163,3320765255823988736044),(1166,120960709206169),(1167,9408668240540568223894),(1168,8191286718313780134033),(1169,140754468692020),(1170,139102718173394),(1171,247725470450524196),(1172,1153045214430617745),(1173,65289853135177458309832745),(1174,10402971780),(1175,120960709206085),(1176,117108055892020),(1177,33854018585804027250196524),(1180,56631627382820),(1181,77380587354569826074599492),(1182,123709488152729),(1183,69825498669118),(1184,950360688727212182),(1186,9335137992517187469517),(1187,46733271146501),(1189,572019281996005438),(1190,8855121764102300934165),(1191,69826572509285),(1192,61026586763311),(1194,8191322747111268884622),(1196,3173110225794890932244),(1197,38085295852459622939607116),(1198,33854018585810625662386222),(1199,1613904),(1201,8892344033168151609384),(1202,2140029502323630850052),(1203,76171182117838041390874820),(1204,139100905914420),(1205,117112082825309),(1206,32989040255012),(1207,563012082606768164),(1208,103912238432364),(1209,69825498636370),(1210,16980336855),(1212,34088551882790),(1213,33539064520726),(1214,16980091054),(1215,1751951388109856789),(1216,8560320698773867495464),(1218,1107986675685048372),(1219,77077544414123640489361580),(1221,2535581001202573302387110565978136),(1222,30238247649287),(1223,69827377856604),(1224,54431530385428),(1226,454910295165706260),(1227,15301517381),(1228,62128917282848),(1230,9445818464106941382829),(1231,140204578291884),(1232,9076694405056833142919),(1233,55531511914578),(1234,130300517498972),(1236,4563738649),(1237,1026920776303419446),(1238,68727664648261),(1239,74355948497810652302508182),(1240,8191210153272293859463),(1241,508963388110790697),(1242,454892702577008665),(1243,4169324478868675223593),(1244,7584096264),(1245,62128916865049),(1246,382836208453320729),(1247,1031425482019938356),(1248,563000534983155732),(1249,7584096324),(1252,563012082607030340),(1253,123709488275558),(1254,12685000756),(1255,68725651431484),(1257,6778691664),(1258,1112515566226948150),(1259,1148538865353081036),(1260,28412966845735167001436185),(1262,101167016550452),(1263,382835108740366361),(1265,69825297104947),(1266,30238717452295),(1267,250089580487348004608691716100),(1270,30240126844950),(1271,77077507399027857300914321),(1272,118761551708253),(1273,29017724939481407440912404),(1274,1040457422299242536),(1275,454896551404675113),(1277,1148555359906676919),(1278,309517654360668408464471081036),(1279,74357719596926305678991495),(1280,120958896709766),(1281,7674638263316085088398),(1282,309514329740850451647054479385),(1283,8892267487368991350926),(1284,1031445275444158597),(1285,999903581619470359),(1286,454892702174330905),(1288,1148553160883421371),(1289,127005875298344),(1290,127004800630824),(1291,594278926303732231058777817224),(1292,936832844864536709),(1293,1787976884513071108),(1294,309521885379608566890307633196),(1295,855771900198150286),(1296,1122384),(1297,999917329071923353),(1298,563017031214342189),(1300,1148519072331514009),(1301,68010194893611054185111712),(1303,118761685950660),(1304,463901001746030614),(1305,9445746396616225120416),(1306,26391030841369),(1307,572019281593229374),(1308,60480052453398),(1310,6494042131851214160008),(1311,950363987329343654),(1312,572024230469492830),(1313,123709353820313),(1315,8523409190731657134287),(1316,77379554494590914934702240),(1317,68010194893611054184792209),(1318,9408884439714182652111),(1319,463918594066161671),(1320,125350030491668),(1321,62128917159968),(1322,1139548160517644462),(1323,72845344517507293060857896),(1324,6912729135),(1325,68726725238871),(1326,38387490413869084560539692),(1327,6912892966),(1328,1459221260486639620),(1329,77380661380305078804144288),(1330,9445746394417134698656),(1331,1085494519158644776),(1332,563017031214735420),(1334,118761551593565),(1338,9335133494965008302268),(1340,1148555359436914863),(1341,121504558719036),(1342,9335178527112722571438),(1343,9076811516241478590614),(1344,1085487370991141009),(1345,990895283792871584),(1346,56631157776422),(1347,8855473099851636269140),(1348,117112150016204),(1349,122604070346814),(1350,572025879736934494),(1352,77380661366797577248817318),(1353,124806919127092),(1354,1148550411634647175),(1355,62129655119889),(1356,8191210148874247389329),(1357,77380661294669607016587286),(1358,999919526551429270),(1360,9076626847213594787892),(1361,8523251547150365376687),(1364,562979093835259945),(1365,4685981958108189401125),(1366,6778789965),(1368,8191183131675536392342),(1372,238718270792998917),(1373,6509895697),(1374,62128916865031),(1375,15053106167432971141196),(1376,1148548762098712766),(1377,131951059410985),(1378,2576175541549400078894363406999606),(1379,118211795779737),(1382,626470506440724837014913581108),(1384,3320765255822310834192),(1385,32989040254996),(1386,69825297080375),(1387,68010194893609953062494260),(1388,1144039658134085701),(1389,508963389251969103),(1391,9408924968811891458255),(1392,117112149426308),(1393,990910679572594820),(1394,56628540153878),(1395,648580471500079129),(1396,454896551270432809),(1397,6308945971),(1398,4612194980714644938793),(1399,309518863470797812551794163720),(1400,27808430148951556166459412),(1401,563009333827960868),(1402,3136320334185749331972),(1403,62128917086216),(1404,508960089911697440),(1405,56826302378620841930293300),(1406,31131979875570177766735876),(1407,123709756711065),(1409,139102583701558),(1410,1459221260487229516),(1411,1787959290313760772),(1412,22542136057876),(1413,4685981958111746252841),(1414,6509764625),(1415,1139540462862303411),(1416,7969714099905612628113),(1418,141295700902000),(1420,3173083187703512612868),(1421,140199410892852),(1422,572024229395554336),(1423,1824027676462817375),(1424,414377900196921350),(1425,14429610036),(1426,37782953708079925550268453),(1427,37480722248671019093557292),(1429,68726255132717),(1430,47832917008403),(1431,34088551653395),(1433,53332421550148),(1434,572010485097603104),(1437,2072790),(1438,37783064352511172675223568),(1439,25692551701197325070286852),(1440,307038449625372706996845379616),(1441,1318928),(1442,1139548160517644476),(1443,56631425949737),(1444,56631627276329),(1445,26391030824985),(1447,4169419068205819101221),(1448,69827176046639),(1449,69822679752751),(1450,33853944789827131569438764),(1451,30226724586605828014473292),(1453,563012082607079492),(1454,1148550411231813822),(1455,5172583969057284454208143283634310),(1456,571990141984759834),(1457,37480722248663321169739820),(1458,38388006963241044042047573),(1459,22542136057878),(1460,972895730905170073),(1461,572019282331623504),(1462,563003285440167968),(1463,572025879736918076),(1465,274751466596843564),(1466,4612172457768168833068),(1467,66498853138067003025858581),(1469,567488191557648428),(1470,567488191758975020),(1471,62129789739056),(1472,563012082338537504),(1473,15302434957),(1474,8412706206641659805856),(1475,68725651234869),(1476,9445881440274957656105),(1477,9408965508355497582782),(1478,572019281391910959),(1479,309517654028559455091544866820),(1480,123153624596567),(1481,563009333827764284),(1482,6510206984),(1483,7969952810475394572389),(1484,21104009729205490045438192053901623340),(1486,981903480318443653),(1489,77077913371533559049035784),(1490,55531041792025),(1491,77077913263409231419187252),(1492,4132331908230449299472),(1493,486444287844851717),(1494,314470621930798349222781698064),(1495,53330877554705),(1498,1139543212379906212),(1500,572024229395554366),(1501,14967038078),(1502,56629010030633),(1503,6241869911),(1506,123627312153226566145671193),(1507,118209782145156),(1508,59380540940324),(1509,4169324483266855952406),(1510,5369045017),(1511,56631426277455),(1512,1026937273473998889),(1513,463901000940683289),(1514,69826370846779),(1515,68726255427661),(1516,454893802491289620),(1517,2662705),(1518,1837521980522930254),(1519,4686035995257410584622),(1520,801736402190434356),(1521,56631425687559),(1523,76473450268042321884119180),(1526,7969952822020266737724),(1527,633902378396466153429483135184),(1528,59380540940356),(1529,1139515171947372722),(1530,633901773564526818120230674457),(1532,55531578957860),(1533,761933),(1534,8892375605650314944687),(1535,4021822604766240997454),(1536,314474552452543293387327520828),(1537,118209782161460),(1538,1148548761024708695),(1539,9408839394920943370390),(1541,1139540462862303419),(1542,7969952775290217078844),(1543,77077876509571710413684926),(1544,7674638256168252850309),(1545,1026939476592181380),(1547,495452589698260999),(1549,1613832),(1550,981903480318476494),(1553,1824027674583752780),(1554,1783495277937418316),(1555,71334445664062866655125668),(1556,14967038156),(1557,1148536114828992690),(1558,563012082606932016),(1559,77078245480472634096861318),(1560,60480052191239),(1561,60480052510807),(1562,138001058660404),(1563,70126220933327874010955926),(1564,6788964824610383765556),(1567,68726725247067),(1569,8523395679932774555780),(1572,1148557009375371469),(1573,8892253977669620867212),(1574,5704318981),(1575,101167016558644),(1576,6493974569610130808872),(1577,6510207044),(1578,15053007084392475664460),(1579,68726255534157),(1580,9408924968811891384480),(1581,463924644199129120),(1582,4132561611055247695909),(1583,463924641380319239),(1584,2089231806845254059076751080964100),(1585,9194709009),(1586,936845489315389576),(1587,959379433189539985),(1588,8486398587000874860689),(1589,279805279992169346329320284185),(1590,1148544363515281623),(1592,454914145603756037),(1594,1067422938259316816),(1595,9076883578784056729640),(1596,4612194980714175127593),(1597,69825901371471),(1598,69826370822199),(1600,16948752297899146146178560586592354308),(1603,68727060734029),(1605,72846340952475784269037701),(1606,463918594066292761),(1607,9335043396577402855492),(1608,8302034750498168823961),(1609,62128917299232),(1610,563017030140936269),(1611,74357424381469331945603206),(1612,62129319985231),(1613,572013784303329327),(1614,7969822192894410432658),(1615,1842018978516606982),(1616,77077913267912831046582324),(1617,120960977641668),(1618,563012081197359145),(1619,55617339782629798798172247),(1620,68726725288027),(1621,1085494519158644788),(1622,62128917299292),(1623,1085497268072390820),(1624,828746454143213701),(1626,12282159236),(1627,9076838540037728886919),(1628,314470925601283958557255327788),(1629,307042983466207710022134759492),(1630,1842020078028251140),(1631,28413077566733106960080900),(1632,1139543212245655604),(1633,247615816287224993892413014041),(1634,9335097462319832473640),(1635,15101255893),(1636,62126970576913),(1638,7583506449),(1639,8523368657785120546951),(1640,55531511914516),(1641,47834259185689),(1642,65289927318511757613383732),(1643,2576175538828874190838386907365422),(1644,549493036112338997),(1645,572024230469156911),(1648,1013430876733325465),(1649,8302034751048126169233),(1650,8301967182757513920662),(1651,51132458631176),(1652,9445881521099398504670),(1653,441397847553171511),(1654,9445881510652964102334),(1655,42041703729380363155399135358583226513),(1656,9445881440274957656089),(1657,972865490711134276),(1658,8523368657784918974599),(1660,1153061708514320574),(1661,563012082606972948),(1662,9076770979996205965462),(1663,43985028718597),(1664,118761551708365),(1665,1031448024223228109),(1666,9076798002144061571207),(1667,118761685901447),(1668,9076838537839242788999),(1669,9335137996365948010660),(1671,53327991848977),(1672,139102651064473),(1673,1153060607593439420),(1674,118757524570247),(1675,1130525566757953671),(1676,572025879736934462),(1678,77077913344507014826090704),(1679,123709555384467),(1681,138554573168781),(1682,1026944425064693846),(1683,8302025743848535875744),(1684,123709555384530),(1685,563012082606972981),(1686,1135039063399170237),(1687,9076798003793396162695),(1688,8892253978219376681096),(1689,123709488038041),(1692,14160740439),(1693,128108541542441),(1695,77077507516135194125549774),(1698,1108005919353659542),(1699,8855504629449289080954),(1700,999917327058567313),(1703,7932955736241568268438),(1705,4612176966317813178393),(1706,14965989398),(1709,7969880750134456926341),(1710,37936842579973),(1711,1824004580007124998),(1712,572025879736918108),(1713,76473450434700800018735264),(1714,4685936895723972141081),(1715,1148550408010080308),(1716,7932928701997742432391),(1719,8191178623127905370262),(1721,252569994295902161458660843524),(1722,1837528577726980174),(1723,9408924972660920205478),(1724,38386715538020300621275180),(1725,382835108136296470),(1726,141303419248764),(1727,3173222820734921252885),(1728,508960090515759129),(1729,1139540462862188716),(1730,1842018980395655174),(1733,139100570288180),(1734,1013430876867567812),(1735,314474553042879636692636508204),(1736,9445881522749001416924),(1737,2535603286540910613948541442342918),(1738,77077544414117043821928500),(1739,563017029805056045),(1740,1153060608197492910),(1741,76774980719650129333895310),(1742,9408920468511067455663),(1743,110621398472192531379216462),(1745,508960090381574231),(1746,563000534513369133),(1747,131957436235919),(1748,47834259185671),(1750,65288709594692868797243445),(1751,123709353918617),(1753,828762948495523990),(1754,28412966872745217947246596),(1755,563012082338611285),(1756,116010826104884),(1757,572019281995890735),(1759,6510256205),(1760,7315521613),(1761,121502545199184),(1762,27204004159657838140555282),(1766,572025879535558743),(1767,88255274414892394825711620),(1768,8892371100950639321294),(1770,29319956398883712532529156),(1771,8255102998),(1773,1769943792292634630),(1774,138003474981060),(1775,1751930493294796804),(1776,100616321048628),(1777,53332153065494),(1778,307042983687550624507871477797),(1780,27203967239144241109311494),(1783,116561924366501),(1784,139103322169557),(1785,76776087812551869449257115),(1786,508960090381033489),(1787,314466089934835922396606816260),(1788,14429642806),(1789,77380587588826833874288800),(1791,454892702778163205),(1792,463893304023654407),(1793,21442624430087),(1794,14832804046),(1796,463924641380343855),(1799,5838675987),(1800,38085295852459622134136876),(1801,33539064520742),(1802,56628540219439),(1803,77380144799408472895103136),(1804,8117526728980210311247),(1805,1040457421293019176),(1806,38387453335714109019439118),(1807,38388006967750691788636218),(1810,37782658352987170354176022),(1811,4649011904371877331020),(1812,62129185644621),(1814,4575067280097163911190),(1816,311998672632244962616758673449),(1818,255033179546553311831286497284),(1820,131407545245776),(1822,7969961814928219381907),(1823,309510702520629220342969499668),(1825,76774611649632621593542664),(1827,1139548160517742780),(1829,314474552969038610054706028588),(1830,53332421533776),(1831,62127776063527),(1832,1139534415213011140),(1833,307043285955912527111399260236),(1834,414377898519330841),(1835,38386900045993434027507756),(1836,4648854256392002174998),(1837,11953940565911451246596),(1838,124809335447748),(1839,16118796218247631296296920847959080966),(1840,2535603291982183741980529763196974),(1841,490925348289355796),(1842,30829305680793252013326340),(1845,16980353230),(1847,999917878961954963),(1848,125908578640077),(1849,8449613206687674122437),(1850,311990209856341742286021501006),(1851,14698610901),(1852,9076622339214444511284),(1853,3542193746401240399948),(1854,247606143699950350403966803974),(1855,572024230469533775),(1856,69824827506767),(1857,572025875709927444),(1859,1783478785128718412),(1860,29140346839060),(1861,139103255052384),(1862,9408965508355497320620),(1864,391847256133115929),(1865,311990209856310214339448127520),(1867,572025878663061566),(1868,117661570228361),(1869,1148550411634647206),(1870,454892702644117512),(1871,9076870068535266394247),(1872,391843406902665236),(1873,123709488275664),(1874,7932924208294592192552),(1875,314474553005990655443782287404),(1876,463904850171043881),(1877,463901001410486280),(1878,101166076813364),(1879,454917993894682649),(1880,508929300431577105),(1881,9445881521099197178046),(1882,4990047236498757679472956892962879),(1883,8322211924),(1884,609138438975003871652071530521),(1885,14429642884),(1886,14647264289761727758386),(1888,1040453574210543748),(1889,38388006882153158119112748),(1890,132506252427473),(1891,9445746397715535364256),(1892,47832917008409),(1894,15436669071),(1895,33854018585813373099032620),(1896,56631426146372),(1897,572019281996062765),(1898,8892375605649576943782),(1900,55531914371117),(1901,69521425955105634350530710),(1902,463926292661051433),(1903,463922444504588329),(1904,34088551882759),(1905,68726725238869),(1906,1783478784793083972),(1907,4685756755037546512428),(1908,2576175537620538721078412552167479),(1910,62129789829217),(1911,4612194981816908029993),(1912,69827377856572),(1914,103365100068916),(1915,2555799030065094259274660068925462),(1916,572019281593335895),(1917,382843355748802585),(1918,103366643679372),(1919,48854727042712331440346837525182193668),(1920,55531042127892),(1921,2089231806845364757556692634509333),(1922,572010484828921881),(1923,563003286044237904),(1924,1148544913069760644),(1925,68723436593188),(1926,572024229798355023),(1927,3099363781346339233798),(1929,8302025743299115614368),(1930,309515537153829871254816047108),(1931,9261094287949012394078),(1932,68725584339012),(1933,68726255476821),(1934,8523571287),(1935,999917328870719671),(1936,14295687315),(1937,382819713698390024),(1938,454917444138770437),(1939,56631627161607),(1940,53331481591816),(1941,454917444944371744),(1942,14610393316862055637047),(1943,222657547345936),(1944,562996686625349657),(1945,8117540287062052216884),(1946,563017030879060045),(1947,572019280452378672),(1948,43985028849689),(1949,283753167957860360),(1950,218254735982601),(1952,68726725271643),(1953,68726724976693),(1955,55529901105197),(1956,572025879736991852),(1959,2515296119950563076736475346599972),(1960,62129789599789),(1961,9408924972111030304974),(1962,1040432131183337622),(1963,309501634506904309066553769988),(1964,118478493705750165850341382),(1965,9335178533711067709628),(1966,30829748429675369062522886),(1967,309519165997571786765207502926),(1968,563017031214809165),(1970,7268584671377546231884),(1972,1148557009375387855),(1974,62125561405457),(1976,123709555384516),(1977,995365344221339735),(1978,1031442526463271045),(1979,72846303851798961427906600),(1980,9076843046387410673871),(1981,558479892791279660),(1982,120410818740364),(1983,5369045009),(1984,8449590688689537269965),(1985,68725986926624),(1986,7933059319581545537686),(1987,55531041775623),(1988,56630687752199),(1989,56631426015279),(1990,1613961),(1993,69825498677327),(1994,391835709247488007),(1995,62128782958640),(1997,38085775490320789081276492),(1998,37936372719621),(2000,8523395679932775022742),(2001,1842020081853472772),(2002,38387933104204405648506956),(2003,76775645018628802216624176),(2004,84122438541352),(2005,463924643528065103),(2006,747680009971744820),(2007,508967237542346769),(2008,46245139234421806358503465),(2009,311990209745647764845791658016),(2010,138001327259700),(2011,1148550411634614455),(2012,1031445275377049733),(2013,30225285519868054475153412),(2014,68725584339004),(2015,60480052191273),(2016,9408979023553701331164),(2017,631422266376505425373113540633),(2018,1297059234885861385),(2019,68726724984891),(2020,558479892791304238),(2021,9482765964655509372982),(2022,120960977658043),(2023,37480722248671019093499948),(2024,11954053171846933282896),(2025,37480242588286357860892692),(2026,1819484489450373164),(2027,72846340961463739788607638),(2028,14228693133),(2029,68173345226776),(2030,558479892791279653),(2031,69826370838587),(2032,29138736037893),(2035,4686031508153813434415),(2037,558480992504234021),(2038,4686036006804967260237),(2039,207992666979528472166138044437),(2041,69825297096763),(2042,1148550411634647238),(2043,2576175538829464567721237097857100),(2044,9408695262138332397718),(2045,1783487578738401321),(2046,1783494178157273166),(2047,7674768860557446545543),(2048,16980353120),(2049,6509699080),(2050,563017030543646797),(2051,968391031698628741),(2052,563017029201076269),(2053,1085497268072390852),(2054,382836208453361669),(2055,53330877685777),(2056,563000536124137532),(2058,140754602909879),(2059,824257148368265256),(2060,572024230469304367),(2061,314474553079579449162203340806),(2062,563012082338209833),(2063,563017031214538760),(2064,689131017068421252),(2065,38388006891177951707627582),(2067,47834259185683),(2068,43985028685829),(2069,4563738631),(2070,69827377618952),(2073,628947897750361596845895303334),(2074,15089684372816524361732),(2076,270245117720600596),(2077,139103322218702),(2078,7010483408622471749767),(2079,1085498917339742412),(2080,9297717512285738139702),(2081,558499136124125238),(2082,105784551419031454325784596),(2084,34155954861285006192615444),(2085,9445818463007429484711),(2086,139104060399804),(2087,76473265985273360310304932),(2088,8191178622027588354190),(2091,139102516822212),(2092,7969822202790015082632),(2094,436900845532217353),(2095,972861642219077777),(2096,103366375186484),(2097,563005485268770869),(2098,4612149944720048955417),(2099,9408884439714383716527),(2100,70126146939162904421793832),(2101,72846340952451042572828712),(2102,17593863929873),(2103,1130507972356915350),(2104,508967235126427693),(2105,46732801155077),(2106,963154829515184409838279139332),(2109,72846562344935913623519272),(2110,15053115174631689027616),(2111,2576175538829316989266697464004652),(2112,132503634845736),(2114,1837523629185761284),(2115,279804675344778585276107866121),(2116,139103053717710),(2117,314469716712371345072197058604),(2118,846777893941313576),(2119,972895731307323525),(2120,62127776047141),(2121,15053052131385275007054),(2123,1736791),(2124,68727664943181),(2125,70126220757660545743331415),(2126,20771662167914422621367140965392244780),(2127,33853944789828779494457388),(2128,563005485335617581),(2130,968356942744461352),(2131,2843685335061080771429824441476516205403177000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24443bb8e150555 0x2cbc4b482511e7a 0x2e2c1b8838d11ca 0xf14028806701d6) (w 0x1b3c64989990a22 0x1a6c2318683091e 0x1c0442380e5000e 0x2174431843310c2)) (q (w 0x429a075c0bf102a 0x2eec400850b00ae 0x10cc075818f0322 0x394431885d102a) (w 0x1c36787010d36 0x24bc6294057817e 0x1dc00740e58a4a 0x3e0c07240eb80e2))) (q (q (w 0x12e426c8d9110ca 0x1b3c64989990a22 0x15c0038683091e 0x62a072c85d10c6) (w 0x1bb46d383ef214a 0x5de42e88630866 0x3b475d88cd02f1 0x239415a8c69180e)) (q (w 0x2eec400817706e2 0x2054072818f0322 0x1b3c02b885d108e 0xa3202bc0bf000e) (w 0xda2072c4a9064e 0x19c400838b0336 0x218c2198683078a 0x1c511881510ba)))) (q (q (q (w 0x20041c590a682ef 0x1a6c0bb818f0322 0x205442e88630866 0x1bd400380571446) (w 0x1b3c5dd805705fa 0x3f0427a83d680af 0x5de3418c491ed2 0x1c403b892d02c9)) (q (w 0xaec69885090116 0x584847814682cb 0x34141698cd5001e 0x1a0c254891d122a) (w 0x22c628416188c6 0x5e680383d7001e 0x75e00388d51029 0x7f60e785c90475))) (q (q (w 0x4cc09a87550ed1 0x5e2107c00708e2 0x102c75141798336 0x118c69f8683099a) (w 0x15e0038057094e 0x41b210cd089090d 0xfcc82b42278322 0x118c4eb8a7914aa)) (q (w 0x422402b869b000e 0x2334423422f800e 0x303c252837101da 0x1a0c11786270762) (w 0x8be02b800708c6 0x2cbc4bc8ee103a1 0x217c2e28172846f 0x180c313863b0baa))))) (q (q (q (q (w 0xdc40808c0f0ce6 0x10cc4328d9d046e 0x218c0b9c5a3000e 0x2fc40a884700ae) (w 0x1732117c85d045e 0x23344f6837103c2 0x189c1d884a501da 0xa3600384630d06)) (q (w 0xb8673d8da5122d 0x1c78485751739 0x15c23184a7148e 0x3a117c007045e) (w 0x12947fc83b705ae 0xbbe5098683178e 0x1c941d3857507ad 0x3c2fd815485e7))) (q (q (w 0xe241c183b714aa 0x1a0c5e382ef094a 0x556844869b08c6 0x552177cf3d0785) (w 0x8bc02b908905e6 0x2c611780b1000e 0x3c7a0aacb410ab1 0x15c23180b10762)) (q (w 0x8bc2b0822f000e 0xe9c1eb40b1800e 0x15d47028725001e 0x118c3418d091646) (w 0x2c600380b100ae 0x1dc04382b5016d 0x45c20f800f057a 0xecc0b8818111ca)))) (q (q (q (w 0x1a0c1d884a50c4e 0x118c0588627181e 0x15c31e800700ae 0x22c52b4057800e) (w 0x2c34043c8011686 0x4741eb84a50086 0x15c23186830766 0xf5a058c0070aea)) (q (w 0x19c292808707fa 0xf142ab84dd00a2 0x2de7c1848f0ab2 0xf5c75d8077010d) (w 0x1072043c80116be 0x30445018ebb11ca 0x2d0c15d80870142 0x60621084351002))) (q (q (w 0x11040508a210179 0x64440080870576 0x2c40c080b7031e 0x1b3c0eb88650aea) (w 0x15c0bb885d11aa 0x5dc432422f800e 0x2da179c007057b 0x19542108447054a)) (q (w 0x420436783d70be6 0x15d402b86831422 0xbcc423828d102a 0x93c00388d50b8e) (w 0x1e1c30d86831422 0x27b2152c22f00ae 0xa9442e42f3960e 0x20045d38086854b)))))) (q (q (q (q (q (w 0x3c05b818f0322 0x2c8c2ba80b10302 0x5dc43281610d9e 0x21740eb800700ae) (w 0x31dc4cf4087854a 0x2c630d81011582 0x404526816f07ad 0x3c17c81d30cf6)) (q (w 0x34245918575139a 0x93c0e3868308c6 0x186c2e387871422 0x5dc34182a5010e) (w 0xafa043c00700ae 0x3a6c2be8cab0406 0x9145aa8f42816f 0x15c03e822e82c3))) (q (q (w 0x5c41d4407d810e 0x21c2e384bc810f 0x1f437b83f70c62 0x15e003868300ae) (w 0x31843ef8405170d 0x1f60778b071c2a 0x2fc40a89bb00ad 0x2fe42e808790c6)) (q (w 0x2fa0b7ca231029 0x3aaa0bbc007057a 0x8c44308a3100fa 0x1f642382c31572) (w 0x6dc71286e51e29 0x1f41468dd110be 0x211c16185751572 0x18d402b800700d6)))) (q (q (q (w 0x1f605f817703ae 0x19dc02685870429 0x37e478f8c2b11d2 0x15c19882fd08c6) (w 0x136003807d1446 0xcc4026838b0f69 0x15c003807d1446 0x1f66348f1e809b)) (q (w 0x83a05fc32f0abd 0x26ec43140818102 0x6065e58b7a82ef 0x20602b806b0101) (w 0xf5c2be834d057d 0x1074766809f061e 0x118c34184a50316 0x66c5d39006838f))) (q (q (w 0x129468489ee841f 0x15d475d800f038e 0x20046b3820f1646 0x211c040818f0322) (w 0x8c00384630d06 0x1340eb8057091e 0x1c0b78081810e 0x2c345a1841c810f)) (q (w 0x12941c589a10776 0xb3c23186831bf2 0x15c24782fd0b62 0x1340408087000e) (w 0xe447b8404d90ba 0x129c02b81d71352 0x1362a18007009a 0x34c202bc30f0e49))))) (q (q (q (q (w 0x12a46804081834a 0x25d4432408788c6 0x21645c0886282df 0x365c5aa416f82de) (w 0x25d444f41c7931e 0x123c73a887483af 0x83e02684b907fa 0x218430289d31ca5)) (q (w 0xff427184e10866 0x10cc2ac820f0972 0x324a107c8591926 0x856219848f1d26) (w 0x19ec25284190b81 0x44c5098ea51282 0x8be1d88687064e 0x856026821510e9))) (q (q (w 0x33642db85c5109d 0x114c33c86030da2 0x274c2528e530f62 0x138c2708c25021a) (w 0x144434385a30866 0x1754730428d8972 0x22b434788412032 0xb0c252845317f6)) (q (w 0x8541468849021a 0x324c2ac85110972 0x168c34383b1045e 0x205421983fd041e) (w 0x11ac08380d6841f 0x3c041cd87d681af 0x8141df88f715a6 0x35c12741078ab2)))) (q (q (q (w 0xf5c107886281af 0xff4225416f82de 0x2db426d8525113e 0x10cc4cc8c9315f2) (w 0x134247889d10ea 0x279c0e186e4841f 0x5c02c88b91e7a 0x4d44ac8c250eb2)) (q (w 0x10cc0718af920fa 0x406a10acc930a36 0x289483f83c500b2 0x10cc4ba88730d1e) (w 0x8544cc8c930972 0x2c34155422f891e 0x3bb47a88d750efa 0x3e9c4378a8704ea))) (q (q (w 0x146c4cc8433009a 0xa3624782151926 0x36402c81d113d9 0x47c0978133108e) (w 0x168c1d8849d01da 0x144411783d7051a 0x152409284b51926 0x1b920e8c16f041e)) (q (w 0x279c3a98f3d0fae 0x16400b851b184a 0x108c1de8b3e845f 0x16411782a58aae) (w 0x5e09a8959002e 0x744438894d11c6 0x5bc092848f041e 0x2ac44be850082df))))))) (q (q (q (q (q (q (w 0x70c47b8857064e 0x3d442f387e50eb2 0xe6c1cc84790c76 0x6640868c530806) (w 0xf642a4848f0a4a 0x138c44f84db0a22 0x324c02684330ab2 0x5bc0268875104a)) (q (w 0x41c478813c83a3 0x40c7d483bf08e6 0x13642888199021a 0x1564081cc250ea6) (w 0x205464983d90866 0x218c42c816f03a2 0x17142be8cc4820f 0x17d404f8ecd1b06))) (q (q (w 0xa7456c819b142e 0x12747cb8c53101e 0x149444f805100ce 0xc7c5b6813501da) (w 0x134247887501c6 0x12d40b783d907a2 0x14442198549024a 0x324c4cc84b909b2)) (q (w 0x4401841d1820e 0x146c0aa8ec1161a 0x12e40e8828d042a 0x10cc64989990a22) (w 0x12d40b783d9091e 0xc60838549024a 0x21c444e894d002d 0x123c08381250062)))) (q (q (q (w 0x5e0b783d9009a 0x166444c8577179d 0x2b642f785c90a1e 0xff462983d70722) (w 0x138c44f852512ea 0x13424785590972 0x12dc7d9403191c6 0x69415d8081017a)) (q (w 0x108c2a5880f00f6 0x123c0188421086a 0x2842254031809a 0x69415d8081017a) (w 0x2cf4407889f00f6 0x155421084350846 0x21d441280310aae 0xc600b8635009a))) (q (q (w 0x40e2ac88e30205 0x41e19381130279 0x14a463282b301ad 0x664400807b0576) (w 0x10d40b7c42101af 0x5c40a810303a3 0x3f7456940318062 0x5bc2ab410391ee)) (q (w 0xc42ab8435102a 0x231c05e4031802e 0xc60188858817b 0x108c1eb8b6d03ad) (w 0x149482e416f87fa 0x2bc457a84db08fe 0xaec0cd8d3102de 0x38c026848f101e))))) (q (q (q (q (w 0x19c030805111c6 0x8bc4ac416f80b2 0x38c09a88e3091e 0x18402c816f054a) (w 0x216407188e3026a 0x66c69880bc82df 0x5c0b78030817b 0x1a3c83181c6802f)) (q (w 0x2f2018c5150a36 0x2f615d8d311502 0x41a0b7c04d10cd 0x1a2c18d82d71f52) (w 0x288405e41c7864e 0xdd44a886dc83af 0x2942117c103041f 0xdc41c38a7d1156))) (q (q (w 0x219442381c71e2e 0x63c4788205021a 0x15342a884d902de 0x40a0e3c4e3002e) (w 0x71c56a820f040a 0x5bc2a8854d09c6 0x288408341c7802e 0x41e0c7854f108e)) (q (w 0x10d421980d710c5 0x35e08385530842 0x35e4056839315ed 0xdd47a8864104ae) (w 0x1ccc36a886306e6 0x3e4c247854f0a2a 0x154c2198862815b 0x2b60b780d7015a)))) (q (q (q (w 0xe4c1cc84771081 0xb0c6c283bf1862 0x23c0e48be6820f 0x29c007897d049e) (w 0xf3c1ec83d7014a 0x42044328103020e 0x2961c983be811f 0x534047420f8062)) (q (w 0x2a740c3818b029e 0xdd41b9820f021a 0x1ccc1b886d30daa 0x123c288854f0a2a) (w 0x23e31a8f93031e 0x2b404781d10aa5 0x5c0e380d702de 0x3574383408f902a))) (q (q (w 0x3fc6bf872f0902 0x2b641982c31dc2 0xba206bcff3115d 0x245c1bb88b913c6) (w 0x136c0718bdd0f32 0x182c5c680d709c2 0x3fe06b8b8d04ae 0x153407f81d710c5)) (q (w 0x1340c788670aa2 0x1a2c6a281911002 0x330a07fcdf9108e 0x39542c28cd104b2) (w 0x219c07180ff1f26 0x49425a8017009a 0x51207fc08f0a92 0x4ac1e3839b0732)))))) (q (q (q (q (q (w 0xb0c2a884e31c5a 0x1afa0a2c9bd1162 0x71e419848119a2 0x26f44c68259028a) (w 0x38c00b80ff1162 0x2b541174017811e 0x2162047c54d09c6 0x181411b4017802e)) (q (w 0x51663e837301ff 0x95a07fc6d501fd 0x51407f864116a6 0x7462a08d4881ff) (w 0x13120ebc95f0b31 0x2f5419f851509b6 0x2d8c5938af50d2e 0x8741e383930736))) (q (q (w 0x75c2bb8c990b52 0x2dfc7768f510ba6 0x160455e86051366 0x75e00b88610866) (w 0x17dc4ba81d107ad 0x75c43141d18bea 0x75e0b780170b9e 0x1a3c21985b31b6d)) (q (w 0x263c7c98863041f 0x75c10ec4e311a6 0x3b7444941d782de 0x3f7c7bd422f9132) (w 0xa7676e885e851b 0xa7444686ff08e9 0x224214ec04d0a92 0xa7410e88971dba)))) (q (q (q (w 0x13400b81d7045e 0x20040e88cee83af 0x2b42117c54909b2 0x15642a98dbf0a2a) (w 0x8ba14ec4331f26 0xa72117c4330656 0xcac08f822f1376 0x75c42380170866)) (q (w 0x87443241d782de 0x75e431816f03ae 0x6dc4ca82050dc5 0x1bfc23a885e840b) (w 0x5c0eb8549009a 0x8741028890845f 0x5bc00b8433045e 0x9747a7420583ae))) (q (q (w 0x2fe42c88b330fce 0x418c0db83990dc6 0x75c00b8205111e 0x56c62583d683af) (w 0x27c6a481830a82 0x47c4be836d070e 0x41420adc9750336 0x11040508a070a82)) (q (w 0x413a0c1c19b023e 0x19cc7ec82650056 0xf12015c6cb02da 0x2012102c3bf07f6) (w 0x56c4ba83d70a1a 0x87644b88090306 0x2ff47ec897d02d9 0x17bc2be85c32016))))) (q (q (q (q (w 0x9760db86e2845f 0x17a41178def2015 0x1364041422f976a 0x8be199822e8107) (w 0x88a14ec1af06b9 0x1fb202dc05b03da 0x3fcc15689470cae 0xaa152c245048e)) (q (w 0x21940cc85e902b6 0x138c42f8abb1002 0x3b7442381d709b2 0x9d4156402b802e) (w 0xfc432b805b04a6 0x308c61284350ef6 0x31ec28a8dbf040a 0x29641bb42bd9066))) (q (q (w 0x1e3c3bc893f054a 0x1d0c3a487470f02 0x10d421581930e8a 0xac15e85530aaa) (w 0x75c31a801718f6 0x2192015c12502de 0x3dfc400821d0106 0xbaa041c4e30a96)) (q (w 0x361210ec2e9053a 0x1a5c10e84792056 0x1fc4041883f0cc2 0x18d45ee87a70f1a) (w 0x20e27084db09c6 0x876432822f10c1 0xe645cc8f470fcd 0x217a117c4db09c6)))) (q (q (q (w 0x63c117821d843a 0x20c28d84230aae 0x75c31a801709c6 0x20e015884702de) (w 0x81628a8f930409 0x81421580310439 0x5bc0eb86350332 0x974419802b108e)) (q (w 0x872018c0170106 0xc42488555031e 0x5c015808304ba 0x211c0b781d70c6a) (w 0x38c2148b088057 0x114c0624031902a 0x1a2c288811f093e 0x3f745a882248107))) (q (q (w 0x1614590803b0cbe 0x35ec72a80d708fa 0x124440a80e300d6 0xc47c9825d0106) (w 0x5bc423802b096a 0x75c31a80170a92 0x384c10d89b88057 0x26dc56988f70206)) (q (w 0x2bd442040318866 0xdcc58e8ea91dc2 0xb0c081808f0d2e 0x138426d84e3201a) (w 0x270c43140838e0a 0x35e2047c08308f2 0x1f746bf85d918a6 0x23c1cc8bd9045e)))))))) (q (q (q (q (q (q (q (w 0xac00b848f02de 0x3a047c4e109b6 0x1964658809f143e 0x200410b8d69021a) (w 0x7a43ff40c58332 0x35e45ee81af0e26 0x11e462984e109b6 0x8bc04180dd1afe)) (q (w 0x23c31a8867201a 0xac00b804d091e 0x1b546df8e528107 0x3e4c12e80311afe) (w 0xc621985530a2a 0xc44c78b87041d 0x7a470940319f26 0x23e56981031642))) (q (q (w 0x1b543698107079d 0x35e7c985530a2a 0x123c0b7803110c5 0x3765b284908063) (w 0x200461480a112a9 0x143427c83d7020f 0x31640a8199018a 0x403c21a839301ad)) (q (w 0x35c062886481af 0x23c0718d7f06e2 0x1c147c982fd091e 0x5bc12e80dd02de) (w 0x5c04180310c6a 0x53c20d402b8056 0x20e306880a8063 0x23e1748feb05d5)))) (q (q (q (w 0x2d543d183a318a5 0x3c2c57487e3036a 0xb147a18357080a 0x31626e84e5048a) (w 0x2f206bc02b10b1 0x60c0bc40bd8336 0x166a06ecf210576 0x309c2d041798b8a)) (q (w 0x75e15b85ed0396 0x39ca102c381135d 0x32c4007420f8a82 0x1f46a4421b868a) (w 0x1f60cd84690a76 0x6740c48d6307ad 0x7120c4c6f90a62 0x7160ce8c590dee))) (q (q (w 0x2514278865b07ad 0x2084636421d8df2 0x347456f844307ae 0x21742718864845f) (w 0x28f214ec85904bb 0xd6448b42a5855e 0x40e2157cad302fa 0x841d142bd86b2)) (q (w 0xb5e3438d08857f 0xe8c15f80df05d5 0x149c29684848637 0x61476684a4863f) (w 0x11a426b81510cd6 0xcf61cd8cfe8657 0xec42db84190271 0x393c70e41398d0e))))) (q (q (q (q (w 0x1daa19fc37504fa 0x3721a2c35706b2 0x2ea4112434d92ea 0xdb67c083d686d3) (w 0x1acc22b839316a9 0x353a1bfc47d0902 0x3b3478f867d008a 0x13f418f821c808b)) (q (w 0x1be41a44385894e 0x62a1c3c5051be2 0x3bf41274045808a 0xfb21cdc2a512fa) (w 0xe6c4be82b50392 0xd21cdc085054a 0x47c02240358716 0x79c13a8224808b))) (q (q (w 0x9d64cf8e8c83cf 0x15ca1d3cd07001d 0x13ec1eb43a9888a 0x33f21dbc52d063e) (w 0x3eba088c00f0222 0x1b821dec8011586 0xf4629d807d0572 0x232a069c0d31be5)) (q (w 0x5f41bb43ed832e 0x229c65f80df15a6 0xfbe3c187950a0e 0x147445385070e81) (w 0xfee79e83c487e3 0x153474388bd01b2 0x378c1e743fd8866 0x3dc569871b0faa)))) (q (q (q (w 0x3dc1618ef6881f 0xee4548441986b2 0x5e62be81788773 0x17142dc441b8ba6) (w 0x30ba20ec57d1426 0x16e445d89a10ce6 0x107e509838b1aee 0x71627f85750389)) (q (w 0x13dc352826b06dd 0x3f5a135c69f1efa 0x41bc080436f9426 0x3ea409e44439426) (w 0x111e6e18486827b 0x5a2225c8b91ef5 0x171c509831d202e 0x4f20b4c3270d12))) (q (q (w 0xc9c08581991e42 0x1ee03d80bc88bb 0x2ca234ca1b0ed5 0x417a059c4ad064e) (w 0x69c39081051a3e 0x242235cdaf095a 0xe7c43040918a6e 0x2d42ae439f90c6)) (q (w 0x2dac3d08fd0816b 0x2a342198fed184a 0x93c05a834688e7 0x2bcc17286ba816b) (w 0x19c05e8800868f 0x44007447580a2 0x224319865288ef 0x11e612582b90bda)))))) (q (q (q (q (q (w 0xe0a23ec27f0b55 0xe0e5ae8621133a 0x562242c54b16ad 0x119c007449d9536) (w 0x144c28b895a88cf 0x17141018c36893f 0xf5c4308ebb0762 0x142c6cc8975041e)) (q (w 0x142c2458fb9074a 0x12cc42f886508c6 0x129623189248947 0x226c57b812d1331) (w 0x121c1c884d9094a 0x2222252c463145e 0x118c25284870a16 0x15f43538218894b))) (q (q (w 0x207c40e88230b8a 0x128c42d8463094a 0x324a10cc2c305d2 0x2ebc21980ff16ee) (w 0x122c1c888951132 0xba444c8a7b08c6 0x34b40b540ff8586 0x166c24183a51a46)) (q (w 0x17142be80d30b3a 0x2212069c4630d0e 0x6b417e80d301fe 0x34e25986a912da) (w 0x22cc0b5c3751f75 0x224c4418145046e 0x7406983a5911e 0x34e16182e912da)))) (q (q (q (w 0x207420dc41b1de1 0x1a9a241c81f104a 0x3fc251c5c50afa 0x16473e40ff88c6) (w 0x21f44408af71166 0x6b43ec839101fe 0x128a07fc2c312da 0x3fc43b888508c6)) (q (w 0x34c3ec8e77061e 0x8644b681ad0906 0x86424183a50dfe 0xba40d6801d0dfe) (w 0x2222069c2c312da 0x121c44d889f1ee6 0x36a46eb845317da 0x12cc185827b1cca))) (q (q (w 0x123c00d80f71d22 0x25b400e858101a6 0x3fe16182e901b2 0x34c4498f051105) (w 0xfec3b540d381fe 0x514219823706ea 0x364431886701ff 0x3b9210cc2c305d2)) (q (w 0x137459285890f52 0xb0c46b8ef109ca 0x6f410c43a592da 0x205442e80d312da) (w 0xb540a2816a81a7 0xbac12c8863046e 0x22e407f416b8586 0x218c07fc0d90866))))) (q (q (q (q (w 0x2174433816b0433 0x91c0fd8e1282d7 0x1e14383835d0eba 0x9647168ddf01de) (w 0x91e7ae82f283f7 0x1a3c1ab849b068a 0xbac6ff825903f6 0x864179c2c3131a)) (q (w 0x9dc5bf416b82d6 0x10cc11b884312a2 0x1daa0b5c16b113a 0x5ac42e4219848e) (w 0xb0c4a8833e82d7 0x137473f87a6848f 0x35842ea876f09ca 0x205213bc68f06ae))) (q (q (w 0x21d2069c0d302d6 0x5ae45888691e0a 0x3fc01b8247011d 0x21f44348433046e) (w 0xed400b82c31e0a 0xde069801702d6 0x10b428884571971 0x357419e8ec108fe)) (q (w 0x21dc12c8d730022 0x6445889df05e6 0x21ac4458763110a 0x12d41618037110e) (w 0xac40c401181a6 0x4440d88170032 0x3d44630401181a6 0x14ac21981450c0a)))) (q (q (q (w 0xba406c896d003a 0x2c1c39e402b8586 0xd0c28a88cd0292 0x7434b8ad506e6) (w 0xb0c17480d912da 0xae0158862806f 0x11cc21981450895 0x11c443182c30a56)) (q (w 0x5c408402b8056 0x2dfa015c02b01a7 0x219a07fc9511c2a 0x96c226402b8056) (w 0xba400e80d918c2 0x40a0a2c2c312da 0x181463e82c30a56 0x3324824831a8293))) (q (q (w 0x65c7b085d50d62 0x5243478a8d1e92 0x1dac3d0814507ba 0x181463e876f0e96) (w 0x1dac31782c30a56 0x31f461882c30a56 0x95483841498c0a 0x31f40a2814902d7)) (q (w 0x221c44586050a56 0x205400882c30056 0xba416383fa8023 0xaac2f2402b8866) (w 0x3ca457b8191028b 0x1e9c01580d91e7a 0x1d043b9893f146e 0x1dac3b787710e1a))))))) (q (q (q (q (q (q (w 0x343c15586428057 0x10cc1df8b190b12 0x2192123c7070eea 0x91c73e401b8036) (w 0xba406c82e7003a 0x19a47268460867f 0xfee0e1874f0af6 0xcfc225c0590789)) (q (w 0xcfe219802b058a 0x1136305851b0dad 0x6c78384e507dd 0x113419f85191df2) (w 0xcfe219802b0d2e 0x1c4c73e8431079d 0xba406c82e7003a 0x2bdc2c48fce87df))) (q (q (w 0x1a3c17383ef00b2 0x3bb428a851b0cc2 0xcfc3068b8d2032 0x4b4529433f8866) (w 0xddc49f83c5079e 0x10cc38387130f22 0x21942858b7686ef 0xdda218c85b002e)) (q (w 0x1b9417680df0896 0x90c7a8860b2122 0x90e219833f048a 0x10cc4cc8bfb02a9) (w 0x1840108af6848b 0x6440a283be867f 0x1d643a982450eee 0x216c00b84710386)))) (q (q (q (w 0xcfc305860d0866 0x2ab40aa414585d6 0x8563058433042a 0x4c457b80cb06f9) (w 0xaac5a783be8197 0x33471487a70ef6 0x8540c880cb0256 0x182c3068433048e)) (q (w 0x24fc0a282eb067e 0x1a5c19a83370672 0x90c45c801b1ef6 0x32e30684330896) (w 0x1d0449f8a1d077d 0x182c065868f06ae 0x10cc12188b90c1a 0x3366e08b268197))) (q (q (w 0xbac0668589077d 0x406428a851b0cc2 0x10cc45c8f7b171a 0x1d02066cfdf1dda) (w 0x51634788ff2032 0x22e40658fdf019a 0xaaa065c4330486 0x19c79e86430eee)) (q (w 0x26640aa8f2907ca 0x22e400d84310866 0x32c06c80e30866 0x336305860d0486) (w 0x3cf449f901f122d 0x1a3c1ab83450e82 0x22e4306860b019a 0x32c06c84330486))))) (q (q (q (q (w 0x1e2c6e08c228197 0x22e47bd835d171a 0x3bb47ef81450866 0x10cc12188b90196) (w 0x32e433801110c6 0x2904786851507dd 0x36ec0158697058a 0x10cc22586051ea2)) (q (w 0x3dec3a08d188057 0x36ec7a8802b1fbe 0x219c43184330c0a 0x205442e80110196) (w 0xae7f98f7a8023 0x367a008c9bb0021 0x15542ab84ed0846 0x2c1c3e387f3184a))) (q (q (w 0x279479480e30faa 0x2ae40358b0916ce 0x4443140cb8586 0x142c1b287248023) (w 0x3a2c58480e310d6 0x22c483a89bc819b 0x21720a2c2c3201a 0x1e8c53040118022)) (q (w 0x2e1c121c76f042b 0xa8479d8cda848b 0x1d9c3a28196848f 0x2894071817d0557) (w 0xcde035868f048e 0x205219cc5410765 0x175415f40118022 0x1dbc73083bf1e16)))) (q (q (q (w 0x308c28a84e30f42 0x3e0c6498559184a 0x23e215fc68f0866 0x21940878471009a) (w 0x5cc425435d8022 0x1444354804d10f6 0x3e0c1fe41739926 0x5cc42389991926)) (q (w 0x216a0b9c01106ba 0x36940c04377809a 0x10cc161823701ee 0x1b3c2a68847170e) (w 0x441ae817306ee 0x139420c840e82e7 0x5cc4238cad09ba 0x441ae86cf06ee))) (q (q (w 0x406464810082e7 0x12cc087838b10c2 0x5cc3548011009a 0x266426c8c930a22) (w 0x2e74007418186ba 0x46c08a8627046f 0x1c042218c0f202a 0xe2c354810f0a22)) (q (w 0x2e411983e8822b 0x314439c88e90cf6 0x2e74007811b0682 0x40430985450116) (w 0x3c842ba880101d6 0x284c08a8cad09b2 0x12cc087838b10c2 0xd743548011009a)))))) (q (q (q (q (q (w 0x6040c8818f02e6 0x2e1a045c9bb10c6 0x3646ea40b994da 0x2c247c18299140a) (w 0x456214810191c2 0x2192045c08b10c5 0x60642d8173804a 0xd2c136812b1bad)) (q (w 0x36041e28513047a 0x145c0fc42998866 0x216c14c88628697 0x22c008804d06ba) (w 0x27946ed8f588023 0x22e161825f01ee 0x1094216845b1c4d 0x4b41e28cd30932))) (q (q (w 0x217214cc25f01ee 0x3640fb40118022 0xb0c75083511572 0xd762128bcc83ef) (w 0x326422d8a252139 0x76c66984991bae 0x20521bec0f71d22 0xa8c32140118022)) (q (w 0x3a1c5c38da50bb6 0x64c02a83530a9a 0xb0c16a80050e8e 0x262c81342a38866) (w 0x10cc16a89b703be 0xfa626e8da286a7 0x1d1438885db0f01 0x2c121f7c7430f7a)))) (q (q (q (w 0x1d143cf83ef0792 0xfbe34389d48793 0x22c21fec9cb0021 0x219c0718d7305e6) (w 0x124430440f90b2 0x2164480840e8093 0xff61fe80110092 0x103e2228fff07ad)) (q (w 0x171420e8e390b31 0x216a20cc6890afa 0x1d840cb43fd87fa 0x15240a28bd10e86) (w 0x12442c80e31612 0xff442d80111396 0xff61b28e50828b 0xa2424d901b0431))) (q (q (w 0x108e3478a2513ca 0x129c0ce84ff1465 0x65a214c6a90df6 0x8643a58d5d0482) (w 0x22cc0be898d0ede 0x3cba120c68f0936 0xc24732846f00aa 0x37c06c812713da)) (q (w 0xb0c347849b0482 0x26341ac82188483 0x10a442d421995a6 0x4421180488853) (w 0x35cc0244423828a 0x38c695813500c2 0x514214842310ea 0x90402444238022))))) (q (q (q (q (w 0x51400885490846 0x2162211c85b10ce 0x2c240718429998e 0x36e0be80da8863) (w 0xc247ab81e9116d 0x36c06c812713da 0x912221c2c31572 0x11c40358fe113e2)) (q (w 0xc7c692445788c6 0x3b453f8cfd0a06 0x289422183ef08ae 0x10c4035868f048e) (w 0x44253892b08c6 0x3b021f7c1450846 0x129c27f8a09063e 0x24ac1f788991126))) (q (q (w 0x440a28423094e 0xcde666833687df 0x289422180490021 0x115e035868f048e) (w 0x90e512806b0485 0x5f480686ef1161 0xb1c75e446181c6 0x2c647fe8af50d5e)) (q (w 0x393c01d84251642 0xa845a58a35036a 0x34ac64382070556 0x1184071817d057a) (w 0xfbc22b88751c86 0x51400885490862 0x167a0dac42300d6 0x6b42e982c786ca)))) (q (q (q (w 0x90c2be8f0b1e86 0x38c06c8f1510f2 0x1ac4708b090266 0x289415543ef90f6) (w 0x21e42be82c68557 0xd5c7858aed035a 0x81c0c78d470556 0x1ac347824707de)) (q (w 0xcdc43484ff10f6 0x2204347824707de 0x1524211806b036a 0x252a0a2c1450022) (w 0x3f9c212842d1f4a 0xbb20dacdbb045a 0x338a103ce891556 0x224440684ff063e))) (q (q (w 0x3b4c21084371be2 0x8b625386051ea2 0x198416287410db1 0x18140a4828d05d2) (w 0x41020dac549036a 0x15240a488591be2 0x21620dac1b501c6 0x8b410382ab81c6)) (q (w 0x216c30281b502d6 0xc620dac1450022 0x5ac103422d83fe 0x6d60da886682d7) (w 0x524103ca590e81 0x1a3c5128d1902fa 0x100484383c4858f 0x1a3c7b08a8d11be))))))))) (q (q (q (q (q (q (q (q (w 0x38c3028f490baa 0xd5c103431981b2 0xb1c0a4831911ba 0x1a3c5128a8d1a32) (w 0x440da854910ce 0x18140b54145828a 0x5ae6f888588293 0x103a0a2c3770289)) (q (w 0x5120dac0990fea 0x21b438442c78036 0x1c7c44f43198ebe 0x227a18fc48f1676) (w 0xcde24783b5004a 0x3f9c36c8fdf0e81 0x524332865d05d2 0xc7c19b860508da))) (q (q (w 0x5140088549058e 0x235c7af8ef08293 0x6d218fc5bf0032 0x3ac4948a010236) (w 0x200437d84ff1e42 0xd5466688471686 0x152474183f1063e 0x97c433817d0d52)) (q (w 0x28d208dc01910b2 0x1dac7fd81971eda 0x4c407883190e8e 0x2c2415e8ea11f2a) (w 0x152408d806b036b 0x3a0c103411b82fa 0xdf4433817d1a32 0x440a485490236)))) (q (q (q (w 0xd542eb411b828a 0x3d4500849714c2 0x643d083190066 0xce03580d901be) (w 0x28e43ea81292109 0xb1c302894f182e 0x37c0a28019066e 0x90404541498236)) (q (w 0x90605183c2840f 0x160c1f880f52035 0x90215ec68f144a 0x1caa163c019203e) (w 0x406c3d5876b0bb6 0x1a3c51280591e7a 0x407c7fb82c68633 0x6410382bd0632))) (q (q (w 0x12ea103c5bf0d1e 0x90c3e282c50f76 0x37c00c8245058e 0x407c1238a250b7e) (w 0x398215ec68f00d6 0x175478a84991e82 0x1ac123901f057a 0x1a3c06c80df040e)) (q (w 0xa6404542078b7e 0x39ec21283c48117 0xc4a123c01908a2 0x904349842d0bb6) (w 0xd740358019058e 0xaf625c84988533 0x11441ab8af3122e 0x81c43343139e2a))))) (q (q (q (q (w 0x46c0a480110a92 0x421c1634207828a 0x16fc4a78f1d072e 0xd1a163c0190d1e) (w 0x175447d8c5713fa 0x298218cc0190af2 0xb1c4334295852a 0x37c06c8149040e)) (q (w 0x43a08dc1450236 0x5260a2811b02e6 0x10dc66483910831 0x41a2103c80110be) (w 0x1fc2328987056a 0x419c3138e99001a 0x171420e8e1b0b7a 0x284c340857d13ea))) (q (q (w 0x1fe39482e8801b 0x14dc1c589b11401 0xad61aa81a909fe 0x3442f85d500fe) (w 0x97c16f8861108e 0x43c0a2848f0022 0x2a5a006c1490236 0x1cb43878f430d56)) (q (w 0x200410380550baa 0x1b3c045884710c2 0x22c42340558a92 0x3192045c5490d9e) (w 0x11140758529016a 0xfac2ba838b1e42 0x940d484ff0a6e 0x1540458861021e)))) (q (q (q (w 0x4400680df01b2 0x360a481450236 0x156035817d0369 0x12543348cbd0f6d) (w 0xa64348845b11ba 0x2d2c74e82e505c6 0x4ca045c0df00d6 0x2d603580f703ee)) (q (w 0xcc1a1879306f1 0x9141ab82c5097e 0xa641e586910486 0x37c1ae806b0032) (w 0xaa405a82a1054e 0xc4a019c0550116 0xcc57681b70baa 0xa9c1508ac309fe))) (q (q (w 0x15406f80d90116 0x1524006806b06ba 0x46c08786cf0022 0x39ea006c149028a) (w 0x426473d40339932 0x375c46e89cf0c0e 0x6424c84971472 0x22e094829480ab)) (q (w 0xca05ac37d108d 0x27043328bbf17f6 0x2d415a801905d2 0xd5c17040338a92) (w 0x116c30386092132 0x28e46eb80550cce 0x22a02ac019092e 0x15401980df0632)))))) (q (q (q (q (q (w 0x4416f80190a92 0x52408d810f028a 0x3a006c863001a 0x354c2c5401185ae) (w 0x1c1422140339d5e 0x229c76788fe80ab 0x10bc1e040b58e82 0x1012087c9ad032e)) (q (w 0x233c3ea8b870fca 0x1eaa08dcea106a2 0xfc4283851f072e 0x7946c941298ed6) (w 0x2d2c11282e505c6 0x1ac2838b510a3e 0x1f8a0a2c68f01b2 0x3d0c20283e50f8a))) (q (q (w 0x46c0358245016a 0x12620a4c14501be 0x3c542288f0b1cae 0x5144158149036e) (w 0x51606c80df00d6 0x23fa0a4c21105fd 0x297448b81b594b2 0x101c78e83971d06)) (q (w 0x369446d41e582fa 0x39ec1208667170e 0xf3c06f823d1f46 0x3c741cb81e50f56) (w 0x541e141f7880e 0x5647b86231aba 0x220a006c00d1029 0x6446ff8889176a)))) (q (q (q (w 0xb0c033813503f6 0x23dc0d6898d15a6 0x25e4709878883f7 0x200415d823903c2) (w 0x23dc12c81ad03f6 0x21720fdc5c715a6 0xf5a103c0672006 0x109c5a1897502ca)) (q (w 0x81c400885b10ca 0x21ea0b2c00d10c2 0x21a2108c885002e 0x7ea11cc86b002e) (w 0x84411c80e3065a 0x596423800d02ca 0x272c0fdcb3b10fd 0x3abc49d421182ca))) (q (q (w 0x21644cb885f0902 0xd5437c8bb5047b 0x219447b81ad15a6 0x14144ba81888483) (w 0x90407188730313 0x340fd821110c2 0x26ac240421182ca 0x38c0ca84d90666)) (q (w 0x21447e58df11092 0x1524108884b10aa 0x596006863502ca 0x65644c804d10f5) (w 0x5960b2816f03f5 0x81c0fdc34d1001 0x8460b2800d10ca 0x216c108801710b9))))) (q (q (q (q (w 0x3bec1aa823c8423 0x8f642c899701c6 0x3b5437c903b0692 0x219400685c71426) (w 0x59410888610ac2 0x3f346e8416590b6 0x299c63b8e05049e 0xf5a108c2d90afa)) (q (w 0x6c0b242418a4e 0x17a41b2900a82cb 0x49c4bd8fc88487 0x217c5ec89f71d3a) (w 0x1c1403586350196 0x9544b240cb908e 0x1b9406f812712f6 0x26d44fb8e9d03d2))) (q (q (w 0x213450681b717b2 0x3406580cd1106 0x3202065c16500d6 0x1b94506806b11c2) (w 0x17c458740cd836e 0x142c3cd831d02b6 0x6441988df91002 0x217c50681e1019a)) (q (w 0xbf400682430d0e 0x90c065885d01ae 0x216c4308165001a 0xff4121823c8197) (w 0x2184065885b0df2 0x5bc4328165001a 0x392a00dc01b10b6 0x2c7441f86150a2a)))) (q (q (q (w 0xfea065c68f1f06 0x235c06f80d90aa2 0xb0c3478ad312da 0xf3442940cd9166) (w 0x8620adc7a90f5a 0x19a40ad800301b2 0xd5c1a282490f62 0xfd43f480cb019a)) (q (w 0x1a3c24d88b30586 0x1fac6ed83dc8007 0x22cc06589e50fd2 0xe92065c68f0936) (w 0x336077812705e6 0xf146118401107d 0x8643f9812d072e 0x23341b9846f0ee2))) (q (q (w 0x33606580cd1fc2 0x11c406684710005 0xe347849b1166 0x26f4271898d038d) (w 0x22cc001823901c6 0x33634382108007 0x2b542ef84b92045 0x56e7a18b8706e6)) (q (w 0x21720b2c7f70431 0x3431a801b0006 0x5be6e28b248007 0x71e1ac85e11de1) (w 0x3dda001c003108d 0x9c400781c900ee 0xdbc7908801056e 0x171c17e8df9040e))))))) (q (q (q (q (q (q (w 0x33441bf41c990b6 0x38c2718e831f26 0x18d443081c90472 0x34001885d0d1e) (w 0x15406540038036 0x2d202ac06b1056 0x20ac0db89b51e16 0x15442340cb80d6)) (q (w 0xc00d800d0c6a 0xb34112405590ba 0x3120e4c68f16a2 0x20ac05a8b8711a6) (w 0x32ba108c06b0392 0x3c2c7a181ad0ba6 0x20ac06580b51106 0x844442806b0392))) (q (q (w 0x6c17e82118c6a 0xe0018055001a 0x15642c90731ae5 0x1540ad82ab02c9) (w 0xc347849b0a92 0x216c00189cb0036 0x306c2d04055908e 0x41ac0e585ed00a2)) (q (w 0x217c4cb803282b7 0x28546fc836f02b6 0x272c42c85c705fa 0x6c006885b10c2) (w 0x36a019c0550006 0xb0c55c885901c6 0x212479880b480ab 0x20ac31a89cb00aa)))) (q (q (q (w 0x6c006885b0392 0xe019806b0006 0x1f6c2bd897f0cd1 0xb140be8b87080a) (w 0x20ac34780cb016a 0x3431a806b0392 0xc17e80330036 0x1d2c02c810e8007)) (q (w 0x1c3c701851f0d32 0x160c4f6849908de 0x3dc74880df01b2 0x1a3c782825f1166) (w 0xce001801b108e 0x156741817d0169 0x217450a85c72135 0xc05ac2fd10c2))) (q (q (w 0x4a2065c033001a 0x299c42f87f70e12 0x3b407a80f106de 0x5f474185c705fa) (w 0x112415d8c6481b7 0x4c402880671002 0x20444308f2101b6 0x2ffc5c340db891e)) (q (w 0x24cc47f40f19e86 0x30042bf410f8e82 0x147c078810f06b2 0x229a078c68f0a3a) (w 0x43e34488f51d6a 0xf2094c17f0b71 0xf641e787d5197a 0x23fc1eb827b0502))))) (q (q (q (q (w 0x4a406f86030c3a 0x147c078826b08ea 0x13fc08785110a3a 0x171c34480db033a) (w 0x644308a151022 0xcc17e80cb0a92 0xc247801b0d52 0x842019c00d0c6a)) (q (w 0x15201ec6350236 0x1ac0e48019028a 0xcc01e85490236 0x3431a80030036) (w 0x2df47ae83068007 0xf61bb88668067 0x13444540558006 0x19e460e40cb90ee))) (q (q (w 0x3f0c75c85450a7a 0x186c34085c7000e 0x36c20f884681b7 0x21842e386810c36) (w 0x154247800d0966 0x36c074886081b7 0x36e001800d10ce 0x2bba078c5370389)) (q (w 0xe45d1410f836e 0x170c0078f790142 0x5247908f530afa 0xe2c198880110be) (w 0x43c3408007001a 0x4540c78191170e 0x211c42e806b0202 0x46c247886110ce)))) (q (q (q (w 0x36c31a800300aa 0x214201cc00d0036 0x211a080c8990122 0xe408088671f6e) (w 0x6c00686350236 0xe02a80db0006 0x6e08183dd1e59 0xf3c61284bb0aa9)) (q (w 0x6c06c87d50e12 0x14ac1448c5b1e56 0x6e161857918be 0x2cbc49f87af19d5) (w 0x40c04782e90fee 0x3b644b640398586 0x23341b98c61037a 0xe406f80d9024e))) (q (q (w 0x14ac2bc801b18be 0x189483d401b8586 0x200421082bb0cb2 0x15c1c88baf078e) (w 0x142c2f484750916 0x6c432885f12ea 0x3400b847108c6 0x6e42e885b0006)) (q (w 0x211c00b8b0d03f5 0x6c006885b10ca 0x40045fa401b90ba 0x35f4432816b0a92) (w 0xc006801b10b6 0xd5c01b401b807a 0xe61618f02806f 0x315c334845f11b5)))))) (q (q (q (q (q (w 0x3f8471a86230af2 0x14ac459868f0072 0x1c644c740558586 0x37fc1e3842b0aa2) (w 0x154583812b1aba 0x14ac3b5803907ba 0xde01b88b30586 0x2c1c0958d5d0785)) (q (w 0x5f43b5805507ba 0x15645982c30a56 0x2d841f2860f097d 0xd5c7a18b8718fa) (w 0xe602a80e30072 0x1dbc3a08b1f114d 0x3e0c4d6809480ab 0x18440da40578856))) (q (q (w 0x13740b78160811f 0xb147858f43170e 0x1eac05182ee812b 0x3c340e38d9709ba) (w 0x15c06c80df01c6 0x23c04a80550d1e 0x15c06c80e31e1a 0xdc01c40558d1e)) (q (w 0xde161852b1166 0x200415d807d01b9 0x216c2d18017044e 0xe631a8037108e) (w 0x229c3e5860f2089 0x15e3a0876f11fe 0x3e2c1aa866505d1 0x18446b788ff03ae)))) (q (q (q (w 0x217c2e4805704e6 0x158442c9065033a 0x211c42d8df90a62 0x3a0c0be8635006e) (w 0x217201cc03910ba 0x38c02a88590ac2 0x216c01b88470072 0x6c001800d0c6a)) (q (w 0xabc2f18c3e8037 0x314c1e3842b0aa2 0x35740308dff0fca 0x5f463087710512) (w 0x2b4c47b82590586 0x6e00d803c806f 0x1c3c79e835f14c1 0xe63b7876b0f46))) (q (q (w 0x15e00c81e51d6d 0x30cc24c860f1cbd 0x3c7470785190eca 0x1f40fb8eb680fb) (w 0x215202bc01900ae 0x1d5c403407d9606 0x1cec38786650af2 0x4bc09a80f500c2)) (q (w 0x2192047ce0f117a 0x296401b409591f2 0x2baa01bce0f1d22 0x36e4e082e90a9a) (w 0x842a78aeb05d5 0x37603083c3078a 0x1c0c3d1805914c1 0xa2a080c74f0eae))))) (q (q (q (q (w 0x169c2d584970076 0x70c17586650cce 0x37408083590077 0x5f401b871701b6) (w 0x383c00c86351d6e 0x38d201bc08f00ae 0x23dc5698fe104b2 0x23e0be8e0f01ee)) (q (w 0x19942d3828b0b55 0x8417682eb06b2 0x5f400080610786 0xd64731807e8003) (w 0x1c5c00081010076 0x383c00c817d011e 0xcdc048807c8003 0x401b8b9103e6))) (q (q (w 0x602b848f0c6a 0x296422d8bcf03f1 0x76c66984991472 0xde70780f71d22) (w 0x116c201847d03f1 0x126424b8a390cc6 0x376c049403b9c1e 0xdc01d80f50116)) (q (w 0x18d402b800101be 0xc006801b0032 0x19947f982e88003 0x6e32b8be31752) (w 0x6e00d802b0fdd 0xae0d78e891695 0x153c00d817d1d85 0x4c45848227179a)))) (q (q (q (w 0x1ac0f38d650056 0xba43328be28037 0x2bc11240378fde 0x19a43a685a5032e) (w 0x237c72d84c10f4a 0xcec7f98ab913e6 0xa347bd860f058a 0xdc00d804f1612)) (q (w 0x4c40158d6503ce 0x26a45e683db00d6 0xf2c38c8f4080af 0x1b643e5860f0a42) (w 0x1a3c3b787410db6 0x6c01b805706ae 0x4c46b281e7009e 0x11200dc02b00d6))) (q (q (w 0x6c01e40378a62 0x4001800d0c6a 0xc6c5ed82ac8037 0xf0c21a865706be) (w 0x3ca416281551632 0x1ac0f38b670072 0xda201ccc7b1aca 0x1eb4334405795fa)) (q (w 0x1df4156865680c3 0x29843ce87a50e06 0x2f342a78ff315d2 0xe40c88057058a) (w 0x36406f80e300aa 0xe66b2806b03ce 0x2bf43b78a0d0429 0x36406f80e300d6)))))))) (q (q (q (q (q (w 0xe4071904280ab 0x1f8a01ccd650c6a 0x2e1c5748405042a 0x154162803906ae) (w 0x79c06f80e30c6a 0x1f54842403980d6 0x6bc1308e011792 0x1ac06f80e30072)) (q (w 0xc006801b007a 0x3b1c42c401b8002 0x232c5c8818f1afa 0x3c7428c83cf03ee) (w 0x276428884210032 0x2f3445289a907b6 0x13ec1a780ba8073 0x216406a8685004a))) (q (q (w 0x2e4403e8b15066e 0xfb202ac48f0c6a 0x5f438c874d053e 0x211462e87e51696) (w 0x6431a805514b6 0x13c713802b07b6 0x3234584802b0a9e 0x26a41ed89d90a22)) (q (w 0xae01c8bcd114a 0xac06f83630115 0x22941ed80390076 0x6c4d48019179a) (w 0x3431a80030002 0x2b4c12c88f68003 0x600088148007 0x114428f85190d31)))) (q (q (q (w 0x54c3f0871b1dc2 0x540df876b1b1e 0x126c47b817d15a6 0x3574814400d8d1e) (w 0x20fc3b58a1b0802 0x1a3c24d8ad50932 0x3c2c7f78308802b 0x428200dc2c306e6)) (q (w 0x3f4725402b8af2 0xe678e8397080e 0x197432f8fab106d 0x3e46d2877f0376) (w 0xb0c7c4800312da 0x40441df400386b2 0x25ca01dc42b09ca 0x1dfa027c68f2012))) (q (q (w 0xe16180031bae 0x3f1202ac0c5170d 0x24cc3b38b950e8a 0x14646e6805508aa) (w 0xa3a02bc0190c02 0x170c21e8ced0706 0x1dba03fc6f71ea6 0x15600c860100aa)) (q (w 0x58403481e7122d 0x236a047c3970f66 0x15404781b71e16 0x3c7420383970f4e) (w 0x296c62a40558032 0x1e9400c8719160a 0x12bc1e2408f8ee2 0x23c21584e5077e))))) (q (q (q (q (w 0x2a12047c76f0e96 0x1394242852303da 0x640be8b871e16 0x13c03487b28123) (w 0xe5c02a802b1056 0xae00c8f1d080e 0x15643e804d1139 0x2afa049c00710e9)) (q (w 0x31e413b40bb89ca 0x3163478a2515da 0x35655486611449 0x2a60a681170151) (w 0x23206ccbef19d1 0xc9c699408d834e 0x216c000808d0002 0x10041df408d90c2))) (q (q (w 0x236046885c81b7 0x5040828079028d 0x206ec001064e 0x14cc06c40df821a) (w 0x239c82c40d9887a 0x23c40b4810500f2 0x442e84ad024a 0x123c4088863108e)) (q (w 0xe5c72b40e3811a 0x126c3b387e9002a 0x6c459800d0d1e 0x400c8125001a) (w 0x2194071808d1166 0x123c408808d004a 0x2cc000400d811a 0xb200ac85d108e)))) (q (q (w 0x1a3c27f8daf0936 0x217c43288b3181a 0x40d082c3095a 0x54046885d004a) (w 0x23400c8859001a 0x560748866801b 0x36bc00dcb8302d9 0x30341aa81a709fe)) (q (w 0x4256885f10ca 0x24c012801510c6 0x23442e8019001a 0x4fc68f8fa8801b) (w 0x344fa81a111b2 0x36000885d095a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,37782732284079753585336344),(2,36264914493380496962117746860115997359175792525316),(3,2089172),(5,127008962437172),(6,8523355084855978663976),(8,8523395679382683140228),(11,968390474627194920),(12,712789),(13,1026941674541514912),(17,8412152194057900466201),(18,16980287575),(21,38388006963242692638056489),(24,932349589020999830),(25,20937409890438213715186062860912754694),(26,9408924967160140472465),(27,69521536631052732615360553),(28,4686036001306335174700),(29,68725986926652),(30,1032278),(31,9076770979996406718599),(32,1085493414545752104),(34,69521425950588290358050857),(35,72846304058972241673969799),(36,8855450583504444506166),(38,2089175),(39,4686035998007800274989),(41,9408758316381741719697),(42,131949851967574),(43,21104030011615395928536477716965564440),(45,56627600588807),(47,9408924968811555815614),(48,990388907281792193805437779986),(54,31133049948863736154619920),(56,79723788034088),(57,84121834545192),(58,5172611201923062654970348990144564),(59,79723788017704),(60,84121834528808),(61,1085487367232561192),(62,117659959001142),(63,77077913371533560996610089),(64,8892253978218906919048),(65,572019281592967209),(67,118211795853465),(69,30226355602150668967780356),(70,459419944321720360),(71,170159794741746027057548207093927794515992),(72,20771276769945814154376571964360949783),(73,14228111444),(74,14362312788),(75,247604632505741808273891450901),(77,9408924972111030395086),(78,65894131807253458274287751),(81,30226466282644251840389124),(82,5704908877),(84,67103352950413652403552390),(86,27808467073957205939494936),(88,42374254142003659302199251840791838760),(90,72846045597354987298152488),(91,631423777865821340842898915368),(92,7969952814323684827189),(93,1837537373954220110),(94,1085487366695616552),(95,9335011868083422134313),(96,59380406648917),(98,38388006967745193424887849),(99,3099426816347825291268),(100,77077913330979720786182196),(101,123153758814294),(102,8892371100950437994536),(103,69823915677937673894011027),(104,8560320698772660527156),(105,116554742538280),(106,563012079385419817),(107,118211727859765),(108,77380661380308928101621967),(109,69827377619012),(110,972878135563821096),(111,14429642805),(114,69521167687164059169529896),(117,80274080735272),(120,140203907621077),(126,38388006958739093010702380),(127,4169428084749983195183),(130,100615582834820),(131,64987400675171622221717520),(136,609131789255712106652380577924),(144,968374534258720808),(156,574474002033395903087248875673),(158,6789122479188201324584),(169,119989651124386389173518340),(172,47832917008406),(174,84023517582453021866131474),(177,14942245535912384790553),(185,14295203927),(187,131947905228825),(188,1062976521021718568),(189,52232909922324),(190,68723436593172),(192,14363041916),(193,1085485721589309585),(196,139104395993303),(202,126452293746774),(230,90718635196456),(231,125905154768936),(232,9335119980317231210641),(233,138000320208948),(234,125905692565556),(236,125905155432500),(238,1026915284114505769),(239,20770952211765379494974515999617990660),(243,572013780679335944),(247,18740600954530314533937159),(249,4649043430118823223321),(254,72846230033291969760231464),(255,100617059360808),(256,96218475716648),(257,127005338427432),(258,9076626847213527859350),(259,15032590353),(260,127004801294376),(261,968374537145409671),(263,1031446924644491461),(265,819750800901324841),(267,101717039816745),(269,828746454143221905),(270,76473450434700800018809047),(271,135802035404852),(275,53327991832593),(276,1035927975692148761),(277,40878588658345834333469803795362250777),(278,74355948497810652570968104),(279,9408924968811891458263),(280,562980193548214313),(281,128105521225768),(282,128105520898088),(283,8043753310768690512006),(285,8560081975006121230376),(287,8892371076208741384232),(288,1013432526134952140),(289,9335137995816190681113),(291,309519165702423881585854701576),(292,220455974060076),(294,490926998093725742),(299,34156213048129349400985616),(302,138553498247253),(306,8449626720234194182304),(308,53332421566486),(309,9298158932677709004853),(310,14610384318460303433760),(311,138554371768461),(314,9408911456361258533036),(318,30239925592079),(323,77078282337941882249027756),(327,77077913371533558714646569),(329,563005484463267876),(331,1148513572759175208),(334,138553499222109),(337,1405117107468304213576655970871203022506303512),(338,6457081081462711713832),(344,132503030849576),(345,8892267488468502978696),(349,132503030603816),(350,51133398310934),(351,2576175538829316912683510613245984),(359,12282388532),(360,12550823988),(361,7969952790685661167656),(362,508960087898234885),(363,1040453574143393927),(364,1085494519158989007),(365,990895282853126277),(366,9408839364679943987252),(376,103916265316404),(378,103366442500148),(379,101167016476724),(380,103366039732276),(381,103366442385460),(391,1031444175731146949),(394,2662693),(395,72846340749789057327202344),(401,101717106917416),(402,101717107744820),(403,101717107744808),(404,1031427681109983284),(405,69521536662593875073040534),(407,101717040627753),(409,9335137995816192155860),(412,1108003719927685255),(414,46734613094405),(415,508960086690045957),(416,1040435979809603719),(418,1783494176009527342),(421,20937612838340042663089264879772835858),(425,2535581004224998536391725387423768),(430,62127708905497),(432,12550701108),(434,13220782105),(435,9076816018191838306356),(437,1139534411521425460),(438,1031444175865422030),(448,12819292332),(450,9335137994716412043477),(451,9335137994716412043304),(455,76774980719648480066453646),(459,8523849805),(461,626470203692441297535418540072),(463,1080990362929733719),(467,972895730904744068),(468,77379554490088415019925649),(471,69822255308792517060386856),(473,9076798001593970188423),(475,8449622218285310992597),(476,5192928279894472799186767297429638),(478,8855085735856715866153),(484,48020917240859311758458829888402620457),(487,224306412503116),(488,72846267120461842346066065),(489,1080947483116642342),(490,125906362728488),(496,21103705443539299784353635982117109780),(497,170159960874955659905719694355698410659865),(499,9445872497403912028212),(500,563012082338586711),(501,1148544910317723688),(507,1148541614467752086),(508,572025878931587117),(511,508967237408383021),(518,563017030140862524),(520,7637744768020833730696),(522,8117414167029421744180),(525,69823915430190760080146472),(532,15101255764),(540,508966138030661649),(541,6788964831207722025012),(546,123709689569425),(547,7969952822018387460176),(549,5368913927),(550,572024230469443663),(551,125358822826131),(552,68726255362056),(554,37782510954677715259981856),(558,117110270533672),(563,1026939476591558788),(564,26296276646654006083641348),(565,1013427026428895377),(571,9798991877),(572,5192925804921125558695574080061585),(578,30226724586609126750715980),(584,38388006963241044042039381),(590,77380661294669607016521750),(591,311994743623349234970693132364),(592,9076770979995400216723),(600,70126147164364874680680500),(609,1135039063399112893),(612,1139536611752910900),(615,27808430148951558582378502),(616,3136171686807120019475),(617,140754468642868),(618,74357239914028594581651601),(629,8214690364031415881901383115702304),(631,77380661308244186030014624),(635,120410818969760),(647,1085494519158907076),(657,3099219650765100589062),(671,1148538862936662068),(688,123709488275639),(689,990895282383364229),(691,8707908163811157508148),(692,9445881510103005716521),(693,76473007717344430653481012),(696,8560320664683168636980),(698,17114554581),(703,68727664771117),(705,69825095983126),(711,2576116113173590456006625907064838),(733,68725181653069),(738,128108608659496),(739,132506789404712),(740,132506789388328),(741,70126146885093315647807548),(743,131957033582633),(744,4990027426739226818096372852605060),(766,1044961018638082147),(768,572025878663061551),(777,17114587340),(780,20937876514619975096159613612529664041),(790,1148555360443424943),(792,9445818456958974992544),(798,127008694264021),(806,51682885427219),(812,139102986289297),(844,237713202851774116047855476780),(846,1013427024415604872),(860,74355948493304302285168775),(862,1157564209300963380),(870,20605326101997283227819880855571382316),(879,76171182113334438943686696),(880,999899734134145169),(881,55531511914532),(883,69823915254531130474790952),(886,1153061708313116862),(897,213856219611140),(898,571987392802971689),(900,218254266122244),(902,213858904293420),(903,222652312633348),(905,224851335888900),(906,69823399006939383589814312),(907,311998672964313385240023711769),(909,51682885427207),(910,882795696649994373),(911,572013783363805209),(913,79172421058601),(914,120960709206212),(915,3252501),(917,572024230469533743),(920,3252503),(922,1153060608666992819),(923,172884213550892417266390405701732030316568),(933,3318049),(934,3350817),(940,3350821),(943,3252519),(944,125901665017873),(949,217707194990636),(951,222105241501740),(960,216060075294796),(979,222657145061452),(981,217709342736460),(988,216060880781411),(989,222108194734179),(993,558508482442772561),(998,544757995795569096143755452420),(999,77075810226494035533922327),(1001,3285359),(1020,4685981958111276490793),(1021,495452589698572343),(1022,4888650045273899197649841059971124),(1026,990904630581076113),(1032,1753300),(1043,4685981958108659130390),(1046,16980090932),(1047,4685981960860659916841),(1048,9445881516150320717996),(1050,5192928279894509769247105644683286),(1053,9445872499604612448308),(1054,125906028175412),(1055,110621398517234025747955790),(1104,101166680678452),(1107,69827377741886),(1113,572025875844210733),(1114,56628540129302),(1116,62127776178221),(1119,69826572509246),(1120,563012082741321796),(1121,21104030014089462360109902238228889646),(1126,34088551882774),(1128,572025878461775924),(1131,69827377725500),(1132,10268893316),(1133,38387195256956705952972844),(1134,68725852823612),(1135,3542202753600629358668),(1137,53332018831392),(1138,17114325164),(1139,10805780576),(1141,1842018980529963033),(1142,16624648652234798334525444),(1144,101708449775640),(1145,6789226047682825166935),(1146,69827377872990),(1148,16980295764),(1149,62129320009807),(1150,101708315557912),(1151,69827377872958),(1154,135802304004148),(1156,77078097730863163929305140),(1158,8191327264454791602311),(1159,1139548159443697773),(1161,9445872508951536042172),(1162,101715093651496),(1163,3320765255823988736044),(1166,120960709206169),(1167,9408668240540568223894),(1168,8191286718313780134033),(1169,140754468692020),(1171,247725470450524196),(1176,117108055892020),(1177,33854018585804027250196524),(1180,56631627382820),(1182,123709488152729),(1183,69825498669118),(1191,69826572509285),(1192,61026586763311),(1198,33854018585810625662386222),(1199,1613904),(1201,8892344033168151609384),(1203,76171182117838041390874820),(1205,117112082825309),(1207,563012082606768164),(1208,103912238432364),(1210,16980336855),(1213,33539064520726),(1214,16980091054),(1216,8560320698773867495464),(1218,1107986675685048372),(1223,69827377856604),(1224,54431530385428),(1227,15301517381),(1231,140204578291884),(1233,55531511914578),(1234,130300517498972),(1236,4563738649),(1238,68727664648261),(1245,62128916865049),(1247,1031425482019938356),(1252,563012082607030340),(1253,123709488275558),(1254,12685000756),(1262,101167016550452),(1266,30238717452295),(1270,30240126844950),(1273,29017724939481407440912404),(1274,1040457422299242536),(1275,454896551404675113),(1277,1148555359906676919),(1278,309517654360668408464471081036),(1279,74357719596926305678991495),(1283,8892267487368991350926),(1284,1031445275444158597),(1285,999903581619470359),(1290,127004800630824),(1292,936832844864536709),(1293,1787976884513071108),(1297,999917329071923353),(1300,1148519072331514009),(1301,68010194893611054185111712),(1306,26391030841369),(1311,950363987329343654),(1312,572024230469492830),(1313,123709353820313),(1316,77379554494590914934702240),(1317,68010194893611054184792209),(1319,463918594066161671),(1320,125350030491668),(1324,6912729135),(1327,6912892966),(1329,77380661380305078804144288),(1330,9445746394417134698656),(1331,1085494519158644776),(1332,563017031214735420),(1338,9335133494965008302268),(1340,1148555359436914863),(1344,1085487370991141009),(1345,990895283792871584),(1346,56631157776422),(1348,117112150016204),(1349,122604070346814),(1350,572025879736934494),(1353,124806919127092),(1354,1148550411634647175),(1355,62129655119889),(1356,8191210148874247389329),(1360,9076626847213594787892),(1361,8523251547150365376687),(1364,562979093835259945),(1366,6778789965),(1373,6509895697),(1376,1148548762098712766),(1378,2576175541549400078894363406999606),(1379,118211795779737),(1382,626470506440724837014913581108),(1384,3320765255822310834192),(1385,32989040254996),(1386,69825297080375),(1387,68010194893609953062494260),(1389,508963389251969103),(1391,9408924968811891458255),(1392,117112149426308),(1393,990910679572594820),(1394,56628540153878),(1395,648580471500079129),(1399,309518863470797812551794163720),(1402,3136320334185749331972),(1403,62128917086216),(1405,56826302378620841930293300),(1407,123709756711065),(1412,22542136057876),(1413,4685981958111746252841),(1414,6509764625),(1415,1139540462862303411),(1416,7969714099905612628113),(1421,140199410892852),(1422,572024229395554336),(1424,414377900196921350),(1425,14429610036),(1426,37782953708079925550268453),(1429,68726255132717),(1430,47832917008403),(1431,34088551653395),(1433,53332421550148),(1434,572010485097603104),(1437,2072790),(1441,1318928),(1442,1139548160517644476),(1443,56631425949737),(1444,56631627276329),(1445,26391030824985),(1448,69827176046639),(1450,33853944789827131569438764),(1451,30226724586605828014473292),(1453,563012082607079492),(1460,972895730905170073),(1463,572025879736918076),(1465,274751466596843564),(1466,4612172457768168833068),(1469,567488191557648428),(1474,8412706206641659805856),(1475,68725651234869),(1476,9445881440274957656105),(1479,309517654028559455091544866820),(1481,563009333827764284),(1483,7969952810475394572389),(1486,981903480318443653),(1490,55531041792025),(1493,486444287844851717),(1494,314470621930798349222781698064),(1495,53330877554705),(1498,1139543212379906212),(1500,572024229395554366),(1502,56629010030633),(1506,123627312153226566145671193),(1508,59380540940324),(1510,5369045017),(1513,463901000940683289),(1515,68726255427661),(1516,454893802491289620),(1519,4686035995257410584622),(1520,801736402190434356),(1528,59380540940356),(1529,1139515171947372722),(1532,55531578957860),(1534,8892375605650314944687),(1537,118209782161460),(1538,1148548761024708695),(1541,1139540462862303419),(1542,7969952775290217078844),(1545,1026939476592181380),(1553,1824027674583752780),(1554,1783495277937418316),(1556,14967038156),(1558,563012082606932016),(1559,77078245480472634096861318),(1560,60480052191239),(1561,60480052510807),(1562,138001058660404),(1564,6788964824610383765556),(1569,8523395679932774555780),(1574,5704318981),(1575,101167016558644),(1577,6510207044),(1579,68726255534157),(1585,9194709009),(1586,936845489315389576),(1587,959379433189539985),(1589,279805279992169346329320284185),(1592,454914145603756037),(1594,1067422938259316816),(1595,9076883578784056729640),(1596,4612194980714175127593),(1598,69826370822199),(1603,68727060734029),(1605,72846340952475784269037701),(1606,463918594066292761),(1607,9335043396577402855492),(1608,8302034750498168823961),(1609,62128917299232),(1610,563017030140936269),(1611,74357424381469331945603206),(1612,62129319985231),(1613,572013784303329327),(1614,7969822192894410432658),(1615,1842018978516606982),(1616,77077913267912831046582324),(1617,120960977641668),(1618,563012081197359145),(1619,55617339782629798798172247),(1620,68726725288027),(1621,1085494519158644788),(1622,62128917299292),(1623,1085497268072390820),(1626,12282159236),(1627,9076838540037728886919),(1629,307042983466207710022134759492),(1631,28413077566733106960080900),(1632,1139543212245655604),(1634,9335097462319832473640),(1635,15101255893),(1636,62126970576913),(1639,8523368657785120546951),(1643,2576175538828874190838386907365422),(1648,1013430876733325465),(1649,8302034751048126169233),(1650,8301967182757513920662),(1651,51132458631176),(1656,9445881440274957656089),(1657,972865490711134276),(1658,8523368657784918974599),(1660,1153061708514320574),(1661,563012082606972948),(1662,9076770979996205965462),(1665,1031448024223228109),(1667,118761685901447),(1669,9335137996365948010660),(1671,53327991848977),(1672,139102651064473),(1673,1153060607593439420),(1674,118757524570247),(1675,1130525566757953671),(1676,572025879736934462),(1679,123709555384467),(1683,8302025743848535875744),(1684,123709555384530),(1687,9076798003793396162695),(1688,8892253978219376681096),(1689,123709488038041),(1692,14160740439),(1693,128108541542441),(1698,1108005919353659542),(1706,14965989398),(1709,7969880750134456926341),(1710,37936842579973),(1711,1824004580007124998),(1712,572025879736918108),(1715,1148550408010080308),(1719,8191178623127905370262),(1724,38386715538020300621275180),(1727,3173222820734921252885),(1733,139100570288180),(1734,1013430876867567812),(1738,77077544414117043821928500),(1741,76774980719650129333895310),(1742,9408920468511067455663),(1750,65288709594692868797243445),(1751,123709353918617),(1753,828762948495523990),(1754,28412966872745217947246596),(1755,563012082338611285),(1756,116010826104884),(1766,572025879535558743),(1767,88255274414892394825711620),(1768,8892371100950639321294),(1771,8255102998),(1774,138003474981060),(1775,1751930493294796804),(1776,100616321048628),(1778,307042983687550624507871477797),(1780,27203967239144241109311494),(1786,508960090381033489),(1787,314466089934835922396606816260),(1788,14429642806),(1789,77380587588826833874288800),(1794,14832804046),(1796,463924641380343855),(1799,5838675987),(1800,38085295852459622134136876),(1801,33539064520742),(1802,56628540219439),(1803,77380144799408472895103136),(1804,8117526728980210311247),(1807,38388006967750691788636218),(1816,311998672632244962616758673449),(1822,7969961814928219381907),(1823,309510702520629220342969499668),(1827,1139548160517742780),(1836,4648854256392002174998),(1838,124809335447748),(1845,16980353230),(1847,999917878961954963),(1848,125908578640077),(1851,14698610901),(1852,9076622339214444511284),(1853,3542193746401240399948),(1855,572024230469533775),(1856,69824827506767),(1859,1783478785128718412),(1867,572025878663061566),(1869,1148550411634647206),(1871,9076870068535266394247),(1872,391843406902665236),(1875,314474553005990655443782287404),(1877,463901001410486280),(1878,101166076813364),(1880,508929300431577105),(1881,9445881521099197178046),(1883,8322211924),(1884,609138438975003871652071530521),(1888,1040453574210543748),(1890,132506252427473),(1892,47832917008409),(1896,56631426146372),(1901,69521425955105634350530710),(1903,463922444504588329),(1905,68726725238869),(1907,4685756755037546512428),(1908,2576175537620538721078412552167479),(1911,4612194981816908029993),(1912,69827377856572),(1914,103365100068916),(1919,48854727042712331440346837525182193668),(1922,572010484828921881),(1925,68723436593188),(1927,3099363781346339233798),(1929,8302025743299115614368),(1932,68725584339012),(1933,68726255476821),(1936,14295687315),(1937,382819713698390024),(1938,454917444138770437),(1939,56631627161607),(1945,8117540287062052216884),(1946,563017030879060045),(1947,572019280452378672),(1948,43985028849689),(1950,218254735982601),(1952,68726725271643),(1955,55529901105197),(1956,572025879736991852),(1960,62129789599789),(1961,9408924972111030304974),(1962,1040432131183337622),(1965,9335178533711067709628),(1968,563017031214809165),(1970,7268584671377546231884),(1978,1031442526463271045),(1982,120410818740364),(1985,68725986926624),(1986,7933059319581545537686),(1987,55531041775623),(1988,56630687752199),(1990,1613961),(1993,69825498677327),(1997,38085775490320789081276492),(1998,37936372719621),(2000,8523395679932775022742),(2004,84122438541352),(2006,747680009971744820),(2008,46245139234421806358503465),(2010,138001327259700),(2011,1148550411634614455),(2014,68725584339004),(2015,60480052191273),(2017,631422266376505425373113540633),(2019,68726724984891),(2025,37480242588286357860892692),(2026,1819484489450373164),(2028,14228693133),(2029,68173345226776),(2042,1148550411634647238),(2046,1783494178157273166),(2049,6509699080),(2050,563017030543646797),(2055,53330877685777),(2060,572024230469304367),(2062,563012082338209833),(2063,563017031214538760),(2064,689131017068421252),(2065,38388006891177951707627582),(2070,69827377618952),(2073,628947897750361596845895303334),(2074,15089684372816524361732),(2078,7010483408622471749767),(2079,1085498917339742412),(2084,34155954861285006192615444),(2085,9445818463007429484711),(2086,139104060399804),(2095,972861642219077777),(2096,103366375186484),(2112,132503634845736),(2117,314469716712371345072197058604),(2118,846777893941313576),(2120,62127776047141),(2121,15053052131385275007054),(2123,1736791),(2124,68727664943181),(2127,33853944789828779494457388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5637b80d90135 0x2162016c1410001 0x21840468019001a 0x44c38a8142801b) (w 0x26e2548ccf064e 0x2c2059c45d0001 0x3d4c533841311ca 0xba2058c6811fea)) (q (w 0x409282e70a46 0x12a42318fa081b3 0x3a60b9803c81c7 0x10cc151800504d9) (w 0x160068001024a 0x3d6393875f1dfd 0x36616180fb01b1 0x7400081251b69))) (q (q (w 0x40616182e905ce 0x3a1c1bd84e5170d 0x23344f6827b0202 0x7407a879301b2) (w 0x409282e705d2 0x1206cc00d0586 0x3a1a002c00d05aa 0x102405d40f5955a)) (q (w 0x9f44a880f50aa6 0x20043898033086a 0x3e407d8a1b10be 0x39642ba80b100f6) (w 0x123c16185490002 0x9406c835706b2 0x144318867001a 0x168c238803d01d2)))) (q (q (q (w 0x10d402e83c68067 0x1ee2ba807a8163 0x357403d80b11001 0x219c00288630066) (w 0x11c401e800d0002 0x211a002c0e90b46 0x23c44338a151452 0x160008125000a)) (q (w 0x49422a80b10325 0x18043b7874b0002 0x357428c8ad51166 0x4041a281530067) (w 0x9423888650c02 0x1400685190e36 0xebc42340d98b46 0x168c00680050a32))) (q (q (w 0x409280d911e2 0x4fc6318800800b 0x12a40cc810d1b5a 0x168c006800110b6) (w 0x211a06cc2fd000a 0x1406c885b0136 0x5c40880058002 0x162d1800d000a)) (q (w 0x38241a2409b90c2 0x26b472c865d1436 0x2d5c1df805d0076 0x384440084352006) (w 0x219c161863500f6 0x26c00081250006 0x127203dc51708e2 0x1c0416a80ff08d2))))) (q (q (q (q (w 0x219c2a4807b10c6 0x26c00081250006 0x121203dc511004a 0xec00e80c7164a) (w 0x3f1c785817d170e 0x4092807b06ae 0x11c404d8f890586 0x1c3c6ae8ed0803b)) (q (w 0xd5c64a876f122e 0x197c331845b03e2 0x124c542864d0202 0x4947c48003003a) (w 0x2194238809b0002 0x2964142401d804a 0x7c413e8e1512a2 0x3574679407b8586))) (q (q (w 0xc24596870f01da 0xb0c0008b7b0ede 0x23741f28f648137 0xd5c7e38b870172) (w 0x425681a10136 0x409280031f12 0x3e3405c40c780f6 0x3b40d0809b027e)) (q (w 0xc03d80c70932 0x425681251f12 0x21740128865001a 0x211a00ec85b003a) (w 0x3f200ec01d0166 0x373443088471166 0xe203dc01d000a 0x409288470006)))) (q (q (q (w 0x219400e807b001a 0x204442d80b3004a 0x2a428884468007 0x20047d48073086a) (w 0x6640868dad027e 0xc23180010952 0x42548d28801b 0x363200ec85d08c6)) (q (w 0x684789842112be 0x3400e403989fa 0x76069800d8006 0x218c68b8c750d95) (w 0x15b410e83bb0842 0x2b4c26c83551456 0x3b6c1b88d7f015a 0x24f408681a10a62))) (q (q (w 0x211c42e88650956 0x14000812510b2 0x123c00e808d001a 0xc247803d0006) (w 0x35fc30789f280f7 0xdc41cb88ff114e 0x69c08685311db6 0x2164423885d0956)) (q (w 0x74046800d0002 0x14001807b091e 0x36001848f007a 0xb407281751445) (w 0xc9c00280170952 0xc000800d0226 0x374255885c800b 0x14000800d0332)))))) (q (q (q (q (q (w 0x6647c240038006 0xc06f82170002 0x12a406b400581ae 0x16002885c801b) (w 0x44c64b803f1a29 0x8da00bc0010d16 0x5c6678d451e42 0x4089846319fa)) (q (w 0x217406b80050d16 0x140068000800b 0x12ac0a0400590ba 0x1924431400d821a) (w 0x10dc2ce859f14ca 0x9c01489970842 0x3c40083c3078a 0x4fc486905f00a2))) (q (q (w 0x239c08684ab0a62 0x324442c86790a92 0x3410b85611cde 0x12ac2a488e70a62) (w 0x160018001000a 0x252006c3b116d1 0x282c4f64017800a 0x5e2388016803b)) (q (w 0x77a013c00510b5 0x9c28c864d0066 0x11c400081250e0a 0x72016c0170006) (w 0xa3c2a2841703c2 0xc6e88ff51d36 0x4c0588aee803b 0xd1472c8a1b1aba)))) (q (q (q (w 0x27dc5ec89271e16 0x218c00e885f036e 0x219c2ba82310586 0x40cc8e3110c2) (w 0x5c001802d004e 0x9c000812506a6 0x4e23880170006 0x760018fb10001)) (q (w 0x2009c013108d 0x217400182171486 0x13c02b40138026 0xc00081250056) (w 0x199c554808e8057 0xb6542827f0122 0x113464a8ad1057d 0x49434786010a32))) (q (q (w 0xc1f480d50002 0xf2456d87808067 0x324c27281930e8a 0xc0008125195a) (w 0x204201fc3e90866 0x349a009c013000a 0x340c2438a89087a 0x13e25684ff034e)) (q (w 0x281c1c08031049d 0xf5a018c0a10882 0x3a02bc4f718ce 0x2240428381207a) (w 0x1ee79081511efa 0xc3c3708e5d04c9 0x39dc18740858a8e 0x1ec7028084811b))))) (q (q (q (q (w 0xacc50c902080f7 0x1ec22080310142 0x694002810b1e42 0x281c13a40318002) (w 0x11041068413082e 0x186c7a98e9b1fea 0x385c27783d680f7 0x1a72042c6f714c6)) (q (w 0x3c337867d0d72 0xeac68f8487020a 0x13fc0008daf095a 0xae0158026811f) (w 0x2464008abb0005 0xac433409590ba 0x124c0168c328137 0xc00081250932))) (q (q (w 0x1ec430402d804e 0x69400980050136 0x218c2c0802d0002 0xc401a8000805b) (w 0x254016851110c6 0xb642e8013002e 0xc018c7611001 0x38141878ddc806b)) (q (w 0x42c1c589210dd6 0x40d2826b0e02 0xfc28888670d0a 0xd405580170066) (w 0x4c2c0802d0c6a 0x9c42e80250032 0xb655d8800802f 0xae40b684111c09)))) (q (q (q (w 0xe0402940338112 0x2bbc63380510066 0x744338f0b06aa 0x218c42f802b036e) (w 0x9400c801310ca 0x6940558003004e 0x442e80170122 0x198c28b84928057)) (q (w 0x3bbc785858d0c32 0x6dc06285d518f2 0x217c21980270006 0x9400b802b10ca) (w 0x15b200bc02710ba 0x2b7c21e88671516 0x12b4047808d06e2 0x219427f8daf034e))) (q (q (w 0x9400b80130002 0xd5400d402b804e 0x9c00c885f003a 0x11ac01888628037) (w 0x36bc27f801b0056 0x5c0d380130006 0x600288110002 0x442001cd1110c9)) (q (w 0x73c48a82d3043e 0x47ba84630952 0xec4250800e800b 0x602009c68719ea) (w 0x1bfc26940038006 0x44168b44802f 0x7600083668037 0x2c0c183d106d9))))))) (q (q (q (q (q (q (w 0x2da013c001023e 0x2a5434089f515c2 0x7c045402b8002 0x1ac4d48b090266) (w 0xce41e8b1a8063 0x172468586730035 0x6e00081cf0bd2 0x5a01ac0031029)) (q (w 0x20ea00bc0010a92 0xfe66380010dfe 0x219400d804d002e 0x80403881fc8037) (w 0x216a029c0010562 0x6e43280250036 0x1ee00082fd017d 0x22e4138df70ff1))) (q (q (w 0x118c1d5820f0021 0x2c3401388008023 0xc03d8847004f 0xe432801b006a) (w 0x2194001804d002d 0xc1c2885c8007 0x13401f401790ca 0x60400b800310ca)) (q (w 0x3c2638d2e8007 0x3dd410f8ead07ae 0x245400284a9123a 0x160438001039e) (w 0x10200bc85b102a 0x106c1cf401b8002 0x245417d83550036 0x205400081cf0006)))) (q (q (q (w 0x24545214017802e 0x217440a80358002 0xdc45de4017802e 0x3b0476d8861007f) (w 0x4344008c29033e 0x21c7ba8391201e 0x5c42d84a9158e 0x1ee66388848083)) (q (w 0x3c0678013061d 0x2b1c254846319ea 0xfc76d40139eea 0x2184086803f8342) (w 0x12a40098aff076e 0x5c020885b10ba 0x10600089308027 0x386448b901d12b9))) (q (q (w 0x32545ef84d909ba 0x23d476f837306ea 0xc34785191d2e 0x10fc400408f8002) (w 0x1bec43185730ec2 0xf5c0d08535009e 0x21742568aff1a06 0xc3548013011e)) (q (w 0x4e40a80170d9e 0x167200bce1912b9 0x1aa42e281790986 0x13e00081cf0006) (w 0x18b41878e050915 0x87c44e82970aea 0x73c00d8c351b72 0x28a047c001122a))))) (q (q (q (q (w 0x1b401d83c500ba 0x21842198adb077e 0x11c42c0808f07d2 0xd442e835510b6) (w 0xc00d804f000a 0x24540e78a9305f6 0x2a02002c0130002 0x220202ecca10102)) (q (w 0x12b40d38cc7010a 0x1b657f83d7087a 0x172040c44519c5 0x2364020800f00de) (w 0x15d40cc8d6700ea 0xe34759405d8002 0x38144e68ddd0c52 0x42ba8057061e))) (q (q (w 0xec12686b280af 0x185c3f4878109ca 0x2ef45a38a590cba 0x3b7c2d685170a26) (w 0xbe201dc00103d6 0x1acc1aa896b0b2e 0xa1c32a85d30d6a 0x30bc60280c90d1a)) (q (w 0x1a0430d84130816 0x3d4c7fa8a95051e 0xec4308cab0b86 0x123c17e863510ce) (w 0xee0008003007a 0x151426c8d9d0a7d 0x6940c980570ab2 0xf2400088010a92)))) (q (q (q (w 0x10cc3b083e910c2 0x1c0443388631712 0x11c42c085490076 0x1401e80030d52) (w 0x32dc019403b8026 0x33845048ae30cfa 0x12b468183d709fe 0x4340857d15fe)) (q (w 0x1fc37b85688067 0xf5c24788670a66 0x15e57f84ad1a06 0x3b44b38f8d027d) (w 0x6845a38ae50aee 0x2022037c5a30b9e 0x225429987610102 0xea440740759132))) (q (q (w 0x1bec3b081a11492 0x2bfc00186a9113a 0x2172040c4ad1a06 0x1bc03a80810066) (w 0x12b468183d70d52 0x217402b800315fe 0x4c002803d0076 0x12c6ca4005902a)) (q (w 0x29e40c58fb50246 0xb7429f838d013e 0x40d1853709fe 0xc240f18fd48027) (w 0x3bd40084033861a 0x1c72008c04f1302 0x14c00783ab00ee 0xd840cd8479049e)))))) (q (q (q (q (q (w 0x42e481cf1646 0x2c3436788010077 0x1400186a90dfa 0x21742d188630d9e) (w 0x334430404b90b6 0x12e42d88630096 0xc35486fd0075 0x12c02a80cd009a)) (q (w 0x140268b0d101e 0x89a01dc04b0196 0x45d78d0f1e1e 0xee01d885a8097) (w 0x112c1b9804b04ad 0x10cc80c8d190c0a 0x171400840538d1e 0x11c402988610afa))) (q (q (w 0x431a8003039e 0x1401d885b10ba 0x3c1442e4011807a 0x1fec52c834a8077) (w 0x218470781590932 0x9a443388630056 0x14008803b01ee 0xac0f9888480a7)) (q (w 0xec029888b110e 0x20d2015c011000a 0x21842be85c50c4e 0x3c144338cf10c26) (w 0x1c0473b8e7107ae 0x12cc07b80030d52 0x442478005024a 0x4642e802b0c6a)))) (q (q (q (w 0x44015ccc710b5 0x4204023824e8077 0x11c16882f8808f 0x3bc41aa8ef5001e) (w 0x299c76485d306e2 0x1c7c430817913ea 0x11e00081cf0006 0x5437b8cf110c1)) (q (w 0x218c2e4804710ce 0x5600880050076 0x15fa01dc9cb10b5 0x116c30386991cf6) (w 0x125c3fd8dd72132 0x2002023c49902b2 0x98c104823b01d6 0xe442ff84b11992))) (q (q (w 0x13c4c083f31dea 0x1aa42be85c502f2 0x431a81cf0006 0x11c40238860809f) (w 0x5401580f7009e 0x1400180110a92 0x1a0430d822a8023 0x5600085c31116)) (q (w 0x1fa43e987b900c1 0x40b447f88a70c2a 0x7ac0f181950d1e 0x30c04b83050606) (w 0x40358b090266 0x79c1298bac8057 0x1ac0f58bd31d56 0x644027c861008f))))) (q (q (q (q (w 0x160423880030056 0x373c18a83a280a7 0x2bc79c8021135a 0x7ac5e98eab008e) (w 0x86000868f00d6 0x21740108cc710f5 0x11c4001802b00a6 0x328a023c03d0b02)) (q (w 0xb646e883651c0a 0x18f442e405390b6 0x11e029804680ab 0x218a010c0210055) (w 0xcfc045402b808e 0x1a3c80f886117a6 0x11e001802b00d6 0x6b47a485fd0b51))) (q (q (w 0x14e0f58bd30c0a 0xac029804700f5 0x173c029887b0006 0x4401580030c6a) (w 0x26ec02a4047800a 0x44023885b0056 0x339a015c03d000a 0x2f7c023ce7b135a)) (q (w 0x1a3c2388ec906ea 0x3ce2029c0010006 0x15fc5aa83df135a 0x14a02ac68f131e) (w 0x160c035902d1e0a 0xac008800301ee 0x1a044334053800a 0x39c473b903f1d72)))) (q (q (q (w 0x218443185c30afa 0x123c09285490966 0xac0088053191a 0x1fc4334057800a) (w 0x2184431848f002a 0xac0088057191a 0x2dd200ac053000a 0xa8405184d90bb6)) (q (w 0xf8c1c8801f091a 0x10cc57b84b3194a 0x494238854904d2 0x323403580f7091e) (w 0x21740008ea106ba 0x14008802b002a 0x2002001c5810006 0x15f419788670026))) (q (q (w 0x49417e800310c2 0x1d846468053091e 0x14008802b002a 0x23459183a68007) (w 0x204c5638f750952 0x300a002c00110b6 0x4e40a80118002 0x16001885b000a)) (q (w 0x2182001c003108d 0x56000832511e6 0x54433810b123d 0x2c6f0832503aa) (w 0x217440a8001059e 0x290a002c0050006 0x5640a8001064a 0x152002c003000a)))))))) (q (q (q (q (q (q (q (w 0x1ac81688d10a2a 0x41ea401f8002 0x331c013885c8057 0x9e002800310b6) (w 0x218c66389bb10b9 0xc015802710b6 0x427c7784027800a 0x34e4244405391ae)) (q (w 0x26a45e683910a9e 0x12cc23885810062 0x9c24781250a92 0x15600280030056) (w 0x35bc0c582910641 0x125c28880ed0702 0x122c33784530926 0x26a427f818f0722))) (q (q (w 0x160441e885d0062 0x15400082cf08e2 0x14001802b004e 0x20b400085668007) (w 0x15c44c740058bd2 0xc600085cb004f 0x14545aa85bb0149 0x201454082b280ab)) (q (w 0x4416819f0cb2 0xbc4605824e80af 0x2b345da8cab0c3e 0x42f480030666) (w 0x1be0008d8a80c3 0x344c2ca813907ad 0x20b453a83e7100a 0x1d6000857d1246)))) (q (q (q (w 0x2052013c0270819 0x15fc02a401b8036 0xa742488f93131e 0x1a3c2a4858110b2) (w 0x200202ac00310ca 0x88c028806900ae 0x1840d6886103d6 0x2c3c82686bd05f2)) (q (w 0x136441689130d96 0x41a034c0010bd2 0xdc41c88199201e 0xc1c2cf8e6b0a1a) (w 0xb0433d8b0f03d6 0x17a465782f910c2 0x23b203bc001105a 0x16c1118b2100c6))) (q (q (w 0x3d6a02dc00103d6 0x1843fe83331f6a 0x1dc0d6805b10c2 0xc42c85e9105a) (w 0x3e4c000884700d2 0x6c423805500d2 0x15640a803d0c6a 0x218480c8bdf1a31)) (q (w 0x219414e86df0d1e 0x218c21988fd0a92 0x23f46c580010006 0x57202dc001039e) (w 0x35e401987310186 0x309428a83e1122e 0x263c6528f931846 0x219414e8c871b6e))))) (q (q (q (q (w 0x216404184330a92 0x18144304061807a 0x174c7da863b00ea 0x13644168a750d92) (w 0xc00386ff10c6 0x1e02031c0010a92 0x21640c98745014a 0x156465685150006)) (q (w 0x200403080631f26 0x218c02d84330ec2 0x154001803d108e 0x425a02ac81510b6) (w 0x15602a805b8006 0x42e481cf0009 0x441683e6800b 0x18e001885880c3))) (q (q (w 0x138c002c00510c9 0x1a3c013406980c6 0x172403480050002 0x160008063039e) (w 0x9e00185490539 0x20b4587832f05e9 0x49426c80270bd2 0x9e000800500aa)) (q (w 0x18d42c0801f10c9 0x1a602a8005004e 0x2c3c00783b31cd5 0xbd448281d90cfa) (w 0x2c8c2aa851105f6 0x90c02740758002 0xcbc41680750322 0x6431a812510b6)))) (q (q (q (w 0x9c002805500c6 0x219c00080690bd2 0x164238003000e 0x133c3848f9d0dcd) (w 0x7bc3d588610c72 0x2cbc49f8d1911fe 0x17742ed844d1dce 0x218c46b898f0d1e)) (q (w 0x1524433825d10ca 0x140008003000e 0x182013c05500c6 0x152426c804f8dfe) (w 0x40e78003000e 0x341c1cd800e80c3 0x39ac59180eb096a 0x37d402788011686))) (q (q (w 0x4942a4881110c6 0x40e78003000e 0x30a42e8406180c2 0x17d40ec8b230cd6) (w 0x29d402786c91a26 0x20b400188110dfe 0x23ac1e7404f8002 0x5dc0304069966a)) (q (w 0x211c02a8005004e 0x44d28566800b 0x15615d8800804f 0x3c62030c00105f5) (w 0x417b40758722 0x1ee00088a080ef 0xbe203fc00105e9 0x407340818002)))))) (q (q (q (q (q (w 0x22e000835a8107 0xb3a046c0010381 0x4168408f8002 0x25600081d88123) (w 0x23f204dc0011059 0x44c2409f8002 0x29600089cc8147 0x2a82054c00113b9)) (q (w 0x459140ab8002 0x2be0008afa815b 0x313a011c0010045 0x44df40b18002) (w 0x2de0008cc08167 0x39e205cc00109a5 0x461c40bf8002 0x31e0008fac818b))) (q (q (w 0x2f82065c0011fb5 0x421d40cd8002 0x32600080c8819f 0x2c6a069c0010f9d) (w 0x45b940d58002 0x3660008b7481af 0x1f3206ec0011dcd 0x42b540df8002)) (q (w 0x34600080d081cb 0x1322073c00111a1 0x400540f58002 0x3e600087fc8017) (w 0x2f7a07dc00106d5 0x46f040fd8002 0x4060008caa81ff 0x3cca081c0010649)))) (q (q (q (w 0x429f41058002 0x42e00081ee820f 0x73a087c0011301 0x448a41118002) (w 0x4560008fb48227 0x2b5a08bc0010399 0x4191411b8002 0x4a60009060824f)) (q (w 0xa5a095c0012119 0x418b412f8002 0x4e60008908826b 0x74a090c0010241) (w 0x4194413f8002 0x516000883c8287 0x25a0a4c0010829 0x40fe40978002))) (q (q (w 0x536002885c8003 0x168c0868531007d 0xc408403f8956 0x6c0a6803f02a7) (w 0x322a00dc863102a 0x14c46a28ec1012a 0xb642e184ab021a 0x53400d88610d0e)) (q (w 0x2054031801910b6 0x20141208c428037 0xfe52584ab0ac6 0x14a00dc01b10c5) (w 0x38fa029c37301ba 0xc3433382c9012e 0x96406b4097860e 0x3bc411182731c26))))) (q (q (q (q (w 0x16e42e981e10426 0x15f400180f91d3e 0x20207cc6870b86 0x19c42cd85d312e2) (w 0x3cf462641558cda 0x56e3b7876b0e1e 0x137c7de8355004d 0x40b46f48130804f)) (q (w 0x19c02a800082bb 0x7d4182815d00a2 0x139c347802703c2 0x608885c90062) (w 0x166c67285eb07ad 0x53c1288577049e 0x61c195815b0cd2 0x3b407780f30602))) (q (q (w 0x14c42d185c90222 0x297c45a819d06e2 0x2194031868f0002 0x408c1ba8373070e) (w 0x1a3c013848f000a 0x4442e4803109ce 0x5341c3886500c6 0x29454140018036)) (q (w 0x21842be810118ee 0xc426c8001033a 0x1724088868f02aa 0x5341c3886500c6) (w 0x2192000c48f007a 0x82013c14d016e 0x25a010c5a30b02 0x3aac0f3825300a6)))) (q (q (q (w 0x7ac0358bd3205a 0x424785810042 0x237a010c0270036 0xf5c1ec850f00ea) (w 0x187c47a824f003a 0x1ac81680f90c06 0x15f408082d90d0e 0x18c247800510c2)) (q (w 0x6c00080270042 0x60a9848f007a 0x2047ec867b021d 0x26c088800301f6) (w 0x237c4ae88f48037 0x7607e84e709be 0x6423800110c5 0x34ca010c6051f7d))) (q (q (w 0x20540a680278226 0x14e1ff86cc8063 0x534432819d0035 0x174c64f90928037) (w 0x326404d8e471fa6 0x1a3432e865f0d2a 0x95a02ac6051862 0x1d621683931992)) (q (w 0x108421b8c651001 0x1dbc11a82331ea2 0x14a04bcd5f00c2 0x5ec82489f30f86) (w 0x123c04d80ad012e 0x30c402a8a4100ea 0x22fc1ba801b10ca 0x534002858110b2))))))) (q (q (q (q (q (q (w 0xc3028c7d0222 0x13a200dc0310002 0x37407e87bf11ba 0x147a485dd0e1a) (w 0x1a3c7b088f518fa 0x468c83750c0a 0x3bc16584d080a7 0x357c0bd815b0296)) (q (w 0x92439f876f1862 0x23d463e8f490bba 0x14c68c83750c0a 0x6e01880010036) (w 0x1d344758a97032d 0x35e41e78cd704aa 0xdd41b9860b1c3e 0x6e00d886080a7))) (q (q (w 0x33202ac0991b35 0x3314152824f0122 0x332443288010346 0xa47ec83910062) (w 0x4442cd83f3075a 0x43c000814d0006 0xa600d857d0b8a 0xc1a018c091049d)) (q (w 0x139c26f8e7f1af2 0x1a3c001898f10b2 0x40cc16081e10002 0x17fc125825101a2) (w 0x174c1f980290d52 0x1a1c2e2859b021e 0x18d4088801b0afa 0x218200dc6cf0002)))) (q (q (q (w 0x8600d80010042 0x347608d4501c9 0x1a1c2be810d0a62 0x19f403f400d8956) (w 0xa6298814305ae 0x205203ac4251e6d 0x5340108865001a 0x1d2c0cb8162801b)) (q (w 0xa9c150876e8123 0x19a41818132812f 0x1eac3a38695032e 0x6c4216870915ea) (w 0x7a40f1876f2122 0x25c03a8b4b146a 0x3c8a03ac09100d6 0xcbc014409781de))) (q (q (w 0x3409288650136 0x360a6801b0042 0xa604887bb00e9 0x408c7a086370789) (w 0x1a3c80f88ff114e 0x299408684d480eb 0x12ac0d086fb1002 0x1b3c3548687102a)) (q (w 0x25c01440918c6a 0x1e2c045402980d6 0x1d41b980288117 0x18c3b0809100d6) (w 0x142c080210b46 0x340a6801b091e 0xc84b885b0002 0xc00388668003))))) (q (q (q (q (w 0x12ac01f40018002 0x15404e40058356 0x111416d800f023a 0x3ac4ba809b0a0a) (w 0x360d18531015a 0xac000c001108d 0x82c5f9824e8037 0x8604780ad001e)) (q (w 0x404780950101 0x40c05982048053 0x1a2c08f8815017e 0xae000805b10b6) (w 0x3d404d83810041 0x4047809b0052 0x219414e801e8043 0xac00185810042))) (q (q (w 0x7e42e801b10b6 0x39ac00786750671 0x74402780290d8e 0xac09280ad0136) (w 0x8637f80010d16 0x3d8419a8c230115 0x346454688d70afe 0x84432829d0d1e)) (q (w 0x7c31a8605077a 0x216c367800310ba 0x6c000800b10c2 0xdc0a28380803f) (w 0x7c00d808f033a 0x219c000800b10b6 0x602d8003000e 0x1c40c281510179)))) (q (q (q (w 0xe0cd811d0132 0x12a40868d5b1825 0x2e0008463158e 0x44c0718b4910c1) (w 0x21c086800b1852 0x211c42c885b102a 0x1dba005c00110be 0x2e1200dcf8309d6)) (q (w 0x12c285801f9686 0x279400088590136 0x11da010c85908c6 0x1eac28887090006) (w 0x2b4597893f114e 0x17844b88b848007 0xdd407e801b09b2 0x20045a1800306e6))) (q (q (w 0x118c4f28f830096 0x21943478b1d10b2 0x6e000885f0042 0x404d850b1709) (w 0x177c08580028043 0x15342bf898f11ae 0xe34788a71772 0xd5406d8ee91725)) (q (w 0x13743928b850722 0xdd407e84d909ca 0x200401088650006 0x118c00d818f0322) (w 0x216442d88630046 0x4005885f108e 0x45c03b400390ba 0x3c08c80a28017)))))) (q (q (q (q (q (w 0x23c09381210016 0x8c40a401b8d16 0x217442d80110036 0x2192001c0010006) (w 0x136442f89c90a16 0x20545638391123a 0x81c00f40118002 0x358453484d906aa)) (q (w 0x2164231885f0d1e 0x219200fc00110b6 0x216c008801f0172 0xc31a86ff10b2) (w 0x3ac05e40038d9e 0x284159838e8023 0x164200fc4410a82 0x4540d684d9121e))) (q (q (w 0x8604d806f015e 0xa678d8bd72045 0x265c062802110c9 0x442f885d013e) (w 0x1fc4647883e8043 0xa743d38cbb0136 0x155462984d909c6 0x21742388c9311c6)) (q (w 0x1cda015c00110be 0x1a3c5eb847b0afe 0x21742388865053a 0x37ea01bc00110be) (w 0x404d80570dfe 0x1bfc39a8080807f 0x1b8c00f85d3035a 0xfc26c8e6b0182)))) (q (q (q (w 0x4ec01b809b12ea 0x403c400821b1622 0x66408680ad132e 0x211c42f86cf0042) (w 0x440a800310ba 0x314c57a8a50803f 0xcf41e3812d00b2 0x265c42e84e10aa2)) (q (w 0x39c6f240218002 0x3043718f93195a 0x2ccc01580210aa6 0x442f885d132e) (w 0x13842a680688043 0x3e1c185402b8a36 0x11643a78ddf0e06 0x268c12d808d0cce))) (q (q (w 0xac63880c10dc6 0x217400f80230042 0x4001885f108e 0x86011801a803f) (w 0x442f80c50195 0x8417e88150206 0x400f800310ba 0xdd4499400390b6)) (q (w 0x40d200fc8a711ea 0x65c0328eb1012e 0xf3c3d5874d178a 0xe844c88f248043) (w 0xae000885e8047 0x9401bd0970005 0x3f201fc00310ca 0x326c1b983f91d4e))))) (q (q (q (q (w 0xc28c88a711ea 0xac01f804b8af2 0x4d401880b0809f 0x102018c5c7047e) (w 0x1cc233800f026e 0x4007c03100f2 0x2054431803710c2 0x3ada018c04f013e)) (q (w 0x3c1401840378032 0x7fc6d940318006 0x2c65a80b1024e 0x1f4093800b811e) (w 0x13e0018031091e 0xc05a8127194d 0x13c018884710c6 0x13e0d680808063))) (q (q (w 0x1a3c64a804b002d 0xa0c07e84dd09b2 0x217c28c88f5114e 0x5e000803f0006) (w 0x34ec2e9904b147d 0x2a8c778802f0916 0x2a4058835503ba 0x23c081812901fe)) (q (w 0x3f426c8017108e 0x229c47a83710506 0xc428c8863102a 0xfc35486fd0006) (w 0x24e200bc0010d9e 0x32fc1c8895d0372 0xa0c259848d1c32 0x23d426c84dd09ca)))) (q (q (q (w 0x49442f80e7114e 0xc428c848f002e 0x2044000803f0006 0x77200bc003091e) (w 0x19f4609402f8152 0x12e21988b88063 0x39fc5b78ca91589 0x1562ea868f0a32)) (q (w 0x229c778804b01b9 0xc42f85d50a32 0x12e0008017007e 0xc02580550055) (w 0xe42e803f002e 0x163a00bcd790065 0xfe79385791c1e 0x230c4d68f4701ad))) (q (q (w 0x51c03c88d88097 0x49c03f40558282 0x6244324057811e 0xdcc46d40598006) (w 0x401400185492046 0x16e2bc83f90d1e 0x2162031c4290005 0x16c00e403b8076)) (q (w 0xe6478d837501b6 0xac00185490052 0x2aa00ec05900c6 0x49c02b897d1bf2) (w 0x16e43288470d16 0x6e00e801b108d 0x14c41b885a30089 0x14840ce8029107e))))))))) (q (q (q (q (q (q (q (w 0x36c3c087c90fd2 0x211c00d89971e36 0x1a3c00e80030a92 0x18c015805917ae) (w 0x6e431885b0002 0x93c1eb815702cd 0x195430f861d014a 0x258c698826f0112)) (q (w 0x6a415d84490b8e 0x177c79a401d8002 0x6842568054808b 0x205424780031022) (w 0x16604f801b00ab 0x144033801d1001 0x3b241ba80fd008e 0x13fc38f8e1910c2))) (q (q (w 0x6424788f90a92 0x3dc2c1868f0006 0x20444238173003b 0x164093801b091e) (w 0x7600e801a808f 0x216400e800b108d 0x6c00c8047006e 0xdc00d400b80b2)) (q (w 0x11e5a4802a803b 0x7c46b908b1de1 0x257200fc01b01ae 0x2b5463e851d072e) (w 0x88200fc01b003e 0x78c5a880a5009e 0x338433e801f04e6 0xc27f8e19102a)))) (q (q (q (w 0x7e023801b0d1e 0x2fe43318e8113f9 0x17840d9857f07f2 0x642a48847003e) (w 0x6c015800b0006 0xc00a801d0d1e 0x5600d848f1022 0x524040826703b9)) (q (w 0x11443d38016803f 0xc27f806b1c32 0x6c01580f70b06 0x39ec3318e80802f) (w 0x6cc2bf83f917f2 0xc00c8549002e 0xac07b85830d1e 0xfc01540178036))) (q (q (w 0x5c423403f8036 0x400f816c802f 0x39ec0768582803f 0xd5405288d71eaa) (w 0xfc27f8861003e 0xc00c8549033a 0x1ac8168451011e 0x204400b802b0036)) (q (w 0x6c247801d002a 0x19f400f400b8016 0xbc03b4015970a 0x2c43140178002) (w 0xc01388148017 0x2c4a7802a8037 0x33240068800803b 0x6c432803b132e))))) (q (q (q (q (w 0x1b3c001800b10b6 0x16a006c01d0002 0x3642d800d05fa 0x2c0068b0b108d) (w 0x265c679401b8056 0xe442c81a1021a 0xc43288150956 0x2e9401d40278002)) (q (w 0x34015801b004e 0x122006c00310b6 0xbf40058635003a 0x216c0068013024a) (w 0x3274030400d8006 0x205425581a71c7a 0xa2009c003013e 0x3b8c022801300a6))) (q (q (w 0x3d2477883550852 0x152442f88470baa 0x34005868f0006 0x14391401b8002) (w 0x2c4308815132e 0x40018cc710b2 0x35e40618032800b 0xa4c5d581b30106)) (q (w 0x3ff43d3872719f6 0x331c42c80451dc6 0x175473f8003108e 0xac6b08b6f0d1e) (w 0x76005800d0036 0x3b8c01080e10045 0x1524423803b008a 0x175473f882f0006)))) (q (q (q (w 0x74005800d0d1e 0x4a00dc01b0056 0x18d40018049024a 0x3bc41aa82fd0016) (w 0x12009c00b0baa 0x18d40018049024a 0x181400982fd0016 0x3bc47a484d906aa)) (q (w 0x3401585d5131e 0x1642d801b0016 0x12006cb3b10c9 0x27c02a4013806e) (w 0x1524025401b800a 0x1cac73f80030032 0x1400985d50d1e 0x3dc2c1897b0016))) (q (q (w 0x4c00585d51de2 0xac00d8847000a 0x21640ce80148037 0xd5400280030032) (w 0x4c6b084d916de 0x6c01580010016 0x3bc41aa8056800b 0x4c005802b0baa)) (q (w 0x4a440a4019800a 0x6a40d68ae68037 0x2c001801f0102 0xd54002801b011e) (w 0xac6b084d916de 0xe00580130032 0x44c03f812b0061 0x10409e40058002)))))) (q (q (q (q (q (w 0xe24116400b8332 0x4e3428127011e 0x4c093808f0161 0x1c089800e8027) (w 0xfac083400f8002 0x171c6aa8fc28033 0xc433401d81ee 0x343c0088800803f)) (q (w 0x12cc07b844f1cee 0x1524089809f0023 0x3b400540218002 0x15e462b849f0932) (w 0x216c40a800f10c2 0xc42f8863009a 0x494008400f8002 0x218c2a48021001e))) (q (q (w 0x13442d8173108e 0x2002007c001003e 0x343c43084d90032 0x27c07b8cf101b2) (w 0x2cac2ea863b04f2 0x13442d8433185a 0x232008c00110be 0x2f2405d839d0eb2)) (q (w 0x862ea88fb1182 0x80c08b81390771 0x4bc46c8109071a 0x2052005c6810016) (w 0x640058801161a 0x36426c802110c2 0x180c6168b2b04f2 0x217c2ea84330c76)))) (q (q (q (w 0x1c040088001009a 0x216c423817311f2 0x24c00786350a92 0x2e001801f009a) (w 0x2054678801d10c1 0x218c37b8035108e 0x7c026885b10ba 0x3e001800b0126)) (q (w 0x293c62b839d171d 0x15e447d8e0f17e2 0x199472c40118baa 0x17545c98b5b1e8e) (w 0x109463540198006 0x741ca8f9a803b 0x3dc00880190932 0x12b45cb80048023))) (q (q (w 0x6615e8246800b 0x175400280111029 0x216c423885f02e6 0x134005809310ba) (w 0x4001800f003e 0x1a002c01f0026 0x1600f800508e2 0x27fa005c0030125)) (q (w 0x42338c130086 0x140008014801f 0x401880168023 0x57c0c64013800a) (w 0x32406a807f014e 0x1ec091854511ca 0x4c0048105173a 0xcbc000844f1cee))))) (q (q (q (q (w 0x14092804d0966 0x834327829a8013 0x4fc4cf8bfd014e 0x151467c89fb1582) (w 0x186c2ba8467173a 0x41c5808f0682 0x205402e802c8027 0x5600f885d000a)) (q (w 0x5200bc2290009 0x2182004c01f0012 0x217c0b987170026 0xc026885b05fa) (w 0x49402684b30002 0x24c00f8009002a 0x1b2004c8630006 0xc4128881010e))) (q (q (w 0x3b4007869c8027 0x29424a8b9d0c3e 0x19bc22985110a6a 0x13fc694856d0022) (w 0x68457f8ec5095a 0xc4498b491132 0x215c0098001000a 0xc0048875104a)) (q (w 0x3c078800a801f 0x156c042400f8012 0x2a4762811b1062 0x23c57f84ad0206) (w 0x7c00588150dee 0x562005c009001e 0x3e30d86ed06e2 0x18c427d817100bd)))) (q (q (q (w 0x1bdc1fb84a7045e 0x211c07b800e8027 0x216c37b80170a6e 0x2400f80930026) (w 0x2182007c0030016 0xc42f81730e2e 0x13442d8fb70002 0x3c00f809305fa)) (q (w 0x218c00180090016 0xe343468eb28013 0x294534870110c2 0x2d0c26c801106aa) (w 0x329421c863501b2 0x18ec3018c2d0542 0x245a485d50866 0x217c049802510ca))) (q (q (w 0x7c026885b10ba 0x2e00280010006 0x20544b781ad01fd 0x217c004801b06aa) (w 0x219400588470002 0x7c026885b004a 0x42005c0030126 0x12b460681a706aa)) (q (w 0x217c00484ff102a 0x24c01288650002 0x7c026885b0016 0x244dd80018006) (w 0x24a005c85d000a 0xf2007c00301d2 0x6406740138006 0x494423832f01ee))))))) (q (q (w 0x403580130a92 0x3c004800b0056 0x2a64052400f800a 0xc44008853707a6) (w 0x34c063819d03c2 0xbf4092863501da 0x2400084ff003e 0x2c049800f0026)) (q (w 0x125a007c003000a 0x3c0988bab01be 0x1ac01585d509fe 0x123c00680090002) (w 0x1404980130016 0x7a000c4710006 0x1000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h35 h36 h44 h52 h58 h59 h60 h64 h74 h78 h79 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3903 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,Z968,(R u37 Z1961 37),(R Z2804 u117 117)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4132,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u21 Z1143 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R Z538 u15 15),Z1353,Z2369,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u79 Z767 79),(R u79 Z1591 79),Z2541,Z3557⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z2011,Z2840⟩,⟨(R u79 Z335 79),Z1189,Z2220,(R u121 Z3143 121)⟩,⟨Z558,Z1393,(R Z2404 u15 15),Z3390⟩,⟨(R u79 Z810 79),Z1732,(R Z2593 u122 122),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1041,Z2047,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z406,Z1235,(R u37 Z2287 37),Z3193⟩,⟨(R Z614 u74 74),(R u21 Z1462 21),(R u79 Z2426 79),Z3449⟩,⟨(R Z904 u17 17),(R (R (R u36 (R Z1840 u35 35) 36) u44 44) u164 164),Z2646,Z3745⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4072 u32 32) u96 96),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1104 85),(R Z2086 u33 33),(R u57 Z2925 57)⟩,⟨Z474,Z1294,Z2340,Z3251⟩,⟨(R u78 Z713 78),(R u78 Z1532 78),Z2469,Z3503⟩,⟨Z936,(R u37 Z1910 37),Z2771,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3911,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R (R Z1983 u35 35) u167 167),Z2813⟩,⟨⟨(R u78 Z287 78),Z4139,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1157 85),(R (R Z2167 u74 74) u122 122),(R u121 Z3040 121)⟩,⟨(R u79 Z543 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3321⟩,⟨(R u79 Z774 79),Z1597,Z2560,Z3602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,Z2020,Z2850⟩,⟨(R Z349 u69 69),Z1201,Z2253,Z3158⟩,⟨Z567,Z1434,Z2411,Z3417⟩,⟨(R u78 Z818 78),Z1757,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2057,Z2896⟩,⟨(R u1 Z417 1),(R u57 Z1248 57),(R u101 Z2307 101),(R Z3207 u122 122)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1482 85),Z2435,Z3472⟩,⟨Z921,(R u37 Z1873 37),Z2686,Z3752⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4114,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1109 85),(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z481 u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2351 u14 14),Z3259⟩,⟨(R u78 Z721 78),Z1544,Z2480,Z3519⟩,⟨Z944,(R u101 Z1932 101),Z2790,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3922,Z35,Z35⟩,Z982,(R u101 Z1988 101),Z2824⟩,⟨⟨(R u78 Z293 78),Z4146,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1167 85),Z2183,(R u57 Z3111 57)⟩,⟨Z547,Z1372,Z2382,Z3326⟩,⟨Z795,Z1712,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4030,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1030,Z2025,(R Z2856 u117 117)⟩,⟨(R Z375 u136 136),Z1215,(R (R Z2273 u100 100) u124 124),Z3178⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1446 u96 96) u124 124),(R u79 Z2415 79),Z3425⟩,⟨Z895,Z1808,Z2627,Z3670⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z1076,(R Z2063 u100 100),Z2906⟩,⟨(R u65 Z447 65),(R u121 Z1268 121),(R u101 Z2317 101),Z3225⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1493 85),Z2450,Z3489⟩,⟨Z925,(R u101 Z1889 101),(R (R Z2699 u100 100) u124 124),Z3765⟩⟩,⟨⟨⟨Z173,Z4120,Z173,Z173⟩,Z1128,Z2117,(R u121 Z2938 121)⟩,⟨Z516,Z1325,Z2358,Z3263⟩,⟨(R u79 Z756 79),Z1553,Z2485,Z3525⟩,⟨Z954,(R u101 Z1936 101),Z2794,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3930,(R u1 Z40 1),(R u1 Z40 1)⟩,Z990,(R u101 Z1998 101),(R Z2832 u53 53)⟩,⟨⟨(R u79 Z331 79),Z4153,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1171 85),(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨Z554,Z1389,Z2388,Z3372⟩,⟨(R u79 (R u78 Z804 78) 79),(R u36 Z1726 36),(R Z2588 u122 122),Z3612⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4035 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,Z2031,Z2863⟩,⟨Z401,Z1224,(R u37 Z2278 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z601,(R u21 Z1455 21),Z2420,Z3441⟩,⟨Z899,(R (R Z1813 u97 97) u100 100),Z2642,Z3701⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4068 u32 32) u96 96),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1081 21),(R u57 Z2074 57),Z2910⟩,⟨Z462,(R u121 Z1280 121),Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z700 78),Z1518,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3496⟩,⟨Z929,Z1905,Z2766,Z3774⟩⟩,⟨⟨⟨Z181,Z4125,Z181,Z181⟩,(R u21 Z1133 21),Z2135,(R u121 Z2942 121)⟩,⟨Z528,(R (R Z1339 u74 74) u122 122),(R u78 Z2365 78),Z3304⟩,⟨(R u79 Z762 79),(R (R Z1576 u15 15) u32 32),(R u57 Z2490 57),Z3548⟩,⟨(R Z958 u17 17),(R u101 Z1941 101),Z2798,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3908,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R u37 Z1972 37),Z2806⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4133,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1144 21),Z2154,(R u121 Z3037 121)⟩,⟨(R u79 Z539 79),Z1355,(R u78 Z2370 78),Z3317⟩,⟨(R u79 Z771 79),Z1592,Z2547,Z3560⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3938,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2016 36),Z2841⟩,⟨(R u79 Z343 79),Z1192,Z2221,(R u121 Z3144 121)⟩,⟨Z562,Z1422,(R Z2406 u15 15),Z3412⟩,⟨(R u79 Z812 79),(R Z1737 u33 33),Z2594,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),Z2051,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z408 1),(R u57 Z1239 57),(R u37 Z2290 37),Z3199⟩,⟨(R Z615 u74 74),(R Z1470 u157 157),(R u79 Z2427 79),Z3469⟩,⟨(R Z906 u17 17),(R (R (R (R u36 (R Z1842 u35 35) 36) u44 44) u52 52) u164 164),Z2674,Z3746⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4075 u32 32) u96 96),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1106 85),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨Z475,Z1296,Z2341,Z3252⟩,⟨(R u78 (R Z718 u74 74) 78),Z1533,Z2471,Z3505⟩,⟨Z941,(R u37 Z1911 37),(R Z2776 u53 53),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u101 Z1985 101),Z2814⟩,⟨⟨(R u78 Z288 78),Z4140,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1158 85),(R (R Z2168 u74 74) u122 122),(R u121 Z3041 121)⟩,⟨(R u79 Z544 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2374 78),Z3322⟩,⟨(R u79 Z775 79),(R u79 Z1598 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4019 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,(R u36 Z2022 36),Z2851⟩,⟨Z353,(R Z1203 u32 32),Z2256,Z3166⟩,⟨Z570,(R (R Z1442 u96 96) u124 124),(R u79 Z2412 79),Z3418⟩,⟨Z821,Z1758,(R (R (R (R Z2618 u35 35) u52 52) u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R Z2058 u100 100),Z2897⟩,⟨(R u1 Z421 1),(R u57 Z1251 57),(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1487 85),Z2437,Z3473⟩,⟨Z922,(R u37 Z1875 37),(R (R Z2694 u100 100) u124 124),Z3755⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4115,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1110 85),(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨(R Z484 u14 14),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3260⟩,⟨(R u78 (R Z722 u74 74) 78),(R u78 Z1545 78),Z2482,Z3521⟩,⟨Z945,(R u101 Z1933 101),Z2791,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3924,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z983 u81 81),(R u101 Z1995 101),(R Z2827 u53 53)⟩,⟨⟨(R Z296 u69 69),Z4147,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z548,Z1375,Z2383,Z3327⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u36 Z1723 36),Z2579,Z3609⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,Z1033,(R u36 Z2028 36),(R Z2858 u117 117)⟩,⟨(R Z376 u136 136),Z1218,(R (R Z2274 u100 100) u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1447,Z2416,Z3427⟩,⟨Z896,Z1809,Z2630,Z3689⟩⟩,⟨⟨⟨Z147,Z4061,Z147,Z147⟩,(R u21 Z1077 21),Z2064,Z2907⟩,⟨(R u65 Z449 65),(R u121 Z1271 121),(R u101 Z2320 101),Z3227⟩,⟨(R u78 Z650 78),Z1496,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3491⟩,⟨Z926,(R u101 Z1891 101),Z2753,Z3767⟩⟩,⟨⟨⟨Z175,Z4122,Z175,Z175⟩,Z1129,Z2122,(R u121 Z2939 121)⟩,⟨Z520,(R Z1336 u122 122),(R u78 Z2359 78),Z3292⟩,⟨(R u79 Z757 79),Z1566,Z2486,Z3545⟩,⟨Z955,(R u101 Z1937 101),Z2795,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3931,(R u1 Z42 1),(R u1 Z42 1)⟩,Z992,(R u101 Z1999 101),Z2837⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,Z1180,Z2217,(R u121 Z3132 121)⟩,⟨(R u79 Z555 79),Z1390,Z2390,Z3373⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1727 36),(R Z2589 u122 122),Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,Z2035,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z403,Z1227,(R u37 Z2281 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z611,(R u21 Z1456 21),(R u79 Z2421 79),Z3443⟩,⟨Z900,(R (R Z1814 u97 97) u100 100),Z2643,Z3703⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R Z4069 u32 32) u96 96),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1083 21),(R u57 Z2076 57),Z2911⟩,⟨Z463,(R Z1282 u81 81),Z2330,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z705 78),(R (R Z1521 u14 14) u32 32),Z2465,Z3498⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),Z2767,Z3810⟩⟩,⟨⟨⟨Z184,Z4126,Z184,Z184⟩,(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨Z532,(R (R Z1340 u74 74) u122 122),Z2366,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u79 Z763 79),(R (R Z1577 u15 15) u32 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3550⟩,⟨(R Z959 u17 17),Z1957,Z2799,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3909,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u37 Z1973 37),Z2811⟩,⟨⟨(R u78 Z284 78),Z4134,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1154 u151 151),(R Z2164 u122 122),(R u121 Z3038 121)⟩,⟨Z541,Z1358,(R u78 Z2371 78),Z3318⟩,⟨(R u79 Z772 79),(R u79 Z1595 79),Z2548,Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3939,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2017 36),Z2842⟩,⟨(R u79 Z344 79),Z1194,Z2222,(R u121 Z3150 121)⟩,⟨Z565,Z1423,(R Z2408 u15 15),Z3413⟩,⟨(R u78 Z814 78),Z1755,Z2607,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),Z2052,Z2887⟩,⟨(R u1 Z414 1),(R u57 Z1242 57),(R Z2299 u173 173),(R Z3205 u122 122)⟩,⟨Z616,(R u85 Z1475 85),(R u79 Z2428 79),Z3470⟩,⟨(R Z908 u17 17),(R (R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52) u164 164),Z2677,Z3747⟩⟩,⟨⟨⟨Z158,(R (R Z4077 u32 32) u96 96),Z158,Z158⟩,(R u85 Z1107 85),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨Z479,Z1305,Z2343,Z3257⟩,⟨(R u78 (R Z719 u74 74) 78),(R u78 Z1536 78),Z2473,Z3506⟩,⟨Z942,(R u37 Z1913 37),(R Z2777 u53 53),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,(R u101 Z1986 101),Z2815⟩,⟨⟨Z289,Z4141,Z289,Z289⟩,(R u85 Z1159 85),(R (R Z2169 u74 74) u122 122),Z3105⟩,⟨(R u79 Z545 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2375 78),Z3323⟩,⟨(R u79 Z776 79),(R u79 Z1599 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,(R u36 Z2023 36),Z2852⟩,⟨Z370,(R Z1206 u32 32),Z2262,Z3167⟩,⟨Z576,(R (R Z1443 u96 96) u124 124),Z2413,Z3420⟩,⟨Z883,(R (R Z1760 u97 97) u100 100),(R (R (R (R Z2619 u35 35) u52 52) u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R Z2060 u100 100),Z2901⟩,⟨(R Z429 u137 137),(R Z1256 u17 17),(R u101 Z2311 101),(R Z3210 u122 122)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1488 85),Z2439,Z3475⟩,⟨Z923,(R u37 Z1879 37),(R (R Z2697 u100 100) u124 124),Z3756⟩⟩,⟨⟨⟨Z162,Z4116,Z162,Z162⟩,(R u85 Z1111 85),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨Z512,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2354 u14 14),Z3261⟩,⟨(R u78 (R Z723 u74 74) 78),(R u78 Z1546 78),Z2483,Z3522⟩,⟨Z946,(R u101 Z1934 101),Z2792,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3925 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z985 u81 81),(R u101 Z1996 101),(R Z2829 u53 53)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4150,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1169 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u79 Z550 79),Z1384,Z2385,Z3328⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u36 Z1724 36),Z2580,Z3610⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4033,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1035,(R u36 Z2029 36),Z2859⟩,⟨Z382,Z1220,(R (R Z2275 u100 100) u124 124),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1449 21),(R u79 Z2417 79),Z3428⟩,⟨Z897,Z1810,Z2639,Z3690⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4063,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1078 21),(R u57 Z2067 57),Z2908⟩,⟨(R u65 Z450 65),(R u121 Z1274 121),(R u101 Z2322 101),Z3231⟩,⟨(R u78 Z651 78),Z1500,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3493⟩,⟨Z927,(R u101 Z1895 101),Z2764,Z3769⟩⟩,⟨⟨⟨Z178,Z4123,Z178,Z178⟩,(R u21 Z1130 21),Z2124,(R u121 Z2940 121)⟩,⟨Z521,(R (R Z1337 u74 74) u122 122),Z2361,Z3293⟩,⟨(R u79 Z760 79),Z1571,Z2487,Z3546⟩,⟨Z956,(R u101 Z1938 101),Z2796,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,Z995,(R u101 Z2000 101),Z2838⟩,⟨⟨Z333,Z4164,Z333,Z333⟩,Z1182,Z2218,(R u121 Z3137 121)⟩,⟨(R u79 Z556 79),Z1391,Z2394,Z3376⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 Z1728 36),(R Z2591 u122 122),Z3632⟩⟩,⟨⟨⟨(R (R Z113 u35 35) u131 131),Z4042,(R (R Z113 u35 35) u131 131),(R (R Z113 u35 35) u131 131)⟩,Z1039,Z2045,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z404,(R Z1233 u96 96),(R u37 Z2284 37),Z3188⟩,⟨(R Z612 u74 74),(R u21 Z1458 21),(R u79 Z2424 79),Z3445⟩,⟨Z901,(R u36 Z1831 36),Z2644,Z3706⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4070 u32 32) u96 96),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1085 21),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨Z469,Z1288,Z2332,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z706 78),(R (R Z1524 u14 14) u32 32),Z2467,Z3500⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),Z2768,Z3811⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4129,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1141 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R Z533 u15 15),Z1341,Z2367,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u79 Z764 79),(R (R Z1578 u15 15) u32 32),(R u121 Z2516 121),Z3551⟩,⟨(R Z962 u17 17),Z1958,(R Z2802 u117 117),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3910,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z971,(R u37 Z1974 37),Z2812⟩,⟨⟨Z285,Z4137,Z285,Z285⟩,(R u85 Z1156 85),(R (R Z2166 u74 74) u122 122),(R u121 Z3039 121)⟩,⟨Z542,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2372,Z3319⟩,⟨(R u79 Z773 79),(R u79 Z1596 79),Z2551,Z3601⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z2019,Z2849⟩,⟨(R u79 Z346 79),Z1195,Z2250,(R Z3155 u117 117)⟩,⟨Z566,Z1428,Z2409,Z3415⟩,⟨(R u78 Z816 78),Z1756,(R (R (R (R Z2615 u35 35) u52 52) u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4050 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1050 21),Z2053,Z2888⟩,⟨(R u1 Z415 1),(R u57 Z1245 57),(R u101 Z2304 101),(R Z3206 u122 122)⟩,⟨(R Z617 u74 74),(R u85 Z1481 85),Z2429,Z3471⟩,⟨Z920,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2680,Z3749⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4078 u32 32) u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1108 85),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨(R Z480 u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2346,Z3258⟩,⟨(R u78 (R Z720 u74 74) 78),(R u78 Z1543 78),Z2478,Z3517⟩,⟨Z943,(R u37 Z1914 37),(R Z2778 u53 53),Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3917,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z981,(R u101 Z1987 101),Z2823⟩,⟨⟨(R u78 Z290 78),Z4144,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1166 85),Z2170,(R u57 Z3106 57)⟩,⟨Z546,Z1369,Z2376,Z3325⟩,⟨Z777,(R Z1601 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3606⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1024,(R u36 Z2024 36),(R Z2855 u117 117)⟩,⟨Z373,Z1214,(R (R Z2270 u100 100) u124 124),Z3168⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1445 u96 96) u124 124),Z2414,Z3424⟩,⟨Z894,(R (R Z1761 u97 97) u100 100),Z2626,Z3668⟩⟩,⟨⟨⟨Z139,Z4057,Z139,Z139⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2062 u100 100),Z2903⟩,⟨(R u65 Z446 65),(R u121 Z1265 121),(R u101 Z2313 101),Z3211⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1490 85),Z2444,Z3488⟩,⟨Z924,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2698 u100 100) u124 124),Z3757⟩⟩,⟨⟨⟨Z172,Z4117,Z172,Z172⟩,(R u85 Z1112 85),(R Z2112 u97 97),(R u121 Z2937 121)⟩,⟨Z515,Z1315,Z2356,Z3262⟩,⟨(R u79 Z753 79),(R Z1548 u96 96),Z2484,Z3524⟩,⟨Z953,(R u101 Z1935 101),Z2793,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R u101 Z1997 101),(R Z2830 u53 53)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4152,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1170 85),(R (R (R (R Z2194 u35 35) u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u79 Z551 79),Z1388,Z2387,Z3352⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1725 36),Z2586,Z3611⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1036,(R u36 Z2030 36),Z2862⟩,⟨Z400,Z1221,Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z600,(R u21 Z1452 21),(R u79 Z2418 79),Z3430⟩,⟨Z898,Z1811,Z2641,Z3697⟩⟩,⟨⟨⟨Z149,Z4064,Z149,Z149⟩,(R u21 Z1080 21),(R u57 Z2070 57),Z2909⟩,⟨(R Z455 u74 74),(R u121 Z1277 121),Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z654 78),Z1507,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩,⟨Z928,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2765,Z3773⟩⟩,⟨⟨⟨Z179,Z4124,Z179,Z179⟩,(R u21 Z1131 21),Z2126,(R u121 Z2941 121)⟩,⟨Z522,(R (R Z1338 u74 74) u122 122),(R u78 Z2362 78),Z3298⟩,⟨(R u79 Z761 79),(R (R Z1574 u15 15) u32 32),Z2488,Z3547⟩,⟨(R Z957 u17 17),(R u101 Z1939 101),Z2797,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1001,Z2009,Z2839⟩,⟨⟨(R u79 Z334 79),Z4167,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1188,Z2219,(R u121 Z3138 121)⟩,⟨(R u79 Z557 79),Z1392,Z2399,Z3384⟩,⟨(R u79 Z808 79),Z1729,(R Z2592 u122 122),Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1040,Z2046,(R (R Z2882 u52 52) u184 184)⟩,⟨Z405,(R Z1234 u96 96),(R u37 Z2285 37),Z3192⟩,⟨(R Z613 u74 74),(R u21 Z1461 21),Z2425,Z3446⟩,⟨Z903,(R (R (R (R u36 (R Z1839 u35 35) 36) u44 44) u52 52) u164 164),Z2645,Z3742⟩⟩,⟨⟨⟨Z155,(R (R Z4071 u32 32) u96 96),Z155,Z155⟩,(R u85 Z1103 85),(R u57 Z2083 57),(R u57 Z2924 57)⟩,⟨Z473,Z1293,Z2335,Z3246⟩,⟨(R u78 Z707 78),(R (R Z1526 u14 14) u32 32),Z2468,Z3501⟩,⟨(R Z934 u81 81),(R u37 Z1908 37),Z2770,Z3813⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4131,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1142 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z534 u15 15),Z1352,(R u78 Z2368 78),(R (R Z3315 u96 96) u124 124)⟩,⟨(R u79 Z766 79),(R Z1579 u15 15),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3553⟩,⟨Z967,(R u37 Z1960 37),(R Z2803 u117 117),Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
