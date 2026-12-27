import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2715289 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228259887) (lf 1826911) (lf 3244337)) (node (lf 95117487743109) (lf 855784546461073558) (lf 1071984270166999238) (lf 126454038577176)) (node (lf 14429659287) (lf 963883583311200390) (lf 140203907735783) (lf 12080472116)) (node (lf 55528894341157) (lf 12396716465226540220432) (lf 8523833435) (lf 55528894341157))) (node (node (lf 1409359877) (lf 7583703085) (lf 140202699579599) (lf 3342667)) (node (lf 7674638256168252833928) (lf 8523341879) (lf 132506789404901) (lf 876572)) (node (lf 17593863946260) (lf 745539) (lf 508967238281003056) (lf 14362894422)) (node (lf 56628540137479) (lf 14161584277) (lf 69826371108926) (lf 56628540137479))) (node (node (lf 1105927) (lf 12282405043) (lf 1153043564894748832) (lf 3211631)) (node (lf 15944596496403) (lf 4161142816) (lf 876643) (lf 14362632278)) (node (lf 51129505521685) (lf 6241755205) (lf 811091) (lf 126458199326806)) (node (lf 792726454291169416) (lf 999917878962176150) (lf 3195139) (lf 792726454291169416))) (node (node (lf 1122313) (lf 1098977826827436180) (lf 9003074085041039229092) (lf 125353990062096)) (node (lf 810731505810817156) (lf 15369609413) (lf 132507057823949) (lf 1376323)) (node (lf 2214797329) (lf 6375989319) (lf 2040053) (lf 139653412798566)) (node (lf 1053944579064430754) (lf 6241869907) (lf 3227941) (lf 1053944579064430754)))) (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 1576329145188302926) (lf 3211583)) (node (lf 113809185431687) (lf 549473243359494170) (lf 1071983720075411622) (lf 136349643374616)) (node (lf 12282159251) (lf 5436399625) (lf 140203907735727) (lf 139650057355316)) (node (lf 10773348927598900822020) (lf 14027432081) (lf 16846119099) (lf 10773348927598900822020))) (node (node (lf 4630683653) (lf 97318390276241) (lf 17248805081) (lf 3178845)) (node (lf 5570224147) (lf 11732696719070832541742) (lf 132506789404841) (lf 17046683676)) (node (lf 720660063086346376) (lf 1794253) (lf 132507192074449) (lf 15436636262)) (node (lf 127005338443943) (lf 1098997070428668052) (lf 1153061709118554334) (lf 127005338443943))) (node (node (lf 2617434119) (lf 12282388627) (lf 15504023779) (lf 3252619)) (node (lf 29139004497941) (lf 581699) (lf 1925347) (lf 15436374118)) (node (lf 12819030159) (lf 14832771277) (lf 2056437) (lf 136353804124246)) (node (lf 1044931881915957384) (lf 1777879) (lf 3293443) (lf 1044931881915957384))) (node (node (lf 13745036271621) (lf 34638307680295) (lf 9003074085041038983332) (lf 136349106503696)) (node (lf 30238247673863) (lf 1630279) (lf 1080994218401956012) (lf 15436415078)) (node (lf 10805780625) (lf 7449731087) (lf 2007221) (lf 16644923512)) (node (lf 7315234853) (lf 14832853147) (lf 3227943) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 12819226791) (lf 14967038159) (lf 3227973)) (node (lf 1187857) (lf 16845889723) (lf 7047274597) (lf 1376284)) (node (lf 14429642887) (lf 57179302821896) (lf 9372026984762365821102) (lf 125356540198966)) (node (lf 99517145063557) (lf 6107619411) (lf 999532) (lf 99517145063557))) (node (node (lf 11074084997) (lf 1080961229026328720) (lf 17248788697) (lf 3211615)) (node (lf 14161191059) (lf 12819292335) (lf 136904835899561) (lf 12080930868)) (node (lf 972865490711134344) (lf 1925327) (lf 9445818464107210014896) (lf 1925315)) (node (lf 127005875364007) (lf 52232641470535) (lf 1148555359906676926) (lf 127005875364007))) (node (node (lf 10134560903) (lf 3557179412) (lf 59930162274341) (lf 9663905808)) (node (lf 10182836931262867980292) (lf 1630403) (lf 62129722662989) (lf 16107044899)) (node (lf 999903581619568790) (lf 13758931085) (lf 2056419) (lf 15772450916)) (node (lf 1417379) (lf 14564384921) (lf 3293449) (lf 1417379))) (node (node (lf 84122371432583) (lf 34088551858198) (lf 61029808136231) (lf 10939990040)) (node (lf 47832446984199) (lf 5839052807) (lf 62129856897103) (lf 16644374648)) (node (lf 417827) (lf 14966972615) (lf 140754200461544) (lf 139654083887216)) (node (lf 11879686285) (lf 16846119067) (lf 3162411) (lf 11879686285)))) (node (node (node (lf 1335443) (lf 16040452239) (lf 1827023) (lf 3195211)) (node (lf 7674566190327676371080) (lf 1564735) (lf 66528037642341) (lf 1597468)) (node (lf 18143619768341) (lf 630851) (lf 62129856716849) (lf 131953610063926)) (node (lf 125905692565637) (lf 1794259) (lf 69826438225983) (lf 125905692565637))) (node (node (lf 11074183301) (lf 3557187603) (lf 1153043565163249872) (lf 3342687)) (node (lf 12013756563) (lf 1144019321196298414) (lf 1117024664621449384) (lf 1597475)) (node (lf 14698111123) (lf 1679437) (lf 9445818463007429755056) (lf 16644595832)) (node (lf 8486322024707295297670) (lf 47834259308566) (lf 17249018097) (lf 8486322024707295297670))) (node (node (lf 13355835527) (lf 99517816152213) (lf 486444291670442020) (lf 100065222246416)) (node (lf 99516071190661) (lf 6778626117) (lf 62129722466349) (lf 17046683683)) (node (lf 1318945) (lf 1695823) (lf 1859763) (lf 15435915366)) (node (lf 1532079) (lf 16711884953) (lf 3211543) (lf 1532079))) (node (node (lf 92918464454789) (lf 104465887019174) (lf 495453140528185382) (lf 10201096216)) (node (lf 100615582834835) (lf 56630687883271) (lf 69826438291535) (lf 13087703092)) (node (lf 1466531) (lf 1712209) (lf 2056315) (lf 1466531)) (node (lf 15906349229) (lf 6241755165) (lf 3309867) (lf 15906349229))))) (node (node (node (node (lf 548869) (lf 7449485359) (lf 69825364451415) (lf 3309873)) (node (lf 112709673787525) (lf 1531963) (lf 1071984270166999206) (lf 10201423896)) (node (lf 100615582834823) (lf 1035941177349128326) (lf 132507192058063) (lf 15772057652)) (node (lf 55528894275589) (lf 16174948559) (lf 8523833403) (lf 55528894275589))) (node (node (lf 2483101701) (lf 7583703057) (lf 14967038159) (lf 3178833)) (node (lf 1543675923) (lf 8523341871) (lf 136904835916005) (lf 1925148)) (node (lf 13745371906056) (lf 12175328519692063703106) (lf 508967238012370992) (lf 15301640259)) (node (lf 10846928735012479320070) (lf 1098999269854691524) (lf 141304358985967) (lf 10846928735012479320070))) (node (node (lf 1543577607) (lf 12550840499) (lf 1153042465383121056) (lf 3244399)) (node (lf 29138736029715) (lf 393248) (lf 1007723) (lf 15301640227)) (node (lf 51129237020685) (lf 7315497029) (lf 811059) (lf 14362173526)) (node (lf 1044931881915957412) (lf 972895731106496662) (lf 3227907) (lf 1044931881915957412))) (node (node (lf 13745036271623) (lf 9002857884217955877012) (lf 8707908163813707907236) (lf 126453501706256)) (node (lf 1237015) (lf 13758931077) (lf 132507057823917) (lf 1597608)) (node (lf 10805780625) (lf 7449731143) (lf 16712114357) (lf 16107044971)) (node (lf 1417261) (lf 6376087635) (lf 3309861) (lf 1417261)))) (node (node (node (lf 1106053) (lf 11879702695) (lf 14967070935) (lf 3277119)) (node (lf 13892722831) (lf 12819341499) (lf 1908841) (lf 139648178307096)) (node (lf 14429642899) (lf 7047012361) (lf 140203773452495) (lf 12214362166)) (node (lf 99517413531813) (lf 16174948497) (lf 1144052309766652090) (lf 99517413531813))) (node (node (lf 4630814725) (lf 132503030833321) (lf 17248805073) (lf 3244381)) (node (lf 10134659219) (lf 12819325111) (lf 136904835915945) (lf 1376291)) (node (lf 7969714099905612644488) (lf 1925325) (lf 141303419347153) (lf 876611)) (node (lf 100616656707719) (lf 1098999269451923604) (lf 1153061709118554302) (lf 100616656707719))) (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 8634112179769926238370) (lf 3187075)) (node (lf 29138736029701) (lf 680003) (lf 2056427) (lf 1925155)) (node (lf 14966513807) (lf 15906513101) (lf 2007267) (lf 139652339056726)) (node (lf 1044931881915941000) (lf 16711885015) (lf 3326211) (lf 1044931881915941000))) (node (node (lf 1677795333) (lf 30239992635415) (lf 1892455) (lf 139647641436176)) (node (lf 47830433718279) (lf 5839118407) (lf 1067481769849749676) (lf 1376363)) (node (lf 1335331) (lf 4058707078566841466894) (lf 2039929) (lf 17046683755)) (node (lf 486415151055273996) (lf 16846151899) (lf 3260711) (lf 486415151055273996)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 17114587351) (lf 3293509)) (node (lf 44533509398537) (lf 12550824091) (lf 66528037642343) (lf 12080021532)) (node (lf 14429905047) (lf 57179973926920) (lf 1974385) (lf 126456051843126)) (node (lf 125906229469349) (lf 5839151123) (lf 999516) (lf 125906229469349))) (node (node (lf 13221568645) (lf 1466419) (lf 17248788641) (lf 3277151)) (node (lf 10403111059) (lf 140200551833775) (lf 136905372803241) (lf 12214255651)) (node (lf 972865490711117960) (lf 1794243) (lf 8892402629997261095088) (lf 16107044931)) (node (lf 127005875298439) (lf 52232641470487) (lf 141304358969585) (lf 127005875298439))) (node (node (lf 11208302727) (lf 29140413874196) (lf 486445941139456068) (lf 10939924496)) (node (lf 99516071190675) (lf 1728707) (lf 62129722662957) (lf 16107462768)) (node (lf 999903581619568782) (lf 15906611405) (lf 2056403) (lf 131956697071716)) (node (lf 1532077) (lf 136903762043033) (lf 3178773) (lf 1532077))) (node (node (lf 92918464454791) (lf 30239925518358) (lf 495453140528414790) (lf 11275534360)) (node (lf 10256632912558071889926) (lf 6912794631) (lf 62129856897071) (lf 17047027838)) (node (lf 811043) (lf 16040714439) (lf 140754200461528) (lf 139654620758136)) (node (lf 15906250925) (lf 9224371956933029675162) (lf 3195179) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 1450033) (lf 2089183) (lf 3244363)) (node (lf 7674638247921714299016) (lf 4228341815) (lf 7584161893) (lf 14362001436)) (node (lf 13745439023113) (lf 745549) (lf 62129722695729) (lf 136351656640566)) (node (lf 125906229436549) (lf 1728659) (lf 69827176546398) (lf 125906229436549))) (node (node (lf 13221666949) (lf 3959873587) (lf 999920078052524192) (lf 3178861)) (node (lf 14161240211) (lf 4228259873) (lf 1925227) (lf 1335363)) (node (lf 14698373275) (lf 5436448837) (lf 1007715) (lf 17046683715)) (node (lf 97318121824421) (lf 51682885550102) (lf 141304291852528) (lf 97318121824421))) (node (node (lf 11208417415) (lf 846776247694688404) (lf 486445941139210276) (lf 9664225296)) (node (lf 10268876933) (lf 5167947781) (lf 7315693645) (lf 17046986878)) (node (lf 18143888220177) (lf 5436465223) (lf 1728691) (lf 15772467302)) (node (lf 1925295) (lf 16711884953) (lf 3277079) (lf 1925295))) (node (node (lf 92919001325701) (lf 104465887019158) (lf 131407277777095) (lf 13087473688)) (node (lf 118207768879251) (lf 127008023109831) (lf 69826438291503) (lf 117659824472116)) (node (lf 1859747) (lf 7583965263) (lf 1040507) (lf 1859747)) (node (lf 15906218125) (lf 1567303803656044572) (lf 3326251) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 4228243495) (lf 69825364418639) (lf 3326257)) (node (lf 112161729912964) (lf 4228341811) (lf 1044962122311188646) (lf 15771828248)) (node (lf 118207768879239) (lf 5436399685) (lf 132507192058031) (lf 131953475846196)) (node (lf 10773132750418740527108) (lf 14027448465) (lf 17114816731) (lf 10773132750418740527108))) (node (node (lf 4630585349) (lf 11216124826914795126800) (lf 17114587351) (lf 3293521)) (node (lf 5570207763) (lf 69823216705591) (lf 128108608659625) (lf 16107044892)) (node (lf 17593863946248) (lf 1695949) (lf 508966138500743216) (lf 15302418532)) (node (lf 10847144907794593103878) (lf 990910679371776148) (lf 141304358985919) (lf 10847144907794593103878))) (node (node (lf 2617319431) (lf 12148170899) (lf 1859683) (lf 3285391)) (node (lf 29139004465171) (lf 1597507) (lf 1941739) (lf 15302156388)) (node (lf 12819112087) (lf 7315628109) (lf 679987) (lf 15772336214)) (node (lf 8560081976655523119240) (lf 999917878962077846) (lf 3252619) (lf 8560081976655523119240))) (node (node (lf 1140924423) (lf 1098981675319459988) (lf 9003056068993060733092) (lf 15771762704)) (node (lf 30238247673875) (lf 15369543813) (lf 132507057627309) (lf 14362673238)) (node (lf 1319065) (lf 5302181903) (lf 2007269) (lf 16108052592)) (node (lf 3288703013) (lf 14967087323) (lf 3326245) (lf 3288703013)))) (node (node (node (lf 1204357) (lf 12819243183) (lf 17114587355) (lf 3350935)) (node (lf 13892706439) (lf 16845873339) (lf 62129454243941) (lf 286748)) (node (lf 118209782145171) (lf 57179973926980) (lf 140203773452463) (lf 13087719478)) (node (lf 95119098552453) (lf 1080978823360118928) (lf 8255283293) (lf 95119098552453))) (node (node (lf 9463472261) (lf 132503030800529) (lf 14966988961) (lf 3293533)) (node (lf 10403094675) (lf 140200551866551) (lf 136905372803301) (lf 1376419)) (node (lf 972865490711134356) (lf 1695939) (lf 141303419314385) (lf 1925187)) (node (lf 127005875314855) (lf 1098999269854576788) (lf 1153061709118423230) (lf 127005875314855))) (node (node (lf 4765048839) (lf 1482805) (lf 1876069) (lf 3219847)) (node (lf 29139004465157) (lf 811075) (lf 1941613) (lf 1335403)) (node (lf 14966841495) (lf 14832738501) (lf 2007251) (lf 126459138850916)) (node (lf 10994736881380318609442) (lf 14564384921) (lf 3350935) (lf 10994736881380318609442))) (node (node (lf 1677860873) (lf 34638307581975) (lf 61029808365607) (lf 10200776728)) (node (lf 47832447000599) (lf 6912860231) (lf 1957999) (lf 1925288)) (node (lf 303139) (lf 14027448519) (lf 141303956283609) (lf 17047576702)) (node (lf 11879686309) (lf 14967070875) (lf 3309863) (lf 11879686309)))) (node (node (node (lf 1335431) (lf 12819226767) (lf 1827031) (lf 3342661)) (node (lf 114908697059465) (lf 16845856923) (lf 7584161895) (lf 12214255644)) (node (lf 118209782145159) (lf 57179973910536) (lf 62129856946257) (lf 12214689846)) (node (lf 125905424130181) (lf 12470404365078690807826) (lf 884828) (lf 125905424130181))) (node (node (lf 10000375941) (lf 3691421747) (lf 17248755921) (lf 3293535)) (node (lf 12013723795) (lf 17114325175) (lf 1117024664621465828) (lf 12215148598)) (node (lf 1270064574820999186) (lf 1925339) (lf 9445818464107209818288) (lf 16107724912)) (node (lf 8486322024707362447522) (lf 51682885648454) (lf 17249067257) (lf 8486322024707362447522))) (node (node (lf 13355786375) (lf 3557064724) (lf 486445941139456036) (lf 11275468816)) (node (lf 10268876947) (lf 1859779) (lf 7584194637) (lf 16643981347)) (node (lf 999903581619536014) (lf 14832738445) (lf 2056371) (lf 136354743648356)) (node (lf 1925293) (lf 2040025) (lf 3277077) (lf 1925293))) (node (node (lf 92919001325703) (lf 34088551759894) (lf 495453140528414758) (lf 98966247473176)) (node (lf 10256777044238822162438) (lf 56630687948871) (lf 69826572574799) (lf 100067638165556)) (node (lf 1351843) (lf 13893165199) (lf 136905574121688) (lf 1351843)) (node (lf 12684992677) (lf 1810525) (lf 3244331) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 7583703087) (lf 140202699612375) (lf 3260747)) (node (lf 7674638256168252850316) (lf 8523341883) (lf 8121032805) (lf 15301640220)) (node (lf 18143619751945) (lf 647235) (lf 62129722499121) (lf 139650191573046)) (node (lf 1368103) (lf 14698602707) (lf 69827176546366) (lf 1368103))) (node (node (lf 13221798021) (lf 3691405331) (lf 1153043565163249824) (lf 3309933)) (node (lf 7748434236364146507923) (lf 507952) (lf 893035) (lf 1597603)) (node (lf 119859250946194) (lf 6241787981) (lf 1007699) (lf 17047249022)) (node (lf 128104447402149) (lf 122609976533143) (lf 3162371) (lf 128104447402149))) (node (node (lf 13355901063) (lf 1098981675319574692) (lf 128108474179749) (lf 13087408144)) (node (lf 12147957909) (lf 6778560517) (lf 7315693613) (lf 12080971828)) (node (lf 2214830105) (lf 6376005711) (lf 1126034062429536434) (lf 131956831289446)) (node (lf 1532067) (lf 1794139) (lf 3326235) (lf 1532067))) (node (node (lf 92919001391241) (lf 100617260679318) (lf 128108608413863) (lf 117657945423896)) (node (lf 10268893319) (lf 118211393151111) (lf 110620845065368920025317422) (lf 125356405981236)) (node (lf 1351717) (lf 7583965261) (lf 1007707) (lf 1351717)) (node (lf 1433647) (lf 1810651) (lf 3178801) (lf 1433647))))) (node (node (node (node (lf 548871) (lf 7449468967) (lf 1576312102422495310) (lf 3227955)) (node (lf 9731956871) (lf 8254906427) (lf 1071984270166769830) (lf 131951596797976)) (node (lf 118209782161559) (lf 4765294601) (lf 140203907735759) (lf 136351522422836)) (node (lf 10773348923200854310916) (lf 16174948557) (lf 17114816699) (lf 10773348923200854310916))) (node (node (lf 2483200005) (lf 132503030849705) (lf 17114587343) (lf 3277139)) (node (lf 1812127763) (lf 69823216672815) (lf 136905372803303) (lf 16643981340)) (node (lf 17593863929864) (lf 1679555) (lf 132507192107185) (lf 15435874371)) (node (lf 96218610196615) (lf 1098999269854691476) (lf 140204578824383) (lf 96218610196615))) (node (node (lf 4764803079) (lf 12550856883) (lf 6913040483) (lf 3342703)) (node (lf 15944596496389) (lf 565315) (lf 1958123) (lf 15435874339)) (node (lf 12819062935) (lf 14027432133) (lf 67076786634802) (lf 131955757547606)) (node (lf 1044928033423917192) (lf 999917328870719638) (lf 3260675) (lf 1044928033423917192))) (node (node (lf 1677795335) (lf 1499191) (lf 9003074083391570215076) (lf 131951059927056)) (node (lf 47830433718291) (lf 1026932878448541828) (lf 130307497500845) (lf 15302197348)) (node (lf 1319057) (lf 7449862223) (lf 16443547829) (lf 16643981419)) (node (lf 7315267629) (lf 16846135515) (lf 3211559) (lf 7315267629)))) (node (node (node (lf 1335429) (lf 16040468655) (lf 1827035) (lf 3178821)) (node (lf 927837190414786694) (lf 12819325083) (lf 66527500755045) (lf 1335324)) (node (lf 12282159239) (lf 43985163288584) (lf 8855513644349823500462) (lf 117659958689846)) (node (lf 125905692598437) (lf 1728595) (lf 8188166236) (lf 125905692598437))) (node (node (lf 10000343173) (lf 1080961229026328744) (lf 17248805025) (lf 3342685)) (node (lf 12013707411) (lf 17114325179) (lf 132506789388457) (lf 12080021539)) (node (lf 972861642219094152) (lf 1794255) (lf 9445818464107210014928) (lf 1597547)) (node (lf 127004935774343) (lf 1761367) (lf 1153061708313116862) (lf 127004935774343))) (node (node (lf 9597689991) (lf 3557179428) (lf 59930162520101) (lf 83572547584016)) (node (lf 10182728842672787832836) (lf 1614019) (lf 7584194661) (lf 1925283)) (node (lf 999887088542466190) (lf 15906480325) (lf 2007219) (lf 15301697636)) (node (lf 1433773) (lf 16711885015) (lf 3211529) (lf 1433773))) (node (node (lf 9739988966106397196292) (lf 34088551858214) (lf 56631493189671) (lf 10200834072)) (node (lf 47832446984211) (lf 6912925767) (lf 69826572574823) (lf 16107503728)) (node (lf 319523) (lf 14027448463) (lf 1153058410180968664) (lf 136355548954736)) (node (lf 12685025453) (lf 14698569883) (lf 3326247) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 16040583343) (lf 17114587343) (lf 3162443)) (node (lf 6493974569610265067656) (lf 12685099180) (lf 8121032807) (lf 548892)) (node (lf 1253401) (lf 647245) (lf 62129856946225) (lf 15772074038)) (node (lf 125906229502117) (lf 1761491) (lf 2089087) (lf 125906229502117))) (node (node (lf 13221601413) (lf 3959857203) (lf 17248690337) (lf 3318163)) (node (lf 14161207443) (lf 17114325167) (lf 1117024664621465768) (lf 548899)) (node (lf 12550627475) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 16643981379)) (node (lf 8486285992611741450374) (lf 51682885648406) (lf 17249067249) (lf 8486285992611741450374))) (node (node (lf 11208351879) (lf 103915996995749) (lf 468429893160960036) (lf 98965710602256)) (node (lf 12147925139) (lf 1613893) (lf 7584194605) (lf 16644333688)) (node (lf 999903581216882830) (lf 15906480269) (lf 1859795) (lf 139653278580836)) (node (lf 1433763) (lf 1777817) (lf 3293461) (lf 1433763))) (node (node (lf 84122371432581) (lf 105015642742935) (lf 468430992672604198) (lf 100065759117336)) (node (lf 10268893331) (lf 56630151012359) (lf 69826572574767) (lf 12080144436)) (node (lf 1368227) (lf 16040714383) (lf 140754200363224) (lf 1368227)) (node (lf 15906218149) (lf 6241869853) (lf 3260715) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 3288702993) (lf 17114587355) (lf 3293515)) (node (lf 7674638256168252850312) (lf 4228309039) (lf 8121098345) (lf 15435874332)) (node (lf 144128933447761928) (lf 745551) (lf 508967238281003088) (lf 14362001475)) (node (lf 56628540203047) (lf 14430134419) (lf 69827176415294) (lf 56628540203047))) (node (node (lf 7231862348606289805445) (lf 92484965266054652776169490) (lf 1153043565163184288) (lf 3342701)) (node (lf 1220629) (lf 507936) (lf 909419) (lf 14362001443)) (node (lf 51129505521691) (lf 7315529805) (lf 1007667) (lf 125358687682646)) (node (lf 128104984289447) (lf 999917878962176198) (lf 3187075) (lf 128104984289447))) (node (node (lf 13356032135) (lf 1098981675319574676) (lf 9003074085041039229124) (lf 117657408552976)) (node (lf 12147925125) (lf 11953940561512599404548) (lf 110016382146554406048989228) (lf 12215189558)) (node (lf 2214830097) (lf 7449747535) (lf 16712114405) (lf 136354877866086)) (node (lf 1925307) (lf 6376104027) (lf 3178789) (lf 1925307))) (node (node (lf 684626317392527492) (lf 104465886920854) (lf 131407143297191) (lf 125354526933016)) (node (lf 12282175639) (lf 127008023044231) (lf 110621361578709332567638062) (lf 126455917625396)) (node (lf 29140078338053) (lf 7583965201) (lf 1007675) (lf 29140078338053)) (node (lf 3288719399) (lf 1810637) (lf 3211569) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9923bac2ef0769 0x9ea12dc25b0a9e 0x15ec2cf42658482 0x1de629e859e8eef) (w 0x9ca3bdc421077d 0x11a23bec4770a86 0x61a231c4630a96 0x242de85bf0bbe)) (q (w 0x1dfe2ac848288d3 0x16723c0c0ed0241 0x154c2d4478389de 0x1e1e03681248f0b) (w 0xeda3c4c53f04e1 0x15341d2478b8a8a 0x8d413843a5875a 0x1e3608083c0875b))) (q (q (w 0x1e3e07b80fd0039 0x17aa3c8c0c904a1 0x59409845eb8c8a 0x1e5622384728f27) (w 0x18623cbc0dd074d 0xadc0f047998c9a 0x1e7621283c08f37 0x1e7e37d8709072e)) (q (w 0xed23d0c4930a45 0xad413f47a38a82 0x1e9e15a827a8f4b 0xf023d4c57b0b35) (w 0x14f42cd47ab882a 0x16723d7c3b50f5b 0x15a43cb47b18af6 0x1ece150859e8f2f)))) (q (q (q (w 0x176407947b58af6 0x17660c581e081e7 0x94a3dbc0dd0d25 0x37437a47b9846a) (w 0x1ef606e87088f77 0xc8c2fc86370c3d 0x6ac13e47bf839a 0x35c122825e8f83)) (q (w 0xd941b487ae8f87 0x7342e685fa86cb 0x17ee1cb83a686d3 0x1e323d7c54308ad) (w 0x90412f478d884a 0x7b60f681e08f8b 0x1ce636b87390039 0x1f1e34384990cfd))) (q (q (w 0xb023e4c2ad03c1 0x10541e247cb8542 0x1f3e07187928f9b 0x7323e8c55b04f9) (w 0x106c22045f98bf2 0x1c843c747d382ca 0x1ad23c7c1010d82 0x1f560bb817904fa)) (q (w 0x164a3ebc4cf0b29 0xa8413747d98af6 0x16262c4855c8fb7 0x1f7619187990c81) (w 0xb5c18647df89fa 0x17d432485c28fc3 0x7dc27447e38012 0x9ba0fbc45f08ca))))) (q (q (q (q (w 0x176413047e58532 0x1f9e11a824e8bb3 0x9ba3f4c53b08a9 0xa3c15c47eb846a) (w 0x172a3f6c155029e 0x91405e45cb8b9a 0xaac0fa81e08b9b 0x904132826104be)) (q (w 0x1fc6123855c8fdf 0x15c23f9c57b0b1d 0xb4418047f58ac6 0x1c4426787188fef) (w 0xdb427283368ff3 0x139616885370a62 0x1fee29b81f30a5d 0xc023fec52f09d6))) (q (q (w 0x15842b8430186e2 0x20062c381e08fff 0x1642401c4d70b21 0x170c00448058a2e) (w 0xe742c445c38b8a 0x17161b486468b13 0xb02403c3430b1d 0x90412e48098436)) (q (w 0x20360d481e09017 0x732407c4cf0b1d 0x14fc12847e38fc6 0x17d62fa81cc9023) (w 0xc8a409c53b08a5 0xa342ec461b8c36 0x164a2ecc4cb0aaa 0x7d412f48158a7a)))) (q (q (q (w 0x2e605c824a902f 0x167a125c06d0ca9 0x1ac09348198a7e 0x16fc2de80089037) (w 0x16fe07683b88b7b 0x203a40ec0e30775 0x132c400481f8af6 0x208605f81209003)) (q (w 0xa742e2482381c6 0x166c2cf820909fa 0x209611a82728b8b 0x209e05f83f5074d) (w 0x9ca414c2d7061d 0x1514139482b81da 0x1192417c3b9105b 0x15141dc483185ca))) (q (q (w 0x20be076882e9067 0x49a41ac2b50b61 0xf2c2ba48378196 0x20ee02f87f69073) (w 0xafa41ec2230585 0x14fc2c9483f8532 0x1e42421c2511083 0x8d43c848419082)) (q (w 0x211e17283a4908b 0x1572424c5610ae9 0x16c2425c39b0492 0xf64424484d855e) (w 0x214603e809e909f 0xf02429c0ad029d 0xa4c2ae4855872e 0xef41804857852a)))))) (q (q (q (q (q (w 0x1e64318430185a2 0x161c42643bd8646 0x21362af85748f33 0xa5a42cc5630ae9) (w 0x8b442841f583ea 0x216e20d85a890a3 0x118242ec3d51091 0x10ea42fc465069e)) (q (w 0x5743c0486186da 0x21961cb83a890c7 0x1152433c15d0585 0x14c2434c2530a86) (w 0x20e2435c5370696 0x150423948398ac2 0xf3c2b9486d8772 0x21c61bf831290df))) (q (q (w 0x15ca439c4ef0b35 0x121243ac56107aa 0x14340f048778892 0x21ee20883be90f3) (w 0x21f61ce840b077d 0x11d243fc41b0b59 0x17c13e4881888e 0xdcc288488380ba)) (q (w 0x13e427d87be910b 0x22262a08476910f 0x6da445c4490905 0x156c3e8827b0422) (w 0x223e2778880911b 0x11ca448c4ef08e9 0x100422048938a76 0x225e1c18440912b)))) (q (q (q (w 0x1f5244cc4150881 0x1044220489b820e 0x133c2c8489d8706 0x22861748488913f) (w 0x4b2451c4ed0b51 0x2132452c131005e 0xa2c0fa44a38946 0xee20fac26104be)) (q (w 0xbbc1dd48a79112 0x22ae17484769153 0xee2456c3c910a9 0x8340f648af85de) (w 0x22c602a848483db 0xc52459c0dd0751 0x156413048b586fe 0xe5c45948b78a96))) (q (q (w 0x172c00448b98ad2 0x22ee0d9827c8b97 0x1f2245ec2ef08f1 0x76414b42b38566) (w 0x159c0cd82608f93 0x23061098278917f 0x904132821104f9 0x205e40b82608423)) (q (w 0x16c2461c4ef0a41 0xdfc29248c589da 0x23262238476918f 0x8443f748cb85de) (w 0x2336133889a8fdf 0x2002467c4490901 0x23462d785ad0a12 0x904469c0ff0f4d))))) (q (q (q (q (w 0x1e643cd88d091ab 0xabc2d6479b8a02 0x6d246bc80103c2 0x132c2c541b582ee) (w 0x143e263850e8b17 0x112a181c2d10605 0xb3c173444b85aa 0x6e60bb81b885cf)) (q (w 0x14420dbc177036d 0x13142744511898e 0x13ae26284ea89d3 0x22e205cc2930171) (w 0x5d40f64293879a 0x2216263888483db 0x68a26fc4bd09bd 0x5bc0d241a382de))) (q (q (w 0x8fe0b8823e834b 0xb7a1cac2cb0729 0x5b40c242df858e 0x13fe25f84fe830b) (w 0x61a27ec4bf09f9 0x5b40c4418782da 0x20c62b288308313 0x232a459c5691165)) (q (w 0x75427248b98922 0x17662a485d889cb 0xd92447c48d111d 0x12fc4434365880a) (w 0x11a60b68468910f 0x222e4c5c90011 0x171c00445c18b82 0x171e2f881cc8013)))) (q (q (q (w 0x7322f8c5f30399 0x181c11f41cd8bee 0x17ce30b8322847f 0xc8a2fbc6190645) (w 0x187c19146078c3a 0xc8e31083228c2f 0x171a1cac6270729 0x192c2f945c78c96)) (q (w 0x170632685c08be7 0x17da2f8c64d0be1 0x19242f045f78c9a 0x17a632485e88bc3) (w 0x8fa308c6490c21 0x1914004423f8c92 0x73632281cc8013 0x1742303c6450c0d))) (q (q (w 0x18dc2eb45d18c6e 0x184e31b86128baf 0x18b230cc6370c49 0x18dc31a461d8c6e) (w 0x172631b85c88c3f 0x179230bc6370c2d 0x18342ee45e58c1a 0x17be30685ee8bbb)) (q (w 0x72302c60d0c09 0xcb400e460d8e62 0xb4e169801c865b 0x72167c2cf0039) (w 0x1cbc00e46218d72 0xb16162801c8c4b 0x72168c2d10039 0xc9c00e42d585aa))))))) (q (q (q (q (q (q (w 0xcce199801c864f 0x72313c6e30039 0x1cf400e462d8e4a 0x18de39a801c8c6b) (w 0x72322c7210039 0x1ca400e46498e1a 0x193633d801c8c97 0x7233dc6f90039)) (q (w 0x1a6400e465d8cba 0x6e00d8336803b 0xcda34cc6bd066d 0x5c19b40118022) (w 0xcde3678698802f 0x112a306c6cf0c19 0x5e405c444b82f6 0x18860b586208173))) (q (q (w 0xb12312c6cd0c49 0x5ec16a42c58d76 0x189e356862685ab 0x18d2316c6c50c59) (w 0x1b4c31b46358db6 0x191636086448c6f 0x192a324c6b50c91 0x19c4326464b8d92)) (q (w 0x19ee358867a8c9b 0x72329c6530cb9 0x1334233401d8d1e 0xea41fa85570b2a) (w 0x1f8a32ec565074a 0x1ce234cc239046e 0x1da400880170036 0x1ae60d684848d6b)))) (q (q (q (w 0x118412184e3052d 0x159c45b825b04c2 0x14ba35ec4af0326 0x5a297c4e1070e) (w 0x97a371c40d082e 0x15542c38817052e 0x1c3611a82508df3 0x1c860c9824504c1)) (q (w 0x1c9606a80db0c4d 0x1ca611184cf118d 0x1bfa397c2ef0dfd 0x982398c70509de) (w 0x1cf612087358322 0x232e38284990df9 0x236638884990e31 0x1c4246dc49d0ead))) (q (q (w 0x152437c48dd893a 0x1f440d582d28df3 0x1e5c1cd82ce91bf 0x127437e48e1874a) (w 0x9e415681ec91c7 0x12a43bf81c9038e 0x19ea472c1ad0a02 0x231a473c10301f2)) (q (w 0x6b424148c7893e 0x23ae16b83aa91d3 0x972476c3790141 0x14ec2c748ef8072) (w 0x158443748f188aa 0x23d607285c291e7 0x176a053c0a70269 0x9c207ac0f50012))))) (q (q (q (q (w 0x176e0728135847a 0x175247bc54504e1 0xd4404248f98012 0x35c06f82c486a3) (w 0x23f606f83a691f7 0x11ca47fc0c10b91 0x240e223890189de 0x1db400880170c69)) (q (w 0x241e22a8756920b 0x5b40b984550d85 0x23d607488f49213 0xb3439184cf08a5) (w 0x130c2c8490b858e 0x15ec44f490d897a 0x2446261858e921f 0x164a489c23b0a8d))) (q (q (w 0x44439c49158afe 0x80c2ce49178216 0x2fc09349198402 0x24762e385fc9237) (w 0x9d248fc5f30c45 0x2442490c20103fe 0x204c2c74911897a 0x342491c4db0676)) (q (w 0x12c23b48f991f2 0x80c0ff8880924b 0xd841b38472924f 0x249602489249253) (w 0x14da495c5c30c01 0x111c229492d8a02 0x130c25f859a925f 0xa742c1859e8987)))) (q (q (q (w 0x24ce22389249263 0x164249ac3970755 0xa7415f493789ba 0x163422785469273) (w 0x16364098590889f 0x24da49dc03d059d 0x18b249ec4dd0fd2 0x24fe008801b002e)) (q (w 0x24ea4a0c1e70b29 0x44c140493b82ea 0x25162c1859c9287 0x18f630b863d09bd) (w 0x120a4a3c64709f9 0x6c424149498a02 0x5c322494b8a0a 0x25363a2801b0022))) (q (q (w 0x16c2305c60b0551 0x24c43df494f8aa2 0x254e16e831092a3 0x255607182e90789) (w 0xe9c1d4834d05cd 0x256600680d712af 0xea41a6801105cd 0x1544240495b874e)) (q (w 0x6c482495d8b52 0xf2c1d349058eda 0x109439d495f872e 0x258e08987a692c3) (w 0x9760bc817504b9 0xb424b2c0df0039 0x35c4b2496781ae 0x112e264844a92cb)))))) (q (q (q (q (q (w 0x143a477c8ef04bd 0x15ec3c14969842e 0x25b61cf82d292d7 0x25a4b7c5070ff9) (w 0x17940c24971810e 0x25ce03381248bcb 0xb020abc13d02ad 0x136c2294927924e)) (q (w 0x10942d8497585b2 0xb24163830c92ef 0x25ee176830c92f3 0x71248ec91d0449) (w 0x67c137497d80c2 0x684139497f853e 0x17d42e488f51303 0xd6c23949838bf2))) (q (q (w 0x190427f498586be 0x27c016809c930f 0x27610f82c2805b 0xbde17b81a108ed) (w 0xefa4c4c3970ab9 0x7a40c2498b883a 0x11ec1b98302931b 0x2ac00882d0931f)) (q (w 0xe8c1d483ff07fa 0x174180499180ba 0x1694148858a8603 0x264e071827e8b4b) (w 0x5440a78215011d 0x265627787a8842b 0x2124cbc5b50ae5 0x27c0f8803506aa)))) (q (q (q (w 0x15841d440358132 0x2666267852086ab 0x266e07b80fd0c4d 0x1eaa4cec4cf0b19) (w 0x22c24cfc3d10202 0x41c1e048b180a6 0x16ce2d985769343 0xf0c1e083710605)) (q (w 0x58c07e81309347 0xbb423949a580e2 0x41409849a789e2 0x26ae24b86e89353) (w 0x26b609680510265 0x11924d7c1010259 0x15a412f49b1916e 0x222644487749367))) (q (q (w 0x26d6271819708c1 0x23024dbc49f0ddd 0x43c31348c1842e 0x67445c49b98212) (w 0x26f602d81b69377 0xdaa4dfc21b0a41 0x13d4175836586ca 0x13d603688b486d7)) (q (w 0x1f3245ac06d10e1 0x123422a49c1822a 0x250416149c3888e 0xc3c036865a9283) (w 0xb1c16483790716 0xb2c16485be861f 0x1c8c24c890a938b 0x2726224855c938f))))) (q (q (q (q (w 0x272e1d1803b074d 0x2cc16289cd8ac2 0xfbc1f483ed0782 0x271438f49cf8796) (w 0x274e05682c493a3 0x274a4eac4b30dc1 0xf642b083a7139a 0x16724ebc3e907de)) (q (w 0x8d42a34805900a 0x15ec4ecc2cd0596 0x27444eb867893b7 0x16ba4e7c70b139e) (w 0x36c4e949d78a12 0x277606c82c493a7 0x11ca4efc5690ded 0x13b42808727091e))) (q (q (w 0x151c2bd873b0b52 0xb2c16489c70e66 0x27862b28723059a 0x27424f1c3d70f2d) (w 0xec07049e58792 0xfbc1d383a3015a 0x126422949e787d2 0x10ea4f4c2cd058e)) (q (w 0x274c1d349eb82ce 0x10fa4f6c3e907de 0x133c4f449ef8716 0xfb41f889e093d3) (w 0x271a1f6c70b046a 0xfb42db87330aca 0x8d42a3857b0e76 0x1cdc38582cd0596)))) (q (q (q (w 0x279a1f6c9df139e 0xfbc33c89e511fa 0xb141f6870b07d2 0xf5c4f641398272) (w 0x96a09cc3ed0272 0x14042d443e98326 0xe5c1e6878c87db 0x1e361cb899e87df)) (q (w 0xee2430c41110c1 0x4aa4e7c2cb0592 0xf5c4e983a50066 0x1c7c0b289cf01c6) (w 0x127418849df8f1a 0x4ac2b280610e46 0x2b405d83d7074e 0x273c07189df058a))) (q (q (w 0x1e3438f82c70592 0x105c2d749df82ca 0x4416249e18a0e 0x27b61c189e78036) (w 0x1f4a4f8c72d0692 0xfd43ec47d38b6e 0x27c43e9873b13e7 0x27c609c89df07ae)) (q (w 0x119c018c0310265 0x74c1d484e90aae 0xb140b2813d05ca 0xc424fac5650272) (w 0x59409589f780c2 0x1c8c4fa80b3093e 0xb1c16483ff13d2 0x27c439989df07ae)))))))) (q (q (q (q (q (q (q (w 0xdbc0aa49d393a6 0x1c862b3872093bf 0x27724f6c38713d9 0x232439340ad815a) (w 0x27c620d85ae93bb 0x19e24fac5e1030d 0xb124fcc697108a 0x1e741d480b305ca)) (q (w 0xa8439d839713ca 0x1bdc2b388fb057e 0x1c7c34b815d13f2 0x21fa4fcc679138a) (w 0xafc150873b0b6e 0x4f40ae8295051e 0x27a4399800d0d2e 0x19e409c89f90e46))) (q (q (w 0xf0209cc70b13a6 0x271438f841513ca 0x4e416280b30176 0x2ee38589d30cf2) (w 0x274209cc2a10579 0x1b40934295879e 0xf041b883c293a7 0x27e61e583c093d3)) (q (w 0x27ee0b1807d0251 0xea24fec2a1057d 0x2824ffc3a7069a 0x13b42394a01845a) (w 0x27b639689ec9407 0x1c7a502c5b510e9 0xb242008415076a 0x273c38f4a078596)))) (q (q (q (w 0x282e07181011413 0x1bdc0568165025a 0x281439d83db13b6 0x28363da873a815b) (w 0x15da507c4ab0dc1 0x157c48549d593aa 0x1cdc056870a9423 0xa544ea40ad8176)) (q (w 0x283c39349d58b72 0x28442ba82a10f06 0x10ea508c2950af6 0x1cca509c37907ea) (w 0x2b433c89d51422 0x275638580bb0e6e 0xe92508c2a10f05 0x122c42c4a1587fe))) (q (q (w 0x2b433c89d5052a 0x216638580bb0e6e 0x1c2c42c89db0ded 0x104c0a385ac90b3) (w 0x15242a689d10f3a 0x2b433c870b0ade 0x1cdc42c873b0b6a 0x15e445149d18176)) (q (w 0xb2c164854708e6 0x12c437048a3859a 0x104c24588a293ab 0x1bdc11a89c50e3e) (w 0x1c9c38586790b6a 0xa544e886e10956 0x1cec05686790e16 0x2b605d873710b2))))) (q (q (q (q (w 0x1b84259890b0e65 0x16d43fa844d0916 0x242e2da87f49147 0x2b4451872313aa) (w 0x2ec39b88590e76 0x2ee0b38440815b 0x21661df805d0781 0x216217ec2fd0789)) (q (w 0x2582451c3970796 0xf1a4b0c4010f6a 0x283c2ba49d18222 0x283e2bd8a1093ab) (w 0x25a62d489690b59 0x9440be80bf0cb9 0x2fc1284a11849e 0x554043865a942f))) (q (q (w 0xafc16182990446 0x286e03a86e09433 0x216250ec15d057d 0x287e20a83970792) (w 0x28864bc849f0e65 0x1c7a187c379061e 0x282250fc9c5143e 0x1bda504c0e3020a)) (q (w 0x4ac05f80dd0e1a 0x594504ca091436 0x19e41eb8a1f0cf2 0x2b638580ad143e) (w 0x19e24f2c9e50e15 0x1af24f2c9e507ae 0xe9a35ec6e101ba 0x271438f83971236)))) (q (q (q (w 0x5640b3865b00da 0x279435e86791237 0x283235ec5670e16 0x10ec22184010b6e) (w 0x27b600b89ec941b 0x27b2187c30f1419 0x10f41c38383081e 0x238250dc72d0886)) (q (w 0x28240cd893b01ae 0x2834295846108be 0xc3c33c8a1b0d76 0x279438586bd0ace) (w 0x155c4f287968a57 0x246c187452b8a56 0x2794385852b0cf2 0x12bc370430f8ace))) (q (q (w 0x10e2187c30f0a57 0x59433c46bd8826 0x178c30c838100da 0x28340c28319063a) (w 0x25e418881e906f2 0x1c8c24e845708a6 0xb1c00182c9061e 0x9344f2870b059a)) (q (w 0x15e443f430f8a26 0x1f642c982990e76 0xfd42198159057e 0x5c4f34319861e) (w 0x23860af82c290ff 0xd241c1872d13d9 0x16dc3ec873a9237 0x258438f493b87ea)))))) (q (q (q (q (q (w 0x100416582c9076a 0x24ec1fe891b0882 0xc3c4f2870b0632 0xc66396887e861f) (w 0x13a217ec10505f9 0x112423241fb83f6 0x1dec17d872690ff 0x1f6428a873b08e6)) (q (w 0xc6416682c90b2a 0xe9c4ff83f507fa 0x1c7c4bc8567072e 0x279438589c5138e) (w 0x1dee1878733093e 0x196c49dc1690265 0x25e4188837f00c2 0x279424f82c70592))) (q (q (w 0x1dec33c830f0e66 0x271e030812a8ef7 0x279e16382c90621 0x44450c49ed80c2) (w 0x196c0ae896102ce 0x27144f3871f00da 0x23ec33c8697093e 0xc3c399877b01ba)) (q (w 0x16141f9430f8e16 0x25410a477b881a 0x53c095804f06de 0x594503843b1416) (w 0x94405f80c90cf2 0x1a5c11a89e5015a 0x13e385830f0dee 0x2561bc891b1441)))) (q (q (q (w 0x127c07189c713cd 0x1ccc1f7871f139e 0x59404a84410b6e 0x2fc06484170cf2) (w 0xc642bd82510e76 0x276402783fd07fe 0x1c2c11a89e50d2e 0x10ea027c30f0dee)) (q (w 0x276c39d409582ca 0x15cc39b40ad8b6a 0x13c39b8561009e 0xc3e1508270842b) (w 0x106c05d4319846a 0x88c1bf85228177 0x23ee0fc84e886df 0x246e2bd87830e65))) (q (q (w 0x158c48d89d50e4d 0x2b439d86f70542 0x1c2c10a85b50b72 0x2162056c04f0e6e) (w 0x12ac2ba4215873a 0x19e414a870a9237 0x13c39b80ad07b6 0x1cac35b891c809f)) (q (w 0xa5624e8456815b 0xb1235bc5070a6d 0xefa385c07500f6 0x2fc386491d8606) (w 0x3741e685fa92c3 0x27561ce83c08bf7 0x9f413f824703d9 0x1b840d681c70392))))) (q (q (q (q (w 0x13c39684970e4e 0x276e2b283a293b3 0x6b4385824904f9 0x13c24b87270dc2) (w 0x27960d681c68e17 0x38c08383b90e3d 0xaf2503c2cb0592 0x1c2c4ec4a098532)) (q (w 0x1bc2e885ec8e17 0x1c00180930346 0x13fa001c04f04ce 0x6b44ee45d1840e) (w 0xf642b949d9833a 0x15a413049dd8ac2 0x28360d6827c9417 0x4b2505c0dd1415))) (q (q (w 0xec0974a1982ca 0x213c39b403b8066 0x196a50dc48b093e 0x4c40ac8169107a) (w 0xf5c50d89e700c2 0x27b64f681308cb7 0x9fa50dc4b3109d 0x81c0018a1f9412)) (q (w 0x11cc23b8979033a 0x122c254872713ce 0x45c02782cd0592 0x13c16489d88007) (w 0x288610d82bc93b3 0x9fc0e18a238532 0xb1c22b817d13b2 0xc24e804f059a)))) (q (q (q (w 0x1ccc3708a1b0e6e 0x12b442740038cb6 0xc2958722858f 0x942295c65b0e66) (w 0x1bdc13d89d98466 0xafc05f80dd0532 0x13c4f38061025e 0x1c2c1eb89ed02b2)) (q (w 0xc39182c70e6e 0x281c295865b0e66 0x159c1304003809e 0x34c13042c78482) (w 0x16a2295c5670326 0xb24480465b8826 0x125c239470b859a 0x27b630c85ec9203))) (q (q (w 0xb1a503c24104f9 0xe0c4b742c78326 0x9ca4b7c5b7064a 0xbfc4b64a258f16) (w 0x1f8a4b6c3c50782 0x25fc139829b0146 0x83c28847e384de 0xd141ef8322944f)) (q (w 0x28ae28084869453 0x11cc23b82070345 0x28be22486b8945b 0xdf42c783410619) (w 0x12544d34a3189aa 0x5c00d864c934f 0x1732519c6850022 0x214a2e6c39b01ae))))))) (q (q (q (q (q (q (w 0xa3c09e48538156 0x125c24f875c946b 0x3b43c58270946f 0x28ee14581e09473) (w 0x94251ec0ff04fd 0xe744c546998d32 0x28d651a814e9317 0x28ba51fc4e708cd)) (q (w 0x27d42fa4a2f894a 0x29060f4859493eb 0x86610c83770a1d 0xee21bbca41049d) (w 0x143e0788273009a 0x9ca520c5f701e5 0x1acc521c17102de 0x291e16386aa948b))) (q (q (w 0x1882524c0d9117d 0x5743464a4b821e 0x227c36148239046 0x1b64368857b148e) (w 0x1aaa523c5b50b72 0xbbc23b4a4d8956 0x1afc52686c7149f 0x291c3fa886f0916)) (q (w 0x208c2b1817302de 0x99406b81f48feb 0x208e12087f50ac6 0x6ac41180df0c41) (w 0x158c12081f504fa 0x1fd635587f504ca 0x208e0b9816f149d 0x21be3fa88d50cdd)))) (q (q (q (w 0x2242523c3db132d 0x22ca527c17302de 0xe3c16b8a5187b2 0x5b40b8854708ae) (w 0x1b4425686c302e6 0x1fd4337848b149e 0x21bc36c86c70af6 0x21be3fa866f109e)) (q (w 0x29343fa884f0cdd 0x224436347f590de 0x1aac25284af0da2 0x21be245817302de) (w 0x1cd62b480df0e69 0x35c10885d904bd 0x17662b48241021a 0x18843e0c1150f81))) (q (q (w 0x1afc2ae87350bb2 0x12a4363844b1046 0xe3c26786ab0da2 0x21bc2a386c31212) (w 0x5ac0b8857b0ad2 0x1766245824102e6 0x205c0de82b304f1 0x904365816b04c2)) (q (w 0x6ac087827c837b 0x9040de80d70c42 0x1aac2b485d90db2 0x37c0de86aa8d8f) (w 0x176436c85690d8e 0x72c0f78a3a837b 0x5ac0c8807b04b6 0x90450545d98d96))))) (q (q (q (q (w 0x1fbc2a680bc8d8f 0x1b1c0c581e1051e 0x1b2c0b585d90c42 0x6ac1328211037a) (w 0x2f612080ff04fa 0x5ae06980d90c41 0x3fc13e81ab017a 0xa6450e40bd8482)) (q (w 0x2f4337868d051f 0xbc0e340bd84ca 0x6f413b8a4b0322 0x57409041bd8156) (w 0x1a3626788f08bb3 0x16c310c7350c41 0x2f405581bd04f2 0xb5c14a40bd8482))) (q (q (w 0x151c1fa838f0756 0x5b40b8857b0fb2 0xb1c361856902e6 0x2f63fa86d5017a) (w 0x1e9c084810f0c41 0x2f612080bd0db2 0x1aaa0b9c1b11115 0x5a404f40bd817a)) (q (w 0x1eb41db41bd8716 0x5c40b787da852b 0x1b0e2ad82608c43 0x1d40b2816b0259) (w 0x29120b5c0e30f9e 0x290a0b5c16b017a 0xd0c18646cb81da 0x13b420085ae8687)))) (q (q (q (w 0x1b5626784548da3 0x19ba3d6c3cf132d 0xf5c0b5466f8d96 0x2f4359866f0d56) (w 0x19be21288ac82d7 0x9cc071816b0d7e 0x188436c817102de 0x25b205ec0bd0d66)) (q (w 0x5ae0b28101114a 0x5be24183730fed 0x2f4357816d049d 0x13b428f40bd82e2) (w 0x5c60b786b882db 0x272a310c4b31071 0x15941d346ab87ea 0x1ace05f87b88d5f))) (q (q (w 0x7ea001c0030cf1 0x15844af41fb86ae 0x19e64e2800286af 0x17ea35fc39713f1) (w 0x123c46445fb8ad2 0x1b6624789328d97 0x28a23e7c56911f9 0x123448147db897a)) (q (w 0x208e24d87288feb 0x25ba437c56912b1 0x79449e488b8662 0x232611082c29123) (w 0x14aa1b5c40506d5 0xe6c437452b848a 0x23f619e892290df 0x23fa1b5c37b06d5)))))) (q (q (q (q (q (w 0x94a47fc0bd018e 0x16dc4f749038306 0xe4c07383b89213 0x12cc2b8492385de) (w 0x894056892a9267 0x117417340ad817a 0x11ca22ec9ff007a 0x24f6223892b85de)) (q (w 0xed4186838f11d5 0x2566076812291d7 0x68a49fc751127d 0x39c1db495f808a) (w 0x1d40d581c692df 0x17dc3188408938b 0x27e639d876b13df 0x150416c84d108a5))) (q (q (w 0x259e06f896689a3 0x28a6077823d04e5 0x28ee07d80d30259 0x290e24f849d0ea5) (w 0x270a2d1c5a30ab9 0x133c4634a45899e 0x133c3f4889e918f 0x122426388788fd3)) (q (w 0x292e1f1839490f3 0x21ba04ec1610139 0xf12390c0d70e42 0xf12526c05b00be) (w 0x166a527c05100aa 0x1672529c5810806 0x10143df4a558f12 0xeaa52bc0bd0806)))) (q (q (q (w 0x171252cc54b0aae 0x2f444345c5817a 0x16f605e85bc910f 0x1702004c0bd0011) (w 0x2f42e545c1817a 0x170e05e85c28b97 0x17e22e4c0bd0b91 0x2f41b445f9817a)) (q (w 0x17d605e85f486d3 0x17c22e3c0bd0b8d 0x2f40e645f1817a 0x3d605e80f4839b) (w 0x1efa4a8c0bd12a1 0x2f447c47bf817a 0x23d605e88f491f3 0x1f8a4c1c0bd1305))) (q (q (w 0x2f434c47e3817a 0x2f605e89f48d33 0x27d62e485ed0349 0x68a52dc5c90bf1) (w 0x24942e48a5d8bda 0x177c0c34a5f8146 0x298e3bf827c94c3 0x11240d684a50905)) (q (w 0x299e03e81c094cb 0x29a62fa85e90345 0xc8a426c4b11099 0x4341e04a6b8b96) (w 0x5dc4064a6d873e 0x21560838854901b 0x18a62f9862907f5 0x29be4b683030789))))) (q (q (q (q (w 0x93c128802708d1 0x6660cc846288d3 0x29c620282eb0769 0x93a079c5c101e5) (w 0xbfc2424a738302 0x80c27e4a75835e 0x8d4076827089fb 0x29e60d6848894ef)) (q (w 0x120a53dc0550fed 0x17c2404a7d8942 0xbfc4e84a7f8906 0x2a06083827c93a3) (w 0x1c5a4ccc4ef1331 0xe5c48e4a8384f2 0x135c3df4a859146 0x2a262a1892a950f))) (q (q (w 0x26f613c89bd04f5 0x2622545c2ef0619 0x15a412084c90996 0x2a3617484869313) (w 0x1f6a512c0ed1449 0xba440e4a8f8b96 0x16fa40ec4890502 0xeda548c2730a8a)) (q (w 0x40c3fb4a9381de 0x34c06c860c952b 0x2a66069813c952f 0x20d254dc0d50259) (w 0x2a7626384cb0802 0x23a2404c2991011 0x16fa474c4c9098e 0x1db254fc0ed11ee)))) (q (q (q (w 0xa641508aa18b62 0x2884551c4c70996 0x2a963e883c09443 0x2a9e51081130e2d) (w 0x6b455383c91549 0x2a963768a210e2e 0x2a943fb805d143d 0x288438b81ad0912)) (q (w 0x86c2648331098e 0x86c50f4a218dda 0x1ecc20d876c954b 0xed429e8aa50e2e) (w 0x288418082e90802 0x2a9617f874500be 0x1db2553c21b0271 0x2aa65108aa7084a))) (q (q (w 0x2aa438b81ad143d 0xcc41808aa50fee 0x288651086ed0436 0x29e626484c714f1) (w 0x75443c8aa70ed9 0x1c5c26481df0d9e 0x1202552c6ed14f2 0x13242638aa5037e)) (q (w 0x24aa510ca210dda 0x2a9627787830a76 0x199411687650926 0x21b2554ca210eb6) (w 0x1d6c277849305de 0x5743514aab9442 0x8cc11a8a82955b 0x1182541c17d049e))))))))) (q (q (q (q (q (q (q (q (w 0xa645418aaf8aca 0x86c26484c5057a 0xa844bb876c9507 0x131c26589769563) (w 0xf1c043830292ef 0x5540b0855b0cca 0x44c20a86850502 0x1db409c8717147a)) (q (w 0xb0c14c815912ee 0x288410d8331057a 0x22042698a689567 0x2aac27788c301d6) (w 0x584332822d0eca 0x1c5c51e86850586 0x12ec14e82a10546 0x28843ad848f0436))) (q (q (w 0x106c2d844d38532 0xa64269876d156b 0x86c15e84c70996 0x2a0c3a88ab30e8a) (w 0x131c2658ab489a7 0x2ade10d8a091507 0x1c5c55cc24104f1 0x2adc3b68a230272)) (q (w 0x134e26987030436 0x2a7a511c0e3115d 0xa645584abb85de 0x1832558c4c70996) (w 0x196a51dc0751476 0x216a32dc4c70996 0x216e26384cb0b6a 0x2af626983d50ed1)))) (q (q (q (w 0x266255fc11304fd 0x2af44244999891a 0x9f2269c4d30ed2 0x153c13c484981fe) (w 0xa640718280957b 0x222617788889583 0x229e17c80f1114d 0x2a0a269c4d30dd9)) (q (w 0xa644f84a838532 0x8cc1274ac3898e 0x1d4410d8998958b 0x1bb425987650962) (w 0x1d6c55b876d09a6 0x2afc38b44d39442 0x1bb255fc2990542 0xb0c0b08665045a))) (q (q (w 0x287a563c6850436 0x287e10d8ac701fe 0x2aac4c9c2991325 0x8c411780911552) (w 0x76c0ea8a1f0eca 0x2adc3b684d30ed2 0x1c5a048cab30e8a 0x1db404881d5954e)) (q (w 0x17c4e04091956e 0x6e20dac1b7036a 0xf243ce8a4d04ee 0x28840ed841312ee) (w 0x1c5a117c3970122 0x132c54e85b10fca 0x1004048819d098e 0x6fc0dd846089a7))))) (q (q (q (q (w 0x11dc2a184d28377 0x125c048819d1112 0x134e510875b05de 0x24426484c50375) (w 0x8bc26987448377 0x15940dd86ec845f 0x2440ce88b90ea2 0xefa269ca210eb6)) (q (w 0xcc40d58303082a 0x2441e481b5072e 0x1db40ea81db1442 0x6d62698745045e) (w 0x93a0eac2ef0e89 0x13cc3df422f82fa 0x6ec45c875089a7 0x674510875b0ada))) (q (q (w 0x6ee0da87690122 0x67451088b90eb5 0x1da42af87510122 0x6d43b48571036a) (w 0x1d122b6c091037e 0x6d43b4856d1072 0x20e22b6c091037e 0x6d43b48091037e)) (q (w 0x1d140dd856c8fcb 0x15d43b441bb8fca 0x6ec04881bf036a 0x1bb40da87690ac2) (w 0x6d62bd85908123 0x17b20ddc4ef10d9 0x1fd20dfca2d0b92 0x1504495456d85de)))) (q (q (q (w 0x2afc4b547e58eea 0x24f44408745033a 0x1d9442d876d09de 0x12c4259875b0ea2) (w 0x217424586ed0956 0x217602c830290b7 0x1b432d81d50625 0xf120eac3790cca)) (q (w 0x3b43a284150792 0xf143a2465b81c6 0x222607281209103 0x8e409180a90a8d) (w 0xc5416e85c30186 0x115c4c684528153 0x270614c85b0931b 0xc4c17482ef1101))) (q (q (w 0x220642d8769092e 0x1d1453a808f0fd9 0x1d6c474871701da 0x58409280e31102) (w 0x10d41c5866500da 0x14cc1bc842b086e 0x131419881db098e 0x10ae2db80910992)) (q (w 0x1b409286d90151 0x17d42f885ff044a 0x12ec49c82c31232 0x164426e84470e5a) (w 0x2a62bd885b0ed2 0x220620a83c90875 0x1ac033811d0d31 0xbbc49e831309f6)))))) (q (q (q (q (q (w 0x2a40ac88810e8a 0x1f641fa872d0976 0x287e2bd859109ba 0x49441b86d90b91) (w 0x151c1c0823900da 0x1efc2fc83e10c32 0x12ec49c82c31232 0x164426e84470e5a)) (q (w 0x18662bd885b0ed2 0x1d141ef83e10ee9 0x5640ae88810c52 0xfd450f89850c32) (w 0x25d439684bb0fb2 0x262438b4619888e 0xc4c174865b143f 0x224452d465b824a))) (q (q (w 0x1ec416085db09f6 0x24e439684bb0542 0x1ac0338a1f1443 0x28b232dc7030cb6) (w 0x19c2e08a210bce 0xbbc491831300d6 0x111c396865b0e8a 0x288250fcaad0cb7)) (q (w 0xea438b82e7003e 0x15a41e483971312 0x1d4409286d90656 0x216c3b48127017e) (w 0x27b4516432b8e06 0x19c1848a210702 0x26144ba806b00da 0xb7452f4309888e)))) (q (q (q (w 0x24f4076831109f6 0xcac3a282ef1172 0x1cb41848125024e 0xed2184c751088e) (w 0xcae17783910806 0x186450f8aad0611 0x12a4257875b0ea2 0x1db4215848b0a5a)) (q (w 0x18ea184c7650b6e 0x8e407a442b8b8e 0x14b648f838081eb 0xc2634283090dd9) (w 0x18660b0838b0cc9 0x7543b680a90cb5 0x122c30c83790716 0x12bc3a884a90eb6))) (q (q (w 0x24429885350dda 0xc243b284c5098e 0x17042ff40a98d0a 0x756112806b00ce) (w 0x2ad2184c29d1289 0xf7c2c74531856a 0x3ac2e546198afa 0x15fc2c8465b81ce)) (q (w 0x1d6c1748a78923f 0x16041c88873076a 0x1d6a4a2c6ed0152 0x1da4245849311d2) (w 0x262637680a910b6 0x14ec0758a6908e9 0x27b62778873052a 0xed41b584d10f7d))))) (q (q (q (q (w 0x29e453282e90ea2 0xa744a289ed0eb6 0x2a439684bb098e 0x262413386850dda) (w 0x15ec15187171006 0x1db2268c0a90f6a 0x14c2268c4d11506 0x1c5c298c4c70996)) (q (w 0x13443bb8a390eda 0x6b455f44d18d0a 0x2a437688730eb6 0xa644bb876d0af6) (w 0x1db24a2c4d10e8a 0x25164a287770a62 0x1c5c2688ab10e89 0x2ab415f44d1928a))) (q (q (w 0x134626889458d0a 0xaec314833d0a45 0x1a1439684bb02ba 0xd1428f42bb8152) (w 0xb0c1108a57067a 0x1664151829d0576 0x1014054872d0976 0x170a15dc4d10806)) (q (w 0x3ac4b9452385e2 0x262610e87be92e7 0x3b402380451521 0x1d440be87e893db) (w 0x1bb412082c704c2 0x17c42f34a1f8152 0x28e655686849443 0x38c0d5883f04fd)))) (q (q (q (w 0x2fc06b81210c1a 0x1a141208a1f0e6a 0x2a8a50fc5690dda 0x1c5c15f8a4d8802) (w 0x287e51c84d1143e 0x13543144a398e06 0x101420187d90b22 0x12ec298876d0af6)) (q (w 0x2a43a284d10e5a 0x29da53cc68502ba 0x134453c8717149a 0x1a1651c86850e8a) (w 0x13542c7833d0a3d 0x2a8415d87d89473 0x131c26582bf0532 0x1a143a284d10802))) (q (q (w 0xd741b0830c8577 0x293608988ac8d0b 0x1aba510ca210349 0x9443a883f5017e) (w 0x1abe054889f0b26 0x134626884011499 0x134438b82350d5d 0xaec2bd83c9072e)) (q (w 0x2512268ca1f0e06 0x13443b689770532 0xa742fc42bb8576 0x127c15d44d18546) (w 0x2a642d87690152 0xafa15dc8930f05 0x53a332c66502be 0x6dc0098057027a))))))) (q (q (q (q (q (q (w 0x15e19a81df03b6 0x1b2c54b82c70ea1 0x216c3b4819d0356 0xfd44f1413d8152) (w 0xbbc09e87d10fb2 0x9043768a0d0eb6 0x15a09ec0a901fe 0x5ac3c988a51476)) (q (w 0x41c13e8165082a 0x90409e874507a2 0x23a02bc0a90d9e 0x76c4fd812900ea) (w 0x54454c80a90662 0xae405483350fda 0x702047c1db03be 0x18340ce807b0322))) (q (q (w 0x38c07b80fd04ea 0x2440b286ed011e 0x100415085970152 0x15e02b87170f6a) (w 0x2a2047c0dd0151 0x354054413d82ca 0x5461eb80a8829f 0x4b403a814f0c19)) (q (w 0x1bb40a88131114a 0x53e05480ff02ca 0xd9c1ef81410c51 0x1ed4386859d057e) (w 0xd140a787170542 0x12ec2bd85910fb2 0x15e02b87030e5a 0x18320a7c19d04e9)))) (q (q (q (w 0x26b4099807b0e42 0x544047813d0dda 0x284c292408f8152 0x2a60f4837703ca) (w 0x11a42fa857f113d 0x93c39684bb0152 0x9c40ff80490b86 0x4f439682bd0fd6)) (q (w 0x1c3411a824f004e 0x106c26384cb1382 0xe2c56186648153 0x2a43b285b70a6a) (w 0x1c5c38686a3018a 0x24426284c70a62 0x23c38180570eda 0x125c3b4409182a2))) (q (q (w 0x1faa054c09110b6 0x23c381841b1546 0x67437688e90e2e 0x132402b876d0906) (w 0x122c26380a90eb6 0xa6c3df40578122 0x24607885c2811f 0x33a054c29b0be9)) (q (w 0x229a09ec5bd0ba6 0x82423a41518342 0xbe41dc41db840a 0x1ea20efc65b0b96) (w 0x106c48442b986c6 0xcd62db86f28663 0x16ba25dc6050449 0x1672262c2b50b6e))))) (q (q (q (q (w 0x57434844c78542 0x132e23882748993 0x189a298c2230a49 0x60412a45d38336) (w 0x19960d984848c1b 0xd8e1ad83630a3d 0x1a8e2508501119d 0xc4a143c2870a8d)) (q (w 0x5dc13c46af8086 0x3bc1dc46cf82f2 0x1c0e28085aa8ddb 0x1c5e224850114f9) (w 0x4d2390c4a108bd 0x50415f413581de 0x1c8622487208e5b 0x1fba0f0c05703c1))) (q (q (w 0x15c0fb474580ae 0x1d4602b87fc83ef 0x7b23adc0570f35 0x15c15941ed80ae) (w 0x1d9602b88d68567 0x423b4c05711c9 0x15c00b401180ae 0x6e02b801a802f)) (q (w 0x256a371c0570dc5 0x15c4c8476d80ae 0x15e02b880c8f07 0x3ce00180a301e5) (w 0x1b6c36987170d91 0x244a3cdc1770d8a 0x4433d47ed8afe 0x1ff6087827e8fdf)))) (q (q (q (w 0x28aa406c29f0bf1 0x8d4287485b8952 0x12bc2b389b08a1f 0x5c3f748a78326) (w 0x138c23048d78036 0x1022472c4af031e 0x189a18bc3170636 0x275a18dc0110036)) (q (w 0xadc0f048e9856e 0x244e51a8154856f 0x28b2046c0fd011a 0x14fc1274945924a) (w 0x1d46280875092b7 0xaf243fc4a510fd 0x25de127846903ca 0xee24c8c95b0b25))) (q (q (w 0x9824d6c0f105e2 0x115a4d8c17902ea 0xe2c5004457888e 0x8640aa49c182d2) (w 0x280627685ae93f7 0x21fa509c07d0265 0x1e9a43fc5670326 0xf7c4f74a1f81c6)) (q (w 0x18e0318124946b 0x28ee1748a2f0e5d 0x29e6113822b03c1 0x29f62b381931015) (w 0xaae15882ab03c1 0x179c158c4471459 0x6c00b801c9507 0x9245064a978022)))))) (q (q (q (q (q (w 0xc6e00b831a9533 0x2a7650685590d71 0x4d4550c2050349 0x6b413c4aa39452) (w 0x2aae055867a9553 0xb0a3fec1ab0ff9 0xcf41864aad83ca 0x13de27b859c867b)) (q (w 0x2ac6517888514c9 0xaf2559c1e9049d 0x200c268859d0a2e 0xaf255ac57b0b22) (w 0xaf227ec59d09fa 0x12a454e4ab79232 0x2afe2f4861a953b 0x1ce2561c0ff1431))) (q (q (w 0x1212563c10f0212 0x2b26255816f82de 0x722565c5b91265 0x1b43344acd94f6) (w 0x3dc07e8738959f 0x1416282848295a3 0x1ad2569c3f50b29 0xc3256ac3850712)) (q (w 0x3dc3244ad7867e 0x1d407e879295b3 0x12cc2dc857695b7 0x203e409880e8aef) (w 0x24aa409c0750c69 0x13545434add89de 0x2b7e07b867a950f 0x15ba570c7f50df9)))) (q (q (q (w 0x5843c34ae38b6a 0x2b9e523877095cb 0x2b32574c3190e35 0x91c3bf837314f2) (w 0x28360d68a0d153a 0x164254ec2a3156d 0x3dc31b4ab79022 0x3ac0338122959b)) (q (w 0x121e276848695d7 0x16c2576c50b0fed 0x2b6210cc1550432 0x3dc31a4ad981fa) (w 0x220c1684aef81fa 0x71c10581b89107 0x12944f24af18396 0x10ae21584de93cb))) (q (q (w 0x20f2579c3830d69 0x2bde3348af582c2 0x48257cc3870885 0x3e413e4afb82b2) (w 0x5d40bb81c295fb 0x296e0d08a5a95ff 0x21ca243c2e9090d 0x2032580c4030b02)) (q (w 0x14140f0480d8536 0xaac1408559048e 0x2bd40b386689607 0x2c1e0118254960b) (w 0x1dba584c0ab04f9 0x120a585c7550936 0x83c0b94b0d8a1a 0x2c3e55886c8841f))))) (q (q (q (q (w 0x15e0f080571619 0x121a586c2af03c1 0xa744434487833a 0xada588c59f0b36) (w 0x3fc09842af855e 0x2c4e30b84d0856f 0x5ca58ac2370f7d 0x13c42694b178a1a)) (q (w 0x3fc4fd883489a7 0xdc1a849fb856a 0x1cd6120873486a3 0x292242ac3cd10a9) (w 0x3fc56c4a498482 0xcc60b3833095b3 0x230a4e0c07d1381 0xf2c54248c38926))) (q (q (w 0x26c64d88744950b 0x2320b5c41502d5 0x12f4543408d8026 0x134e25f84d2950f) (w 0x2832551c0051545 0x130c2e24a0d8952 0x1716248893c8987 0x2320b5c3d102d5)) (q (w 0x5844e9408d865e 0x274e57186f2927b 0x1a9a571c5550501 0x2c6e3448b1982ba) (w 0x10fa58ec0770255 0x6c3f7443f870a 0x1b8e20b840d0dc6 0x1fbe110821d06d1)))) (q (q (q (w 0x1b7a58fc49d0dcd 0x139402b4b218542 0x4ec1f94b2394f2 0x1bf424786fe964b) (w 0x2ca624b874c964f 0x18d2595c4970dfd 0x125c3894b2d821e 0x2ca624e8b28965f)) (q (w 0x5dc0bd89490db5 0x2cc624e867e9293 0x9e42ac824700ad 0x1b1202bc1ad0566) (w 0x2ac2599c6d30932 0x124c37f4b35842e 0x127c38c4b378e0a 0x2cee24f87049673))) (q (q (w 0x203256fc0fd15bd 0x39c0904b3d8c26 0x9540c18698967f 0x3ac1db460d8c1a) (w 0x2d0e084867a9683 0x9f25a2c3850875 0x7825a3c17902ee 0xa8c27b4b498362)) (q (w 0x2d2e045815489ef 0x7942924b4d8832 0x7343054b4f83d2 0x2d4610681e08c17) (w 0x5c2056c06b0159 0x2b0415f4171835a 0x1342560c15d0bb2 0x27645604b538442)))))))) (q (q (q (q (q (q (q (w 0x11240ca883093b3 0xb5416886b896ab 0x2cd659a8a648d73 0xb0a5abc5d90d25) (w 0x1eba5a9c2bf16a6 0x1ebe0c1890305ba 0x942481c34705cd 0x156413c4b59846e)) (q (w 0xba427682990912 0xedc1dd82950ef2 0x13b445083b4852b 0x2a7a2d0c5a10ef2) (w 0x3b452a84ed151a 0x9520a7c0ed029e 0x6c1674779955a 0xb84450c337002e))) (q (q (w 0x46c4e74a8d85ca 0x32435349e793ce 0x2d6e30782de955b 0x1aa25aec33b0621) (w 0xcc04c4b5f8192 0xeda01bc2e7006e 0x4f25b0c4030722 0x9c127413d8006)) (q (w 0xe4c5494b63827a 0x2a6607c8a989527 0xe8a4a3c369128d 0x35431b4b658732) (w 0x2da62ad827896cf 0x15725b5c3910645 0x5ec19b8b6d8732 0x3841d54b6f82f2)))) (q (q (q (w 0x2dce064812696e3 0x23a25bac40d07d9 0x56c3c348e9884e 0x1b46368886c8f0f) (w 0x29aa5bbc38f115d 0x22bc49189a70722 0x21b414c8a0096f3 0x382500c0ed153e)) (q (w 0xcdc1694b7b8156 0x1bbc24a86e896fb 0x280420083ba96ff 0x23a45864a0181da) (w 0x67457148e993c2 0x2e0656c8280961b 0x1dd25c1c0c10b85 0x9e25c2c8730a7a))) (q (q (w 0x9743584b878366 0x2e2606e83aa84bb 0xb0c15f82211019 0x2dde0718b769717) (w 0x2e3627882f50f29 0xeea5c7c5bd0c1d 0x1dd41778541128a 0x2e4e0a0870c9723)) (q (w 0x2d9a066c0cd0f5d 0x2d8c38647af81b6 0x5dc533865296c7 0x64007801502ea) (w 0x246077809094cf 0x2d9e25f85c50eb1 0x9cc14f829b1441 0x81c4c34b95875a))))) (q (q (q (q (w 0x171445c89878bee 0x9416f4b6796ce 0x20b25cbc313061a 0x1bb2416c9ad008a) (w 0x54409e86ed8726 0x1bb42e04b9985de 0xc4c012806f0b9e 0xc1778151061a)) (q (w 0x173e1778a0080df 0x1bb606580c30b95 0x11ca5b1c23516c5 0x9421d8c5410762) (w 0x4245964b15962a 0x2e6e15587fc965b 0xd2e1a5834708bd 0x2e7634084930d0d))) (q (q (w 0x1a024ecc0c913b1 0x32412a4b9f892e 0x16f439585c69743 0x8e407581870bbe) (w 0x1de412a8201046e 0xb0c15f82510242 0x2c1c093472b8192 0x1cae064872b160f)) (q (w 0x2e8e03681670ca9 0x76a5d2c65b0c29 0x1ef43454ba78a86 0x23de47b88ae8f7b) (w 0x260228cc51900dd 0x20342fa85c90122 0x37c32649818536 0x204e06a88129753)))) (q (q (q (w 0xeea4a9c06b12a5 0x25ba5d5c0eb05f2 0x23fc5c5496f8726 0x6fa5d6c15d0bb2) (w 0x18d20dfc2ef1246 0x1c2c3994b9b9736 0x1cae0ae872a8e17 0x2ebe07582f910d9)) (q (w 0x2ec6436826d08f1 0x8842fb84d91185 0x1240d18a690bce 0xbbc1b5886d08f2) (w 0xa8c14e84ef14a6 0x2a94277892b0982 0x22a42cc886c89b3 0x257a461c0ed153e))) (q (q (w 0xdf431983130bd6 0xe4423b89ef0812 0xbbc45488af0a82 0xb6c03583108bd7) (w 0x10244f786310b82 0xeec1c884bf06ce 0x5442df804f10da 0x248c177826701da)) (q (w 0x13cc27885ea8c63 0x22bc43682cb097e 0x23fc40d42cb85de 0x13ce2f385ed0b82) (w 0x17ae240883b0905 0x10ea319c2a1029d 0x206c2e4483b82b2 0x6b455c481b91fe)))))) (q (q (q (q (q (w 0x2ece051813c9573 0x2ed60cd82e508cd 0x2ede3778b850de5 0x8945dcc5c70bf9) (w 0x2ef614e87be9777 0x2b32590cb210de5 0x1ebc099812d00ee 0x93a3d7c163134a)) (q (w 0x9c407889f50306 0x2b3611a87eb026a 0xefa5dfc0df117d 0x2f0e1cb8bc18792) (w 0xefa467c503119d 0xc0c1e34bc58a9a 0x15ce2b18572978f 0x130626084bf1201))) (q (q (w 0x1642480ca870b21 0xfdc09e4bc9899a 0x2f2e00185c30c36 0x2f3620783fd0875) (w 0x10ea5a2c4191689 0xa024efc41913be 0xd743d14bcf820e 0x108c18147a3930a)) (q (w 0x12cc2d944238786 0x1ac11a80f48b67 0x48409382510086 0x5e40bd855c81eb) (w 0x2f4e02f828097a3 0x14d25eac1130fa9 0x5dc5a44bd786e6 0x2a2a5a4c4490912)))) (q (q (q (w 0x840904a8b892a 0xbe44174021824a 0x24542fa42f98342 0x17c38b4bd99282) (w 0xffc1d1405f8d46 0xa5a5edca8d0e2f 0x2f762e68137826e 0x2f7e2b38967074d)) (q (w 0x494022804708ed 0x248416046d98db2 0xb4416983be97c3 0x14042ce863497c7) (w 0x263c1df4be589da 0x16bc2a485530ade 0x16d415e82990b5a 0xf3c48786350826))) (q (q (w 0x15fc2be8a86931f 0x2fa6259857497cf 0x5f429f8bc908c5 0x1ae25f5c25504a2) (w 0x6b40e389c500f6 0x3242ec49c59532 0x108420e88d69533 0x2bfe2598afe8843)) (q (w 0x70c578807d0461 0x5dc0ba801503a2 0x126c1b7423183ae 0x2bc44df8a6695e3) (w 0x1b124dfc49b099e 0x189c1e989bf109a 0x26fe00c8015001e 0x18dc2d9c5b30c4d))))) (q (q (q (q (w 0x6400a800f137e 0x642d949bf87a6 0x263a2d9c015001e 0x263e00a800f0032) (w 0x299e10d822314cd 0x263c11884b10d89 0x1b4c3568a6708d6 0x16ce1e988cd0b66)) (q (w 0x16cc36484ab0905 0x5dc4df84ed0d5a 0xa845f245b382f6 0x15ec00a800f0032) (w 0x121424188850d92 0x75c0bd81770d92 0x2a9c57f48cd8db6 0x233450786370d5a))) (q (q (w 0x3c00c81010faa 0x1f562d986db002a 0x3c00c889b0c91 0x12cc313489b802a) (w 0x3c00c8a0f0c6e 0x12ac31348cd802a 0x3c00c88cd0d92 0x16cc36d87d5002a)) (q (w 0x12c431345b39136 0x226e50d86ac8fab 0x643248ad9168d 0x1b5a466c015001e) (w 0x283c466489b9136 0x27c2466c89b0da6 0xa642e284ed0b6a 0x8c4258862d057a)))) (q (q (q (w 0x1b0413386ad14ce 0x11ac44d86d30b66 0x6433888cd0c6a 0x8c636b800f002a) (w 0x18d411888d30c91 0x3c00a8179119a 0x2b22118c6710032 0x189c0bd8177002a)) (q (w 0x1b5c2d982310d92 0x5400780190ce2 0x16ce1f786348463 0xa645e786490542) (w 0x3c0bc80191137 0x2282466c177002a 0x22cc2b489ff07fa 0x8d435880dd0f2e))) (q (q (w 0x2154071864904e2 0x3c00c8413115a 0x22861e68397002a 0x18d2469c97d0d59) (w 0x13b446687b11142 0x5dc242848305f6 0x6400a800f02f6 0x540b748a18d92)) (q (w 0x22840b7c17b02ee 0x129431348a18d92 0x233600a800f0032 0x12241b689f30875) (w 0x1ddc200816507ae 0x1e6a4bec17b02ee 0x7fc3df8a8712ea 0x79c41a864904de))))))) (q (q (q (q (q (q (w 0x15f42d88299057a 0x165429f85790a76 0x1b3435d89150b26 0x3c00a80190c6a) (w 0xe441ef83b48f37 0xcf61a0833c931f 0x18b436988911311 0x6435684a50952)) (q (w 0x1aec2458015001e 0x14745cb49898d9a 0x12a431349bf899e 0x262448f89bf0c6e) (w 0xcf430d8611057a 0x1224174898f0d76 0x122c0bb817b0d92 0x1b340078019002a))) (q (q (w 0xa6c424864894cf 0x5400781790032 0x27bc1dd484982ee 0x77400c815701c6) (w 0xd6419786cd0d76 0x263c19e8a670532 0xba41b883750f36 0x1b240bd81770912)) (q (w 0x19220abc3590916 0x1e6e14c82a11702 0x5dc0bc815712fa 0x3c00c88a10d92) (w 0x1fdc2444157802a 0x5ec0bb86c102ae 0x18a20abc0150d92 0x1e3c1e046c1868a)))) (q (q (q (w 0xe5c1d787770802 0x3c2d9800f079a 0x5e444d80150032 0x54007801902ee) (w 0xef4203415782ae 0x133c25286c4877b 0x29522d9c51f0d5a 0x122c2d9489b8542)) (q (w 0x25f62c28b6e8b67 0x148448f857d1311 0x233431684cf113e 0x1b4c2d9837d06f6) (w 0x5400780190a02 0x1ec22d9c4ed0916 0x13b42d986db0f36 0x5dc0bc88a102ae))) (q (q (w 0x1b2400a800f0032 0x16ce56983a482af 0x1b260ba81791415 0x1e6e0bd8175155d) (w 0xaf4450c15f0449 0x166415f86030c52 0x13ec27c89510c2e 0x18b42e2856d09ba)) (q (w 0x263c1a284cd0f36 0x1aec2bd87d90b22 0x6400a82ef0d9a 0x234c1894603801e) (w 0x5d410d853306f2 0x9b4454453382ee 0x182427f82a91252 0x21241b485f10c8e))))) (q (q (q (q (w 0x137431b8533057a 0xbbc36684cd099e 0x81c27684470c06 0x5424b85c51172) (w 0x2512154c00f0032 0x185c30d85ed0122 0x15f445783b506ce 0x24bc2c882dd0a7a)) (q (w 0x111c2e289750552 0x125c17786cd0d76 0x24ac4c384768553 0x15f419e89850a26) (w 0x165418684e90a76 0x133416b82e10b22 0x1b142b2879b08ca 0x5d40e886030552))) (q (q (w 0xbbc36686bb02f6 0xd9c4f742a9892e 0x15f419e892b076a 0x165429d853d0af6) (w 0xbbc36686bb0b22 0x12bc3134533892e 0x252301c5150c6e 0xed41fa840107ae)) (q (w 0x11cc29d85410b26 0x119c16b830d06f2 0x5ec0ba8533099a 0xbbc24b86c50aca) (w 0x119c16b830d0c06 0x1b142b28533099a 0x125c177817b02ea 0x6411881570552)))) (q (q (q (w 0x2563388015001e 0x13441eb883b057d 0x263c26e861716ce 0x1aec2c9859107ea) (w 0x111c4ba846b0d9a 0xbbc24b87a306f2 0x15f45b345338802 0x2d9a301c46b0af6)) (q (w 0x14cc4c784dd12a2 0x1e8c30185930b22 0xbbc23586cd0d76 0x22e4103844712ea) (w 0x17e2299c4970b8a 0x11440c085c9123e 0x945cc87e7018a 0x1b2433d860d061a))) (q (q (w 0x144c2998313008a 0x11ac2b5844d096a 0x1aec36682ef0552 0x2542e288b9040e) (w 0x643388157092e 0x180e1188015001e 0x179c1dc83930b81 0x1834301895f14be)) (q (w 0x9402286c90cf6 0x144c2998313061a 0x171445c84b5040e 0xaa404a844d088e) (w 0x1b3435d82ef092e 0x15ac00a800f0032 0x8c4338815708d6 0x41c2118854812b)))))) (q (q (q (q (q (w 0x16ca154c3cd072e 0x181a211c2d708a2 0x2941ca800905ee 0x1b3435d844f07c2) (w 0x26144bd4009888e 0x164c2be87bf05ef 0x60c4978009122a 0x1c340c080bf0846)) (q (w 0x1b3435d89750fce 0x123c4bf8447079a 0x19141548649046a 0x6400a800f08d6) (w 0x15e45e8400982ae 0x2fc1d383f50b26 0x19241e683970e1a 0x5400c800f0552))) (q (q (w 0x11ac00486c50aca 0x3c00c864502ae 0x1b243584009802a 0xa5c12e40098012) (w 0x220abc1dd03a2 0x263388231012a 0x1efa04ac4f90779 0x1804112418386c2)) (q (w 0x154c2838bc683bb 0xc0a118c5ad0b5e 0x264c436425d86da 0x291a154c4ef12d6) (w 0x5d442f43958ac2 0xf8623084e902f6 0xf820b6c16d0911 0x5ee0bd817503a2)))) (q (q (q (w 0x3841aa41d18faa 0xcbc194897c86ab 0x12d608b800887c3 0x10f20e8c55f03a1) (w 0x281436d43498692 0x7443624507921e 0x3c00c85130a0e 0x5ec59941d1802a)) (q (w 0xff421e417b8916 0x9342b481568a0f 0x14ce16b899c82af 0x15ec15088050271) (w 0x1924422868e8273 0x16ce0078019002a 0x55c33d80090d9e 0xad400a8019001e))) (q (q (w 0x55c33d80090b66 0x180e00a8019001e 0x17241c884031681 0x32c06480c307f6) (w 0x136458746098c3a 0x75c2b2817b0d5a 0x1b1428985b304ce 0x180c36d857b113e)) (q (w 0x55c33d80090d76 0x6400781d10e72 0x99c5ea4157802a 0x6400781570c8a) (w 0x28743474157802a 0x1b6c0ab86490542 0x5400c800f0c06 0xf3c1df41578012))))) (q (q (q (q (w 0xf4408087cc82f7 0xb4c1688bc083a3 0x2f0a0ebc41502ae 0x13660ab82d10826) (w 0xea22d9c4ab0d71 0x1442301c3c90aca 0x84e24284810426 0x7da338c4011329)) (q (w 0xf241d141f78962 0x1ae62b483a28d1f 0x1aee401818112b5 0x189a362c2410ab9) (w 0x126c325893f10fe 0xcb41678333092a 0x20aa364c157064e 0x213c2d1864d0466))) (q (q (w 0x84c2b88649033a 0x16cc56484ab0902 0xb4c16882d50a26 0xcb40eb894d0ac6) (w 0x84e0ab8333064e 0xb6407682f916f1 0x133c223845305ba 0x15c61ea899688a7)) (q (w 0x242c25884530c59 0x1934109864b058a 0xcb40eb894d14a2 0x1b243128333064e) (w 0x114e0ab82cf05a6 0xbbc22981bb0c69 0x193407682130c96 0xb3c16986c914a2)))) (q (q (q (w 0xc9c19681d7129a 0x223a0ddc1570666 0x12c413c862d033a 0x265c2ba85a50c6a) (w 0x9042ae83d510ea 0x84c32581bb0c92 0x55c19982d305aa 0x19320ddc6270ac6)) (q (w 0x8d4109c84f1056 0x2b242558649033a 0xcb40eb894d0b66 0xc9c0dd867b0666) (w 0x1e92229c2d502ae 0x192c07686491376 0x291c51945a581c6 0x114c32588af0b4a))) (q (q (w 0xccc19681d7129a 0xc9c2b081f70c5a 0x144c16a8157059e 0x15b4229864a8b4b) (w 0x7dc31685a50c6a 0x253416782d50a26 0xccc193832d03ae 0x2532229c56102ae)) (q (w 0xc9c19681d70ada 0xd522b6c1570666 0x18d42b083d5148e 0x15840fb862d0ada) (w 0xb4c0dd851305aa 0x6ee0ab8327059e 0x12ac324819d0425 0x6ec32585b31592)))))))))) (q (q (q (q (q (w 0xcb40eb894d05aa 0x15140ab8333064e 0x720ddc62708a6 0x2dc40fbc3f51082) (w 0x55c16982cf049a 0x9fc32442138c9a 0x230c071819d0532 0xec4457847912d6)) (q (w 0x127c17784ef10e6 0x25340dd87390af6 0xccc193832d03ae 0x227c316435582ae) (w 0x192c229c87f0763 0x55c167857b06aa 0x55c167845286ab 0xbac55f81a488a7))) (q (q (w 0x26b42df8273040a 0x25d432480ed0f12 0x14ec29e857d0d8a 0x18b4229853f0af2) (w 0x189416a864b10fe 0x127c16982cf058a 0xc9c19681d7129a 0x6ec39c81570666)) (q (w 0x287c16544538c4e 0xcb40eb894d093e 0x1ce40ab8333064e 0x90432486350376) (w 0xd5422986310c92 0x127c31382130cf6 0xc9c19681d7129a 0x6ec39c81570666)))) (q (q (q (w 0x2dac28742138c9a 0x147c0d2837d06f6 0xb54325848909da 0x19ec16882c50c4a) (w 0x159431684cf0ad2 0x25340dd8739093e 0xccc193832d03ae 0x260a0d2c19d02ae)) (q (w 0x694177892312a6 0x8142fa83690bd2 0x3b411a8a7704e6 0x193435d82c50c4a) (w 0x159431684cf123e 0x127c10985690cf6 0xc9c19681d7129a 0x6ec39c81570666))) (q (q (w 0x134c30c8baa834b 0x111c4a982d9037e 0x247c177892f0b8a 0x6b425c42cb899e) (w 0x16421aac4890902 0xdec10e87bf0afa 0x13b428f852106fa 0x1924165864b06aa)) (q (w 0x133c35d891f034a 0x15a42b2867b0c5a 0xb54289864d0426 0x127c16882c50c4a) (w 0xc9c19681d7129a 0x6ec39c81570666 0x6ee1fb8a96834b 0xf5c1d185650761))))) (w 0x55c16781a505a6 0x427 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(4,1335320),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(16,17593863946245),(22,7674638256168252850309),(24,7969736621752241520773),(26,66800826099900788803485832),(27,68916446482411162749247630),(29,972885831676248197),(39,1491011),(43,77077581330114941900103842),(47,1148550411634647175),(49,144128933447737351),(55,31435871731116694447521808),(70,999912927468396679),(71,2150158270771006118244576951386156),(72,14647106643980540108804),(74,2576140874392818175220634211680322),(78,3020103697),(83,1270064574820999191),(84,14610298722576773791788),(86,18610368442077862137856801333925978118),(92,100067639189659),(93,1153061706836607121),(94,32040223829836485148057604),(102,468429890140741637),(121,1992356458997481521156),(122,3173137247392655155220),(154,47832917008403),(155,103915392819347),(156,8523751479),(158,1033125766064871882756),(167,70126220505415531538866201),(168,468430991934283783),(171,1335409),(181,127008022741145),(182,571996609764312226408547811408),(183,127558852722851),(184,70126220951341721758015622),(185,8781695141208258961583),(189,1121518367436062918),(193,2150170653798176453410861072367660),(194,1315079681447600132),(195,1315106069726666756),(196,1315106070263537668),(204,8707908163811694452869),(209,1324087980348203014),(210,684627416702812273),(218,1040492),(219,1035923583082487942),(220,1035927981531652230),(221,981897982155399259),(222,8892123361184792559752),(223,2109625644049759123721647493791748),(230,1806001728584532012),(232,14430027929),(234,2271793298505211346584496205070345),(235,968354193227153521),(237,468430992672546863),(238,14610325736477352624144),(239,1012666085185398941849200246788),(240,102266259734690),(246,105015844151461),(250,1098983324587016340),(251,8154118479801355771929),(253,16108069005),(263,8560329707621518287023),(264,100617462079638),(265,8117224991653937234033),(266,999919528296767623),(268,631424986754742959875395158166),(279,11073396786),(280,5192928280801130306443336580513926),(287,14646976032994075500562),(293,92368640614409),(301,103366241058964),(302,126457864577158),(306,104465887043734),(323,441397847687389234),(327,12818030617),(329,118210654806169),(330,69822218338743175975985174),(340,453136229485945146385466318918),(341,105015642783906),(343,140200551743650),(344,88859885128368867582066694),(345,1148522920622260386),(347,972878135564640392),(348,69825297244231),(349,38387564232378275183771710),(354,80273342496835),(355,1031424932129874068),(359,887298196832829572),(360,896305396087570564),(361,950348591616016516),(362,124804368744580),(367,1459221259950268420),(371,125358017388676),(379,468430992672677956),(380,463918594066161671),(382,8191327264457945718919),(384,14966907031),(385,126457663250566),(388,8523726907),(391,69822679760918),(395,192422991355981),(396,69822679785494),(397,119860593524904),(401,15053020595190753755202),(403,923326993851793540),(405,69825901322327),(406,932334193106534532),(408,140203907580049),(409,986377388634980484),(410,141303418781822),(411,119860593524899),(414,57180846399558),(417,490949539357368390),(420,9445732883617849909408),(421,9003056068993060839629),(424,13221855373),(427,136903963369620),(433,508966138500735047),(434,38387453479846891496267846),(436,1842030525603495980),(437,69826572378191),(439,62129789796369),(443,50581092057133),(458,17114800281),(466,120960776175764),(470,34088551882774),(478,32040039506532928642973762),(496,140204108898467),(500,1031427680908943508),(502,9445881521099398504670),(503,17114521753),(528,9408843898519966613556),(529,972858890151043109),(533,277331515939669825596911108140),(543,9445732885816738578577),(549,15436906723),(551,4021845122763840700453),(555,468430992873914404),(558,73753072152123709762871444),(561,1062977070777794724),(564,30225580699301730022735878),(579,1044962114592628775),(593,136904701681880),(602,1335449),(605,15089941082393800966160),(608,66527634972742),(609,38387896282777701094899756),(610,1148550412104351927),(611,69827176546359),(612,11274559513),(613,4095641094161963606038),(616,1819524075560099884),(617,279808000370424893023302664236),(620,9408807831785098477681),(623,13429734148748914294828),(626,633898146676441616215547707565),(628,131957301805228),(629,130307430383788),(633,89160714310927763967721478),(634,508963937061117969),(635,69827176570927),(638,110621398517234025747824702),(639,13503584177088541343790),(642,8892375605650314879142),(643,1153043565096140960),(647,391858251249393671),(648,1144046262788145326),(652,2292187139337231843430017150418960),(657,14647106646730057334788),(661,1031423831812808851),(662,277330608654923736974124138512),(663,9445818464106941554893),(664,508966138500743185),(665,108309479489637),(696,17114800372),(697,140754200232117),(699,136905372663977),(708,9003029041897000100018),(709,139654822838458),(710,59380608049220),(720,69823804758733514997424190),(721,77682892848727232232439986),(734,1751936540138848260),(735,391858252256043033),(736,1769950938648330244),(737,1787965337157812228),(738,60480052568151),(739,1751958533056086060),(740,1823994134176776196),(741,1842008532686258180),(742,99516138307731),(743,77380660763244850986803225),(744,13503584177088541343783),(745,8449424029661579591814),(747,3318037),(748,15944596504596),(749,34088551653395),(750,3350811),(752,3252517),(754,1842000837849948164),(756,3252519),(757,8781695141208057888974),(759,3350823),(760,1769972931565568044),(761,14352044320389790793794),(762,1783483730447679532),(763,14499618272979467206722),(764,1819512527466643500),(765,120960708944025),(769,1031442526262296724),(770,3350833),(771,14794766178158820032578),(772,8214690354359640390107274043138069),(773,38085074311363111413989420),(774,32040260759357278010900486),(776,3252549),(777,3318085),(779,14942340130748496445506),(780,7248535643),(781,14610298737421724516418),(782,3318109),(783,3318111),(784,136905372655785),(786,80273342496875),(787,92368775725188),(788,32039965719552235623956508),(790,1026900988382969956),(792,4649047937566741291033),(793,8560329651539981819929),(794,1143994578694602878),(795,1080944183911415920),(798,2271899778577775274351287710793772),(802,963850593599782998),(804,819735405523927094),(805,1035908187637710950),(806,684627416702812184),(809,657604719426961424),(813,15089828501747556081668),(814,1031443075078324372),(818,8560329705973257527431),(823,17114521750),(824,122604070248551),(828,5839020087),(829,810728206269186100),(834,57180980633668),(838,508963939276259364),(839,1098999269787582660),(844,262463237560086321246666539012),(849,1148550411634647238),(853,1098997070428151901),(855,468418346409451527),(857,81917307691044),(858,1117012568181407864),(859,77380661380308926557970608),(860,990910679371776181),(861,62129185398829),(862,9445881504605046235344),(863,136904097587350),(864,32947139713126520039424028),(865,1098994319703179412),(867,100617461989529),(869,544992186539229222),(872,5192928265382676990855906528378902),(874,508963939276308516),(876,299612925378856203508879925255),(881,1148540514217656372),(886,15089733919008555704326),(892,140204578349204),(897,9445881521099398504638),(901,1080933736537448515),(902,3691421716),(907,1098997070428741828),(912,9003096605238333579460),(914,92369245610118),(916,62129387118609),(917,450407795049865241),(918,51131451678741),(919,1035926876180766772),(920,8855473082259450224692),(922,100617462030469),(924,1116972980930379896),(926,9002835366219214913669),(930,9002835366218745168020),(936,633902378027490739008688488652),(941,77380661380308377741394082),(946,9445881505701738938530),(948,9408924972107942928520),(950,73752887693693471329730708),(954,56631157776466),(955,8523595838),(956,29140078297108),(957,1148538865957093530),(958,3837386676579804168214),(959,1071984270166614182),(960,391843406298685460),(961,604180028914085126022018384023),(962,1153061708313116883),(963,15944596504593),(965,51682885394454),(966,1761433),(967,84122774044758),(968,29140413816857),(969,118757524684936),(970,495453140528439366),(971,990910679371653273),(972,140203706269883),(973,129757943210147),(974,1148536666665402518),(975,7969804170247281492020),(976,4464621033075656753200),(977,3837386685927398170694),(978,140200014823574),(979,140200014921878),(980,8523726942),(981,118761685926038),(982,140204444647639),(983,1080982668093562992),(984,8523726910),(985,69827176415287),(986,8523595831),(987,84122639171612),(988,30240126828564),(989,819739254820618292),(990,1143996227424518168),(991,262470492037476332793191841836),(992,968374537145360519),(993,134153036538003),(994,1098981675453816980),(995,8855464059666629992472),(996,12685009068),(997,69822679744544),(999,990910679371653253),(1000,116010759012502),(1001,1148550410627842201),(1003,7584129116),(1004,1040476),(1005,15053034108739421585474),(1006,13540387581146570522690),(1007,2271904730338006202848682145497134),(1008,108308875313222),(1009,17614360195764021198591594200123359236),(1010,495453140528382039),(1011,3691421732),(1012,62129387118628),(1013,34088551882790),(1014,53881573171255),(1015,1842034377115516977),(1016,9224471039422762541239),(1017,8523710556),(1018,572019281996062790),(1019,117661570228358),(1020,1080989267109191734),(1021,9445818464106941382829),(1022,104465886945415),(1023,17181909224),(1024,1148555905367113890),(1025,8188207149),(1027,67076383940677),(1028,12819243040),(1029,1098981675453816996),(1030,1819512527802261548),(1031,4169450606599498072132),(1032,8254824468),(1033,76773025234158532221239422),(1034,753747),(1035,1098977826827509908),(1036,69825297104947),(1037,122406174350330066272141318),(1038,4827785482278566801817606686490711),(1039,69826572492892),(1040,81915763957782),(1041,7584129041),(1042,30240126844950),(1043,1098997070427824149),(1044,108307264618504),(1046,391843405627465735),(1047,391851654179504153),(1048,1044961022799282309),(1049,47833453846550),(1050,1148555359906676919),(1051,238708374114467845),(1052,16712007895),(1054,7583563793),(1055,1564704),(1056,50581091885081),(1057,6174449684),(1058,30240126771225),(1059,1031445275443626117),(1061,1126034062429315219),(1062,136904567357609),(1063,16712007833),(1064,72845455238512379174199438),(1065,999887088206897294),(1066,122060220588185),(1067,1099002567986733211),(1068,999917878962176135),(1069,9408924972108949561510),(1070,126457663250575),(1072,8117540288163107889312),(1073,391843406097358868),(1074,1098997070764212372),(1075,3221463065),(1076,3984965149811403948052),(1077,9445818464106941358256),(1078,4058752127208035762198),(1079,125358822563987),(1080,508963937195270152),(1081,572024230469492830),(1082,2097401),(1083,1044962122512515238),(1084,631419243840446821342454792354),(1085,972895731106570438),(1086,120411020517574),(1088,120960709165216),(1089,7342628397935618048132),(1090,1144046262788087982),(1091,314470321470415540720478142508),(1092,247715573369307155),(1093,1148550411701747919),(1094,69521019978091384634785926),(1095,572019281996062758),(1096,57181383041069),(1097,554003234286264390),(1098,1153040265822601311),(1099,9445818455309774610592),(1100,1153040266292756640),(1101,69826370789398),(1102,9445818452011172618400),(1103,8188207205),(1104,91882494582086001678884893),(1105,136904097587335),(1106,972865490711134341),(1107,8892362075606959333524),(1108,56631157776406),(1109,896273507364388902),(1110,14899929238),(1111,56630687973398),(1112,1044962122310688903),(1113,972892981387763865),(1114,508963937195335697),(1115,124806717800596),(1116,56631627538470),(1117,1040432131183132807),(1118,495453140528324646),(1119,1031423832416747653),(1120,131403921899695),(1121,38387232159450402956697625),(1122,1148555358832672879),(1123,544997684097187857),(1124,7583670304),(1125,8855464075059792781364),(1127,8892375605650516467910),(1128,77380661380303427791585442),(1130,140200014946457),(1131,981897982156111924),(1132,8855464076159304409142),(1133,1144039658134380649),(1134,1026920778719633462),(1135,63777589254200074196631684),(1136,3221463057),(1137,1026919679208005684),(1138,9003096601389706879145),(1139,6752319063033396625460),(1140,9445881516149313994914),(1141,604181235552049050617540902982),(1142,6493974569610130817105),(1143,1098981675319574661),(1144,486445941139406884),(1145,17181909207),(1146,14647012062339038109700),(1147,463918594536169494),(1148,19949194611137382822494212),(1149,131957301805245),(1150,57181383303245),(1151,14942159953224739758086),(1152,36876406867773700033691694),(1153,125358352932996),(1154,1144034165945630846),(1155,76775201828339497806086180),(1156,9408924967162623557777),(1158,107),(1159,8523751525),(1160,876636),(1161,8191336241416805433486),(1162,753723),(1163,1117010915222388856),(1164,69827176046639),(1165,1121530463137759401),(1166,69521425955105635693084806),(1167,884795),(1168,30239858483222),(1169,56630687506451),(1170,468430992672219143),(1171,3837386693622704234528),(1172,468430992672809039),(1173,495453140528414807),(1174,77380661380308928101482672),(1175,486445941273698372),(1176,8523595835),(1177,1153058410181042345),(1178,1098999269787467924),(1179,8188108845),(1180,8523309088),(1181,972861642084851848),(1182,1677885457),(1183,1026940575633997924),(1184,6174384160),(1185,968378385771675814),(1186,88859885128367218314625047),(1187,277332120402588641210264829996),(1188,1085495069048594558),(1189,8892375605650314944687),(1190,981902380337037398),(1191,1148548762098712766),(1192,2576128491365168170659189658861612),(1193,468429891281559557),(1194,999917878961037335),(1195,9003038047446651535492),(1196,391843405828882440),(1197,8254824484),(1198,77380661366798129219485894),(1199,1324087980348203017),(1200,9999671349),(1201,140202162446514),(1202,99515802632220),(1203,896315842521899142),(1204,77380661420845722727334094),(1205,69826572509246),(1206,69823657410009289765077124),(1207,51682885181459),(1208,6493974569610130817159),(1209,47830903496711),(1210,57181383442509),(1211,30225580739835776339165190),(1212,6979977283),(1215,56628540227631),(1216,144296839149656701945826493130459018575876),(1218,468430992672694351),(1221,1148538315999994054),(1222,88255422209552704338296836),(1223,51133398310982),(1224,6174449700),(1226,69826572509278),(1227,140204444647640),(1228,572019281996062768),(1229,92369245626500),(1230,62129387118660),(1231,14430126233),(1232,8191327264458147291289),(1233,8486475169637499846790),(1234,118757524643975),(1235,62129319985231),(1236,7969961801733609947271),(1237,126455112474729),(1238,47834259185671),(1239,972895727750684820),(1240,1098978926540275860),(1241,103366241173652),(1242,73753367372096930460377261),(1243,131952670613609),(1244,100616589467780),(1246,8486358058452854882472),(1247,97927160843895160598741041),(1248,1085460429197680780),(1249,508966138433806372),(1250,70126220757662197494333593),(1251,7969714099905612644361),(1252,9224471042172816867506),(1253,1098999269854691461),(1254,1121517267991543941),(1255,5839020054),(1256,1040453574143393927),(1257,9187577554574280818814),(1258,999919528296767638),(1259,9445881516150320775343),(1260,824249994830913561),(1261,1031445275444134084),(1262,17181909145),(1263,8117540283763920208022),(1264,1153061708514320574),(1265,120960373399705),(1266,8523427186985137373320),(1267,468422194498838549),(1268,972895731106570390),(1269,999920078052524177),(1270,391843405828792327),(1271,38085074455495893286748226),(1272,140754603065534),(1273,1810559),(1274,30830043577577798159613956),(1275,75323526398020),(1276,9371513495230343659596),(1277,631424986754742959874925396121),(1278,8523276320),(1279,1098997070428741780),(1280,633902372972501819284898897945),(1281,1076417492459208774),(1282,2089209),(1283,100617462005910),(1284,1564720),(1286,72846303991414398502846614),(1287,69826572509239),(1288,1031443075077414962),(1289,7969754636150751002769),(1290,118761014722708),(1291,9999654962),(1292,118757524684948),(1293,136905372278937),(1294,4160987161),(1296,32040297616812779986280454),(1297,83020040822866),(1298,423386197419933721),(1299,1144046262788145329),(1300,47832447107091),(1301,9408924972660920205478),(1302,88859885128367218314625030),(1303,1040457421293019305),(1304,549501283926122566),(1305,981897982155882520),(1306,38085074455497542554189890),(1307,131956831363177),(1308,549501284328996941),(1309,69217755492009345446109236),(1310,104465886920857),(1311,73752924623204367514050724),(1312,17614096554156082120619024945135108102),(1313,131956697145449),(1314,62129320009764),(1315,140204444647577),(1316,1031424932129742981),(1317,1801492083522560018),(1318,14899929271),(1319,999917878961578119),(1321,69826371084375),(1323,2576128491667288936085707345477676),(1324,124809335308436),(1325,17614360195764928077432756408097587204),(1326,1819483939358957574),(1328,1747451633954234372),(1329,8781695141205171814550),(1330,1071983720276615337),(1332,32038674285319895036256262),(1333,262470492037476332790507159556),(1334,999917878961954963),(1335,549710667369995814319500083332),(1336,69824827506767),(1337,55528894382125),(1338,8560329705974398263431),(1339,391847256133115929),(1340,1085469776657326242),(1341,117661570228361),(1342,1031427681043259561),(1343,1071984270166999175),(1344,968374537145335961),(1345,118478567708927282362368006),(1346,1121522765952377038),(1347,34156176199688194714189870),(1348,495453140528324659),(1349,508963388580823108),(1350,125908712800453),(1351,269899643983874462136911577092),(1352,3210048751038498021398),(1353,51682885427219),(1354,7896134314484615553175),(1356,29139004497942),(1357,972865490711134355),(1358,8523825199),(1359,391851654649405465),(1360,1324114369768120326),(1361,1324114371378864147),(1362,4685981958661636546622),(1364,1040435979809603753),(1365,6641507992001781465140),(1366,1116958681842524181),(1368,76775645023141753464930473),(1369,59926940893229),(1370,222109872562282),(1371,7248191508),(1372,1040435979809628329),(1373,463918594536169497),(1374,134702926586022),(1376,6752310062972779307028),(1377,118759537975444),(1378,12012920868),(1379,1116993323036344440),(1381,136905574195369),(1382,252570296601193585955502989358),(1383,1116971880478351369),(1384,1116976830361927800),(1385,1810540),(1386,1117012568382251128),(1387,490949539155984452),(1388,84122774044726),(1389,118758598451335),(1390,4685981958661636636759),(1391,810732055700734004),(1392,68915413117919680392642612),(1393,1130507972356915350),(1394,1677901841),(1395,9187577558968099127408),(1396,9150404785519160893462),(1397,47830433693703),(1398,9408915964910768808070),(1399,1143998428126150782),(1400,62129789771793),(1401,9150670547930928742520),(1402,7583506449),(1403,1116971880479072281),(1404,9445818454210262966432),(1405,88512363937812),(1406,824256599484997779),(1408,572019281995980887),(1409,596757225156310956348273868950),(1410,1116981226327908377),(1411,238708374114566149),(1412,824256599484965011),(1413,1117024664285020265),(1414,1130507972356784167),(1416,314473646016437503046470615084),(1417,314468809833471633322033012780),(1418,2150158270771006118239078789251092),(1419,9408884439714383716527),(1420,136347495178265),(1421,136349643374625),(1422,65287897906426778783719557),(1423,125355600846953),(1424,139650191917119),(1425,2854842513474000280329566383196065650500247714),(1426,9224371956933029675195),(1427,8486529193585601749044),(1428,126459139006569),(1429,1035926878462746676),(1430,1144014920800567422),(1431,1035927977974374454),(1432,1026904286045216792),(1434,76775645023141754001875113),(1435,8855473082259047522356),(1436,1080963974248079414),(1437,1080962874736451636),(1438,1463728157239992364),(1439,391830761445163027),(1441,6752319061932744146996),(1442,990910679170154641),(1443,12282257558),(1444,71939609694265668510605484),(1445,8191286718314249896081),(1446,932349587208978577),(1447,508963937866588197),(1448,860289795288826018),(1449,1819524076030214176),(1450,1044962122512277637),(1451,810676521906913300),(1452,3959857172),(1453,1747451636101980164),(1454,468418896635412488),(1455,1143983578141630485),(1456,69825095983126),(1457,2029380554283074863110),(1458,1098999270056067268),(1459,38217860739756093822885803305158148162),(1460,116011228913830),(1462,1126034062429610162),(1465,238708374383042568),(1466,9445881521099398504667),(1467,116008611012695),(1469,810731505945059460),(1470,65894242622850078675615876),(1471,131956831748201),(1473,119988322697587809748828164),(1474,572019281996005463),(1475,1040435979809603719),(1476,9003002015350158434457),(1477,1819516378978639904),(1478,4169432591651232735311),(1479,1463706163987136516),(1480,10847153946333620658230),(1481,418865005472260125),(1482,262474117966281357701614321670),(1483,11953958589105986699334),(1485,628928854659661707696850108542),(1486,8855473066865884733464),(1487,1035911485299957784),(1488,29139474292761),(1489,92369781465097),(1490,11990775497364351410180),(1491,468430990323638319),(1492,6678405983749633261592),(1494,279806487847933661454094483462),(1495,4058752127208035393543),(1496,33249297426088228964261943),(1497,1033125767164584837124),(1498,9003074083391570092165),(1499,9372026945720910856279),(1500,1373656164356964396),(1501,33853833920188962826453008),(1502,2576128490155799620174094440710188),(1503,125906229543045),(1505,14899929286),(1506,1103503968993730758),(1508,1941626),(1509,2150165698411241641351949769031684),(1510,120411020460192),(1513,7342659925882862485639),(1515,77380144848943670346965168),(1516,1783483732729380896),(1517,73752924587181618748833997),(1518,851279846919291027),(1519,567043036882722275686236831878),(1520,279253416621113366),(1521,67103352950414751847989380),(1523,4538408008819061309486),(1524,1121530463808848041),(1525,1044961020785106964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715289,get4 s2715289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84e10983f50b25 0x24fc2b2822f08cd 0xb542ca84cd099e 0xccc193832d059e) (w 0x8be109853f02ae 0x8bc33d83d71165 0x55c0d282d3059e 0xb2e2b48b88845f)) (q (w 0x8bc1fa83d70749 0x285c0ab82cf034a 0x8bc1fa82cb0cf6 0xb4c0d282130a7e) (w 0x2320d2c157059e 0x2162046c41902ca 0x2c8c24042138816 0x12a42a885850b0e))) (q (q (w 0x8be2db83ed0a02 0x6a165c53d0771 0x112417d855d07e2 0xec612088be86ab) (w 0xfc62e6839b10ad 0x1912229c58516d9 0x26ca25cc0d301b2 0x1ec322456d81ba)) (q (w 0x30c2e045a580ea 0x111c0ed89268b67 0x1dc422386d48d8b 0x1d843ab848b0966) (w 0x15842ba85611236 0x39440d8b8a8d93 0x64c0be86c88d9b 0x1ac03381be8d93)))) (q (q (q (w 0x1c241ea86c88d9f 0xbec46746c98ee6 0x117622e83a88dab 0x2dca364c6c90de5) (w 0x138422f478982ba 0x4b2256c4ad0f9b 0x1f5657781311026 0x5943ea80db0061)) (q (w 0x9523eac3d90063 0x1f543b94805817e 0x57435447d58de6 0x42c08886349027) (w 0x5f45af82549057 0x1b2636487d50d16 0x102c54687171209 0x1c5e2b283970822))) (q (q (w 0x1c223eac1930de5 0x2fc0be87d504aa 0xf941b88a8c8fab 0xdc61cb896d0786) (w 0xe5c1d4803d1055 0x22b21e1c5650faa 0xf0e1e483c30e2e 0xf0238bc2fb10f5)) (q (w 0x1eaa3eac3970816 0xf441587ab872e 0xfd4346403d8792 0x1dc2415c771074a) (w 0x5f41d183f50d1a 0x2fc434468d872e 0x15a438484cf1056 0x1a360be87710d1a))))) (q (q (q (q (w 0xb0c072829f0159 0x176415f893d024e 0x245426e871d02ba 0x1aa447880410f82) (w 0x35c12c83f50c6a 0x201438487bd0d72 0xe5c0be80bf0072 0xf446d868d0a26)) (q (w 0x1b241e187570de6 0x15a44c887088073 0xe41d283a907ea 0xe601e839702fa) (w 0x1f6a01ec3ff15f1 0xe2056ca2d0bde 0x79c16140398792 0x19c074812481cb))) (q (q (w 0x96626b859481d3 0x27e21e1c3690fb5 0x1a361dc83df05d6 0x2484112829b1771) (w 0x49416182bf00da 0x1d5c26784dd1026 0x1dac3f387090326 0x1ef637980ed02fa)) (q (w 0x1c2429d8193120d 0x1ef40be87e70b22 0x236c01c874b0de6 0x1b243f387090326) (w 0x342364c6f302fa 0x4944ac815d1546 0x179c550800113da 0x9cc40685f10bae)))) (q (q (q (w 0x3b4138829f0536 0x1b6c06b8b9a8003 0x1b6c59687448f7b 0x64438485690f7a) (w 0x8923a2c7090316 0x17242ff80eb00c6 0xafc10085f90be2 0x1a343c5482b8586)) (q (w 0x32c415868d8232 0x8e411b82551322 0x1cec3b586f30e8a 0x136c2a2874b02fa) (w 0x1c7401c84cf09ba 0x151434647458d92 0xafc100860a8d1b 0xd1434680e50586))) (q (q (w 0x1c2411b82551322 0x1d143ab86f30326 0xe43a5817d0ed6 0xe629f85910d92) (w 0x2cb431a8bdd0f89 0x62c0c887fd0f7a 0x57415f82990de6 0x93c38485690d52)) (q (w 0x5f4364871d0072 0x1a2c1eb80308073 0xb7a018c6f30072 0x16e421c40398676) (w 0x35c1d3433b8706 0x29ba346c5690736 0x16dc49646c9882a 0x272c5bd87d48e8b)))))) (q (q (q (q (q (w 0x15941fe83c9074e 0xb8450a478b873a 0x20ee1fe88d68f7b 0x1b72424ca1b0db9) (w 0xe1446b48578962 0x13b44f8485f8712 0xf6c42b857490d3 0x212438248578abe)) (q (w 0xe561ca87089093 0x215c43dc90f0df9 0x23821cac849072a 0x215e34988498446) (w 0x15845b2487f8cae 0x233610b81e0917f 0x25b4088810b17c5 0x234e00580e0919f))) (q (q (w 0x23c61c1838711ad 0x1b72483c4150879 0x7e446646218c42 0x14de14585390a6e) (w 0xaa623c819d0551 0x2336267848d125d 0x242e2b28bdb11ad 0xff43ea80ab074d)) (q (w 0x29d45aa867b1216 0x112438b85650dba 0xe5c1e48b2b11c6 0xfac2ae49218916) (w 0x2be05580af0782 0xf9c1b880b50ab9 0xe5c05783a70752 0x1c82057c4490aca)))) (q (q (q (w 0x2aaa05aca8d09c2 0x1f5410983a71396 0xe5c38b890b07fa 0x3405743718aca) (w 0xdc61e48370815f 0xf064c582150605 0xfae03580670b85 0xb9a390c38b1675)) (q (w 0x2b7c09649278aca 0x3606a800d02ca 0x17e351805f0fed 0x9cc13885e71541) (w 0x24b61fe88f08d47 0xff443fc85f10fd 0x24fc4968704927f 0x3b415a86f4925b))) (q (q (w 0xf2c1cb83be927f 0x25b63088b9692b3 0x134c3d0821d0bea 0xde438086f7122a) (w 0x125426a84d707ba 0x102c54247a1899e 0x1f8445f497b865e 0x1254496837907aa)) (q (w 0x25f43d0870692fb 0x13bc26887b08f43 0x185c1e4898b0e12 0xba439782ed0df6) (w 0x1bdc26b84d50f42 0x1e8623583dd0e02 0xba4397898b0df5 0x1e863d0859492fb))))) (q (q (q (q (w 0x25ec37d872f0619 0x22fc16b846b06f2 0x22fe24a892d07aa 0x17924c1c91f09a5) (w 0x149401583230442 0x270c4978975134e 0x1bf42f2c447099e 0xf741bc87010dee)) (q (w 0x239c09849878926 0x25f418648e787ae 0x239c37a81390e12 0xe9c06a833300e2) (w 0xde435883d702d2 0xb5c2b28399125a 0x144c197838d05ca 0x1e2c37d48e78652))) (q (q (w 0xde416b88e71516 0x22fc3838493130e 0x19c5c748e788d6 0xcf41898b97004a) (w 0x1bec39789231516 0xe8c1eb83c90cea 0x261c226856511ce 0xe6449683790dee)) (q (w 0x22fc383849308d6 0x13bc15d47a18f42 0x36c5ab86748577 0xb5c2c648bf817e) (w 0xccc45f83a511cf 0x22b410980e30166 0x1bf41f984cf0792 0x1ac449083710842)))) (q (q (q (w 0x16141cc8329125a 0x25f61eb89a48843 0x10d41d28927074d 0x57415f82990b5a) (w 0x2c4be867501c2 0x24b42c283990026 0xca4289832f071a 0x2e42d1438d8d26)) (q (w 0x1bf42b28449145e 0x16c4276851f099e 0xafc14c86dd0b5a 0xe9429986fc886b) (w 0xccc4e580db0aca 0x57433a83d7001a 0x1a4c1c687f7086a 0x108419783790d62))) (q (q (w 0xe641f987a10dfe 0x5aa006c92d0b0a 0x42c33d438d8d62 0x10d60268a688843) (w 0x19ea299c4250e11 0x128436a45a381aa 0x249e47884388dab 0x25f6220892d0879)) (q (w 0x261e124810d04f9 0xd5c17380ab064d 0x20ea4c4c397139a 0x1afc3c18989069a) (w 0x1c5c20a817b1146 0x15841cb86b106e2 0x1e0e246879486e3 0x1e0c37e84b10ae9))))))) (q (q (q (q (q (q (w 0xe5c0bd86dd05d2 0x1bfc39887050ac2 0xdc437f867106e2 0x5ee47985b90e0a) (w 0x228c35f80ab05a1 0xffc46b437192b2 0x44608884208ce3 0x1b41bc89eb0cad)) (q (w 0xb5c1748311061a 0x27cc1d383a5178a 0x24843c68675072e 0x108620a817b0e0e) (w 0x243c38283871101 0xc9448586fd13e6 0x19d457d8329072e 0x1eac07180bf0f1a))) (q (q (w 0x4c46946bf8842 0x102c20888d68f07 0x22c01a88808f57 0x56c030865710be) (w 0x19d4090812302b2 0x218241dc0bf0f1a 0x1b432b8167006a 0x228e1ba836d00c2)) (q (w 0x49c0ac88531225 0x38c1e283751146 0x2fc3c686751076 0x1afc3d5842111ae) (w 0x47c4aa83129077 0xe2c32b815b00da 0x59c32b411f86f2 0x1c1408f843b127a)))) (q (q (q (w 0xff43c586fd121e 0x24843c686751076 0x108405f817b0e0e 0xf2434986bf0f56) (w 0xb0c0f381b4823f 0x5ee2c2896882b7 0x10862b282e51269 0x1362299c11f0a65)) (q (w 0x21644e583a70156 0x13661cb83c90f3a 0xf2c4e6837106ad 0x136438246bf872e) (w 0xfd4299811f0e12 0xf242db892689b3 0x14cc1fa811f0e12 0x136626c83290f57))) (q (q (w 0xb5c1d288bf16f5 0x38c38284cf0b1a 0xe5c1e4879d0f56 0x1e34490811f0e12) (w 0x14cc35f87070652 0x159437e86b107ea 0x147438244d989b2 0x16dc186858d10ce)) (q (w 0xa641d285ad05ae 0x2cc33d82bf117e 0x1e2c2c283f30dfa 0xfd435f87071242) (w 0x19d4349815d0d62 0x1e7407188590f1a 0x2f0c17483c9072e 0x2ce08f87090a66))))) (q (q (q (q (w 0xfdc06083eb0c35 0xd64090812507f2 0x1c0437b80b311ae 0x19d4349815d09b2) (w 0x1c243ce80e30f1a 0x2ce1e48397023e 0x147a26cc3fd0ce1 0x144224dc4cf0936)) (q (w 0x32c2d94533842e 0xd6e1ad87a28b67 0x19c614581ef16a1 0x20dc06580230f71) (w 0x19f4064869a8f17 0x1eae2358b668f47 0xeec1da85411289 0x85e10b82808f73))) (q (q (w 0x97a0b9c1b102e6 0x992145c2410516 0x159c058828b016e 0x1f1405582648163) (w 0x2c42ae828d0522 0x2ae2b382410892 0x7e4058c0d704c5 0x6c40f0819708c2)) (q (w 0x642b382410892 0x90458440b78156 0x7e413140b7816e 0xa2e2b3819708c2) (w 0xa2c0f0810902e5 0x112400c80ab016e 0x159c4da40ab8482 0x2a343e68016816f)))) (q (q (q (w 0xa04148855d0732 0x90423f87f700ba 0x252c05b81e10ace 0x11fe281816f0892) (w 0x140e2328831059d 0x140c0cd8a2f0c4d 0x2ac23f84850366 0x11fe0b784490ace)) (q (w 0x6cc168819b0a05 0x159c22484830902 0x18da3e2c16f0156 0x140c0cd8637834a) (w 0xe8423247cd8ace 0xacc2ae81970516 0x5cc14088850b4e 0x1f340d9848500ba))) (q (q (w 0x2ac2b382410892 0x1f1423f87c502de 0x140c0c985d282e7 0xa2e2b384490156) (w 0x120c29381c30c4d 0x5dc0ab86d30f36 0x2ac145800f02ea 0xbfc33240ab8892)) (q (w 0x11240b980ab02eb 0x55e0ab86d28157 0xa4427382b30b15 0x2bf444141738652) (w 0xb42145c2411492 0xaac140805d0212 0xa46120819b032e 0xe8614584c90ce5)))))) (q (q (q (q (q (w 0xd64547447f857e 0x164c2c880670726 0x4941dc80210fee 0x2074071805d0596) (w 0xe8423f82990502 0x90422486e10ce6 0xa2c23d82e9094a 0x2ac250815708fa)) (q (w 0xa2e05584a50dca 0x2ed41f383530021 0x119a1d0c5670842 0xd5417081730522) (w 0xb4408685cd0502 0xe5c4b3855d0742 0x11f414582ff05f6 0x55c2b382410892))) (q (q (w 0x85a0b9c0ab0942 0x9040f08b490362 0x5cc05584a102ae 0x9041f888170363) (w 0x85e224856701ae 0xa2e0f088c11691 0x42410b428d851a 0x205c146825e842f)) (q (w 0x159c12084490aba 0x5cc05584a102ae 0x55c120828a84bf 0xa2e0b980ab0942) (w 0xafc10e82210c15 0x1bbc348815d10ce 0x119c26681b5121a 0xb8414185670892)))) (q (q (q (w 0x65c51f42838ce6 0xacc5c341978ace 0x6cc244828d8a22 0x2ac25081570482) (w 0xa2c0ec832502e6 0xa4622482e1032e 0xb4c524819b0505 0x99c12f828b0522)) (q (w 0x2ac2508157094a 0x11241708197042e 0x9040ec828c8337 0x43c0d841d982ae) (w 0xc9c0d9848903b2 0x12840ab819b01be 0xc9410b81730156 0x65e22482e1032e))) (q (q (w 0x66e00b84530a65 0x66c28587b10de5 0x12942b382410532 0x122427681970942) (w 0x2ac0b984490366 0xec20b9c241170e 0x12840b9863701be 0x1952055c2170156)) (q (w 0x93c36e4173927a 0x119c0be88bb0466 0x28bc0558565151a 0x65e31b810f0892) (w 0x7841598247170d 0x1224286819709ce 0x18dc00b81b30892 0x2a3422f419782ae))))) (q (q (q (q (w 0x6cc02e87a48337 0x1bc20cbc637032e 0x10a42d541b1936e 0x15940cd41b38b62) (w 0xd9c1ef87de8337 0x167c2ce82030a2e 0x16441a2890d057a 0xcb20ecc7d90af6)) (q (w 0xc6a10bc0d501b6 0x7b212fc3fd07fe 0x35c5d441ed848e 0x13f41a287dc8507) (w 0xf7c2bd87d90b22 0x1ddc1b3857b0b26 0xc140b6428b8f62 0x150422283b905d2))) (q (q (w 0x1e520b6c45b08aa 0x72146c6cb0ba2 0x2415f829182ba 0xa6400c800f002a) (w 0xfb4106880085f7 0x15944e4420d8e8a 0xc1608c82be85ff 0xd561388aa104e5)) (q (w 0x16c20d1c1a308f1 0xe862bc853b1406 0x1c041d8c1390515 0xf9e37a82a10dee) (w 0x17243f982db15ad 0x13ec44385f9067a 0xaf40f3859085b7 0x1fb4236826e87e3)))) (q (q (q (w 0x100c16d83b30476 0x12fc3bb813511ee 0x5441778267009e 0x1dd41c882da84df) (w 0x9bc15285991526 0x13c25f82ef02a2 0xb74186426f84ce 0x185c1b5835f09be)) (q (w 0xcfc1a142db897e 0x170a19fc33d0fe6 0x1efc16d835f0d5e 0xeec1da83910726) (w 0x17d452b863f0f52 0x1ad216dc5f906d2 0x55a1a1c3fd07fe 0x15a43e143b39292))) (q (q (w 0x10a620a8a4c8843 0x2d32141c0dd0505 0x159c5da445382ce 0x84e1ce821288b7) (w 0x180a1cec55f0959 0x125456e446d872e 0x11f6338853688f7 0x2a9223fc4bf128d)) (q (w 0xa7c5f04489892a 0x13264888bd8895b 0x1b6227ec51b137d 0x16145ba4503891e) (w 0x13340da45118b6e 0x149e15988d08a37 0x8ba29bc2fb0565 0x82c241455f8836)))))))) (q (q (q (q (q (q (q (w 0x18da105c5511002 0x7a43f345518022 0x73c3e4458b836a 0x6d427b8a86839f) (w 0x13de2bd84050806 0x167e2be83df0b25 0x216222ac1e508a9 0xd2444c45a78826)) (q (w 0x1543644349882a 0xf440b288a50262 0x1c422e8c10103a2 0x17d22e9c71d0fea) (w 0xd8415c460387d6 0x189e0a087d88573 0x19961af835d0f51 0x156412388e503c1))) (q (q (w 0x81410484788d5f 0xc4c01c83108d93 0x11dc58688348073 0x103c28346cb89da) (w 0x1b4e0b48a128a0f 0x11b236cc5550f4d 0xa1c2ed446d85ca 0x171c2de823b014a)) (q (w 0x9c0f4898d0bbe 0xa1e2238457125e 0x16b222bc97f1301 0x20b220fc585083e) (w 0xff44f147c38086 0x153436147c58732 0x3ec1cf879c8d87 0x23fc44440fb87a2)))) (q (q (q (w 0x1e76247892e873f 0x1ee226ec4dd0369 0x230c27c861b0bd2 0xe4437b8701067e) (w 0x125c2a082ef08e6 0xfac5ae83128f73 0x13fc32086430bee 0x179c500895e8c83)) (q (w 0xc4c01280670b82 0x16dc320835f05ee 0x1bdc38087b90e12 0x81c1c983910e0a) (w 0x1504177847708e6 0x1ecc52042f7892e 0xbbc24b833f09f2 0xd7e1c983910a7a))) (q (q (w 0x190e0b2841b12f9 0x16dc01e86e312f9 0x23c43fd820c8f67 0x1ac428085110b5e) (w 0x1c1c2458b2b0b6e 0xc0c43e420d872a 0x134c495430391ae 0x165429d857d09aa)) (q (w 0x28242d843958b26 0x2f9c37f821d0a16 0x164c2ca83950af2 0xd6437b8259122a) (w 0x1bec1cac3f509b2 0x25f42db87050f1a 0x185c5a947b987ae 0xc523e4c3f707f2))))) (q (q (q (q (w 0x9c23eec2d911fa 0x57434947ed9066 0xb8e17183a4903b 0x12c437f872f15c1) (w 0x158436e85751236 0x265c384482d87aa 0x20b61ea8561105a 0x26f2419c5611235)) (q (w 0x158449948379182 0x20b641687050b72 0x1b72294c5290871 0x188437d482d905a) (w 0x26643844621905a 0x12c43d686ff0dfa 0x88c2b0856f0956 0x10544be81670cae))) (q (q (w 0x1c1441686fb079e 0xc0a255c6dd0c42 0x217c1c483850426 0xc0e08f87088427) (w 0x20b437d84ab0b6a 0x6b43bf82808957 0xeec07186dd0952 0x1ea415c829909da)) (q (w 0x6d22b7c4050eee 0x1bf4268861709b6 0x1abc529859d03c6 0x1dfc28284ed03c2) (w 0x1ac42a78559048e 0x15bc2bd86f70e02 0x5c2310c1ad0952 0x13b42ce8299170e)))) (q (q (q (w 0x6b425483af0906 0x6141a0845882e3 0x178426d801f0b1e 0x17d452b81090cf6) (w 0xa741518281170e 0x24dc37b87010532 0x287434944598af6 0x5c422284590d5f)) (q (w 0x24dc2618621035a 0x11ac382856f0dfa 0x11240b844458af6 0x1c14310857b088a) (w 0xc243df41718dba 0x13b40fe833f14a6 0x1bf45328ab11476 0x1bdc3808803121e))) (q (q (w 0xdac24f85130af6 0x12ac383870902e2 0x47c37d41718dba 0x5c6384817103fb) (w 0xe360b8838d0ce9 0x28343828b3510f5 0x1b740d686b104fe 0x19d407f8709071a)) (q (w 0x63c4e2417182e2 0x1e940b8438d894a 0xcc0cc4445835a 0x279411481f300fe) (w 0x15c0c7838d0386 0x6b451784a500ba 0x19d457286568067 0x1114071807b00f2)))))) (q (q (q (q (q (w 0x8a4463865680af 0x1da40e087050436 0x111401986fd035a 0x12ac38386b102e2) (w 0x14402b8b4280ff 0x2d0a02bc44500fe 0x133c0b6407f80a2 0x4540eb416d8df6)) (q (w 0x1c14071816d130e 0x5f40c6807f0ed2 0x238c37e81ad00ae 0x1ac40b884450066) (w 0x16c2019c4ab0e0e 0x78443c850d0602 0x2aa42aa8559048e 0x5c435880330566))) (q (q (w 0x1fc2019c445035a 0x1b7202bc1e11002 0xa7424440338066 0x1bec37b8b8509ee) (w 0x1fe38286ff023e 0x18a45cb88e10701 0x164c307862303ce 0xcfc52b85f3036a)) (q (w 0xa8c595872f0b8a 0x1ea4529859d080a 0x1bfc37b87010612 0x1c1c08f857b0df6) (w 0xcc03f85130956 0xbdc492835e82db 0x1c0445487750a82 0x5c625587070dee)))) (q (q (q (w 0x2e5c189895f1171 0xf5c0b2843b06f2 0x183c1fa86af0cea 0x185c2f987d90bda) (w 0x5c420084030b32 0x1c04595872f067e 0x1c1c28982670dee 0x13ec08f86fb0956)) (q (w 0x5b401986ff09f2 0x2e5a03fc03300fe 0x17940358067171e 0x125c37b87010626) (w 0x195a0b6c4ab0e0e 0x5b403687050662 0x248c51a835b0626 0x1fc38486f70e02))) (q (q (w 0xbbc19e83df07ea 0x1c1c24b80b30df6 0x5c601986ff0956 0x1bf414c88c50b89) (w 0xe8c2a48565057e 0xf5c05986fb07ea 0xb0c0498656831b 0xc441bc843b02d2)) (q (w 0xf5c0c682d7061a 0x1fc38481710cea 0x1bec17783f50802 0x12ac38384970166) (w 0x276a049c0330dfe 0x179418686fd05ae 0x1ecc21d870506f2 0x1c1c24b86f70e02))))) (q (q (q (q (w 0x5b438241718956 0x195c4f7833106b6 0xf5c33a892302c2 0xcf4049815902e2) (w 0x2cc1ef86fb05de 0x1c2437b870107ea 0x1bfc24b840100fe 0x24e25587070066)) (q (w 0x1bec177859f02e1 0x207433a878d07ae 0x1bfc200807f0e12 0x19d20b6c1590066) (w 0x5b4349815d0f72 0x125c200807f0e12 0xcc37f84ab0e0e 0x269c5f3416d82b2))) (q (q (w 0x164c2ca821d0a76 0x2f0c37d41718586 0x5c20c6c2e90e5e 0x24c37f816d0dee) (w 0x80c23c41718066 0x24a4146419983fe 0x27ba0ebc497088e 0x137c5cb861906ba)) (q (w 0xda432381d70c7e 0x132430889151282 0xda431c8317092e 0x250448a86f70e02) (w 0xb020ebc4ab0e0e 0x75c0ccc6c90332 0x5c42558707092e 0x63404986ff02da)))) (q (q (q (w 0x24e019807f0802 0x38c49f86cb1255 0xbbc3ba88a90a82 0x1c1c01986ff092e) (w 0x1b2c239416d8956 0x1fc0b6870882e3 0x10a437d86750126 0x5b603f87090836)) (q (w 0x1e3437d80330e5d 0x5943d941d782da 0x133c4c1420387ae 0xe4449b82030e0a) (w 0x75c1da87950a7a 0x242c19c86fd164e 0x1bdc206841711ae 0x1fc38480330dfe))) (q (q (w 0x1e3437d83d70126 0x75e255870702da 0x150407182b502e1 0x2cdc17787751152) (w 0x1bec049807f0e12 0x1e3401986ff03ae 0xace255870702da 0x38c15f829902e1)) (q (w 0xbbc3ba88a90a82 0xacc3d9820d02b2 0x1c2401986ff03ae 0x1bec1eb809300fe) (w 0x4ba03fc16d0f1a 0x1b7446f80db00f6 0xf5c03f839b0d62 0x2ddc37d409381fe))))))) (q (q (q (q (q (q (w 0x1fc1cb80330dfe 0xb945e4846682db 0xac429d86fd032a 0x155c2a68267037e) (w 0x17042f3872f1656 0x3ac49186f7003e 0xcc37f838f115e 0xe5c37d84ab0e0e)) (q (w 0x2234049867500fe 0x1fc01986b10016 0x5b43e8400b82da 0x2c33d401f80fe) (w 0xe6c36e801f0356 0x65425b400b80fe 0x171a00fc45f08ce 0x27f437a4033853e))) (q (q (w 0x1fe10187090016 0x52c04185a30255 0x13645e6843b11ae 0x2144045808707ae) (w 0x195c1c589c100fa 0x594349807f02be 0x6343ca407f8dba 0x12ac3838b2b0826)) (q (w 0x1ac43b240838dfe 0x6e2049c4130b6e 0x63c0e181cb00a6 0x1bf20b6c22b095e) (w 0x2c049816d0106 0x20e28484ed0dba 0x1bd437f8b2b0c61 0x12ac383800b0df6)))) (q (q (q (w 0x1fc33a80830127 0x24c33a40838b2e 0x163a049c59700fe 0x23c429a84cd0166) (w 0x15e42c3858514f2 0x20c04984130b52 0x20e36e86b10b6e 0x132c54f40938606)) (q (w 0x1bd437d80ed0f62 0x1c2415080930016 0x2c37a86ff0106 0x7f2041c07f0cea) (w 0x2c37a82a1029e 0x20c254807f0cea 0x157c384407f8dba 0x1ac436e808300fe))) (q (q (w 0x20e465800c80ff 0x1c141cc83a70aca 0xe941a386e300fe 0x21fc2558707125a) (w 0x20a049c07f0e0a 0xfcc37f80b905fe 0x235c2c287a10732 0x1c1400586e3011a)) (q (w 0x35433d892d00fe 0x12ac383809301b6 0xe2442486568107 0x1c1404987b70106) (w 0x3b4572408380fe 0x1bd404186750df6 0x103400640838016 0x20c32b885f0e42))))) (q (q (q (q (w 0x12ac383807f0e0a 0x59c1ca843a8107 0x2cec04186fb0e0a 0x106c03f84ab0e0e) (w 0x1fc42b87048107 0x2041c0830cae 0x2eb447c823d1192 0x1c04090802101d2)) (q (w 0x3b403f87050dee 0x27ba000c00b0dea 0x14941b183b706fa 0x88429e857d0596) (w 0x1642049c80309ae 0x207400040b389aa 0x2cec1eb86750c62 0x1fc37d87090106))) (q (q (w 0x12ac383800b0dea 0x1c241eb86428003 0x195c006885e8107 0x2cec209870515ca) (w 0x1fc25587070002 0x5ac33a400d8e12 0x3600086b1001a 0x119a0a7c2130001)) (q (w 0xd1c15786dd031e 0x15342ab88d70432 0x1bf41b689d50aa6 0x133c0e88101133e) (w 0x195c1118525099a 0xf5c0418437029e 0x1c2400084130d62 0x1c140068b3706f2)))) (q (q (q (w 0x20e255870700fe 0x195c0418ae50ce9 0x41e4800d029e 0x20e197817a801b) (w 0xf24384800d0175 0x1e34000414f8002 0x219c10d802c82d7 0x136408886930116)) (q (w 0x41d784310f3e 0x53c0b5867502ce 0x40b38881001a 0x2bd432b400d801a) (w 0x3603f8705001a 0x36006816b0ce9 0x400680e30cdd 0x135c0da40018e12))) (q (q (w 0x1c0408f86fb14ae 0xa942bd8a390dee 0x2cdc3d487b1054e 0x403f87310e0a) (w 0x12ac383800b0dea 0x3423583e6801b 0x2172000c0010016 0x105c44b400b86ea)) (q (w 0xb624e873e801b 0x253203fc341100d 0x2da088c40d082e 0xa2205bc4490942) (w 0x47e2c1823b054a 0x2a20a7c5010989 0x175c0678135053e 0x9c0c385e30bc2)))))) (q (q (q (q (q (w 0x1efc10e863c8153 0x5ae1ff82e2819f 0x1aca0b6c6f90001 0x81452d417182fa) (w 0x5ee11a83ad04e6 0x43608a810d0c6d 0x456029805104fd 0x9520c6c5651269)) (q (w 0x6fe0da81b983d2 0x20ca0ebc3d50945 0x2bac30641fd87aa 0x265c48786f28407) (w 0x75c37383d50ac2 0x1ebc33341d783fa 0x7f40eb86ee841b 0x129c2dc87fe83af))) (q (q (w 0xbac16d41d783ae 0x13aa109c4c303fb 0x91405841f983f2 0x8f603081248163) (w 0xafa144c4cf101d 0x135406742a58536 0x8842ca8915099e 0xa9e0ff8acc819f)) (q (w 0x1722159c425119d 0x29cc40680f1004e 0x9cc514824f04a2 0x8d4133804f0fd6) (w 0x13a40f180bc81e3 0x163421187e885c7 0x155c4ab42f7899e 0xc0e0088b7c8603)))) (q (q (q (w 0x27c04c81f10109 0x26600b8550810b 0x1e142aa845d04c5 0x6c04c409f8b52) (w 0x7c600b83028133 0x28aa131c15d13f9 0x16cc3514303833a 0xd062f98b5a862f)) (q (w 0x9421aecab30b21 0x8d44fe87d90282 0x1c6457a86588283 0xce14d803286bf) (w 0xd8e2d78555106d 0x20e0eb840d0105 0xdd626784d5172d 0x2d2a1c0c8ef0001))) (q (q (w 0x154c1d4438d884e 0x32c09143958a92 0x106c37943e780d6 0x110c20b825e884f) (w 0x103421e44318882 0x10c41c1825f0636 0x31c47a4431807a 0x56e0ad84d0886f)) (q (w 0xe4440a80b307f5 0x167c20444458a7a 0x11141dc83b705d6 0x2a8c1f5812502ba) (w 0x17d430e861f0bd2 0x75c0d88093101a 0x1bbc37586e108d6 0xa8414d86e501da))))) (q (q (q (q (w 0x2dfc3184093853e 0xa8437280930dd2 0x10264ad85908127 0xb9418a899b138d) (w 0x10ec1d2837905ae 0x39452b444582ca 0x1014314815f1272 0x7f44a84459868a)) (q (w 0x24c4348815f01ca 0x2a743ec834508b2 0x1bcc1ee857b0b22 0xe2c2db831b0caa) (w 0x1b8421d843d070e 0x59412f83d70dd6 0x1e5c1ae800083fb 0xae42a2838f05b6))) (q (q (w 0x2e421c7c57b14e2 0x11762fb87df0bce 0x1b8422e83f70d21 0x117619c85130dd6) (w 0x1f621c7c38f0369 0x1bac370838f08ba 0xa7415182a10672 0x1bcc18d87a90eee)) (q (w 0x7f4200841b081e 0x26ba0fec25f07ae 0xe3e39283cd02ca 0x5640768ba30249) (w 0x16bc12f8528881f 0x117620d82b513c2 0x4b223cc1650861 0x58c58e44899336)))) (q (q (q (w 0xcbc20e83c08947 0x9161228000865f 0xb0c10087791629 0x248c1f543c1857e) (w 0x54c3388096883b 0x2d62b280b4812f 0x54e1eb80db02d5 0x5ca0b5c41b0871)) (q (w 0x5ce2dc844302ce 0x129e17784971185 0x12ae0ae80c90ef1 0xb0c2c881e512b5) (w 0x62c00044b781ca 0x98613080008317 0x2132c2650001 0x96c00040dd81ba))) (q (q (w 0x38612680e084b7 0x2069c0d30001 0x36400040d781ae 0x37e06f800081b3) (w 0x2262c5630001 0x159c00044c98ad2 0x6460c8800089b3 0x2120c2410001)) (q (w 0x90c000425784ae 0x64e0c980008487 0x2275c7970001 0x26c400044f79016) (w 0x2e612680b88a13 0x2286c8d50001 0xa4c00045259166 0x14a640b80008527))))))))) (q (q (q (q (q (q (q (q (w 0x20fac1f50001 0x22dc00042118422 0x154643780008a6b 0x22a9c9650001) (w 0x1f3c00043e987d2 0x157e2e680008aab 0x2163c2c70001 0x14ac00045638bf6)) (q (w 0x159e4b380008a57 0x22b4c7350001 0x29f4000456f914e 0x163e55c80008b07) (w 0x222dc45b0001 0x15cc00045a397be 0x16a61268b7a8ae7 0x22b6c56d0001))) (q (q (w 0x1ae400045c18d1a 0x108621080008b9b 0x22ebc7cd0001 0x9343c142838506) (w 0x17865df8000849b 0x2055c0ab0001 0x281c00045e58f8a 0x17b636180008bcf)) (q (w 0x22f9c73d0001 0x12e400045f78d8e 0x2c605880008973 0x205bc0b70001) (w 0xd9c1de4001813e 0x27e2bd859d0eee 0xef633282b90625 0x17ee08781090c89)))) (q (q (q (w 0x11240cd84a50dc9 0x2654266873f0e82 0x118a307c1b5121e 0x18462708539068e) (w 0x19fc34387c71339 0x161c121855c8c43 0xeac1a984668abb 0x95e170855b04ae)) (q (w 0x211a0c0c1811489 0x30459f435381b6 0x188e0648ab68b0f 0x18ec2e4895309bd) (w 0x221c2e385f90c32 0x11c40d0823b067e 0x1ec427d827504e2 0x137e24b87770bb6))) (q (q (w 0x1ec43bb83f70129 0xfe43ec40958fb2 0x167c3604095812a 0x11522edc7d9036a) (w 0x208c32f445583ce 0x1c3438746198da6 0x18ee05f8ab68c73 0x1d1c1ed84cf0c32)) (q (w 0x1d2439f86e51436 0x1b4c578865e8c33 0x75c3a084ef07b6 0x291c3a58a1b0e8e) (w 0x2b6c25c463d898a 0x1b9439f83db0c7a 0x1b9225cc7490c32 0x1d241ed84b9109a))))) (q (q (q (q (w 0x18660198a608973 0x16542bf84cf0179 0x23ea05ec59306ee 0x95c172845b0ade) (w 0x13640c9853504c2 0x1e3c0b2812884af 0xfa429585a504ae 0x1642094c0dd0dca)) (q (w 0xe640f842578a7e 0x1745e941f18736 0x164c28a88928737 0x13cc0d143e98b2a) (w 0xd8c2d641a3975e 0x106c15a814f0b6e 0xe942518902829f 0x6c4392843b088a))) (q (q (w 0x1954229808704be 0x5541eb86ef1092 0x106c15a80ff02ca 0x9942f089b88363) (w 0x227c3c886e70482 0xafc305857f050a 0x5741618221043a 0x99c37581b10ce6)) (q (w 0x53c3778597056a 0x3941e1414f8d22 0x1a440ae8593036a 0xa8c2bd86e10dd6) (w 0x10143488a1d053a 0x56e0ad82be8363 0xa1604e83310ca9 0xa14406814f0dbd)))) (q (q (q (w 0x1bcc2db89e104be 0x25cc14c881b02b6 0x1b84375815d057e 0x17aa142c96f0ad6) (w 0x122c4d58b1f0892 0x3fc0b289df03fa 0x2c84276829907ea 0x165c3d487770fb2)) (q (w 0x11e20fec3d7075e 0xf5c0fe86f30b6e 0x7f634882850ce6 0x1e4a142c03d0635) (w 0x1054080838f149e 0x176434841018792 0x494100860286c7 0x245415f88671282))) (q (q (w 0x13241d383f502ba 0x1b8437580c10192 0xe5c05f81010ce6 0x38c1b186910792) (w 0x105445681010ce6 0x164c2be80ce8203 0x1a4437086eb10ce 0x1840ae8126819f)) (q (w 0x22c21d80350d22 0x2fc1c281670832 0x1c40448084806b 0x19cc10b816901b6) (w 0xe1419286ad006a 0x1c60b48133006b 0xd403880770911 0xcd4377403582d2)))))) (q (q (q (q (q (w 0x11041fa80cf0fb2 0x19cc0b38419168a 0xd61ac8385006a 0x2c4a038c5b713c1) (w 0x1bcc3ec83f907ee 0x1bbc10f829900e2 0x21240af88e1057e 0x1a441ac86e10dd6)) (q (w 0xa1201ac0350caa 0x116432a40778a0e 0x10ec0da8a9d0716 0x6c42c9867302ca) (w 0x15ec0fe84010806 0x40437286e10dd6 0x1a62042c03504be 0xe942e680bf096e))) (q (q (w 0x66416b802500ca 0x26ac177830d0626 0x7c432a85110dd2 0xde41c3838b0636) (w 0xd412f86e10dd6 0x1bcc2db843102b2 0x5ac08086e5010a 0x1bcc2db803504be)) (q (w 0x8c5354025810a 0xb5c186831505d6 0xe242b281f10746 0x133c11c86550dce) (w 0x94442483f907ee 0x1044218ab704aa 0x2fc39280dd0d22 0xde412f86e10dd6)))) (q (q (q (w 0x26742b286e68047 0xb5c1a381f1074e 0x97c0118065874a 0x218c36f40238dde) (w 0x141c2dd814f0d22 0x19541c481670132 0x19cc03280bf127a 0xd412f856b0046)) (q (w 0x1b9401289b70dde 0x106c2dd40238202 0x15ac0b484430876 0x1954011803504be) (w 0x9437786911092 0x206c5a9842680cb 0x1bac200896f12e6 0x19cc4f5815d0dc2))) (q (q (w 0x1a44424865500ca 0x97c01286ef0046 0x8e08086e5006a 0x1bcc1b587c90fb1) (w 0x1bbc04986df029e 0xafc2b586e10dd6 0x8c1eb867302ba 0x68a012c1010dca)) (q (w 0x26ac1778bb11246 0x16bc27685010dd2 0x10040d886f30b6e 0xa64100802503fa) (w 0x1a44433815d057e 0x8c1eb86730dc2 0x84a011c1010dca 0xa8c48040258af6))))) (q (q (q (q (w 0xc242ce8b01080a 0x40437286e110e6 0x75c37484ef0af6 0xe8a01ac0230de2) (w 0x92c0f882ef1052 0x59c1bc83870ce6 0xcec21e843902ca 0x1b940eb86e90ac2)) (q (w 0x1bc42dc83d50202 0x1bbc4f980658046 0x212432a4035806a 0x10f43778167010b) (w 0x1a441ea85b500ca 0x8c37880350de6 0x117420786de80cb 0x59c33980850dde))) (q (q (w 0x16d408086e502ca 0x1a441ea856113a6 0x22601186f10de6 0x110437783850109) (w 0x19412f80890862 0xd437985b50d22 0xd601186f107aa 0x19601189dd0de1)) (q (w 0x5ca042c41b0069 0x97c21686910192 0x2654377841900ee 0x19cc2b980850de6) (w 0x10040eb86e900ca 0x8c37883d5006a 0x16d42dc8bb680cb 0x1b9401a840100ca)))) (q (q (q (w 0x1bc40eb86e90202 0xdec28f40238046 0x1961e889a0806b 0x1ec203bc1d712f5) (w 0x1241d6408589f6 0x106421f40898fd6 0x33e20586b48127 0x1a6a080c19104b5)) (q (w 0x98c353414f84c6 0x5ce54c86a682d7 0x2e520ccc68901da 0x1611a80050146) (w 0x115c1368393115d 0x892051c267009e 0x4f4300815f0a32 0xafc15e81350122))) (q (q (w 0xbbc2e280a30fda 0x99c027897f02a2 0x2e7405587c68123 0xc241518a56827b) (w 0x13bc4b589951472 0x19fa0d1c57b1006 0x68c34080ab121e 0x1a0c0018513027a)) (q (w 0x163c011413d8d16 0xc14582990347 0x8a0d8c46b0d06 0x12ec3ed41fd858e) (w 0x79e0f38b11080a 0x87e30d852d12d9 0x199427c840506c9 0xaf449b84d08497))))))) (q (q (q (q (q (q (w 0x56c0af81e7043e 0x2a744c7824b0c2e 0xcfc33687d9036a 0x1a0c001849705de) (w 0x4f40d886810af6 0x63c011413d8d16 0x1594472802282b7 0x12bc011418f8892)) (q (w 0x181445086288363 0x6d415e83450fb6 0x13e43ec83df057e 0x1ddc3d884fb07e2) (w 0x15ec14c86830006 0x79c00181d883cf 0x13bc0ec41e78532 0xa6400181e70f62))) (q (q (w 0x87e413859283cf 0x1a2a12fc5830045 0x8a0f3c1e7056a 0x8bc01141ad835a) (w 0x424140422f8826 0xa1615081d884db 0xb1e2418aed0909 0x14c203ec07d0045)) (q (w 0x2994011431b86fe 0xcee2548022866b 0x8a0c8c1910045 0x40401141cb8396) (w 0x62e0c580228203 0x8a03ac0750045 0x6bc01143478962 0x64e0c98022835f)))) (q (q (q (w 0x34e069824504c1 0x8a0e0c1c10045 0x36408041a98352 0x406426802281b3) (w 0xaa21acc3f913dd 0x8a154c4ef05de 0x87c38643639436 0x71e0e38022843f)) (q (w 0x120c174819d1521 0xc0a1b2c0ed0902 0x2a7c13a830385d2 0x3b41b2894f0532) (w 0xa9c3f5438f8a02 0x16ac404886a854f 0xf0e1af86768727 0x2064263836708fd))) (q (q (w 0x80434c440b8a7e 0xb0c02182bf0956 0x103e06481270242 0x106604480271765) (w 0x109e24a849f0ebd 0x15c2216c5690045 0x73c4de44318992 0x19720e7c2410702)) (q (w 0x24a41ac443985ca 0x22a42a08391102a 0x26ac3418003115e 0x19b42b484310d12) (w 0x43c084867d0c9a 0x1a042cb80e30226 0xd6628682b504ca 0x72218c2410f4d))))) (q (q (q (q (w 0x10c40878109085a 0x68a1acc35902ba 0x2b0a0d1c359056a 0x14221acc0dd07ae) (w 0x1f04011442d898a 0x4f433e44318482 0x10fe2f98022827b 0x9f40d5c1ab0045)) (q (w 0x8a220c10f0482 0x15a400e44438ffa 0x110401182650212 0x44c132444582ba) (w 0x13242a981f488af 0x1104120815d088a 0x44c0f38264888b 0xd640d18445027a))) (q (q (w 0x996141842c827b 0x524040802f012d 0xaac0fa814d028e 0x19341c08569039e) (w 0x57c32782650212 0x56412080090cda 0x2c6c26281d70882 0x6da017c359027a)) (q (w 0x25e120827d0422 0x1fd434e83d51099 0x8c56582ef0d4a 0x75c34f84c50d36) (w 0x1a7444786a48293 0x25c4268577033a 0x52408983cf0bce 0xbc0ae86a90d3e)))) (q (q (q (w 0x110409e8b1b03ae 0x1e72017c3590346 0x1e6a03fc4db00fe 0x18d416780978a36) (w 0x2a3417d8070827b 0x18dc167856507c2 0x4f631b81b1027a 0x720a4c5b70d79)) (q (w 0x24214864904c6 0xffc0a48635059e 0x4f448183c905ce 0xbbc012413d8c6e) (w 0x24e2012c93105b6 0x10142ed8a5702ba 0x24dc0da8a9d004a 0x96004849d0af6))) (q (q (w 0x15841ea8be90045 0x69401286d70293 0x18b419c82c50c4a 0xb3c09e864505c2) (w 0xcc432940258c6e 0xbec14080e315ca 0x18dc1a6817702f2 0xb3c00480250db6)) (q (w 0x192c24885ce829b 0x534324802310b6 0xc943fb81770012 0xb84316813d0c8a) (w 0xb3c01286db0b6e 0x71401140258c6e 0x5360d88636827b 0x25a0bbc02505cd)))))) (q (q (q (q (q (w 0x25e0bb82cf029a 0xbec03883e1066d 0x5dc2b280970db6 0x961678637004a) (w 0x7204bc4b30045 0x1324058414d8192 0x44620981108163 0x17ea041c5b50105)) (q (w 0x12345c641778226 0x2d619280b482f3 0x24a0d1c1671689 0x12f4215409382ce) (w 0x55e0ab85d6836f 0xa320ddc3dd0375 0x15ec54e41c5891e 0x84617a824a839f))) (q (q (w 0x9ba125c4d509f9 0x12743ee4265892e 0xa36223850284df 0x8a114c2290045) (w 0x1294011422b8456 0x8b611680228557 0x8a113c2270045 0x1e4011407b80f6)) (q (w 0x1ce039802280f3 0x8a0d3c1a70045 0x70c0114195832a 0x8e0e480228387) (w 0x1902000c4c90001 0xb440e841c9897e 0x13640c9846483a3 0xb9e0d68484859f)))) (q (q (q (w 0xbd60d8856508c9 0x1ce431b80970ffd 0xbee31b87390b72 0x117c0be84cd0811) (w 0x18dc2b281b105ea 0x192a17ac2d5004a 0x16dc048839507da 0x241453980bf0836)) (q (w 0x50411a870d01e2 0x127401286370c4a 0x18d433283c08123 0x194c3d3831502be) (w 0x8cc26d84510376 0x2adc421806100fa 0x2fc3c9825504a2 0x18941628ac301fe))) (q (q (w 0x74432280910c92 0xf5c00e849d019a 0x12d41938333065a 0x24608b82f50c5a) (w 0x2416983d70751 0x9404884c901ba 0x6c41674009822e 0x1ce41b186368123)) (q (w 0xb4424040098012 0xb5431b85010766 0x25c41c40cd8c6a 0x18dc19d80cc8377) (w 0x3241fa8842819b 0x94070801d074a 0x2432683c9003b 0x2400e864c81c3))))) (q (q (q (q (w 0x73c10181b6803b 0x194c11b83310c6a 0x94412a81e9068a 0xb144218ab7127a) (w 0x193431b81a50c4a 0x53407086450012 0x19340fb80090c9a 0x2d1c16840e18012)) (q (w 0x7465a382d2829b 0x7a600481250c99 0x16dc2d785010461 0x38c20a82a10c6a) (w 0xafc31b829903d2 0x10540e883c683d3 0x38c0a681e90c92 0x19340f48649024a))) (q (q (w 0x24645dd414d8012 0xb0414c845683a3 0x15ec49c893703a2 0x24431681a50c4a) (w 0x38431b802505aa 0x7a44b1863483d3 0x534070806d0482 0x2ea0f4c0090c9a)) (q (w 0x194c1c585b70792 0x24326814d00da 0x24dc0e841f78c6e 0x18d42bd87cb1272) (w 0x18940f4864903ee 0x244316806d034a 0x384004864d029a 0x53631b802505aa)))) (q (q (q (w 0x9d411d82070815 0xa440a641e984e2 0xbea0a6c0090c9a 0x5bc16841f7893a) (w 0xcec0a682d505ce 0x18cc324416f8c6e 0x18dc19d80cd02de 0x24326814d0c8a)) (q (w 0xe4449487aa819b 0x1fb42df83bb0b32 0x111c49582ef01da 0xe440ef864682df) (w 0x248c17787ab038a 0x48c3c380d0838b 0x181c19185d50cb6 0x26140e2832b0a5a))) (q (q (w 0x254c0b786cf0626 0xb14177892312ea 0x111c07081a50c4a 0x19340fb80cd0c96) (w 0xbec0a686450012 0x131c49b81e8819b 0x18b2068c57b0542 0xb540708091019a)) (q (w 0x27d2012c637004a 0x13602682ef07ce 0x532066c15b0279 0x2820a6c07b130e) (w 0x206040822900f2 0x2860648b07081d 0x6b43d2416f82ba 0x8ac11381e0834b)))))))) (q (q (q (q (q (q (w 0x33e20880ce83d3 0x7de27082e108c5 0x155c1ce84950e8d 0x75c1ea87410746) (w 0x159417083ff0e92 0x89e1cb868e8407 0x127c3a0805f0e8d 0x89c1928203092e)) (q (w 0x80e1ff82e10aca 0x66c52c80bf17d5 0x8c60fb84e10326 0xffc1708329064a) (w 0x2e8435242718916 0x112423282cf02fa 0x127c138875d0d0e 0x122c1eb82e1092e))) (q (q (w 0x2b141cd42718aca 0x1fdc00981970a66 0x1f9c38d82e70bd6 0x11940be81950326) (w 0xca419280b50892 0xb842b282270916 0xa461ea827107fe 0xa4421382310edd)) (q (w 0xca4192848b04e2 0x8c61ea83ff05c2 0x9c63348acf10e1 0x64a148c6150071) (w 0x118c52c817d100a 0xc9427081b10336 0xb161ff82e10652 0x5f40c98aad04a9)))) (q (q (q (w 0x9ec38d42d18d12 0x17642ac80e301da 0x1a9c05f82bf0532 0xb442338a591636) (w 0x89c3a483d70d12 0xf541ff82e10aca 0x1efc269803484f7 0x219c110821d123e)) (q (w 0xfdc35387370ece 0x2e5a01ac6a70b2a 0x172c30d861506f6 0xb46035806707d6) (w 0xf541eb80350d11 0x8c419c827b099a 0xf54162876f0ebe 0x6ac563827e806b))) (q (q (w 0x26c41e86688463 0xb9c3fb805500b2 0xaac3b78449064a 0x289c3e8805680ab) (w 0x17ac3fb805d041e 0x1c6c0d682e700aa 0xb3c0fd84e70332 0xc94155819b0696)) (q (w 0x89c22487490dae 0xca405a83ff0aca 0xb841ea83d7006a 0x16fc2378824806b) (w 0x118202ac54101da 0x1662b284490556 0x9f414c85590b41 0x6b414a80e304fe))))) (q (q (q (q (w 0xff41ff8a328137 0x66e1fe8098816b 0x272c1d380d50049 0x11c0258122841f) (w 0x40c07c8024808f 0x3f407b80248097 0x2fc40880dc81ef 0xbda07ec2f7113e)) (q (w 0x20c213dc70d017e 0xa561558449032a 0x7a2162c2e510c9 0x91e5408023048e) (w 0x2882149c2e50525 0x64c13042d3840e 0xb861cb89a285ab 0xb520a6c1ad0299))) (q (q (w 0xb562648551048a 0x8a173c347109d 0x7b613f827d03da 0xec217ac1930bed) (w 0xa9c4bb42fb8542 0x22415e813512fe 0x8a14fc29f046a 0xeda011c1ad0676)) (q (w 0x28a153c3b906c2 0xaac43b40a384d2 0x1cc4b84269835a 0x7b60f681c6864f) (w 0x60a042c2a30109 0x16743ca87a903b6 0x60e2bd8447110e 0x72a0edc36d17ad)))) (q (q (q (w 0x69c02981e10316 0xcec0d4850480a7 0x6a60ed83be834f 0x6c4271822b0a71) (w 0x104c2d3891c8397 0xc4c1ad81c483b7 0xbbc367897512a6 0x14ba0e2c447092e)) (q (w 0x1fec105422b8942 0x76a105c5010e8a 0xf245e185af06e6 0x66a151c413072e) (w 0x66e2b383a713fe 0x92029c0530385 0x4600d80170022 0x227400840178706))) (q (q (w 0x6e1e483490a0e 0x38603a807b01c1 0x1cc0e043298492 0x1fbc19143338356) (w 0xce622a880c866f 0x106c4fd80ff0db1 0x824278808e868f 0xc6c1b782bd09ae)) (q (w 0x5941a3408f8446 0x27bc5498bca8413 0xcf4047806f06b6 0xa7c01380bd131e) (w 0x2cf2047c70d0fce 0xdfc18d837509ae 0x1c420f8010868f 0xe0c35b43498b6e)))))) (q (q (q (q (q (w 0x6c40c986110022 0x81c534434b8b6e 0xa644348bb0869b 0x9445d3860a86b3) (w 0x19c40e0435b96b2 0x5340f6427784ee 0x11240ba81ad020e 0x1740f6414d8556)) (q (w 0xaac43b82c71162 0x11a202ec1ad0892 0x8a044c6190112 0x3e415680e103d2) (w 0x6b43bf8a6304f2 0x1a1a0bac5010676 0x2a8c2e142ad893e 0x143c51043618bd2))) (q (q (w 0x227c078891f0a7a 0x18641b1c4cf0d76 0x13921bac235049e 0x1e643ad895d03d2) (w 0x144419d85010836 0x86c476437f8b6e 0x23ea1c0c5210a3e 0x90c2c44395869e)) (q (w 0x1c4c03286808737 0x16b42c2801080cb 0xe7620985b700e2 0x16dc288822b0021) (w 0x1b40ea422b8a02 0x1cc03c863683ab 0xec626782d08747 0x6400780150049)))) (q (q (q (w 0x242368710801f 0x19dc07e80fb042e 0xf241cb85a70e32 0x15e410f4015801e) (w 0xeb414c85b10a92 0xf241cb80150033 0x2f0c1b9866f01c6 0x15243558592802b)) (q (w 0x1940f385b10742 0x541338855021a 0xba41e4866f072e 0x76c51b8bc306e6) (w 0xc3200ac3c9072e 0xfbc343868107d2 0xb5c1d383f5146e 0x169c14184c910ca))) (q (q (w 0x432032c3c9072e 0x5403240fb887e 0x1a5200acbc305d2 0xd7c0d183f51082) (w 0xdcc33780e30032 0xf241cb81db1786 0xda00cc429002a 0x18dc172866102ce)) (q (w 0x13d414480378216 0xe9c1fa886505ae 0x28dc26483970792 0x684143803680cb) (w 0x1df457285d9033e 0x1d8c3ae87190d4a 0x3ec16b804f00ca 0x64264856710ca))))) (q (q (q (q (w 0xc94174800b06da 0x76c2d38bc301c6 0x28dc1cb866f0792 0x1a52005c00f002a) (w 0x119200ac04f0142 0xaac546818d02e2 0xfcc05c82fe8033 0x15941cb80190b0a)) (q (w 0x57400a40198892 0xfdc1d840158d2a 0x210c55b8239067a 0x1a5406487910246) (w 0x13c38c890d0cee 0x2f0c174866f01c6 0x9ec33f403787de 0x1c5c34380b50032))) (q (q (w 0xdc00583970792 0xa5434e401987de 0x3c35282b304f6 0x2c1e48019108a) (w 0x2bc00e4019806e 0x290c10182950132 0xf242d387170032 0x3c0058397075e)) (q (w 0x86c03081c08033 0x662148018803b 0x3a401bc6cd1759 0x2f0c38b819a80cb) (w 0x13241cb83c90b4e 0x2e0058019001e 0x206a00cc8f51049 0xa8a04cc0e9073e)))) (q (q (q (w 0x16dc00d866f028a 0x6c007822e8037 0xb12005c00b0037 0x36c00440a18aca) (w 0x2e212800a8013 0xe5c1e680dd13fd 0x261c07040af8992 0x2e619d81ad048e)) (q (w 0x166a022c0450621 0x3c05c40db9022 0x8dc19b82c28173 0x16a412682e081f7) (w 0xe5c1e58357139a 0xe24008410b83ae 0xfd4085410d870a 0x10bc07089a88217))) (w 0x27344ee80d5004a 0xf4c1cb86bf06ae 0x42e1fa810b001e 0x91c0730049)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5192928279894546622197356578373684),(1,548888),(2,32040297603305829394718739),(4,84122639941766),(5,17114521721),(6,9445881516149918261408),(7,163),(8,14631420108),(10,819713409922015257),(11,132505782591692),(12,119988322814696794364256260),(13,17114734807),(14,91270471360521),(15,5030641768989042606747434027090053),(16,17593863946245),(17,1085494516071661704),(18,9798992004),(22,1026938370905677910),(23,12281348129),(24,17047003262),(25,1751958533391704108),(26,1031443625437757472),(27,279806487847933663103630385158),(28,11953958589105315053572),(29,972885831676248197),(30,1153054010255188128),(34,468412848717225991),(35,39034340671495),(37,100615582834820),(38,1764745442952505436582666146332690),(39,1491011),(41,70124560519167617329586228),(42,3800475183379724541977),(43,631423172849414610433667858594),(44,129757876101284),(46,1148544913942167735),(47,9408924972111030304974),(49,144128933447737351),(50,34156065411124714734329881),(55,31435871731116694447521808),(56,140203907473598),(57,9731907719),(58,10268778631),(59,16711901399),(60,9731907717),(61,10268778629),(62,10268844169),(63,549505681905721421),(64,936843840987472005),(65,140204444614875),(66,8523669551),(68,17614299348535210354287811697999757316),(70,13892788359),(71,11510585530381583088788239142136487490328390205446),(72,1085493419445878836),(73,140752254001297),(74,38387305946426147770712093),(75,16712081641),(76,14942159967518860746777),(77,1040432127760121943),(78,3020103697),(79,38387305887879353286017086),(80,1031443076353261701),(81,262474421378372920821372215300),(83,1270064574820999191),(84,2150183032291100057638407510360085),(85,127008962437172),(86,148380394030805228115620728096892842852358),(87,118211258556468),(88,103365100068916),(89,8188207181),(90,121509860540440),(91,1085494519158644788),(92,8892371093251708624949),(93,1153061706836607121),(94,279806488807155357634017927172),(102,8560320671284534231176),(103,1117015317564457080),(104,4685977453962363068438),(105,1098968479300739124),(107,10000425012),(108,103364361756724),(109,572017632124248084),(110,10268876852),(111,10000310324),(112,84122438541365),(114,7315234848),(116,30238717452295),(120,3911164655021236592678),(121,1992356458997481521156),(122,3173137247392655155220),(123,10268893316),(125,2292174755704676234238832251658272),(126,972861639735705701),(128,16711983320),(133,136903626825781),(134,14631444625),(136,140202699489366),(138,104465886683271),(143,69822948237338),(145,80274080735364),(148,1031441972680376372),(154,47832917008403),(155,103915392819347),(156,8523751479),(158,1044931881714614408),(160,69822679785501),(164,2040049),(166,1040457422433869977),(167,963840145017462809),(168,468430991934283783),(169,13758570629),(171,72544109497576520995094580),(173,15369347237),(181,1116962534629761049),(182,140204578078772),(183,477417847941996569),(185,1116958681842524182),(186,77077913371508268000813109),(187,100615448461398),(188,508963389520404559),(189,17614360195764928077464281604348329988),(192,508963389520125997),(193,21103644626026188297274718012517597228),(194,1315079681447600132),(195,1315106069726666756),(196,1315106070263537668),(197,11611185204),(199,132506655170733),(200,11074052148),(201,15369281588),(202,15369281669),(203,5172608729973948614067075218030724),(204,9150269673679834505269),(210,140203236188310),(211,132506655146159),(212,5192893616968577866350577162248368),(213,12282290311),(214,15503646887),(215,15503515783),(216,16175145189),(217,1148555359906635966),(218,1040492),(219,33853944789819433645621292),(220,59926940852244),(221,16712081623),(222,8892123361184792559752),(223,69822545502228),(224,96768164659336),(225,127555161342116),(226,2555883225403340968844075859361817),(227,127554490237064),(228,171520924371698959144977180292695021789202),(229,1153054011127627949),(230,1806001728584532012),(231,1040431),(232,314473646348532921974772826128),(234,277318517883936931956115259401),(235,2040039),(236,69825834008638),(237,9408875424267852464334),(238,14610325736477352624144),(239,1012666085185398941849200246788),(240,102266259734690),(243,105015642619928),(244,132503634845858),(246,1044935730005196936),(248,14161658060),(250,1098983324385443892),(251,1085495068914720932),(252,130307430383805),(253,16108069005),(254,125906363514932),(257,1148543812819034198),(260,1148549861811347609),(261,633902378396466153429482995874),(262,1080982668093292560),(263,9003002018649632612486),(264,69825901289551),(265,95043827664779391332100698072559374079113342229004332),(266,999919528296767623),(268,631424986754742959875395158166),(271,9002984000946681864245),(275,134155184300228),(276,11879686289),(277,1148550411634647246),(278,16174686353),(280,9150440845103512715384),(286,75318694191126),(287,14646976032994075500562),(288,12282388532),(289,12550823988),(290,12013690932),(293,1459228408990449713),(299,884787),(300,7584055341),(301,103365100077108),(302,126457864577158),(303,125906699345972),(304,1098976176620339252),(305,69822679588889),(306,38387859384786503334289452),(308,127008962560183),(310,855784546461073555),(311,66527232106504),(312,74958714018894321853972505),(315,57733181580107307937882248),(317,7969502403781802254389),(321,81922609283096),(322,69825834008631),(325,4685977456161453523006),(326,4464575992126815543303),(327,12818030617),(328,15053011593488519725060),(329,1031442522436575284),(330,15504023685),(335,391849455156371503),(338,3959873568),(339,47834259382294),(340,6752080350259759079511),(341,15638257893),(342,1080947481573662744),(343,140200551743650),(344,88859885128368867582066694),(347,972878135564640392),(348,8523472967),(349,4685981958661636407358),(355,77077581330138584218648710),(357,67625804152854),(359,1044961022799544372),(360,153825244228826549612027259864821664989193),(361,33551602663448636805144582),(362,118757189115956),(365,172881555277472244730351835987772319318060),(367,1459221259950268420),(369,4868365150114150132479208490049540),(371,16711983257),(378,125906363555892),(379,972858890956636261),(380,463918594066161671),(381,572015433637969975),(382,8191327264457945718919),(384,9003038053494368141444),(385,9408924972660919164967),(386,34086538371093),(388,8523726907),(391,69822679760918),(395,2068969204282341653205597420691462),(396,69822679785494),(397,62129655578641),(401,15053020595190753755202),(403,792721505079361671),(404,824257148368265269),(405,69825901322327),(406,932334193106534532),(407,1148544363515281623),(408,140203907580049),(409,824255499839086727),(410,130857387729079),(411,279806488733480985624857493553),(412,1000287592114184734565871312945),(413,16175145191),(414,57180846399558),(415,69825968316486),(416,262473514794756239832709087236),(417,136354274590840),(419,34156065582269748992204817),(420,140203907449022),(421,9408924971010780168244),(422,33551602465288054177587206),(424,13221855373),(425,1031445275443667077),(426,10847144912743133528070),(428,633902372972501819284898963511),(429,2555846084784310597051641881788436),(430,67073766473773),(432,119989651124392437494104068),(433,279806489176306432231891968046),(434,71939646596776401702412313),(436,1842030525603495980),(437,69826572378191),(439,62129789796369),(440,9187478466033005797508),(442,18777495628445988257162887806121771012),(443,50581092057133),(447,140203907670178),(448,396184641297983610593089519720),(454,9408771827179080302737),(455,631422266376505425373113540633),(457,633902378359572668580665860128),(458,131957301747901),(461,9003029041897000099892),(462,1148550410560700606),(464,77077212210552893074104390),(465,131951194415241),(466,120960776175764),(470,34088551882774),(478,69825968332808),(481,1080963976328773686),(500,4169432591650628706374),(501,1787965337627672585),(502,9445881521099398504670),(503,17114521753),(504,8187789357),(524,153521189556928375632842383381),(526,14647178713120188342281),(528,12617670708),(529,972858890151043109),(531,136354877808745),(532,1761463),(536,118209782014004),(538,32039153918684608174850087),(539,119988322814683599352291349),(540,1031443072930709637),(545,12752183431),(549,15436906723),(551,4021845122763840700453),(553,113812205387921),(554,468429893160804397),(561,1062977070777794724),(573,572019281996038231),(574,77380144830929270763659426),(575,33854018585804027250196524),(579,1044962114592628775),(589,62129789771856),(595,4686017986907825692697),(598,30239724142614),(603,3557138464),(604,117658012811350),(608,66527634972742),(609,38387896282777701094899756),(610,16712114228),(611,69827176546359),(612,2007092),(613,4095641094161963606038),(616,1819524075560099884),(617,279808000370424893023302664236),(620,16443547700),(622,8523653165),(623,172883549241165336321562663305343079227414),(628,131957301805228),(629,990910679371423796),(633,89160714310927763967721478),(635,1098981675453677620),(639,13503584177088541343790),(643,140752186966176),(644,1098978924459884596),(648,140203907670235),(657,14647106646730057334788),(658,972892981387534388),(659,77380661380303427321823394),(660,1098976177224319028),(663,9445818464106941554893),(667,140200551833772),(680,125358822285364),(682,990910679371259956),(686,9408938480159858057268),(687,84672462872628),(689,120960708714548),(694,103366039642164),(707,391830761713639443),(709,69822679785517),(710,59380608049220),(719,778331),(721,567043036882722275684961534004),(723,1148536666665402503),(729,14499438108649850052614),(734,1751936540138848260),(735,391858252256043033),(736,120960775774260),(737,1787965337157812228),(738,60480052568151),(739,1751958533056086060),(740,1823994134176776196),(744,118211325739161),(745,76775202080543825650565174),(748,15944596504596),(750,3350811),(752,125906027847732),(754,14698094644),(755,100616455241780),(756,3252519),(757,8781695141208057888974),(758,116009483796532),(759,3350823),(760,1769972931565568044),(762,1783483730447679532),(764,1819512527466643500),(772,8214690354359640390107274043138069),(773,38085074311363111413989420),(774,32040260759357278010900486),(775,65894353303272187520335958),(777,3318085),(779,14942340130748496445506),(781,14610298737421724516418),(782,3318109),(783,3318111),(784,8855464059666629689368),(785,59377184907289),(787,69821203193877),(788,32039965719552235623956508),(792,4649047937566741291033),(796,963870381587210260),(797,10000105525),(823,17114521750),(824,105016045478050),(828,5839020087),(834,57180980633668),(858,1117012568181407864),(864,32947139713126520039424028),(866,468430992873742368),(868,468430990793498671),(871,257522661627167861782427672585),(872,5192928265382676990855906528378902),(874,1085494519158989007),(886,15089733919008555704326),(897,9445881521099398504638),(901,1080933736537448515),(902,3691421716),(907,1040450275608510671),(916,62129387118609),(917,450407795049865241),(918,51131451678741),(924,1116972980930379896),(936,633902378027490739008688488652),(950,73752887693693471329730708),(954,56631157776466),(955,8523595838),(956,29140078297108),(957,1148538865957093530),(959,1071984270166614182),(960,391843406298685460),(963,15944596504593),(964,29139004497928),(965,247727118711201797),(966,1761433),(968,29140413816857),(977,963853888912793621),(980,8523726942),(982,140204444647639),(984,8523726910),(986,8523595831),(989,819739254820618292),(990,125908578574484),(991,262470492037476332793191841836),(993,47832446869511),(1001,1148550410627842201),(1002,120411020517526),(1003,7584129116),(1004,1040476),(1005,15053034108739421585474),(1008,108308875313222),(1009,17614360195764021198591594200123359236),(1010,495453140528382039),(1011,3691421732),(1012,62129387118628),(1014,391851654649405462),(1017,8523710556),(1018,572019281996062790),(1019,117661570228358),(1020,1080989267109191734),(1024,1148555905367113890),(1025,8188207149),(1033,139646432714777),(1034,753747),(1037,122406174350330066272141318),(1039,69826572492892),(1040,81915763957782),(1042,30240126844950),(1045,18611342091828325549418534994167611396),(1047,391851654179504153),(1050,1148555359906676919),(1052,16712007895),(1055,1564704),(1057,6174449684),(1058,30240126771225),(1060,7583539217),(1061,1126034062429315219),(1072,8117540288163107889312),(1073,391843406097358868),(1074,1098997070764212372),(1075,3221463065),(1077,9445818464106941358256),(1078,4058752127208035762198),(1082,2097401),(1091,314470321470415540720478142508),(1093,1148550411701747919),(1095,572019281996062758),(1096,57181383041069),(1098,1153040265822601311),(1101,69826370789398),(1103,8188207205),(1108,56631157776406),(1109,896273507364388902),(1110,14899929238),(1111,56630687973398),(1114,508963937195335697),(1116,56631627538470),(1118,495453140528324646),(1122,1148555358832672879),(1126,62129320009796),(1127,8523395679932774629508),(1132,8855464076159304409142),(1133,1144039658134380649),(1134,1026920778719633462),(1139,108309143945317),(1140,9445881516149313994914),(1141,604181235552049050617540902982),(1145,17181909207),(1151,14942159953224739758086),(1155,1153042465383178400),(1156,9408924967162623557777),(1158,107),(1159,8523751525),(1162,753723),(1163,1117010915222388856),(1164,69827176046639),(1167,884795),(1169,56630687506451),(1172,468430992672809039),(1173,495453140528414807),(1179,8188108845),(1180,8523309088),(1181,972861642084851848),(1182,1677885457),(1184,6174384160),(1185,968378385771675814),(1186,88859885128367218314625047),(1195,9003038047446651535492),(1200,9999671349),(1205,69826572509246),(1207,51682885181459),(1210,57181383442509),(1211,30225580739835776339165190),(1212,6979977283),(1215,56628540227631),(1222,88255422209552704338296836),(1223,51133398310982),(1227,140204444647640),(1228,572019281996062768),(1230,62129387118660),(1234,118757524643975),(1235,62129319985231),(1238,47834259185671),(1255,5839020054),(1256,1040453574143393927),(1259,9445881516150320775343),(1260,824249994830913561),(1267,468422194498838549),(1268,972895731106570390),(1271,38085074455495893286748226),(1273,1810559),(1274,30830043577577798159613956),(1275,75323526398020),(1276,9371513495230343659596),(1278,8523276320),(1282,2089209),(1287,69826572509239),(1288,1031443075077414962),(1292,118757524684948),(1294,4160987161),(1296,32040297616812779986280454),(1297,83020040822866),(1298,423386197419933721),(1304,549501283926122566),(1305,981897982155882520),(1310,104465886920857),(1313,131956697145449),(1315,140204444647577),(1317,1801492083522560018),(1321,69826371084375),(1323,2576128491667288936085707345477676),(1326,1819483939358957574),(1332,32038674285319895036256262),(1334,999917878961954963),(1336,69824827506767),(1337,55528894382125),(1339,391847256133115929),(1341,117661570228361),(1343,1071984270166999175),(1345,118478567708927282362368006),(1348,495453140528324659),(1350,125908712800453),(1354,7896134314484615553175),(1356,29139004497942),(1357,972865490711134355),(1359,391851654649405465),(1366,1116958681842524181),(1370,222109872562282),(1371,7248191508),(1373,463918594536169497),(1374,134702926586022),(1376,6752310062972779307028),(1377,118759537975444),(1379,1116993323036344440),(1383,1116971880478351369),(1384,1116976830361927800),(1385,1810540),(1386,1117012568382251128),(1388,84122774044726),(1393,1130507972356915350),(1394,1677901841),(1395,9187577558968099127408),(1396,9150404785519160893462),(1401,9150670547930928742520),(1402,7583506449),(1403,1116971880479072281),(1409,596757225156310956348273868950),(1410,1116981226327908377),(1413,1117024664285020265),(1419,9408884439714383716527),(1420,136347495178265),(1421,136349643374625),(1426,9224371956933029675195),(1428,126459139006569),(1431,1035927977974374454),(1432,1026904286045216792),(1436,1080963974248079414),(1447,508963937866588197),(1449,1819524076030214176),(1452,3959857172),(1456,69825095983126),(1457,2029380554283074863110),(1460,116011228913830),(1465,238708374383042568),(1473,119988322697587809748828164),(1477,1819516378978639904),(1481,418865005472260125),(1487,1035911485299957784),(1490,11990775497364351410180),(1494,279806487847933661454094483462),(1495,4058752127208035393543),(1496,33249297426088228964261943),(1501,33853833920188962826453008),(1502,2576128490155799620174094440710188),(1505,14899929286),(1509,2150165698411241641351949769031684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715289 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6a0a2c8610ba1 0x42c4fe81718852 0x6c3b9810b1636 0x2b5457b401b8216) (w 0x44c3ea8b050876 0x1a24064870d0e36 0x1dbc1fa84150d4e 0x6e1e4810b0036)) (q (w 0x2ba20c6c4cf156d 0x5120cdc0e3020e 0xf1400783d102ca 0xfd420a819b07a2) (w 0x1dca0a2c10b0036 0x42c00d814507de 0x42e01582de8037 0x101a0a2c2950049))) (q (q (w 0x1c340b8419b85da 0x68635386890192 0x20020d1c00f03c1 0x3c19641e1801e) (w 0x8be0078b02842f 0x233a11bc00f0b45 0x3c23e4247801e 0xa1e0078370849b)) (q (w 0x19c2144c00f055d 0x3c29342a3801e 0xace00785d0855f 0x23a202bc00f00ad) (w 0x3c0ba42c5801e 0x9de007827682eb 0x14a0f4c00f03d1 0x3c1054053801e)))) (q (q (q (w 0x3e007837e8417 0x68216fc0d501c1 0x65423241a18f1a 0x942a685570076) (w 0x104417e89e914da 0x68201dc3d1020e 0x1f5c3ab41078796 0x1dc2170c1010fb2)) (q (w 0x1eb2170c2e10fb2 0x6c08382e10ac2 0x4144f4401b8342 0x6ec00d4105842e) (w 0x3ec3c8401b8342 0x164207dc62902ba 0x1a9a083c57b068a 0x1cdc08380fb07ee))) (q (q (w 0x1dbc3b986890ece 0x1d243b9876f06d6 0x3ee3b987d90036 0x1c6a083c4cd00b1) (w 0x66600d87490332 0x1a2458d8aad0241 0x21c3fb82688343 0x19a40b3845302aa)) (q (w 0x6c344876f15ea 0x3ec20d8199056a 0x2fc47383aa82ab 0x20d42858343031a) (w 0xa04571854f0ab6 0x1d5458584cf035a 0x38c15a841b02aa 0x66407d876f0342))))) (q (q (q (q (w 0xd421d41558ebe 0xd0c2c2810d0d6a 0x106c0b384530432 0xad40b980e31636) (w 0xbbc13880fb0332 0x55423584270e92 0xd6344876f0036 0x1d5426786230d4d)) (q (w 0xd63b78689006a 0x15ec3ec86c10b21 0x1a9c58d8b7281f7 0x1de426841558d12) (w 0x3242c382bf0b92 0x1d9c39b86a71636 0x1a240aa806b00ce 0xd0a0b9c01b0e92))) (q (q (w 0x59c19882b5071a 0x1e04090871b01c6 0x1d243538b1b0192 0x1a240aa8acf0036) (w 0xd601a81730ee6 0x24220aac1ad045d 0x1a42e4417387ea 0x9f419481ec80d3)) (q (w 0x220c6c33b035a 0x21e043800981aa 0x4ca06ac13b0345 0x225209dc9a50012) (w 0x57c33487b5021a 0x1a9c0b2850713fa 0x1dcc2dd803507ae 0x258409541998e36)))) (q (q (q (w 0xd4c56881650e36 0x7a0d0c03507ae 0xfc1d481fb0aae 0x2b4414a82e5032a) (w 0x126a00fc5650256 0x25840968147118a 0x4342c2839907e6 0x106c0b2843b06f2)) (q (w 0x21243348ad307ae 0xd43b78755099e 0xfe0cc871b0d4e 0x6845688a9b01c1) (w 0xd41eb816506a6 0x4b403d8ad08257 0xd0c0468009003e 0x5941eb803f0256))) (q (q (w 0x21c0964009806a 0xf5c116807d037a 0x141c579401f82ca 0xf5c2db87d3007a) (w 0xd0c21d403f82ca 0x6f400f814b0116 0x19a41c5822d00fa 0xfc3b989fd02be)) (q (w 0xf5c004871b02ca 0xada004c6a7006a 0x59400fcac305be 0xd4004803f87ae) (w 0xd617482688013 0x21e07f81a50411 0x2a62045c15f13f9 0xf6409d408d81da)))))) (q (q (q (q (q (w 0x19ac0b1812b80fa 0x14f42c8413b8d16 0x2ee08680ba828f 0x19f20a5c5b50106) (w 0x2ec44b541638972 0x6c31c419989de 0x206c5a941a18192 0x2a6407580e702ba)) (q (w 0x6940a5871c834b 0x2bd438a865907aa 0x13c0ae80c90f02 0x1c620a5c1a10012) (w 0x6c0a58747011a 0x269c0ff8bbc811b 0x26640c083f707f2 0x207c223888f12d6))) (q (q (w 0x6061ea80088297 0x1c7c0a581010e7d 0x240eb87410e86 0x21d4004414b8036) (w 0x6040a5874b0b6a 0x1d820a5c0090036 0x4044cb874d121e 0x6060eb83d50ac2)) (q (w 0x68622386cf0f11 0x4044cb873b0eae 0xaa413383d50ac2 0x52c0048181092a) (w 0x1d4c24581a08297 0xf542b081010aea 0x75c3ae873304ce 0x6c046814b0e8e)))) (q (q (q (w 0x22c3b0408d8012 0x15840958a470cc6 0x75c340871302ca 0x174c17386768257) (w 0x4ac1778597141e 0x212405d864e8257 0x20e34585b50106 0x20c52388490275)) (q (w 0x241ea85610256 0x20e00d808d02c6 0x240eb803f0d01 0x5a403e82b68177) (w 0x1fd401f867e8257 0x4ac18d866a8277 0x4ec3458757099e 0xf542b08101132e))) (q (q (w 0x2405d849505de 0x234041801b02c6 0x2b9c045820c8107 0x1a1c00483db0ac2) (w 0x1c62045c08d0106 0x1a1c04580bb807e 0x1aa2041c08d0106 0x4044cb869d0fea)) (q (w 0x15841ea81d70d3e 0x1a7c00d869b05de 0x20c352800903ae 0x20e08780248037) (w 0x6a045c37b0625 0x48a004c0090292 0x81c23b401b80f2 0xde43f0846280f3))))) (q (q (q (q (w 0xbbc0e5815b09c6 0x41e08381b4811b 0x13c2fa8a210031 0xa6c3b580e904ce) (w 0xafc0f282010542 0x663c582c30fce 0xc5a091c30504a1 0x8d438680ed01d2)) (q (w 0xdf41c889ee8257 0xc4c2df83bb06f6 0x4744128205009a 0x1c340768a770186) (w 0x22a2026c009093e 0x1a5a09dc2ef0da2 0x32407a414b93b2 0x56e214869481eb))) (q (q (w 0x14740da416981ea 0xb0c0b4873b12f2 0x66004849f0032 0x1aa43ec83f5120d) (w 0x242b5815d0b76 0x6600c81590792 0xda415c87db0f51 0x1f64309824b0a2e)) (q (w 0x16441618939039e 0x5a62bd8803156a 0x60600c874b0e3e 0xf742cf80930c1d) (w 0x197c30e83fb07ea 0x2ad405985bb0fb2 0x15ec0c0815d02c2 0x242b580190e96)))) (q (q (q (w 0x16040cd4019921a 0x13bc15084c70576 0x11cc21a84748127 0x5842a1825082c3) (w 0x187c24f80db0126 0x13bc00483090bf2 0xbcc3fa80388127 0x32c061811d0b92)) (q (w 0x127c2fc86130126 0x24e27780090612 0x24a06dc2d10625 0x5a42bd8803010a) (w 0x24e004849f0e16 0x24c39d80f50d51 0x6600c80931026 0x6425e81b50ed5))) (q (q (w 0x2c422869a8033 0xa540bb40938012 0x133c119873f04fa 0x1c3c0d68ab704a2) (w 0x64004800b0126 0x64004800b0f46 0x2400c800b0e82 0x87428b81608127)) (q (w 0x135c2a1835b057a 0x1c3455b80f584a2 0x2c3a18597093e 0x24c00c800916b2) (w 0x24c00587a28127 0xc5200cc0190012 0xc8452983eb0a2a 0x18742fa810b07f6))))))) (q (q (q (q (q (q (w 0x127c55a81cf0c26 0x133c26b8009121a 0x1643ab409389aa 0x5f439580930ec2) (w 0x95426684cf0472 0x2d6455b884304a2 0x11ec4fc87748127 0x263c2a18545134e)) (q (w 0x2adc421825109aa 0x24e00c809305de 0xc42085c11b0521 0x4761a0861b0a46) (w 0x2ad405986090fb1 0x15ec004849f13ce 0x4aa059c0c90d42 0xbac045404d809a))) (q (q (w 0x22e24f826f0c52 0xfec04583eb0c55 0x227c16c85950afa 0x2424f899d099e) (w 0x32405986a88117 0xe2049c0190126 0x16438840b3974a 0x1cac34f412b8e26)) (q (w 0x164395869c82c3 0x227c2c884cd02c2 0x94412a853f02fa 0x15c11480cc82c3) (w 0x29ec00981970732 0x9a41638b170a16 0x159414a82ab066a 0x62009c1ad0892)))) (q (q (q (w 0x2bd4328405782c2 0x24340268694819b 0x22c34e404d8b2e 0x24341d7869f0026) (w 0x30c4f380cd009a 0x24c24f80570192 0x18a2026c0090032 0x13544c78543134e)) (q (w 0x130455b884304a2 0x18a202bc00905de 0x167c40a84f11462 0x22a4457886d0596) (w 0x2417784c1093e 0x2ce08d80b28127 0x32455b84cf0e55 0x1bb4065810a8187))) (q (q (w 0x24c075808b00ae 0x248c24f80c30d2e 0x6400482ef0982 0x5bc3524019809a) (w 0x15e2148718809b 0x643b187330099 0x1efc36487b08033 0xcac19f81bf110e)) (q (w 0x2d6417784970422 0xddc0c1404d8012 0x18a408e8545122a 0x32c064841d03be) (w 0xcfc026861b0646 0xbbc24b82110656 0x87a045c0091246 0x15ec1e483970aca))))) (q (q (q (q (w 0x24005868b0127 0x33621486768187 0x19f4005868b050a 0x42e00480190006) (w 0x19fc26a803505b5 0x73c14e88030cee 0x15ec142890f036a 0x1a0c156800303b2)) (q (w 0x42c00486870d02 0x247c17140358032 0x16423284cd069e 0x19fc22482ab0aca) (w 0xa7c0be802706c6 0x1a1c001870d0fce 0x19fa08dc6810d06 0x1334267817d00b2))) (q (q (w 0x193a08ecab704aa 0xcd400984ed06de 0xdec19b40138d0e 0x6ca0b0c51f0a42) (w 0x15e42be816109da 0x227c17b82d9123e 0x4c33f8621099e 0x19dc0f3811d017e)) (q (w 0xebc01a868b0236 0xab400186810216 0x6434186870012 0x133c061867e8027) (w 0x19f4005868b036a 0x33400c86870012 0x19da01ac0190cfa 0xbbc15681990552)))) (q (q (q (w 0x2400c80130d0e 0x54404740c3806a 0xab43418003046a 0x24009868705de) (w 0x23e00c80c3006a 0x2d6412884d31511 0xa402180f28217 0x13c4342831310da)) (q (w 0xbbc00189ef06f6 0x1f9428a88ea8053 0x159408580bf0052 0x164c33f83f5131e) (w 0x200c2c88a31113e 0x19dc0f3841b0742 0xab43418003011e 0x24009868705de))) (q (q (w 0x64061868b006a 0x6611681c28027 0xa63b0800b0e81 0x1c7201ac16f0d51) (w 0x1a7a047c70f0016 0x243400a40c382de 0xc4200ac04f050a 0xfac24e860d008e)) (q (w 0x17d40db823908a2 0x73c0df825104aa 0x1f642bd8591068a 0x5dc0aa40478012) (w 0x3ce19d818f052a 0xfec18f859f0985 0x1cfc49b83690c5e 0x7640b7829d01e6)))))) (q (q (q (q (q (w 0xd14214871f0e82 0x24342c887d9039e 0x15ec0098513002a 0x2d8453880fa802b) (w 0x12dc1ae81190a8a 0xa74023860909a2 0xd1448681d902de 0x3ce2bd85910fb2)) (q (w 0x13c39381ad0295 0x4c00a851301e6 0x3ce00586a8802b 0xd63b5873b0069) (w 0x19aa061c7270185 0x66572819d0032 0x30c00780150069 0x5a00ac90d0026))) (q (q (w 0x48c1874017870e 0xac201ac2350542 0x6dc16480070bd2 0x2d640df80470bea) (w 0xd1404284970e1a 0x11e00487d9036a 0x32401a815b0d35 0x144c00a890d008e)) (q (w 0x2c3b540358026 0x3cc34d40478e86 0xd4023816f0187 0x2c39d40c98012) (w 0x2401a80c90e3e 0xbbc260808a806b 0x19c01c408b8012 0x177c2f185bd0c26)))) (q (q (q (w 0x22bc024834c8073 0x150c2a2892b08ee 0x130424b818704a6 0x952024c00905de) (w 0x125c03583110056 0x2ada033c00905de 0x19c01c80490372 0xbbc5ac870d038a)) (q (w 0x144c0048923092e 0x24a40e440398116 0x22a443686c90722 0x3b453b80550b7e) (w 0x2449182ef092e 0xd9c03c81c88093 0x22bc43685410722 0x248c17784971152))) (q (q (w 0x16cc54140558012 0x12402a80eb0166 0x144c04580390196 0xe6004849705de) (w 0x29a432381bf09fd 0x25145ac82070bde 0x273c4f3892b08ee 0xc7400382cd0cf2)) (q (w 0xd417784c10072 0x5424b80130a26 0x8cc4a140078012 0x19dc0d681e704a2) (w 0x19f400386810e1a 0x2945254015800e 0x93c276844f0f52 0x6dc4a182330efe))))) (q (q (q (q (w 0x19dc1a281cd035a 0x73c3ec8299053a 0x15ec0ec82850b22 0xcec34180030a26) (w 0x1a2c00a80130d02 0x24003867d0016 0xcec0898154802b 0x540f1858b0cee)) (q (w 0x2c34586810026 0x5600480070cfa 0x6dc52b849d0425 0x4240a240358af6) (w 0x13740aa867f021e 0xa741a2803503c6 0x1f640da81cf0cee 0xc289828503b2))) (q (q (w 0x4c340833b0d06 0x560048015000e 0x1a2c340800f0025 0x6a200ac007002a) (w 0xe600881f90822 0x50438684190fcd 0x1a2c06682a10632 0x1c004867d0016)) (q (w 0x24ac1b387748093 0xcf429d853d1796 0x3bc1bb835d02fe 0x8d40a8870d0fce) (w 0x156004849705de 0x2d8c2e1815f03b9 0x28c09a82bf057a 0x1c343f380270fc6)))) (q (q (q (w 0xc11a815112fe 0x3ea033c009092e 0x13430b84d10e5a 0x84419f832b0fb2) (w 0x1ae004849705de 0x1f9400884ed0a5d 0x2341578401081a 0x16aa03cc5b70362)) (q (w 0x22e4276819d15c6 0x38c03c867f0b8a 0x1a2c2db80710276 0x19c33b81e700d6) (w 0x1a0c00180130a26 0x5424b8049000e 0x189c07d408b8012 0x136108832b009a))) (q (q (w 0x8d402a82cb06b9 0x14f449b405585de 0x100403c87750cfe 0x19dc0f382af00e2) (w 0x13434585b700aa 0x12404581e3096e 0x4c0048015092e 0x1e00386830006)) (q (w 0x73c14e83450069 0x4e14581b50fb2 0x560908043024d 0xd63ab800b0e7d) (w 0x10e3a3800b0ee1 0x49c00a80e700d1 0x2d6407a40158242 0x24249890d156e)))))))) (q (q (q (q (q (q (q (w 0x1a7c00786a48093 0x92413640698d52 0xbda03cc1ad03ce 0xb2045c4cf0c76) (w 0x1c0048a430172 0x632052c0091652 0x5341b98747152a 0x2ce003833504d2)) (q (w 0x2cc3a0803b0565 0xee003848b014a 0xea052c49f0011 0x1a01dc009093e) (w 0x2401680b98f1a 0x45c00182848193 0x5f408340cb800e 0xfb2066c235049e))) (q (q (w 0x4441c180e78416 0x1d2c02f85b70406 0x1d1c387848b019a 0x33605c803b0192) (w 0xa43a080930e25 0xec00480c9019a 0x63201dc009093e 0x1d1c3a0800701fe)) (q (w 0x54c2a583008127 0x222c1eb80110bd6 0xa143a585110a02 0x24c387870d017e) (w 0xcec00381170006 0x24e05c87470e82 0x1cfc00383d70115 0xee05c80930076)))) (q (q (q (w 0x24e1c1841701cd 0xa143a5805f0b6e 0x1d1c15580b30e1e 0x1c08b80030e82) (w 0x28f202fc0b90076 0x7643878299035a 0x1c08b8003050a 0x1404440b38e82)) (q (w 0x9c02c84e903c6 0x2fc3de87e702fa 0x113408b80030e1a 0x1c3c11a800707ae) (w 0x1d04059874b00ba 0x17c289803b0e86 0x40c107403b8172 0x6b40c68b69157a))) (q (q (w 0x1374009405d800e 0xa641fa805d0e22 0x45c00181d90fb2 0xec003890d07ae) (w 0x32c00380bb0012 0x6d401f87f880bb 0x17e0658513000e 0x172044c03f000d)) (q (w 0x3840e3405d80be 0x5d40c6803101f2 0x17e19d8007035a 0xf410581590725) (w 0x14044458011070e 0x17c38e85110b6e 0x17e00383d70676 0x17c3b880870e31))))) (q (q (q (q (w 0x3c46d405f800e 0xbc402240878012 0x14013842313ea 0xa7c07887e7017e) (w 0x1d5c022ca730e1a 0xf5c08b8003001e 0x17c043890d046a 0x21e01d800700ba)) (q (w 0x1d4c02280091486 0x17c11a80870ec6 0x1741eb81170006 0x22a02fc0070076) (w 0x144c004871111b2 0x141ba8976810f 0xde41868b4f05e2 0xfd41d2843b05ae))) (q (q (w 0x2fc013841b017a 0x1c3414f87e70eae 0xf5c08b800304f6 0xec0b2890d046a) (w 0x22404380a5000e 0x1c02e83d700be 0x59407b812c800b 0x16dc049822a80bb)) (q (w 0x4b416f813080bf 0x5940034087800e 0x22c07b80868117 0x14003829507ae) (w 0x1c01f8712800b 0x8d40224087800a 0xc3a68b29010e 0x1c1eb8759022e)))) (q (q (q (w 0xee004803b000a 0x284405f82e500b9 0x22438982350e1a 0x1c00283d70076) (w 0x9ea01dc46b000b 0x1cb405440458932 0x1f8c02280bd0146 0x125c02a815100ce)) (q (w 0x25fc00381170006 0x1f9c3868027046a 0x1c1eb80050012 0x28640034045921a) (w 0x7945c982c280ab 0xeb414d817b06ee 0x1a6c062805501c6 0x258438687e7004e))) (q (q (w 0x1c08b800307ae 0x1140148743046a 0x1a013c0090076 0x27dc0e0401f803e) (w 0x93c05f817d0846 0x65421c403b84a2 0xf40068010808b 0x16dc1eb81650a0e)) (q (w 0x1c38e8719001b 0x9fc2a28a22807b 0xafc10d82990076 0xf400f81590586) (w 0xf5c07e88b9033a 0x2b6200fc2ef000e 0x12405f812d008a 0x1c1eb800d0e32)))))) (q (q (q (q (q (w 0x1c38881650e3a 0x125c003803f003e 0x260138009000a 0x9c006c03f0e1d) (w 0x18a2004c009000e 0xd1420284031726 0x1f643bb82bf097a 0x1c08b8003036a)) (q (w 0x134072401f8542 0x7c38a81b500d6 0x1c08b8003000a 0x16003803f0012) (w 0x1ddc1a283df013d 0x45c00181b50fb2 0x341508743000e 0x2e400380050012))) (q (q (w 0x1e2db8750800b 0xf3406e82d50209 0x260028293072e 0x2a340d180050735) (w 0x2dc36a81a70122 0x3600284d90892 0x7f42f080d70049 0x7e00282410862)) (q (w 0x852013c0df0141 0x34c008802507ca 0x241e685630526 0x14094867c8013) (w 0x64c26c80088023 0x2543364009800a 0x7dc00486830d02 0x440c9800d0362)))) (q (q (q (w 0x2bc004403b800a 0x4e43434009800a 0x99c02782a10076 0x4ba01dc0110012) (w 0x9403a81c100b6 0x90c14b82e503de 0x17b413080d30a4a 0x136406e83d704b6)) (q (w 0x1a0201ec0050326 0x1ec41f88265020e 0x1415081930af6 0xee01d803d0d12) (w 0xaac02c839508c9 0xfe002819309b2 0x7c40f08b250345 0x106c4eb80b51466))) (q (q (w 0x2e7c0468289058a 0x16dc0fb805f0d02 0x2c33e81930362 0xd1c15e4045800a) (w 0x14540a340498446 0xfdc4f787e5076a 0xdf41bd866d07d2 0x13c177804900de)) (q (w 0x2c33e868304ce 0x12615686870d16 0x193c0d780730279 0x2c418d81f302ae) (w 0xb3c266834f09d2 0x11241558059007e 0x1a1c15680490d02 0x143458193008a))))) (q (q (q (q (w 0xee01e86890076 0x186c2fa857d1005 0x91406b8260808b 0x38c456869a809b) (w 0x1ed41f8840109be 0x13c2bd82a1121a 0x13c486828b04ce 0x15606182a104ce)) (q (w 0xd440b383270049 0x89c33585c10aaa 0x141cb800b0792 0x1d2c198865e80b7) (w 0x2744a083f500b6 0x10dc49e405b83c6 0x17d42fe82250f0e 0xa8414d805b0066))) (q (q (w 0x243450e821b0402 0x136402a815d10ce 0xce0028267009e 0x10c02ac2630d49) (w 0x9a019c03b0066 0xbc41694027800a 0xfc413a84bf0476 0xa84263830f0fda)) (q (w 0x16e076857b094e 0xd5202ec4970c61 0x75427980e504ae 0x30409284ad01d2) (w 0x1a4431815d10ce 0x1740768267009e 0xce01d803300b6 0x11c061815d00c9)))) (q (q (q (w 0x19e133804f0272 0x13b405883a30701 0xd9401f84cd03f6 0x59c22482ab00b2) (w 0x2b9424f86510d3e 0x16c0c9805d01da 0x19e00280670a26 0x19c0ae890d00c9)) (q (w 0x14a032c267009e 0x13a40ab81d303e6 0xfc167834f0162 0x64c22482ab00b2) (w 0xca029c0050a26 0x1a9c019c03b00ca 0xcc0b5803a80cb 0x97412680b080cf))) (q (q (w 0xe742d38bc30e72 0x33c03387730b6e 0x1dbc0d881f7001a 0xf2401383970326) (w 0x19e00280330e92 0x29fc2408343046d 0x1d7c22482ab0e2e 0x15ec26384ed09de)) (q (w 0x1ae00283c9072e 0x1ac3b989170cdd 0xcc3a483c9004e 0x14026402780ce) (w 0xa841a48772809b 0x2c6c15f40678532 0x6c40fb806700d7 0xec0198193022e))))))) (q (q (q (q (q (q (w 0x50c0f54067800a 0x624110825909ae 0x31c47f85e30bf2 0x20bc0cf806510c6) (w 0x11343af82f905de 0x1dbc3b38267009e 0x9c0198067054a 0x4f2032c0050076)) (q (w 0x7cc0ab81af047a 0xb3c1a784e90162 0x11241558059007e 0xec076819300ca) (w 0x2c6c0028067004e 0x9e01d8033022e 0x1354019c3f90fe5 0x7c00486768077))) (q (q (w 0x9fc0d582828013 0x1433b81fd03ce 0xd9c0568590807f 0x21b41658541102a) (w 0x22a417788af0082 0x38c3408b9f0506 0x19dc01f80ab03fa 0x240088003007a)) (q (w 0x27cc2754009800a 0x460028677011e 0x6da004c0270011 0x1f640da83f901ca) (w 0x2140ae803d9272 0x113438c800d0e26 0x36047870f0d2a 0xfd420a81670879)))) (q (q (q (w 0x45c1e185bb0fb2 0xf2400685130b2e 0x9c04780090e1e 0x57448c803c801b) (w 0x144c2bd869510ce 0x297445e403f889a 0x13bc30b86c9175e 0x1c4c19582ef12d6)) (q (w 0x1c641b5803b00a6 0x1a5438a804f007e 0xff406a877a807f 0xb141a589d703e2) (w 0x287410d82990836 0x64c0fb869510ce 0x6c402f8713011a 0x1401f871d0b6e))) (q (q (w 0xfdc28e80da8083 0x15fc48a891f1462 0x13c17789230c16 0x8741108a1d0e2a) (w 0x247c305405390ce 0x874029812b099a 0x1c544338a1d0442 0xfc02087190d2a)) (q (w 0xfe0028193089a 0x17c26681b50e39 0x125c59c8b2f0256 0x64c006803f0916) (w 0x140048027089a 0x71c1518114801b 0x1a6a01fc1ab0386 0x13401281ab1582))))) (q (q (q (q (w 0x9042f084d90326 0x1400f81fd017e 0x43c147827e8083 0x9e202cc6a500a7) (w 0x22d432883330546 0x6ac120869f05de 0x74093405f800a 0x76002802f10ce)) (q (w 0x10402c805300bd 0xfc0d880ab0356 0x178426c804d004a 0x140c9825f0482) (w 0x1784012803f0916 0x13640c9825f009a 0x2400680050482 0x1c6c17a86888013))) (q (q (w 0x360028009004e 0x9c411882a30665 0xfc24581b10ede 0x17843a4873905de) (w 0x64c00f825f009a 0x2ac3af824109b2 0x3400480270e36 0xf540808009800a)) (q (w 0x1413040098012 0x7e002825a801b 0x37a013c00501ad 0x140c2403f800a) (w 0x14e00284c48083 0x90202cc0050991 0x14121405f800a 0x19e00287ba80cb)))) (q (q (q (w 0x1422037c00509ed 0x142944073800a 0x21e00281f480eb 0x8fa044c00502d9) (w 0x142a8408b800a 0x2460028554811b 0x15b2049c0050abd 0x14210409f800a)) (q (w 0x28e002898c8143 0x179a052c0050505 0x142f240a9800a 0x600280008157) (w 0x1572056c00501b9 0x140c840af800a 0xbe002802e8163 0x362059c0050315))) (q (q (w 0xef43df4005800a 0xc3a036c06d013a 0x8ec08f85dd014e 0x11da04ec7bf0646) (w 0x92053c2c9059a 0x32013c027007e 0x2d602c803f0162 0x9401f80b1003d)) (q (w 0x6ac01340a18142 0x255a058c07304fa 0x132c06840b78ab6 0x3b4150889b0fda) (w 0x17c02c80b08173 0x1cfc3c6867e8163 0x98c34e40bb8012 0x1cfa05dc0bb0012)))))) (q (q (q (q (q (w 0x2ec00487110852 0x4cc03d80f68177 0x2b41eb8165025a 0x2f6004867f00f7) (w 0x81c238823b08fd 0xfc413a830f080a 0x3b43da8a9f098e 0x2ec05e857b0542)) (q (w 0x1c44017803c8177 0x1a740e780090176 0x1e34336403d8012 0x1ec425f80950d36) (w 0xa2a05dc2a10006 0xa2a062c78d0e86 0xa8405d80030d06 0xa8400180bb018a))) (q (q (w 0xe5c1e480108177 0x2b456140118e1e 0x44214867d07ae 0x6ec34440118176) (w 0x440b1878d0d0e 0xf1413588aa8023 0x137c1f180e30a8e 0x254042807f013a)) (q (w 0x1ddc1b38401088e 0x99c02787b1097e 0xf4150857b07e2 0x22b204ac0110792) (w 0x100404a80d101c6 0x256150803d0eee 0x1b204ec03d093a 0x24e40e883f907ee)))) (q (q (q (w 0x57443387d9039e 0x15ec49b804f02b6 0x2744868429007a 0x44c054406d8022) (w 0x1b446e8b29035a 0x262036c009013a 0x4204cc267009e 0x8a04ec06d029e)) (q (w 0x49416080610436 0xa6413e80e3005e 0x8e02f81ad04f2 0x60c34d83f70fb1) (w 0x1c7c011874100fe 0x24dc01789390e86 0xf4008802d0af6 0x24036809d0e1e))) (q (q (w 0x1d1c04a8056805b 0xb6004802d1486 0x9c04883fd0ed9 0x10544e882470e2e) (w 0x241e4839700b2 0xb408b806a80c3 0x1ae0dd82a10022 0xb403581bb02e1)) (q (w 0xb40a4874880d7 0x98c02b402d80d6 0xb435287470022 0x295c09f811e8023) (w 0xfe415087b5057e 0x1e4340402d839e 0x24e422180250306 0x17c01781e7016a))))) (q (q (q (q (w 0xfe41fb802d0cee 0x15ec49b866d0fb2 0xf4001807b0d06 0x2459840038022) (w 0x1a22001c00300f6 0xe001802d80f6 0x15e01e80b90021 0x5447f80eb00c5)) (q (w 0x219c14e84d103a2 0x13c34a8a1d02ba 0xf4008857b126e 0x2372031c0570e2a) (w 0x892035c00900ae 0x17e42ff88ff002a 0xb0c14e84550be2 0x5601e8011057e))) (q (q (w 0xbc362828d088e 0x151a036c03d091e 0x17d41c8896f0116 0x1a8434b87bf14ae) (w 0x5453480a680f3 0x8441468079121a 0x15c223807f010a 0x4449c857b126e)) (q (w 0x1c9c0094015807a 0xbc01180150eb2 0x442bd893700c6 0x8c5944013807a) (w 0x4e004801300d6 0xa00ac4db0065 0x2aec00840138026 0x121c3d840238542)))) (q (q (q (w 0x1d7c19d87ed04ea 0x4c07682a10046 0x24a001c0110006 0x9c0128075026e) (w 0x8e05a80590142 0x2b1c011883f0885 0x8e02f802f016a 0x52400980030e36)) (q (w 0x73c52b809a8007 0x1a9403680150eba 0x1c640178939126e 0x1ccc03d868700ae) (w 0x1dbc2bd803d0ec6 0x1a1a008c0030022 0x4e001807b00aa 0x2d4058808d0105))) (q (q (w 0x1c6400ac05f07aa 0x2400880030026 0x1ec425f82fa8007 0x13c00182a1141e) (w 0xc48787108023 0x10a4008c0110012 0xce48780028027 0x4e00480130e7e)) (q (w 0xac2e385df0081 0xcc02d80bc807b 0x1fe40da40338026 0x2400185130066) (w 0x1f641fb83368067 0x24e41b588670076 0x1c8c3a780bd0d3a 0xcc01780130006))))))))) (q (q (q (q (q (q (w 0x8c001890f0012 0x2400880150022 0x2402e80348007 0x1d5438880bd0006) (w 0x2c34540118012 0x2da009c0030cfa 0x16004809f000a 0x1d22009c07b0025)) (q (w 0x4e00986890f1a 0x219c04c83391439 0x23c02380c302ba 0x4c0088447091e) (w 0xe400040138006 0xc942db81e91116 0x9c2098bc306e6 0x241e483970b4e))) (q (q (w 0x4466876e8003 0xcbc013886505ae 0xf2405781db0b4e 0x11ac2258059072e) (w 0x4c3b987490022 0x2452000c0090006 0x57c5dd864f02e6 0xafc15e81e302b2)) (q (w 0x16dc2d783590512 0x124336841b0a26 0x67c276807b0d16 0xbbc45c892b0982) (w 0x442478001088e 0x1ec33b40138006 0xc02e40138026 0x15fc44f81c48047)))) (q (q (q (w 0x287436284550c16 0x1c5434a815d10ce 0x13c24780130046 0xc0008011088e) (w 0xd0a011c02d0027 0xc3b9833100e2 0x218c0158b82805b 0x1fa42c68975008a)) (q (w 0xb43b784cf02f2 0xa9455d82990d4e 0x67c17c8767088e 0x19a424882ef105e) (w 0x8c38d80ed15ca 0x4c02780110002 0x600980231632 0x4601280891095))) (q (q (w 0x1a2c13c81ab014a 0x17c05a805903ce 0x12c03940138006 0x16405a8013015a) (w 0x4235844b00be 0x9c00840138012 0x1aa40d5801c8023 0xc400680bf004e)) (q (w 0x76001805900be 0x21a008c0590021 0x9f413c80e31042 0x2d400e80110356) (w 0x17c235844b00b2 0x240098001005e 0x2cc13b806e8003 0x9f413c80510a6e))))) (q (q (q (q (w 0x16405a80110356 0x1843b0401180be 0x4e001874b0002 0x76001807b0d15) (w 0x3044488bad1055 0x219c07482a50042 0x1aa4076815d10c6 0x1d5c009801d11b6)) (q (w 0xc027871d0ed6 0x1ec33e40138012 0xed2011c0130016 0xd8430d82eb06ce) (w 0x14f42be89ad02c2 0x227c16c82dd123e 0x3c3438621099e 0x1a0433f86831662))) (q (q (w 0x8c027800100f6 0x1c0a011c0090026 0x16dc19d8017049a 0x2ac00282f70e32) (w 0x2374033808907ae 0x8c38887130cee 0x2400980590002 0x9601e858c8047)) (q (w 0x133c448821d0fd2 0x9e0ae8867054a 0x10a015c0030185 0x57404c8b8b001e) (w 0x1c3c02380290056 0x8c009800b0002 0xc0c1dd400b8006 0xcec1c78401144a)))) (q (q (q (w 0xa9c314402981da 0x165416c853d0afa 0x1a4267858d113e 0xa4521869d0d42) (w 0x4c02780010d3e 0xc011800b01da 0xa43a9402b8012 0x28c3a7874d006e)) (q (w 0x15142df830b060e 0x27d42f182730a86 0x8406087c311fe 0x5742ec8125095a) (w 0x13c00080ed0056 0x2401180130016 0x1a010c6950017 0x16dc288801710d6))) (q (q (w 0x1e004833b0a02 0x1fe43f4891f0049 0x224410080070e32 0x57443382bf0436) (w 0x1c4438988dd0042 0x4c011800b0e2a 0x12003c0090002 0x16dc00b85ab049a)) (q (w 0x2b402c833b0a02 0x24ea002c0ab07ae 0x1ca4334400b80fa 0x143b78b0b0016) (w 0x1a2405683d70112 0x43af87730eaa 0x160018009000e 0x1dcc000800f0ebd)))))) (q (q (q (w 0x1a9a005c003000e 0x2c2c0028767004e 0x1d54005876f0e36 0x1d82002c009000e) (w 0x24001844b0022 0xa6401782be800f 0x1c02f81ad04f2 0x2814000c0050002)) (q (w 0x644174005803a 0x20e43a580ed05de 0x40eb8761012e 0xc01880050e3a) (w 0x10cc0408296800f 0x7c4ab83a700ca 0x41ea8053001a 0x1054143400b8012))) (q (q (w 0x19ac086800b007e 0x23cc03b86a91092 0x2e0018001072e 0x70410d88670d51) (w 0x20bc335819d0036 0x1d2c07682ef15ca 0x13400387710016 0x75c38e87610062)) (w 0xc002800100a6 0x2001c001140a 0x48003002a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h30 h32 h36 h44 h58 h59 h62 h64 h78 h79 h92 h96 h100 h106 h112 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715289 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1131 21),Z2382,Z3547⟩,⟨Z285,(R Z1393 u123 123),(R Z2641 u123 123),Z3933⟩,⟨(R u79 Z545 79),(R Z1813 u100 100),Z2837,Z4044⟩,⟨Z901,(R Z2035 u48 48),(R u57 Z3117 57),Z901⟩⟩,⟨⟨(R u1 Z37 1),(R u32 Z1197 32),Z2425,Z3670⟩,⟨Z405,(R u32 Z1560 32),Z2674,(R Z3955 u78 78)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1882 37),(R (R Z2881 u64 64) u184 184),Z4084⟩,⟨Z956,(R u106 Z2152 106),(R (R (R Z3236 u59 59) u64 64) u191 191),Z956⟩⟩,⟨⟨Z88,(R u121 Z1265 121),(R u112 Z2486 112),Z3820⟩,⟨Z460,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z3998⟩,⟨Z684,(R u37 Z1910 37),(R u57 Z2926 57),Z4126⟩,⟨(R Z1036 u92 92),(R Z2219 u123 123),Z3319,(R Z1036 u92 92)⟩⟩,⟨⟨Z141,(R Z1338 u92 92),Z2589,Z3910⟩,⟨(R Z506 u78 78),(R u106 Z1755 106),Z2791,(R Z4020 u20 20)⟩,⟨(R u32 Z794 32),(R u37 Z1969 37),(R u121 (R u106 Z2975 106) 121),Z4153⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2281 37),Z3491,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1144 21),(R (R Z2406 u15 15) u48 48),Z3608⟩,⟨Z333,(R (R Z1470 u30 30) u157 157),(R Z2646 u123 123),Z3937⟩,⟨(R u79 Z550 79),(R u36 Z1825 36),Z2841,Z4049⟩,⟨(R Z907 u20 20),(R u112 Z2052 112),(R u121 Z3150 121),(R Z907 u20 20)⟩⟩,⟨⟨(R u1 Z44 1),Z1220,(R u112 Z2467 112),Z3742⟩,⟨(R u1 Z421 1),(R Z1579 u15 15),Z2680,(R Z3960 u78 78)⟩,⟨(R Z612 u92 92),(R u101 Z1891 101),Z2891,Z4090⟩,⟨Z969,(R u106 Z2167 106),(R Z3258 u123 123),Z969⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),(R u121 Z2516 121),Z3854⟩,⟨Z471,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z4004⟩,⟨(R u79 Z767 79),(R u101 Z1933 101),(R u121 Z2931 121),Z4130⟩,⟨(R Z1040 u92 92),(R u112 (R u106 Z2250 106) 112),Z3325,(R Z1040 u92 92)⟩⟩,⟨⟨Z152,Z1352,Z2593,Z3915⟩,⟨Z520,Z1765,(R Z2803 u126 126),(R Z4027 u20 20)⟩,⟨(R u112 Z821 112),(R u37 Z1974 37),(R u121 (R u106 Z2982 106) 121),Z4157⟩,⟨(R u21 Z1083 21),(R u101 Z2311 101),Z3501,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1166 85),(R u112 Z2413 112),Z3635⟩,⟨Z353,(R u85 Z1488 85),(R u36 Z2650 36),(R (R Z3943 u20 20) u78 78)⟩,⟨(R u79 Z556 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2856,Z4057⟩,⟨Z923,(R u57 Z2076 57),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z923⟩⟩,⟨⟨(R u65 Z64 65),(R Z1232 u96 96),(R u112 Z2473 112),Z3752⟩,⟨(R u65 Z441 65),(R u79 Z1596 79),Z2688,Z3984⟩,⟨(R Z616 u92 92),(R u101 Z1896 101),Z2907,Z4094⟩,⟨Z980,Z2181,(R Z3263 u123 123),Z980⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2560,(R Z3896 u78 78)⟩,⟨(R Z484 u42 42),(R u101 (R u65 Z1698 65) 101),Z2765,Z4009⟩,⟨(R u79 Z773 79),(R u101 Z1938 101),(R u121 Z2939 121),Z4143⟩,⟨(R u85 Z1061 85),(R u112 Z2256 112),Z3357,(R u85 Z1061 85)⟩⟩,⟨⟨Z172,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2613,Z3921⟩,⟨Z532,(R u36 Z1774 36),Z2812,(R Z4031 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),(R (R Z3100 u92 92) u123 123),Z4164⟩,⟨(R u85 Z1105 85),(R u101 Z2322 101),Z3517,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1171 85),(R u112 (R u79 Z2417 79) 112),Z3663⟩,⟨Z401,Z1553,Z2658,(R Z3948 u78 78)⟩,⟨Z566,(R u37 Z1874 37),Z2869,Z4061⟩,⟨Z928,(R u121 (R u106 Z2096 106) 121),Z3231,Z928⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),(R u112 Z2482 112),Z3757⟩,⟨(R u65 Z449 65),(R Z1601 u96 96),(R Z2699 u100 100),Z3990⟩,⟨(R u79 Z657 79),Z1905,Z2911,Z4098⟩,⟨Z988,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u112 Z3307 112),Z988⟩⟩,⟨⟨(R u65 Z127 65),Z1322,(R (R Z2566 u58 58) u178 178),Z3902⟩,⟨Z499,(R u36 Z1724 36),Z2769,Z4015⟩,⟨Z777,Z1958,(R u121 Z2943 121),Z4148⟩,⟨(R u85 Z1066 85),(R u106 Z2265 106),Z3424,(R u85 Z1066 85)⟩⟩,⟨⟨Z179,(R (R Z1389 u92 92) u123 123),(R (R Z2619 u59 59) u179 179),Z3926⟩,⟨Z541,Z1785,Z2823,Z4037⟩,⟨(R u85 (R u65 Z873 65) 85),Z2011,Z3105,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1111 85),(R u62 Z2349 62),Z3524,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1133 21),Z2394,Z3550⟩,⟨Z286,Z1447,(R Z2642 u123 123),Z3934⟩,⟨Z546,(R Z1814 u100 100),Z2838,Z4045⟩,⟨Z903,(R u112 Z2045 112),(R u57 Z3118 57),Z903⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1202 32),(R u79 Z2426 79),Z3689⟩,⟨(R u1 Z408 1),(R u32 Z1562 32),Z2675,(R Z3956 u78 78)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),(R (R Z2884 u64 64) u184 184),Z4087⟩,⟨(R Z957 u20 20),(R u106 Z2164 106),Z3239,(R Z957 u20 20)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),(R u112 Z2487 112),Z3821⟩,⟨Z462,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z4001⟩,⟨Z689,(R u37 Z1911 37),(R u57 Z2927 57),Z4127⟩,⟨(R Z1037 u92 92),(R Z2220 u123 123),Z3321,(R Z1037 u92 92)⟩⟩,⟨⟨Z146,Z1339,Z2590,Z3911⟩,⟨Z512,(R u106 Z1756 106),Z2792,(R Z4021 u20 20)⟩,⟨(R u79 Z808 79),(R u37 Z1970 37),(R u121 Z2976 121),Z4154⟩,⟨Z1076,(R u37 Z2287 37),Z3495,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R u112 Z2409 112),Z3610⟩,⟨(R u79 Z335 79),(R u85 Z1475 85),Z2647,Z3939⟩,⟨(R u79 Z551 79),(R u36 Z1828 36),Z2849,Z4051⟩,⟨Z920,(R u112 Z2057 112),(R Z3155 u126 126),Z920⟩⟩,⟨⟨(R u1 Z45 1),Z1221,(R u112 Z2469 112),Z3745⟩,⟨(R u65 Z434 65),(R u79 Z1591 79),Z2682,(R Z3981 u20 20)⟩,⟨Z613,(R u101 Z1892 101),Z2899,Z4091⟩,⟨Z970,(R u106 Z2168 106),(R Z3259 u123 123),Z970⟩⟩,⟨⟨(R u1 Z103 1),Z1282,Z2537,Z3866⟩,⟨Z473,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z4006⟩,⟨(R u79 Z768 79),(R u101 Z1934 101),(R u121 Z2932 121),Z4132⟩,⟨(R Z1041 u92 92),(R u106 Z2252 106),Z3327,(R Z1041 u92 92)⟩⟩,⟨⟨(R u36 Z156 36),Z1355,Z2594,Z3917⟩,⟨Z521,(R u36 Z1770 36),(R Z2804 u126 126),(R Z4028 u20 20)⟩,⟨Z830,(R Z1983 u167 167),Z3052,Z4160⟩,⟨(R (R Z1102 u30 30) u150 150),(R u101 Z2316 101),Z3503,(R (R Z1102 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),(R u112 Z2414 112),Z3639⟩,⟨Z372,(R u85 Z1490 85),Z2652,(R Z3944 u78 78)⟩,⟨(R u79 Z557 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2859,Z4058⟩,⟨Z924,(R u57 Z2080 57),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z924⟩⟩,⟨⟨(R u65 Z65 65),Z1235,(R u112 Z2477 112),Z3754⟩,⟨(R u65 Z443 65),Z1597,Z2691,Z3985⟩,⟨(R Z617 u92 92),(R u101 Z1898 101),Z2908,Z4095⟩,⟨Z982,Z2183,Z3295,Z982⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),Z3899⟩,⟨Z488,(R u101 (R u65 Z1703 65) 101),Z2766,Z4010⟩,⟨(R u79 Z774 79),(R u101 Z1939 101),(R u121 Z2940 121),Z4144⟩,⟨(R u85 Z1062 85),Z2259,Z3412,(R u85 Z1062 85)⟩⟩,⟨⟨Z173,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2615 u59 59) u179 179),(R Z3922 u20 20)⟩,⟨(R Z533 u15 15),(R u36 Z1775 36),Z2813,(R Z4033 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),(R (R Z3101 u92 92) u123 123),Z4166⟩,⟨(R u85 Z1106 85),Z2325,Z3519,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,(R u112 (R u79 Z2418 79) 112),Z3665⟩,⟨Z402,(R u32 Z1554 32),(R u36 Z2659 36),(R Z3951 u78 78)⟩,⟨Z567,(R u37 Z1875 37),Z2872,Z4062⟩,⟨Z929,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z929⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R u112 Z2483 112),Z3810⟩,⟨(R u65 Z450 65),(R u32 Z1614 32),Z2700,Z3991⟩,⟨(R u79 Z660 79),(R u37 Z1906 37),(R u57 Z2923 57),Z4101⟩,⟨Z1016,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3312 u96 96) u126 126),Z1016⟩⟩,⟨⟨(R u65 Z128 65),(R Z1335 u92 92),(R (R Z2567 u58 58) u178 178),Z3904⟩,⟨(R u106 Z500 106),(R u36 Z1725 36),(R u62 Z2770 62),Z4016⟩,⟨Z788,(R u37 Z1959 37),(R u121 Z2944 121),Z4149⟩,⟨(R u85 Z1068 85),(R u112 Z2268 112),Z3427,(R u85 Z1068 85)⟩⟩,⟨⟨Z181,(R (R Z1390 u92 92) u123 123),Z2626,Z3927⟩,⟨Z542,Z1808,Z2824,Z4040⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z2017 36),(R u62 (R u57 Z3106 57) 62),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1112 85),(R (R Z2351 u42 42) u48 48),Z3525,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1140 21),Z2399,Z3551⟩,⟨(R (R Z298 u69 69) u78 78),(R u21 Z1458 21),(R Z2644 u123 123),Z3935⟩,⟨Z547,(R u36 Z1819 36),Z2839,Z4046⟩,⟨(R Z904 u20 20),(R u112 Z2046 112),(R u121 Z3143 121),(R Z904 u20 20)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1205 u20 20),(R u79 Z2427 79),Z3694⟩,⟨(R u1 Z415 1),Z1566,Z2677,(R Z3957 u78 78)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1889 101),(R (R Z2885 u64 64) u184 184),Z4088⟩,⟨(R Z959 u20 20),(R u106 Z2165 106),Z3241,(R Z959 u20 20)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),Z2488,Z3823⟩,⟨Z465,Z1659,(R u101 (R u85 Z2736 85) 101),Z4002⟩,⟨(R u79 Z756 79),(R u37 Z1913 37),(R u57 Z2928 57),Z4128⟩,⟨Z1038,(R Z2221 u123 123),Z3322,Z1038⟩⟩,⟨⟨(R u36 Z148 36),(R Z1340 u92 92),Z2591,Z3913⟩,⟨Z515,(R u106 Z1758 106),Z2795,(R Z4024 u20 20)⟩,⟨(R u112 (R u79 Z810 79) 112),(R u37 Z1971 37),(R u121 (R u106 Z2980 106) 121),Z4155⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3496,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),(R u112 Z2411 112),Z3613⟩,⟨(R u79 Z344 79),(R u85 Z1482 85),Z2648,(R Z3941 u78 78)⟩,⟨Z554,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2850,Z4052⟩,⟨Z921,(R Z2060 u100 100),(R u62 Z3166 62),Z921⟩⟩,⟨⟨(R u65 Z62 65),Z1227,(R u112 Z2470 112),Z3747⟩,⟨(R u65 Z437 65),Z1592,Z2684,(R Z3982 u20 20)⟩,⟨(R Z614 u92 92),(R u101 Z1894 101),Z2902,Z4092⟩,⟨Z971,(R u106 Z2169 106),(R Z3260 u123 123),Z971⟩⟩,⟨⟨(R u1 Z104 1),Z1288,Z2541,Z3868⟩,⟨Z476,(R u37 (R u1 Z1678 1) 37),Z2753,Z4007⟩,⟨(R u79 Z769 79),(R u101 Z1936 101),(R u121 Z2933 121),Z4141⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2253 106),Z3328,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1358,Z2607,(R Z3918 u78 78)⟩,⟨Z522,(R u36 Z1771 36),Z2806,(R Z4029 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),Z3090,Z4161⟩,⟨(R u85 Z1103 85),(R u101 Z2317 101),Z3505,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1169 85),(R u112 (R u79 Z2415 79) 112),Z3641⟩,⟨Z386,(R u85 Z1493 85),(R u36 Z2653 36),(R Z3945 u78 78)⟩,⟨Z558,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2862,Z4059⟩,⟨Z925,(R Z2086 u42 42),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z925⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1239 57),(R u112 Z2478 112),Z3755⟩,⟨(R u65 Z446 65),(R u79 Z1598 79),(R Z2694 u100 100),Z3986⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1901 101),Z2909,Z4096⟩,⟨Z984,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u112 Z3296 112),Z984⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),(R Z3900 u20 20)⟩,⟨(R u106 Z489 106),(R u101 (R u65 Z1704 65) 101),(R u62 Z2767 62),Z4011⟩,⟨(R u79 Z775 79),(R u101 Z1940 101),(R u121 Z2941 121),Z4145⟩,⟨(R u85 Z1064 85),(R u112 (R u106 Z2261 106) 112),Z3417,(R u85 Z1064 85)⟩⟩,⟨⟨Z175,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z3923⟩,⟨(R Z538 u15 15),Z1782,Z2814,Z4034⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1997 101),(R (R Z3102 u92 92) u123 123),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1107 85),Z2329,Z3521,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1191 32),Z2420,Z3666⟩,⟨Z403,(R u32 Z1557 32),(R u36 Z2661 36),(R Z3953 u78 78)⟩,⟨Z576,(R u37 Z1878 37),Z2875,Z4064⟩,⟨Z936,(R u121 Z2102 121),(R (R (R Z3233 u59 59) u64 64) u191 191),Z936⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),(R u112 Z2484 112),Z3816⟩,⟨Z455,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1907 37),(R u57 Z2924 57),Z4102⟩,⟨Z1019,Z2214,Z3317,Z1019⟩⟩,⟨⟨(R u65 Z129 65),(R Z1336 u92 92),Z2583,Z3905⟩,⟨(R u106 Z501 106),(R u36 Z1728 36),(R u62 Z2771 62),(R Z4017 u20 20)⟩,⟨(R u32 Z789 32),(R u37 Z1960 37),(R (R u121 Z2945 121) u123 123),Z4150⟩,⟨(R u85 Z1069 85),Z2276,Z3449,(R u85 Z1069 85)⟩⟩,⟨⟨Z184,(R (R Z1391 u92 92) u123 123),Z2630,Z3930⟩,⟨(R u79 Z543 79),Z1809,Z2829,Z4042⟩,⟨Z883,(R u36 Z2023 36),(R u62 (R u57 Z3111 57) 62),Z883⟩,⟨Z1129,(R u112 (R u106 Z2356 106) 112),Z3545,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1142 21),(R (R Z2404 u15 15) u48 48),Z3557⟩,⟨(R u79 Z331 79),(R u21 Z1462 21),(R Z2645 u123 123),Z3936⟩,⟨Z548,(R u36 Z1822 36),Z2840,Z4047⟩,⟨(R Z906 u20 20),(R u112 Z2051 112),(R u121 Z3144 121),(R Z906 u20 20)⟩⟩,⟨⟨(R u1 Z43 1),Z1215,(R u79 Z2428 79),Z3703⟩,⟨(R u1 Z417 1),Z1571,Z2678,(R Z3958 u78 78)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1890 101),Z2889,Z4089⟩,⟨Z968,(R u106 Z2166 106),Z3252,Z968⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),(R u57 Z2490 57),Z3825⟩,⟨Z470,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z4003⟩,⟨(R u79 Z762 79),(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4129⟩,⟨(R Z1039 u92 92),(R Z2222 u123 123),Z3323,(R Z1039 u92 92)⟩⟩,⟨⟨(R u36 Z150 36),Z1341,Z2592,Z3914⟩,⟨Z516,(R Z1761 u100 100),Z2798,(R Z4026 u20 20)⟩,⟨(R u112 (R u79 Z812 79) 112),(R u37 Z1972 37),(R u121 Z2981 121),Z4156⟩,⟨(R u21 Z1080 21),(R u101 Z2310 101),Z3500,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1159 85),(R u112 (R u79 Z2412 79) 112),Z3632⟩,⟨(R Z349 u69 69),(R u85 Z1487 85),Z2649,(R Z3942 u78 78)⟩,⟨(R u79 Z555 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2855,Z4055⟩,⟨Z922,Z2064,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z922⟩⟩,⟨⟨(R u65 Z63 65),(R Z1230 u96 96),(R u112 Z2471 112),Z3749⟩,⟨(R u65 Z440 65),(R u79 Z1595 79),Z2686,Z3983⟩,⟨(R Z615 u92 92),(R u101 Z1895 101),Z2906,Z4093⟩,⟨Z972,Z2170,(R Z3262 u123 123),Z972⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2548,Z3895⟩,⟨(R Z481 u42 42),(R u101 (R u65 Z1692 65) 101),(R u62 Z2764 62),Z4008⟩,⟨(R u79 Z772 79),(R u101 Z1937 101),(R u121 Z2934 121),Z4142⟩,⟨(R u85 Z1060 85),(R u112 Z2255 112),Z3352,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2610,Z3920⟩,⟨Z528,(R u36 Z1773 36),Z2811,(R Z4030 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1988 101),(R Z3099 u123 123),Z4162⟩,⟨(R u85 Z1104 85),(R u101 Z2320 101),Z3506,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1170 85),(R u112 Z2416 112),Z3661⟩,⟨Z400,(R (R (R Z1550 u78 78) u96 96) u126 126),(R u36 Z2655 36),(R Z3947 u78 78)⟩,⟨Z565,(R u37 Z1873 37),Z2863,Z4060⟩,⟨Z927,(R u121 (R u106 Z2093 106) 121),Z3211,Z927⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R u112 Z2481 112),Z3756⟩,⟨(R u65 Z447 65),(R u79 Z1599 79),(R Z2698 u100 100),Z3989⟩,⟨(R u79 Z656 79),(R u101 (R Z1904 u69 69) 101),Z2910,Z4097⟩,⟨Z985,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u112 Z3298 112),Z985⟩⟩,⟨⟨(R u65 Z126 65),Z1319,(R (R Z2565 u58 58) u178 178),Z3901⟩,⟨(R u106 Z495 106),Z1712,(R u62 Z2768 62),Z4012⟩,⟨(R u79 Z776 79),(R u101 Z1941 101),(R u121 Z2942 121),Z4147⟩,⟨(R u85 Z1065 85),(R u112 (R u106 Z2262 106) 112),Z3418,(R u85 Z1065 85)⟩⟩,⟨⟨Z178,Z1384,(R (R Z2618 u59 59) u179 179),Z3924⟩,⟨(R u79 Z539 79),Z1784,Z2815,Z4036⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2000 101),(R (R Z3103 u92 92) u123 123),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1109 85),(R u62 Z2339 62),Z3522,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1196 32),(R u79 Z2424 79),Z3668⟩,⟨Z404,(R u32 Z1558 32),(R u36 Z2664 36),(R Z3954 u78 78)⟩,⟨(R (R Z587 u44 44) u140 140),(R u37 Z1879 37),(R (R Z2880 u64 64) u184 184),Z4083⟩,⟨Z954,(R u121 Z2106 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z954⟩⟩,⟨⟨Z87,Z1256,(R u112 Z2485 112),Z3817⟩,⟨Z459,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z3997⟩,⟨Z675,(R u37 Z1908 37),(R u57 Z2925 57),Z4125⟩,⟨Z1022,(R Z2217 u123 123),Z3318,Z1022⟩⟩,⟨⟨(R u65 Z130 65),(R Z1337 u92 92),Z2588,Z3908⟩,⟨(R u106 Z505 106),(R Z1737 u42 42),Z2776,(R Z4018 u20 20)⟩,⟨(R u32 Z791 32),(R u37 Z1961 37),(R u121 Z2974 121),Z4151⟩,⟨(R u85 Z1073 85),(R u37 Z2278 37),Z3488,(R u85 Z1073 85)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1392 u92 92) u123 123),Z2639,Z3932⟩,⟨(R u79 Z544 79),Z1811,Z2830,Z4043⟩,⟨Z900,(R u36 Z2030 36),(R u62 (R u57 Z3112 57) 62),Z900⟩,⟨(R u21 Z1130 21),(R u112 (R u106 Z2366 106) 112),Z3546,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
