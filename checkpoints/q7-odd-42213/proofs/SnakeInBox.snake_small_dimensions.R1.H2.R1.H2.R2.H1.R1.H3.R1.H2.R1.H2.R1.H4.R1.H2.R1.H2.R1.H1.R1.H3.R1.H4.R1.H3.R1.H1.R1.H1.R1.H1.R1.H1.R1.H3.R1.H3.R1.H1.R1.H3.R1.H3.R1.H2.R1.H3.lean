import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2749243 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138552827412566) (lf 155655) (lf 155655)) (lf 417811) (lf 9298167940976811344076) (lf 3326231)) (node (lf 82209907429036952849072136) (lf 581699) (lf 136905372803241) (lf 3375445)) (node (lf 303139) (lf 7315497029) (lf 1657386792662171696) (lf 3449251)) (node (lf 1532077) (lf 1744981) (lf 141304224653533) (lf 11274838056))) (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 4228177943) (lf 1585320401457348688) (lf 3457321)) (node (lf 46731190509587) (lf 125908377247941) (lf 68727060930637) (lf 3211615)) (node (lf 88253503491431971867082756) (lf 5436465223) (lf 1007699) (lf 3506559)) (node (lf 12684992653) (lf 1843415) (lf 141304358887615) (lf 117659824472116))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 16845856923) (lf 1603340847750594628) (lf 3408183)) (node (lf 12550643867) (lf 127008023109831) (lf 139104127393965) (lf 3375461)) (node (lf 2751782919) (lf 1712209) (lf 1126035161941164210) (lf 123155772080156)) (node (lf 12819226791) (lf 1126020867820241050) (lf 141304224686305) (lf 15301640259))) (node (node (lf 112711552868493) (lf 8523341883) (lf 1612349146650951718) (lf 3342663)) (node (lf 103364630364300) (lf 647245) (lf 140203907735783) (lf 3342701)) (node (lf 26940786663433) (lf 123709085556881) (lf 8523833403) (lf 14362001443)) (node (lf 62125695639569) (lf 68725718556701) (lf 3522821) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 15033262176) (lf 1597573) (lf 1597573)) (lf 837768498751226002) (lf 69825498701915) (lf 3522845)) (node (lf 936845489248256140) (lf 1630403) (lf 893035) (lf 3490133)) (node (lf 1351843) (lf 14027432133) (lf 132507192107185) (lf 3375485)) (node (lf 1053944579064430754) (lf 1531270608053633044) (lf 1153060609606910140) (lf 123156577386536))) (node (node (node (lf 11074117765) (lf 16644882534) (lf 11074117765) (lf 11074117765)) (lf 170428463366166) (lf 15101305041) (lf 3244331)) (node (lf 46732801187861) (lf 1026937276964839618) (lf 110016382146554406048989228) (lf 3342687)) (node (lf 125905692598437) (lf 7449731143) (lf 679987) (lf 117657408552976)) (node (lf 1433647) (lf 2040033) (lf 1153061709118619838) (lf 12080472116))) (node (node (node (lf 2751537159) (lf 139654889193596) (lf 2751537159) (lf 2751537159)) (lf 139100906021021) (lf 128108474425541) (lf 3522871)) (node (lf 12550627475) (lf 1035945575865442498) (lf 1957999) (lf 3506533)) (node (lf 6912532487) (lf 6510223437) (lf 17114783975) (lf 131951865233436)) (node (lf 16040583343) (lf 53332555816989) (lf 3162371) (lf 876611))) (node (node (lf 918828891648401540) (lf 8523341883) (lf 9076843046387410583718) (lf 3457353)) (node (lf 120958896808076) (lf 1679555) (lf 140203907735727) (lf 3309935)) (node (lf 1333091880732508168) (lf 1728595) (lf 16980598971) (lf 15302156388)) (node (lf 132503030849705) (lf 139103322218715) (lf 3211529) (lf 15772319828)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 169328347856932) (lf 69825364451415) (lf 3227941)) (node (lf 1543675923) (lf 5704884293) (lf 1941739) (lf 3424599)) (node (lf 1351717) (lf 14832738501) (lf 141303419314353) (lf 3473789)) (node (lf 7315234853) (lf 52232641372183) (lf 2089087) (lf 15771959336))) (node (node (node (lf 1105927) (lf 16108052592) (lf 1105927) (lf 1105927)) (lf 2039977) (lf 1859683) (lf 3244337)) (node (lf 10182981059645553156114) (lf 5839118407) (lf 132507057823949) (lf 3473761)) (node (lf 125906229502117) (lf 100949364644900102929432590) (lf 2023635) (lf 16644177936)) (node (lf 4228243495) (lf 6241869851) (lf 141304359002361) (lf 138550545711156))) (node (node (lf 1155085) (lf 139100905906333) (lf 1044961022799544484) (lf 3408193)) (node (lf 1286173) (lf 4765294601) (lf 69826572574799) (lf 3424615)) (node (lf 127004935774343) (lf 7584096337) (lf 17249018089) (lf 11275624488)) (node (lf 3288719377) (lf 53332555767885) (lf 3252619) (lf 16107724912))) (node (node (lf 113809185431687) (lf 4228259873) (lf 136904835916005) (lf 3195211)) (node (lf 1556634) (lf 1925327) (lf 140203773255855) (lf 3441009)) (node (lf 15637749925) (lf 6107619411) (lf 9372081034554964132026) (lf 1925283)) (node (lf 132503030833297) (lf 139103053766813) (lf 3490065) (lf 139652204838996)))) (node (node (node (node (lf 1409359877) (lf 15772450916) (lf 1409359877) (lf 1409359877)) (lf 12685058213) (lf 1843297) (lf 3309863)) (node (lf 82814444134824463330082835) (lf 6778560517) (lf 1941613) (lf 3391835)) (node (lf 55528894308389) (lf 14832738445) (lf 9445818464107209818288) (lf 3383707)) (node (lf 15906250925) (lf 1540282755446259734) (lf 1720444884832075838) (lf 139649252048936))) (node (node (node (lf 2617434119) (lf 16913358972) (lf 2617434119) (lf 2617434119)) (lf 12685107355) (lf 1876069) (lf 3473717)) (node (lf 1269787) (lf 6912794631) (lf 132507057627309) (lf 3195235)) (node (lf 8412490009117514285188) (lf 16040714439) (lf 2056371) (lf 10469531676)) (node (lf 7449600047) (lf 14832853203) (lf 141304358969569) (lf 14362001475))) (node (node (lf 95117487743109) (lf 1135011022429847708) (lf 61029808136231) (lf 3522881)) (node (lf 10478164982626875768844) (lf 1477224662940811272) (lf 69826438291503) (lf 3178861)) (node (lf 1035923583015338118) (lf 132506252353743) (lf 8523849851) (lf 1335363)) (node (lf 3288702993) (lf 53332555702301) (lf 3350935) (lf 16913031292))) (node (node (lf 11745222791) (lf 175926021586976) (lf 136904835915945) (lf 3342667)) (node (lf 53328528777233) (lf 5436448837) (lf 62129856946257) (lf 3539313)) (node (lf 483373) (lf 14698602707) (lf 208915598884956) (lf 16912769148)) (node (lf 434227) (lf 139103053717709) (lf 3227925) (lf 14362173526))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12550840499) (lf 9298167940976811344028) (lf 3293467)) (node (lf 82209907429036952849055752) (lf 680003) (lf 1117020816129425576) (lf 3391829)) (node (lf 319523) (lf 7315628109) (lf 1657386792661942320) (lf 3187075)) (node (lf 1925293) (lf 51132995510293) (lf 141304224653501) (lf 13087604776))) (node (node (node (lf 4630683653) (lf 15435915366) (lf 4630683653) (lf 4630683653)) (lf 170428463464486) (lf 1585320401457348640) (lf 3506473)) (node (lf 46732801122323) (lf 117111747289221) (lf 68727060930605) (lf 3244383)) (node (lf 88255274378863047984037892) (lf 6376005711) (lf 1007667) (lf 3539327)) (node (lf 15906349229) (lf 2040023) (lf 140204578824383) (lf 123157382692916))) (node (node (node (lf 13356032135) (lf 139654083887216) (lf 13356032135) (lf 13356032135)) (lf 9224227824150620029082) (lf 1603340847750594596) (lf 3424567)) (node (lf 14698127515) (lf 118211393151111) (lf 8855504637150434525356) (lf 3391845)) (node (lf 6912548903) (lf 6510223439) (lf 17114800375) (lf 125354795368476)) (node (lf 11745419407) (lf 1810525) (lf 141303956250849) (lf 15302418532))) (node (node (lf 95118293049477) (lf 516143) (lf 9076870068535266394310) (lf 3375433)) (node (lf 120956816408716) (lf 745551) (lf 132507192058063) (lf 3211631)) (node (lf 26940786647049) (lf 132505178579089) (lf 114248139091603012690067514) (lf 14362632278)) (node (lf 7583703057) (lf 68725718491165) (lf 3547567) (lf 125358553464916)))) (node (node (node (node (lf 1204359) (lf 15772418144) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 53332690001999) (lf 3244321)) (node (lf 114361021636750) (lf 1728707) (lf 909419) (lf 3539285)) (node (lf 1368227) (lf 14832771277) (lf 132507192074417) (lf 3391869)) (node (lf 1417261) (lf 1531274456545656852) (lf 1153060609606779068) (lf 125355600674856))) (node (node (node (lf 13221601413) (lf 138553901154406) (lf 13221601413) (lf 13221601413)) (lf 1396149972701069334) (lf 17248821469) (lf 3309867)) (node (lf 46732801122309) (lf 954875284410613892) (lf 110016824881924623630434348) (lf 3375457)) (node (lf 125906229469349) (lf 5302181903) (lf 1666398938913718322) (lf 123154966773776)) (node (lf 3288719399) (lf 136354475983060) (lf 1153061709118554302) (lf 15772057652))) (node (node (lf 2751537157) (lf 103915996946589) (lf 130307497435301) (lf 3391803)) (node (lf 14698111123) (lf 963883583311200390) (lf 69826572574823) (lf 3539301)) (node (lf 88859811084653856798556166) (lf 7583965261) (lf 17114783959) (lf 16644276252)) (node (lf 16040452239) (lf 68725718605909) (lf 3187075) (lf 1925187))) (node (node (lf 918828892453707908) (lf 17114325179) (lf 9076870068535266164902) (lf 3490121)) (node (lf 12819062927) (lf 1794253) (lf 140203773452495) (lf 3342703)) (node (lf 1333091880732491784) (lf 5839167571) (lf 17114816731) (lf 15435874339)) (node (lf 132503030849681) (lf 123709890977949) (lf 3326217) (lf 131955623329876)))) (node (node (node (node (lf 1597587) (lf 139653010145376) (lf 1597587) (lf 1597587)) (lf 169328347856916) (lf 69825364418639) (lf 3309861)) (node (lf 1812111379) (lf 6778626117) (lf 1958123) (lf 3473751)) (node (lf 29140078370853) (lf 15906480325) (lf 9445818464107210014928) (lf 3506557)) (node (lf 11879686309) (lf 1540282755446358086) (lf 69827243663455) (lf 131952670539816))) (node (node (node (lf 1543577607) (lf 2031723) (lf 1543577607) (lf 1543577607)) (lf 16644473000) (lf 6913040483) (lf 3375413)) (node (lf 5838659603) (lf 6912860231) (lf 132507057823917) (lf 3490145)) (node (lf 125905692565637) (lf 14027448519) (lf 2023603) (lf 10940022812)) (node (lf 3154436111) (lf 6376087635) (lf 141304359002353) (lf 139650057355316))) (node (node (lf 42333143965709) (lf 851282596235411612) (lf 1062975421309026468) (lf 3440961)) (node (lf 51129237020685) (lf 5436399625) (lf 69826572574767) (lf 3457383)) (node (lf 127005338427527) (lf 6510223377) (lf 2105593) (lf 12080021539)) (node (lf 7583703087) (lf 68725987057749) (lf 3260675) (lf 2031683))) (node (node (lf 11745239183) (lf 21475344432) (lf 128108608659625) (lf 3244363)) (node (lf 12751945870) (lf 1794243) (lf 8855513644349823500462) (lf 3457393)) (node (lf 15637815465) (lf 5839151123) (lf 2072701) (lf 16107462768)) (node (lf 132503030800529) (lf 139103322218701) (lf 3522833) (lf 123159664394326)))) (node (node (node (node (lf 2483101701) (lf 131956697071716) (lf 2483101701) (lf 2483101701)) (lf 103366241173668) (lf 53332690051153) (lf 3375401)) (node (lf 14161240211) (lf 55531042086981) (lf 68727060930661) (lf 3178845)) (node (lf 55528088969221) (lf 15906480269) (lf 9445818464106941382832) (lf 3408255)) (node (lf 12684992677) (lf 135254360342726) (lf 1720444884831944766) (lf 12080144436))) (node (node (node (lf 4764917767) (lf 17046683755) (lf 4764917767) (lf 4764917767)) (lf 12819325107) (lf 59930162520101) (lf 3506485)) (node (lf 1270064574820999186) (lf 56630687948871) (lf 139104127590605) (lf 3228003)) (node (lf 1368103) (lf 13893165199) (lf 1859795) (lf 13087506460)) (node (lf 11879702695) (lf 16846135515) (lf 141304358904033) (lf 14362894422))) (node (node (lf 112709673787525) (lf 1135011022027194524) (lf 1612349146651181126) (lf 3547567)) (node (lf 103914386186381) (lf 180324605132808) (lf 110620845065368920025317422) (lf 3195245)) (node (lf 1384489) (lf 123709085573265) (lf 8389615707) (lf 1597603)) (node (lf 7583703085) (lf 68725987057693) (lf 3416479) (lf 17046683715))) (node (node (lf 13892706439) (lf 21475229728) (lf 136905372803301) (lf 3391821)) (node (lf 6509830173) (lf 6241787981) (lf 62129856946225) (lf 3359091)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 1711436586065690716) (lf 17046683683)) (node (lf 3959857203) (lf 121510330736797) (lf 3293461) (lf 15772336214))))) (node (node (node (node (node (lf 1106053) (lf 125359358771296) (lf 1106053) (lf 1106053)) (lf 12148170899) (lf 9298167940976408625308) (lf 3326235)) (node (lf 96766755192972) (lf 811075) (lf 1117024664621465768) (lf 3424597)) (node (lf 417827) (lf 7315496973) (lf 1657386792527724592) (lf 3219847)) (node (lf 1532079) (lf 1531274456545771588) (lf 139104127525053) (lf 116559507521576))) (node (node (node (lf 4630814725) (lf 15772467302) (lf 4630814725) (lf 4630814725)) (lf 170428463464470) (lf 1585320401457250336) (lf 3522857)) (node (lf 29139004465157) (lf 125907840311429) (lf 68726792429645) (lf 3293535)) (node (lf 88255274414894044026257412) (lf 7449747535) (lf 811091) (lf 92368640737296)) (node (lf 15906218125) (lf 1843413) (lf 1153061709118619886) (lf 125356405981236))) (node (node (node (lf 108862792384647) (lf 16913465468) (lf 108862792384647) (lf 108862792384647)) (lf 103916399665309) (lf 1603336999258325028) (lf 3473719)) (node (lf 102814874558611) (lf 127007486173319) (lf 9298240007368015970476) (lf 3424613)) (node (lf 56627600613383) (lf 7583965263) (lf 16712130791) (lf 126454307012636)) (node (lf 16040452263) (lf 53332555817045) (lf 1157564758855909600) (lf 15435874371))) (node (node (lf 112710479093893) (lf 1040447) (lf 9076870068535266394278) (lf 3408201)) (node (lf 120958896808090) (lf 12175328519692063703106) (lf 132507192058031) (lf 3244399)) (node (lf 1333091880732508196) (lf 132506252353681) (lf 17114833147) (lf 15033172003)) (node (lf 91882494582086001678942224) (lf 105181121531399715726917660) (lf 3383707) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 29140480991253) (lf 69825498701911) (lf 3326241)) (node (lf 114361021636748) (lf 1859779) (lf 876643) (lf 3359063)) (node (lf 1466531) (lf 15906513101) (lf 141303419363537) (lf 3416479)) (node (lf 3288703013) (lf 120960574963908) (lf 1139548160517701820) (lf 126455112319016))) (node (node (node (lf 13221798021) (lf 139653412798566) (lf 13221798021) (lf 13221798021)) (lf 1482921) (lf 17248821457) (lf 3326251)) (node (lf 10182836931262867980292) (lf 1026932878448541828) (lf 110016824868412175078228012) (lf 3408225)) (node (lf 125905424130181) (lf 7449862223) (lf 2056439) (lf 125353990062096)) (node (lf 4228259887) (lf 1794139) (lf 1153061708850118846) (lf 131953475846196))) (node (node (lf 2751602697) (lf 139100905971885) (lf 1062977070778040516) (lf 3350935)) (node (lf 14698373275) (lf 1035941177349128326) (lf 62129856897103) (lf 3359079)) (node (lf 96218610196615) (lf 5436448785) (lf 16577781975) (lf 138548935098396)) (node (lf 1450033) (lf 51133398294557) (lf 3195139) (lf 1597547))) (node (node (lf 1171471) (lf 17114325167) (lf 9076870067985174806694) (lf 3539273)) (node (lf 12751945870) (lf 1695939) (lf 140203773452463) (lf 3375473)) (node (lf 11879653543) (lf 6107603027) (lf 17114816699) (lf 15436374118)) (node (lf 97318390276241) (lf 139103053766869) (lf 3293453) (lf 16644735060)))) (node (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 1387137825643986964) (lf 12913288357932669026382) (lf 3211559)) (node (lf 5570207763) (lf 6778691653) (lf 1925347) (lf 3490135)) (node (lf 55528357437477) (lf 13758931085) (lf 9445818464107210014896) (lf 3539325)) (node (lf 12685025453) (lf 1540282755446358038) (lf 69826438225983) (lf 16644374568))) (node (node (node (lf 2617319431) (lf 2031851) (lf 2617319431) (lf 2617319431)) (lf 11585104751532957909018) (lf 106993846205060452603936802) (lf 3391797)) (node (lf 5838659591) (lf 6912925767) (lf 139104396091597) (lf 3514795)) (node (lf 125906229436549) (lf 16040730831) (lf 2056419) (lf 92369446043676)) (node (lf 7449468967) (lf 8255168603) (lf 141304359002337) (lf 14227767363))) (node (node (lf 9887797121271134814221) (lf 1135011022429913260) (lf 1062977070777794724) (lf 3473729)) (node (lf 10477894764999764770828) (lf 5436383241) (lf 62129856700463) (lf 3506535)) (node (lf 783718705347707014) (lf 7583965201) (lf 2040041) (lf 12080930868)) (node (lf 3288703017) (lf 53332555767837) (lf 3293443) (lf 2031811))) (node (node (lf 13892722831) (lf 21475344416) (lf 136905372803303) (lf 3260747)) (node (lf 1556622) (lf 1053962173398220994) (lf 9372026984762365821102) (lf 3482023)) (node (lf 1044931881915957412) (lf 14698586323) (lf 1711436586065690716) (lf 2031651)) (node (lf 1080961229026328744) (lf 123709890863261) (lf 3358995) (lf 125358687682646)))) (node (node (node (node (lf 4630585349) (lf 16644866148) (lf 4630585349) (lf 4630585349)) (lf 4228276247) (lf 53332690051105) (lf 3408169)) (node (lf 115460667555987) (lf 55531042021381) (lf 62129722662989) (lf 3277149)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 9445818463007429755056) (lf 3441023)) (node (lf 11611185293) (lf 1761493) (lf 1720444884026638398) (lf 13087703092))) (node (node (node (lf 4765048839) (lf 17047576702) (lf 4765048839) (lf 4765048839)) (lf 12819325083) (lf 55531981545509) (lf 3522869)) (node (lf 1270064576834265106) (lf 56630687883271) (lf 139104127590573) (lf 3309923)) (node (lf 3154452519) (lf 16040714383) (lf 1859763) (lf 116558702215196)) (node (lf 12819243183) (lf 14832853147) (lf 141304224751857) (lf 15033172035))) (node (node (lf 95118293082253) (lf 1564735) (lf 1612349146651181094) (lf 3227973)) (node (lf 121508719730843) (lf 180325276237832) (lf 110621361578709332567638062) (lf 3244397)) (node (lf 26940786663461) (lf 132505178595473) (lf 8389615675) (lf 14227767331)) (node (lf 3288670225) (lf 68725718556749) (lf 3449251) (lf 17047249022))) (node (node (lf 13892968591) (lf 1597507) (lf 132506789388457) (lf 3359055)) (node (lf 6509830161) (lf 7315529805) (lf 62129722499121) (lf 3391859)) (node (lf 1433773) (lf 14698569875) (lf 208915598770268) (lf 17046986878)) (node (lf 3557187603) (lf 139103053717661) (lf 3162391) (lf 131955757547606))))) (node (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 12550824083) (lf 53332690034775) (lf 3391773)) (node (lf 114358941237388) (lf 1614019) (lf 1117024664621449384) (lf 3473749)) (node (lf 811043) (lf 100344827939109294114897932) (lf 132507192107217) (lf 3277179)) (node (lf 1925295) (lf 1531274456545771540) (lf 1153060609606910172) (lf 117659019165736))) (node (node (node (lf 78582687194285503361908741) (lf 131956831289446) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 170427658059798) (lf 1585320401323032608) (lf 3162411)) (node (lf 46731190509573) (lf 125908377182341) (lf 68726792429613) (lf 3318163)) (node (lf 95119098552453) (lf 6375989319) (lf 811059) (lf 116557896908816)) (node (lf 8707709976289488437388) (lf 2040021) (lf 9445881521099734106302) (lf 126455917625396))) (node (node (node (lf 1140924423) (lf 17047683198) (lf 1140924423) (lf 1140924423)) (lf 139100906021045) (lf 1603340847750348836) (lf 3506487)) (node (lf 120407060603027) (lf 127008023044231) (lf 9298226494919463764140) (lf 3457381)) (node (lf 6912598055) (lf 62128917192783) (lf 16712130775) (lf 10469859356)) (node (lf 12819226767) (lf 68725987057755) (lf 1157563659344281824) (lf 15436636262))) (node (node (lf 112711552966797) (lf 8523341871) (lf 8781695141208057757862) (lf 3424585)) (node (lf 990895282651873420) (lf 1695949) (lf 140203907735759) (lf 3285391)) (node (lf 1333088032240467976) (lf 1080987069898670284) (lf 16980599003) (lf 15033720928)) (node (lf 97318524493969) (lf 105181121517887267174711324) (lf 3178761) (lf 14227955796)))) (node (node (node (node (lf 1597575) (lf 16644833376) (lf 1597575) (lf 1597575)) (lf 1387137825643986964) (lf 69825498701903) (lf 3178789)) (node (lf 1204243) (lf 1613893) (lf 1007723) (lf 3408215)) (node (lf 1859747) (lf 14027432077) (lf 141303419314385) (lf 3441021)) (node (lf 7315267629) (lf 1761367) (lf 1153060608667254972) (lf 11275165736))) (node (node (node (lf 107763146522757) (lf 16107044971) (lf 107763146522757) (lf 107763146522757)) (lf 2039989) (lf 140752589652176) (lf 3178801)) (node (lf 10182981046450943836164) (lf 1630279) (lf 139104396091621) (lf 3440993)) (node (lf 99517413499013) (lf 7449731087) (lf 2023651) (lf 126453501706256)) (node (lf 7449485359) (lf 6376104027) (lf 1148555360443678910) (lf 16644472884))) (node (node (lf 9740061023700435124228) (lf 139100905971869) (lf 1062977070778040484) (lf 3375425)) (node (lf 981886983818403986) (lf 5436399685) (lf 62129856897071) (lf 3408231)) (node (lf 127005338443943) (lf 62128917192781) (lf 16712130793) (lf 139648446742556)) (node (lf 3288719401) (lf 68725718605853) (lf 3227907) (lf 16107044931))) (node (node (lf 9731956871) (lf 139650796044462) (lf 132506789404901) (lf 3162443)) (node (lf 1261710) (lf 1794255) (lf 131407143362735) (lf 3408241)) (node (lf 15637749927) (lf 5704933395) (lf 16846119099) (lf 1335403)) (node (lf 132503030833321) (lf 121510733455517) (lf 3457297) (lf 138552693194836)))) (node (node (node (node (lf 1089541) (lf 15301697636) (lf 1089541) (lf 1089541)) (lf 169328347742228) (lf 12913288357382577635406) (lf 3227943)) (node (lf 1812127763) (lf 5704818693) (lf 2056427) (lf 3539287)) (node (lf 29139809902597) (lf 15906611405) (lf 8892402629997261095088) (lf 3359103)) (node (lf 11879686285) (lf 1540278906820018198) (lf 1720444884832075870) (lf 138549740404776))) (node (node (node (lf 4764803079) (lf 16912449643) (lf 4764803079) (lf 4764803079)) (lf 12819341499) (lf 15504023779) (lf 3424565)) (node (lf 1252047976952643590) (lf 5839052807) (lf 139104396091565) (lf 3539297)) (node (lf 6641602578041397330052) (lf 14027448463) (lf 2056403) (lf 98966515908636)) (node (lf 4228243471) (lf 104576584825608357357961242) (lf 141304358969585) (lf 14228676692))) (node (node (lf 86321394720901) (lf 1135011022429913244) (lf 1892455) (lf 3506497)) (node (lf 10478164982626875817996) (lf 180325276237892) (lf 69826438291535) (lf 3539303)) (node (lf 1035923583082487970) (lf 62128917192721) (lf 2056315) (lf 548899)) (node (lf 62125695672361) (lf 68725987057741) (lf 3326211) (lf 16912449603))) (node (node (lf 113811198713999) (lf 175926021586976) (lf 132506789404841) (lf 3293515)) (node (lf 2214830097) (lf 1679437) (lf 1974385) (lf 3506545)) (node (lf 385069) (lf 14295916691) (lf 208915598884972) (lf 2031779)) (node (lf 1466419) (lf 139103322218653) (lf 3178773) (lf 126458199326806)))) (node (node (node (node (lf 2483134469) (lf 138553766936676) (lf 2483134469) (lf 2483134469)) (lf 3422871575) (lf 53332689952801) (lf 3424553)) (node (lf 29139004465171) (lf 97926681115943859833552900) (lf 62129722662957) (lf 3342685)) (node (lf 55528894275589) (lf 1695823) (lf 1007715) (lf 3473791)) (node (lf 15906218149) (lf 16711950551) (lf 14093884496544365527102) (lf 116560312827956))) (node (node (node (lf 11208351879) (lf 16644964464) (lf 11208351879) (lf 11208351879)) (lf 12550824091) (lf 59930162274341) (lf 3359031)) (node (lf 10537361555) (lf 98531217821735768159698950) (lf 130307497500845) (lf 3342691)) (node (lf 56628003282983) (lf 1071971074416623758) (lf 1728691) (lf 117658213859356)) (node (lf 16040468655) (lf 14698569883) (lf 141304224751841) (lf 15033983072))) (node (node (lf 112710479126669) (lf 516155) (lf 1612345298024710182) (lf 3342661)) (node (lf 121508719730829) (lf 180325276221448) (lf 110621361574202983892762670) (lf 3309933)) (node (lf 22542605918217) (lf 132506252353741) (lf 8523833435) (lf 14228414548)) (node (lf 7583703081) (lf 51132995575837) (lf 3514795) (lf 117661971955796))) (node (node (lf 26940249612297) (lf 565315) (lf 136904835899561) (lf 3440975)) (node (lf 1297089471455658000) (lf 6241755205) (lf 1657386792662171728) (lf 3252619)) (node (lf 1417379) (lf 8043744303020015894674) (lf 139105067049149) (lf 98967321215016)) (node (lf 483379) (lf 139103053652125) (lf 3277079) (lf 16644751446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe4a2b1c48f0ac5 0x102c1c9484b856a 0x1c04357484d8576 0x21462ac859a909f) (w 0x382429c36b0729 0xe1242ac19b033a 0x166a42bc5750a42 0x1c3436148598a42)) (q (w 0x217638c868c90b7 0x1c6431f485f8cc6 0x218e386870a90c3 0x219e2ba88658d5a) (w 0x892434c4cb0b31 0x191c435c59b0a46 0x1a542ee85df0e3a 0x14a41ca486d8d22))) (q (q (w 0x21c62b2858690df 0xe1a439c20704dd 0x1c6438b487586d6 0x1bba43cc70910ef) (w 0x10cc22d487b90c6 0x21fe386860690fb 0x220634687190d01 0x181c441c70d0ca1)) (q (w 0x221638286708c0f 0x1aaa443c5650b15 0x222e38b88898e32 0x1bec295488d884a) (w 0x8bc3ca46fb8bca 0x622448c22d111f 0x1c0431b489384da 0x1b4c37a8692912b)))) (q (q (q (w 0x22662928444912f 0x1ab444dc70d0d05 0x2226444868c913b 0x1ad4359489f8726) (w 0x1094451c6571143 0x18d2453c277114b 0x1c0434248a99106 0x22b629085969157)) (q (w 0x8c43d748af8726 0x224644888b18efe 0x166a459c5650b11 0x1c6432748b584ca) (w 0x22e62da8886916f 0x88a45dc8610c9d 0x88a0d9c1b70366 0x12642c641b78c7e))) (q (q (w 0x7e410748bd8786 0x150c2a38802841f 0x22fe38c86ec8a8f 0x12bc2c748c18d9a) (w 0x231629c85889187 0xb9431586a70ced 0x13a40c448c782f6 0xcbc45748c98926)) (q (w 0x1764316432b8656 0x21641c9432f82f6 0x22be29384448c5b 0x9e2465c24f0b15) (w 0x176430048cd84ba 0x233e38686348c03 0x1f563bb87d50029 0x23461ff84b50b1d))))) (q (q (q (q (w 0x234e34486b50c75 0x235e1c488d5842a 0x1bd434348d983f2 0xe2446ec6c711b7) (w 0x227421348df888a 0x22de45b871691c3 0xe2a471c8a904f5 0x1ad434448e591c2)) (q (w 0x23a638c86cc91cf 0xf02475c55f0b35 0xf0c2c548ed8ace 0x23c6294838891df) (w 0x1c5a315c62b02f5 0x16742818717917e 0xdf406383c0917f 0x23d642c839491e7))) (q (q (w 0x1c3a47bc8bb04e9 0x22a410948f98e02 0x126c377850491f7 0x23fe430870891fb) (w 0x156413285790446 0x240e117879e9203 0x88a482c2650445 0x1c2a483c26511ee)) (q (w 0x242613a88839106 0x59431a870d0c39 0x242e08c81df0422 0x243630f87010ca5) (w 0x84a47dc8fb04f5 0x2214371490f8a52 0x99c488c4db05ca 0x1c7434a862c9227)))) (q (q (q (w 0x190c32385dd0bbe 0x18b6132840d0446 0x1c74348c7010d21 0x22d448bc393122b) (w 0x103431685230a52 0x246638086668c5b 0x247616e891b8d5e 0x15942d2491f884a)) (q (w 0x1c7438086429243 0x248e2cd82230c87 0x18a4492c6ff0b9d 0x67c26249278006) (w 0x622494c44d08a2 0x1c0430f492b849a 0x24ae123892a925b 0xb9400189250ce5))) (q (q (w 0x219e4338420924b 0x24be2ed870b0af1 0x109c498c8650af1 0x24d60fc82109267) (w 0xe4a49bc51f0885 0x1c343324939881a 0x17940db493b8d06 0x30c1f883c0836f)) (q (w 0x24fe25d844e927b 0x88a4a0c5270445 0x9440c4494383f2 0x46422242498492) (w 0x251e445859a928b 0x3d4077823d04dd 0x175e2ec85d69293 0x11022ecc2050139)))))) (q (q (q (q (q (w 0x1a0c36183850a4a 0x228421046c38bb6 0x253635a86949297 0x25461c9894f8c8e) (w 0x15e24a9c11902c9 0x1a342f289558e12 0xf4c2ac836b0726 0x255e13289428bcb)) (q (w 0x25661ea80a9070d 0x9d2432c865084d 0x2576211895b9146 0xe1244fc89f0845) (w 0xdac1c9495f8a52 0x2426484857892c3 0x84c4b1c8a904e9 0x259e1a8842692cb))) (q (q (w 0x145419984b905e9 0x108a25cc2890a36 0x66428949319262 0x222421149698a36) (w 0x144c4b484c692d7 0x6ec0b68154898f 0x25be2b6818892db 0x188c4b8c1df02d1)) (q (w 0xd4416e866b0bbe 0x25d64a7822692e7 0x19aa4bbc4a30aed 0x25e6311866b8d6a) (w 0x15da4bdc16905ba 0xd5c21244fb89f6 0x25fe14a838a92fb 0x1c3a4c0c2950709)))) (q (q (q (w 0x14841c349839156 0x1c3c34489858af2 0x18dc31d85dd0bbe 0x17442e780028bbf) (w 0x177434283868b9f 0x15e4109870f0a52 0x220449c45d18bbe 0x3c231bc36b070e)) (q (w 0x10342f246858182 0x261e14a87a48bcb 0x15d24c4c32f0dd5 0x199c16b498b8602) (w 0x177621386af0bba 0x189230fc84f0c3d 0x178c32446258bc6 0x213e1a882dc8c93))) (q (q (w 0x18f2073c0c101cd 0x249c0bd463d8bc6 0x263633282d6924f 0x84a4c7c91b084d) (w 0x264e29189918bbe 0x1102314c62902f5 0x19cc17249958a3e 0x92c12281888ce7)) (q (w 0x2666441857c932f 0x1c2c1c285210af1 0x1bca4cdc5db0d06 0x267635886f38dea) (w 0x17724cfc4270a0a 0xb5a4d0c351052a 0x16dc42049a3852a 0x16f442149a58b62))))) (q (q (q (q (w 0x86a4d2c9a51092 0x30c1e049a78a72 0x113a4d5c56b1353 0xd4447249ad897e) (w 0x26be42d866491cb 0xb5a4a9c1df12a5 0x26ce14a89b18cd6 0x1be24dac85b0c39)) (q (w 0x178e32c85050bc6 0xe224dbc6f50cd1 0x15c07449b99276 0x90e06082429377) (w 0xe124dec5230b35 0x172400149bf87a2 0x1bd431045c98b96 0x18861ea84228b97))) (q (q (w 0x259a4e0c975072d 0x125c4b749678d5a 0x270e2b585ae92df 0x24e24e2c28f0709) (w 0x169a4b5c40d12d6 0x42c4b649c78aca 0x27261b5893892db 0x2622165c2890595)) (q (w 0x166c0dc84db04c2 0xa9c22849898b2e 0x156413289089397 0x273e08c8166939b) (w 0x39247bc8f71285 0x10c16549d1817e 0x84c291857893a7 0x176e2ed86350e16)))) (q (q (q (w 0x18d63c3840d0f31 0x16ba385c0bf0139 0x228c21349d584d6 0x268a4ecc27913af) (w 0x1b2422349db8cc6 0x1244b949dd8d6a 0x214187836693bf 0x1c6430d49e18116)) (q (w 0x18fe4a9863f13c7 0x3924f2c5bd0a35 0x23844ac49e78186 0x3d2470c36b07aa) (w 0x5540e189e98382 0x27ae11880430216 0x8424c8c0a91321 0x126c2ba496392c6))) (q (q (w 0x90411f854093db 0xd4c3598426847f 0x77413d86570d6a 0x27be44484208483) (w 0x105c17288850d41 0x27c602b8086910b 0x275212ac23904a9 0x2fc07749d58ada)) (q (w 0x27d60f1827693e7 0x1acc35a865704f5 0x9ea4fbc4270d67 0x253c1cb49f983ba) (w 0x60412d422b8456 0x156445a425784ae 0x1f7a4a7c40d04b7 0xea440949fb8746))))))) (q (q (q (q (q (q (w 0x27fe189844e93fb 0xe12500c97905b5 0x280e14a857d1306 0x2642502c62502c9) (w 0x1c64360499187c2 0x28262938442940f 0x21d4505c9830af1 0x167a506c0a907c2)) (q (w 0x116a507c45b0a3e 0x21d2508c3970a4a 0xd5416e4a1387c2 0x285e039808a942b) (w 0xe1a50cc4cb0b2d 0x1c0438e4a1b87c2 0x11c421b8468943b 0x1740744a1f8a8a))) (q (q (w 0x288e49d82de9443 0x111c2bb88f90d89 0x118444b839691f3 0x289e38686ce944b) (w 0x3a2514c33909e9 0x13644634a2b833a 0x149422f44d989ae 0x28be42f82da945b)) (q (w 0x1404518c7010de1 0x1bb42814a338da2 0x28ce519845c946b 0xad443a8881072d) (w 0x1b5422f4a3786d6 0x8ac34a85270d6a 0x1c04362422b872e 0x1b1646e84408d2b)))) (q (q (q (w 0x1b4a46eca1d0da1 0x289c34146d38dea 0xdac4c383888d07 0x1b364f186cc943b) (w 0x11b24f1c49b0aed 0x28e62648a27855e 0x23e614a849b11f1 0x1b1a344c9dd0d11)) (q (w 0x28c433346c78dea 0xd5416f85050ccf 0x28b41cb49dd809a 0x28ee25785889463) (w 0x28f63f2836b0fed 0x1a3251fc2b50ff9 0xa541cb8445140e 0x1412346c433056a))) (q (q (w 0x169a503c57510f6 0x175c0014a418a6a 0x19a446d83848baf 0x236e02682de8cd3) (w 0x3d2521c2b50455 0xf842bc4a4580e6 0x292626485a6948f 0x1172525c8b70b39)) (q (w 0x26e416d4a4d8866 0x29463338502949f 0x9dc32cc65b0cb1 0x294e1aa850484ef) (w 0x117a52ac02901d1 0x7d252bc2b50866 0x7743984a598326 0x29762ac857894b7))))) (q (q (q (q (w 0x1b4252fc03f0109 0x2a450d46d18e02 0x298621b84628e03 0xe1250ac04d1429) (w 0x15642cc46898d12 0x16a4274896e94c7 0x9742d44a658b5a 0x299e2918557044a)) (q (w 0x13844ea889314c9 0x9ac2d448938a92 0x16b2534c96f0312 0x207a2d5c5ab0a5a) (w 0x67409c45ad852a 0x55a535c1090052 0x43410441578216 0x15c624b85708413))) (q (q (w 0xb22279c49309e5 0xa2416642c98512 0xaa614382a88513 0xaaa166c28b06fd) (w 0xa1c15642ab850e 0x5560858154855b 0x13d20acc10b02b1 0x1244261437f8926)) (q (w 0x131624884c48987 0x4da09cc1090271 0x124c51441378212 0x12b624484ac89eb) (w 0x12a2255c4890955 0x40c0a544a98912 0xa7e13f829e8297 0x48215fc281057d)))) (q (q (q (w 0x122c26e41218202 0x137e24584de89bb 0x10d226dc48b09b5 0x4040914435891a) (w 0x49608081248247 0xcaa25cc1830971 0x7844ee432b8826 0x136624584d893bb)) (q (w 0xa2eac5d50005 0x174c00145cd8b9a 0x9e2f080268007 0x5ea04cc5f50131) (w 0x192c11a417b8c4e 0x174e33782e4846b 0xb922f0c67105c9 0x19dc17245f58cea))) (q (q (w 0xb9633c82e48c4f 0xcc2183c67b060d 0x19fc198464b8cfa 0xede34c83b68663) (w 0x10d2337c6bb0869 0x1ae421a46718d7e 0x10d635e84348ceb 0x158a295c6fd0a55)) (q (w 0x1c6404c45638e0e 0x192e38c864a8133 0xc1a11ac70d0469 0x1c341db43078e1a) (w 0x14ae386852a876f 0x17c22f7c6f50bdd 0x196c30445f18d6a 0x17ce32d85f28c13)))))) (q (q (q (q (q (w 0x17f2013c65b004d 0x1c0c0bd45fd8e06 0x174e38185d282f7 0x173232dc7050db5) (w 0x1c142f045cd8e0a 0x19d638286748bc3 0x18422fcc6ff0bf1 0x1bfc30b46118dfe)) (q (w 0x197637f865c8c2f 0xa337c6ff0cdd 0x1b9c2fa40038dce 0x17b635385ec8beb) (w 0x180a2fdc6a70bf5 0x1a9c35246038d4e 0x175635385d48cef 0x1812313c6a70c4d))) (q (q (w 0x19342f546058c9a 0x1836326860c8bd7 0x52176c2ed0029 0xa1c00a428b8516) (w 0x19363e68014850f 0x5213ec27d0029 0xba400a428d851a 0xbce179801485d3)) (q (w 0x5233cc7830029 0x1edc00a467b8f86 0x19fe3ec80148cfb 0x5234cc7dd0029) (w 0x1eec00a46a58fa2 0x1ad63e380148d4f 0x5235cc7bf0029 0x1cec00a46bb8f3a)))) (q (q (q (w 0x4e00982f4802b 0xbd235ec75b05e9 0x3c17a40098012 0xbd63b886bc801f) (w 0x9f2326c76f0c99 0x43c146427d8eb2 0x19c60838670851b 0x19d221ac1070869)) (q (w 0x41c3374675820e 0x19e63a886788cdf 0x19f233dc7690cf5 0x1de433f467d8ebe) (w 0x1a663be86988cff 0x1a9a352c7730d49 0x1db435a46a78ec6 0x1ae63b386b88d6b))) (q (q (w 0x5235dc7550d75 0x126422940158e66 0x46422346bd8afa 0x46445782108d7f) (w 0x7f40fd89268db7 0x85c10981170dcf 0x233c42d86da8deb 0x3c00987d48db7)) (q (w 0x84237ec8350012 0x1c3c31e86951412 0x46424d85770e2a 0x1c0e32482248dff) (w 0xd7c28947058e46 0x68c2c547078962 0x294a38cc4c30e1b 0x1e9a39dc1e30936))))) (q (q (q (q (w 0xadc2e7475b856a 0x1d7e1ca839906e6 0xa4c029834d060d 0x2082029c4a507c6) (w 0x1c642c34307852a 0x1c66436885287c7 0x147c31c86c70885 0x126c08c86ff0422)) (q (w 0x1df647182108ee3 0x1bfe37f85230ee1 0x2123b8c5611169 0x24923c1c1bd038e) (w 0xb7a3cec36f06da 0x263c16f47b786a2 0x226c47882128f77 0x264c2e847bf919e))) (q (q (w 0x4fc0a289268ba3 0x5162b285a8827f 0x23aa3e1c4c90a01 0xd3c17247c78812) (w 0x25c05d47cd868e 0x2ee29c858c812f 0x29323e8c49d09fd 0x22f428247d98286)) (q (w 0x80c12147dd884e 0x22f60ef827a915f 0x238e244848b0a01 0x23ae2b383791279) (w 0x814478c37b0139 0xf141724925817e 0x189c36f84ac927b 0x1f1c4458422931f)))) (q (q (q (w 0x8924c9c3c50812 0xf141c24a098402 0x294e20484229453 0x1f72536c54b0289) (w 0x195432b86f31142 0x15a42c54a6f84f2 0x294e1e48a5294e3 0x29ce189802d0559)) (q (w 0x10cc53ac14308bd 0xc5e18b858a94ef 0x29e621984cb08b5 0x13442b083d1118d) (w 0x1f1c2ce859b0842 0x29f60a0822694f7 0x20f4004800f0d31 0x192443b886a94ff))) (q (q (w 0x20da435c6b70d56 0x2a06244848f0aee 0xe3418a802b0559 0x123c2ba4a8381d2) (w 0x2a1e2ae8578950b 0x1662544c54b0b5d 0xe12545c1ad035e 0x12aa546c28304fe)) (q (w 0xbf4547c5d30db2 0x2a3a548c489031e 0x5ec3174a8f8912 0x2a4e2d989208c5f) (w 0x88a54ac52708bd 0x12245424a97835a 0x129414d86c2950b 0x2a6e01d845e9533)))))))) (q (q (q (q (q (q (q (w 0x29360d781ab1499 0x18c254dc0391535 0x138428d46318b9e 0x2a7e2198440953b) (w 0x162a550c3430ce5 0x165a551c21b0a72 0x1102552c48f0916 0x10c42214aa78606)) (q (w 0x2aae24c85869553 0x103c21283250b2d 0x2ab64ca8576864b 0xa1a557c34305b9) (w 0x840b34ab1805a 0x4c007867a9567 0x63c2be4ab58012 0x16bc27085c6956f))) (q (q (w 0x4245584ab98b52 0x2aee08884469563 0x2af617c82fd0d85 0x166a55fc6e509b5) (w 0x12dc4594ac1881e 0xd740444ac3849a 0x16cc4434ac580ea 0xbe417e8856958f)) (q (w 0x189c36f84a890af 0x2b2e37584da9593 0x2b360e781d50c55 0x1a9a567c5b31585) (w 0x1fec0098009001e 0x109448d82de8d4f 0x193c43b859a8ff7 0x9e4486816895a3)))) (q (q (q (w 0x16ba569c263121b 0x24742134ad58a6a 0x2b465688274923b 0xe1256bc771118d) (w 0x292c13c4ad986da 0xffc1f886fc9497 0x2b762b4858c95b7 0x5a256fc8a1084d)) (q (w 0x26d40b34ae18d9a 0x2b8e2b386fc936b 0x62203bc0770115 0x15a42348463038a) (w 0x163c2c584b70a6a 0x2b9e2b4858895cb 0x29b449081c914d1 0x12dc2c44a6d9586))) (q (q (w 0xe12561c1891256 0x15644984ae99132 0x169429a846495d7 0x2bb623a85b709c2) (w 0x2bbe2d2853508c5 0x11d457684e113d6 0x192436b4aed8b6e 0x29961368a6495e3)) (q (w 0x189a484c3db1211 0x248a204c40f0812 0x28a2579c56103fe 0x6dc30d4a2986da) (w 0x20f40098a7e95eb 0x2bde37d868094ff 0x117a57cc8a30845 0x2b86219814315c2))))) (q (q (q (q (w 0x1b0a57dc5b11165 0x2bec2c584990786 0x126c2824afd8aca 0x2c06199836695ff) (w 0x108a581c3d30845 0x14ec2344b0587b6 0x155c2d34b078736 0xf4c24d86c29613)) (q (w 0x193c43082249617 0x128c4cc827a961b 0x118c0e281549333 0x187c0b44b0f88d2) (w 0x2c4e44e83869623 0x7242794b158846 0x2c6618b8afa962f 0x25bc0c4826b0b4d))) (q (q (w 0x131a58dc1f103d6 0x17c07444c789ce 0x12d41fc8870963b 0x13a413685a6963f) (w 0x2c8e03780849643 0x86a58dcb1b0a35 0x1092592ca6b0a7e 0x2c9e1a182d7064e)) (q (w 0x2ca614984a50881 0xb5a595ca8d0f69 0xe12596c28104fe 0x792597c6c911ce) (w 0x51c111462f8c5e 0x524113414784c6 0x27ae4f584649663 0x2cd62a18b3388c6)))) (q (q (q (w 0x100e20282eb0805 0x1882202c3530849 0x14ac38d462181f6 0x2ce62578586966f) (w 0xe5259dc7210b39 0x1c6a59ec4231112 0xf6c4288559125e 0x2d062908930967f)) (q (w 0x116a5a1c2b10ce5 0x16725a2c4cd0566 0x26742134b478996 0x2cf25a5c5031693) (w 0x15f25a6c9310a42 0x174046486590ca 0x2d4625e858c969f 0x11825a9c3750719))) (q (q (w 0x28b44254b559182 0x12cc098844e945b 0x1a2614a868896af 0x2cea470c0fb11c1) (w 0x2cee42584cb129a 0x2d6642588811301 0x17925adc437089d 0x150c3c68799056a)) (q (w 0x147c22f4b5d8a8a 0x1a4c43186d30af2 0xf4c1b5884b0d1e 0x10dc2264b5f856a) (w 0x251c2114b6188e2 0x11c421b8b32928f 0xcac3254b638a8a 0x21dc42e84d10562)))))) (q (q (q (q (q (w 0x192e44b845a8657 0x237a5b2c5430289 0x28425b3c433052a 0xe22508c85d11d2) (w 0x2adc13d4b698d8a 0xebc1d98386956f 0x40c08282228767 0x2db621b854096d7)) (q (w 0x2a325b7c1f90425 0x9944364a8d87a6 0x29d43c04b71881a 0x1f3c23a84810f8a) (w 0x9fc14082d706a2 0x2dce36989b7050a 0x108a27dc4fb0b31 0x10343104b7581f6))) (q (q (w 0x2dde46982128c43 0x3d25bcc4e90b55 0x2df62d58b7b8396 0x10ba5bfc85d1271) (w 0x2e0e2e08b8186ca 0x16925c2c07d01e9 0x2125c3c54909c2 0x1bec4aa4b8983d6)) (q (w 0x2e3627385aa9717 0x1eea5c7c0a90425 0x67c09b47bb86a6 0xa141408a749723) (w 0x112e225838c9727 0x1a5a5cac3fd0b19 0x18f410947038e06 0x2e661188780972f)))) (q (q (q (w 0x1bea502ca050d95 0x2e6e14282830aae 0x84a5cec5651641 0x2d925cfc6fb0c66) (w 0x1b1c2224b658b62 0x2c3413a4ba18c72 0x2e960ee82789747 0x2cde2ac8b3704b5)) (q (w 0x113a5d3c2650b31 0x12fc09b4ba9895e 0x2eb631e82109757 0x7e45d7c2650449) (w 0xb5c20d83849763 0x217433588e712c2 0xa044a286c10d92 0x2ece142827f0506))) (q (q (w 0xd440ef8a5105ad 0x2d8c26484e10f9e 0x8c43c08bb30f82 0xe9c1d487b50f7a) (w 0x1e6c528c27f0502 0x8642274bb5845e 0x169458b85a8976f 0x19244824b178a86)) (q (w 0x2eee0a1862c9773 0x24542db894f0fb5 0x16f43ed87d71272 0x2ef614182810b6e) (w 0x14aa5dfc2c30735 0x18cc1084bc183f2 0x161c0888b9b1787 0x2e6e0fc84af089e))))) (q (q (q (q (w 0x1462573c4af15cd 0x6942624bc5837a 0x2f265bb8388978f 0x1f125e5c3350b55) (w 0x2f3e23a8bcd9726 0x2f460f183550a05 0x1f4a5e9c9190ca5 0x2ed43e24bd58752)) (q (w 0x23a449c8b930fb6 0xd44596866310ba 0xa0c14082310f02 0x140a5dacbd50f7a) (w 0xe8c3dc4bd783be 0x26dc16b4bb5976a 0x22342ce4bd98d26 0xa0c2068b36911b))) (q (q (w 0x7e45ea87bd050a 0x29444748bcc966f 0x2cdc54687db0d02 0xe8c3dc83a70f6a) (w 0x8bc3cd8bd50f7a 0x1f6c52887c4951b 0x217447489391726 0xe8c3dc82830502)) (q (w 0x2e6a528cbd50f7a 0x2cac1e185870a6a 0x1f5c2578a510d02 0x1e6c5d987c1151a) (w 0x2ef41d387b5045e 0x2ed43e783a30f72 0x2cb2528cbd50f7a 0x212c4c0866b0836)))) (q (q (q (w 0x1f0434386930daa 0x11ec5b98bcf0f8a 0x1ef41418a5108ea 0x1ed45da87cf17aa) (w 0x2e641d187b9074e 0xd8c02f808c8f6b 0x294612788c28f8b 0x18ba546c5b31739)) (q (w 0x29b2317c7c90eae 0x44422a47578b66 0x120e0ad84828f93 0x1f4a536c0fb04e9) (w 0x4ec0b447b58f6a 0x11445c8844c9657 0x9ca59bc53b165b 0x16cc2c34b7384ba))) (q (q (w 0x2aaa5c8c565095e 0x14aa555c4410786 0x7740b54b93841a 0x2e6e12e82769733) (w 0x2e7612e81cd04e5 0x16ec1738359098d 0x24009867c898f 0x22ba3f4c7e9001e)) (q (w 0x25bc4cb88af84d6 0x2ece0f881eb0312 0x249a5dac05f01c5 0x51c113825f0122) (w 0x107449149278446 0x9942ac89071202 0x2ef62a484629203 0x295c15a815f05b5))))))) (q (q (q (q (q (q (w 0x13842a4846a979b 0x2f560168136979f 0x2f6e227844d0336 0x12bc46185870a6a) (w 0x92456e4bdd8b7a 0x2ac2eb4bdf8312 0xf4c4cd4be18146 0x2f961bb85d897c7)) (q (w 0x6225f3c23d019d 0x161c0d18be9846e 0x1b9c1094beb8b16 0x2f9e5f380ee8dcf) (w 0x184405a8a7d0245 0x2fb631586290baa 0x13ca5f7c1910af9 0x8425f8c1cb067a))) (q (q (w 0x2fbe43188cf17de 0x1dec3b582b50c59 0x18b608185430a8a 0x11123b2c3a90ec9) (w 0x414108476b852a 0x16a43bd41018202 0x974081862d12ae 0x9ca081c55716d6)) (q (w 0xdac346462d8c9e 0x1dee1ed89308d1b 0x22a498c4990885 0x22b41ca4b6b86ca) (w 0x2ee65dc8696915b 0x2fce2708549138d 0x140a5fac22f0ee9 0x14dc1cd4bf786a2)))) (q (q (q (w 0xf4c43a4bf98b5e 0x2ff61a9842697f7 0x11945ffc3390595 0x1d4c46781009803) (w 0x132427f4c0397ea 0x1d741d38774980b 0x154c08186fa8ebb 0x41c08281010c66)) (q (w 0x1d741b58bf50ea6 0x40e2708b348203 0x4063ba81010ec9 0x4060808c030c81) (w 0x41618d81a50985 0x842083cbad0dad 0x1d763208753919e 0x255a3a9c7530c39))) (q (q (w 0x14dc1c647658c92 0x300e2af852a97eb 0xc9419085211271 0x30261478b60980f) (w 0x40a605c8d3070d 0xe8c3b0410388ea 0xb415541018202 0x40608087748ec3)) (q (w 0x19ba21ac2850869 0xa14338466f850a 0xa1614286748ce3 0x2fca33ac31b178d) (w 0x152457647758b66 0x2cce2a28b3295db 0x2a425b6c54516d9 0xf7454c44fd89fa))))) (q (q (q (q (w 0x2a662b28b189523 0x263a178c2f1098d 0x3ec48444c78912 0x263e0ed89989213) (w 0x2ae2195c4130655 0x16c457e49998a92 0x119c297846a9573 0x11ae2d88a9888cf)) (q (w 0x2f7254cc2fb1579 0xf7442b4abd88f6 0xcae1a2832a90af 0xe123abc54b0ead) (w 0x1243ce8be1127a 0xb5c16d83490686 0xb9249ec1010156 0x251257ec3c507a2))) (q (q (w 0xfdc5284b198866 0x2a8c29b844a94a3 0x93c1fe858b0b1e 0x14dc539838c8897) (w 0x93c4658aa30b1e 0x2e4c1c44a7387fa 0x2f1e08280e89727 0x7e45d64bdd8b1e)) (q (w 0x6e457a816497e7 0x29363ec8143149a 0x8c54d80910ba9 0x218410a8445044e) (w 0x187430d88cf10b6 0x46421987b503f2 0x111257ac1010286 0x59c5f986cb05a2)))) (q (q (q (w 0x117c3158af5181b 0x7e452684330286 0x4043ec848b0232 0x50c606845e8fb3) (w 0x19c437d4a4d8866 0xad4059821d0bae 0xe4c1ca8851056e 0x4043da885d10ee)) (q (w 0xdac14a829712aa 0x8745058384843b 0x47c10a421d86d6 0x282e511838492ab) (w 0x2e02511c5b51241 0x7c428e4af58b76 0x29ac0744b81896e 0x303e2718b32981b))) (q (q (w 0x232e2b383f11195 0x1112341c68314ad 0x26dc3638bcd979a 0x2604340868711d2) (w 0x163a608c43306d6 0xc443b04c138626 0x2bf260bc44f182b 0x4044c0838917c2)) (q (w 0x2e865d082149833 0x14a42bc89831435 0x18bc3184a1b8a46 0x11720f2c10103ca) (w 0x126c432462f9282 0xad422d463186a2 0x2ad24a0c43308b7 0x9342c74ab59032)))))) (q (q (q (q (q (w 0xfcc55a4c1b896e 0x1a8420a4c1d87d2 0xad41cb46a18bc2 0x295c5788226983f) (w 0x152c1bc839a9843 0x2cc100822686f3 0xf744c583849847 0x137a4c5c8631136)) (q (w 0x17dc0564c25836a 0xb72056c1010b92 0x309e15889610646 0x492614c18d0249) (w 0x13b42d74c2b8c1e 0x24060fc8900985b 0x2b2617c5b11241 0x1632618c0b3016a))) (q (q (w 0xfd42174c3387ee 0x6d42814c3586be 0x2c3413941ab8356 0x30de1328b0d83f2) (w 0x3940e381a117d1 0x71e07880ef01c6 0x8941118039016d 0x157c2088596816f)) (q (w 0x30e632c827297d3 0x12f42c34c3b8e2a 0x30fe29d838c987b 0x310621282fb0845) (w 0x13624c4c1011311 0x40453d44d98202 0x1bd608086f494f7 0x172209fc101027d)))) (q (q (q (w 0x40400145c98202 0x173608085cc8007 0x175a3cec1010f39 0x4042e745d78202) (w 0x175608085d48b9f 0xcba315c1010c55 0x404314432f8202 0x5ee080817a8c53)) (q (w 0x2b5a3afc1010ebd 0x4044634ad78202 0x2b360808acc918f 0x1b9a493c101124d) (w 0x4045f046e78202 0x4060808bec97c3 0xe9c5f6c39d0ffd 0x1fbc2de87ea9887))) (q (q (w 0x311e1d387ea988b 0x18662ea86190295 0x18aa624c5f50d39 0x173c3724c4b8baa) (w 0x24e419482b709b6 0x310c4fd4c4d9096 0x313e5f082e493f7 0x314609185d50c25)) (q (w 0x22fa629c543185d 0x10342ce4c5586a2 0x150c2a2882c98af 0x2400786b898b3) (w 0xb9235cc80b0026 0xec1908c5b8bae 0x1084011829b0122 0xe1c1c2839310a6))))) (q (q (q (q (w 0x1c8444d86911142 0x10341b5871b0e3a 0x317612f8acc8077 0xb5a62fc27504f6) (w 0x2c12630c3430562 0xc446094b0581f6 0x283429189909827 0x6940d180e898c7)) (q (w 0x26c1df80ce98cb 0x84c0108c5098cf 0x2f843384c518422 0x19ca634c2b5056e) (w 0x136a635c40b080e 0xa4462d4c6d835e 0x31c609d8a2698df 0x1192639c40d10a1))) (q (q (w 0x10c2314c7588de 0x103410e4c7788ca 0x50c4a1421d8ab2 0x2cc05a8c5a98f3) (w 0x31f62ac886898f7 0x116a63fc4a3118d 0x252c37b4c818a4e 0x187446789349907)) (q (w 0x28142214c858232 0x321e14a8c10940b 0xb5a642cc8502c9 0x1d4c0b54c89856a) (w 0x169a645c11903f2 0x2f542264c8d8a92 0x12440c18bd5889e 0x2cc1ca4c8f892a)))) (q (q (q (w 0x324e02080f49923 0x2cca64ac03f01e9 0x325e41a84950926 0x2b41e683df0ce5) (w 0x11d441a4c998b9e 0x61c0c181f5192e 0x11e40b68464992f 0x125424988350a8a)) (q (w 0x98c463416d992e 0x4860108120992f 0x2fda64dc2311069 0x21644254c9d8996) (w 0x9ca64fc85d10ee 0x4646424ca19152 0x8bc3d54c858286 0x73440c8c851947))) (q (q (w 0x5b63c8816d104a 0x32960b6822f191d 0x329e0fd81fd027d 0x2c6264dcc9b1949) (w 0x46440c4b19852a 0x326c41a4ca58422 0x28b615a8a2c9937 0x28c615e80b51461)) (q (w 0x32a62ad83cb0ae9 0x23a454aca950445 0x11ec0b64cab8c92 0x326c0c3818303ea) (w 0x5b641a8c9b02e6 0x5ce42e88e91459 0x114a0c1c32f0dd5 0x133c46341878556))))))))) (q (q (q (q (q (q (q (q (w 0x326e2498c52945b 0x1eac63c8b331049 0x124c118822f0f22 0x77c3164cad892a) (w 0x1e44658c861195f 0x20f41328231195a 0x145441888391936 0x326e248849302da)) (q (w 0x1eac64786ff1031 0x8c41178cad8f22 0x5b428a88311936 0x20620b6c4910926) (w 0x323c3d581df190a 0x20c4118822f0f22 0x5b459988250b7a 0x20f2248c4950926))) (q (q (w 0x50c41889010b6e 0x8bc3c887ab195a 0x124c59988250462 0x124441c816d092a) (w 0x8940488c50990b 0x5240fc8c790426 0x15644ab897713c6 0x218c391863d0c92)) (q (w 0x326e1328c7d0e36 0x20f42a288251946 0x202c2e188310b72 0x5b42488839190a) (w 0x4ec4ab47cb8f96 0x125624a849308ca 0x1254412826518f9 0x1c2443b87150c92)))) (q (q (q (w 0x16e441e855913c6 0x20c43e5822f0f56 0x20e4642880b0b86 0x323a0b6c16d0922) (w 0x8bc0b688190462 0x1246206842082db 0xdac1c2449586a2 0x1f2e460845a8b87)) (q (w 0x202e22089af05ad 0x231a41ccaf904f5 0x1c124d7c49f093a 0x1c1612d886d10de) (w 0x15d4436c9831301 0x260e48b8a1890df 0x1c7429286d108b5 0xad42658a191306))) (q (q (w 0x7e43ae8c789307 0x8bc3d58a198232 0x11ec3c888251032 0x974418848108ea) (w 0x15442a7883d0b4e 0x1206249849702da 0x329257cc1190421 0x233c63c882508e2)) (q (w 0x9cc327865110c2 0x1eac0ef81f918fb 0x1204118822f0f22 0x125c41e85a704ba) (w 0x5b42a785510926 0x124e61d89e28903 0x1d72020c0410511 0x209440c8c790232))))) (q (q (q (q (w 0x8c43c8847508f6 0x7e40b6848104ca 0x31f224bc22f0f56 0x7e424b883103be) (w 0x8bc3c887ab04ca 0x5b60b684810462 0x114a240c2950711 0x7ec10844978222)) (q (w 0x15460ff82228a9f 0x1e4620784d70b2d 0x1eae14a83cb15b1 0xad41b884110725) (w 0x4fe09f845e9033 0x209608a81d502d5 0x1112418c25d04e9 0x173a41ec11b053a))) (q (q (w 0x141256cc6290282 0x77c1394c3b83be 0x32162ae857698fb 0x109a647c2fd0959) (w 0xdc2e74ca387a2 0x32b61968884994b 0x32ce13382610c55 0x1bd265ac36b1315)) (q (w 0x20d237ac2170226 0xac074416d82da 0x117628f845c906b 0x5ca65bc0fb084d) (w 0xd242134cb98286 0x2d42e74cbb87ae 0x32fe12f8628997b 0x576139815d1285)))) (q (q (q (w 0x17fa518c1491461 0x2fca001c0b70006 0xa5444c45ff8232 0x3f45d248999302) (w 0x2e3c29489589983 0x331631e889b1987 0x18aa663c0ab0b9d 0x332e3138cc9822a)) (q (w 0x333619683230a05 0xe12667c0b50bad 0xf92553c29b154e 0xf9234ec5f50d3a) (w 0xdac24042e385c6 0x175c3d582e499a3 0x59a66ac2b719a7 0x1704528403d807a))) (q (q (w 0x335e27f882e94a3 0x5a266cc29105c9 0x15da614c1671852 0x26fa66dc489091e) (w 0x47410b4cdd8536 0x13b413689c699bf 0xac462d4ce18a92 0x126455d4ce3852e)) (q (w 0x316a55dc58f1546 0x339605383cd07be 0x5aa559c0191565 0x1bea673c0190042) (w 0x13fa674c48f091a 0x85a190c3210652 0xb440b44ceb8226 0xca42af82e485a3)))))) (q (q (q (q (q (w 0x1bea676c59d0b36 0xa446718c690abe 0x33be051836b052a 0x334e2eb8cd30ce1) (w 0x2ef2678c06f0089 0x2ef623784e1086e 0xf9434d82b10ba5 0x189c21a43e585fe)) (q (w 0xf741e58672886b 0x33ce2ae857a8d37 0xe12170c2e105c5 0xc042be42e399b2) (w 0x33d6110827299b3 0x33de14882b719c5 0x33e607a833d0b5d 0x59a01ec0370079))) (q (q (w 0xf41cb80390066 0x9d40ee80fe807b 0xf40898cb304e6 0xb94313860d17c2) (w 0x31e42ca84608c1b 0x138463a45958286 0xb6a63ac549086e 0x118267dc2b70092)) (q (w 0x14d42264cfd8286 0x33960508ce499ff 0x34062a484ed1445 0x2822681c46f0899) (w 0x12f409b4a098166 0xc8e19182d69a0b 0x622681c4371a05 0x5b4124418982da)))) (q (q (q (w 0x265e0b689968493 0x224a494c16d1251 0x5b4495489382da 0x29a60b68a689257) (w 0x3a004c16d0011 0x5b4009400f82da 0x1d5e0b687568027 0x2b0a572c16d15c9)) (q (w 0x5b458d4ac382da 0x2fae0b68bea9637 0x2f7a5d9c16d1765 0x5b40e34bdf82da) (w 0x71e0ff86fa82db 0x137429381b90445 0x341e0a18cfd08be 0x33da0e3c55d038d))) (q (q (w 0x98c3154d098f6a 0x343644d89809a17 0x163418d8c650985 0x159412780e9158e) (w 0xf7e1ef86a09a1f 0x3322688c0130cfd 0x3c35a4cc98baa 0xc8a689c0090026)) (q (w 0x220460f4323864e 0x34565f78c509103 0x345e00480130cf1 0x2de268ccb2114d1) (w 0x346e4958b7984da 0x3d268ec26d0311 0x16ba5f3c07b17ce 0x232629c82031192))))) (q (q (q (q (w 0x84268fc057005d 0x3c6884d218a46 0x6341394d118012 0x15e2691c21118a2) (w 0x9c42824d219a42 0x2d415b839684e3 0x349e5f880f49a4b 0x6242a4826b0b56)) (q (w 0x9b45be4d2994d2 0x34a425e858896fb 0x16d42b28b7d1256 0x34b613685aa9a57) (w 0x30b2697cd1b1475 0x922616c54904da 0x78c0274d3184da 0x34d626485aa9a67))) (q (q (w 0x221a694cb7d1a51 0x346c5634d378492 0x2df44954d1b8b66 0x34ee03980849a73) (w 0x62269bc5b51a6d 0x62269ec1e903de 0x39402e8d3f8182 0xe226a0c24901d2)) (q (w 0x105417f86a917c2 0x48a6a1c3af0d42 0x1e40224d458c1e 0x3c00a414d829a) (w 0x25f200ac0090026 0x2fc0b6497d81fa 0xede2ad83b69a8f 0x34da6a4c11d0421)))) (q (q (q (w 0x34da6a5c3f716fa 0x1940174d019a02 0x353e2da8d4a9a9b 0x137c61282631285) (w 0x34061fb8d009aa3 0x52c315825f1285 0x35565e880fe9aa7 0x316a68bc00f1a2d)) (q (w 0x6c40a54d57853a 0xb8a0d8cc231412 0x29c0508ce50bae 0x52e0da814a85c7) (w 0x9fc637c29718dd 0x356e0088d469ab3 0x2a9a601c6711805 0x357642d889b0866))) (q (q (w 0x31b62cc8c6d04e5 0x17046afc359085d 0x2a2e54582729ac3 0x28c05585cf0d35) (w 0x33fa6b1c389070a 0x33fe59c847d095e 0x52e4a1814b0b39 0xa5463785d71805)) (q (w 0x225c52b4c03852e 0x30042344d65983e 0x225c60f447988f2 0x18841ea8b12912f) (w 0x2fc40794b1386d6 0x1e943418a1c9803 0x259e44d89669acf 0x1bf26b4c4e508c9))))))) (q (q (q (q (q (q (w 0xd8437e4d6b87d6 0x25bc4574d6d86b6 0x3f45fe48af8312 0x161c186842e97fb) (w 0xf8e2b285b507c6 0x33b24b3c9671301 0x175c44d885b154e 0x166c05386ad0a3e)) (q (w 0x264c206803b12d6 0xdac1328b130c42 0x214a01dc0fb07aa 0x2602310c40d16e2) (w 0xb8a4b5c36b1102 0x170459c4d6f8822 0x35ce25e81889ae3 0x31ba6bac1bd01e9))) (q (q (w 0x21b42bc4d778166 0x26564ca89ec90db 0x22ba10ec3d30439 0x1c4c4ca48af932e) (w 0x126c34388e70d8e 0x28c42eb4d799302 0x30c2518c84d05ca 0x3ec4b34d7b8042)) (q (w 0x113c18984c492cf 0x173c6354d7d88a2 0x259e1ea89669aff 0x307c16b84071aed) (w 0x349415a884b109a 0x196437c4d8186d6 0xc8c00c8c989b07 0x239c4b082db1302)))) (q (q (q (w 0x1b04364885d0cd6 0x1a3422280b3016a 0xdac21982b516ce 0x130c57d4b67852a) (w 0x2cbc22244c388d6 0x326644e8980965f 0x260444ec89d0929 0x125444489389b0b)) (q (w 0x361e24d880a9113 0x362615e81490455 0x28c642e88e91461 0x4a63fc4a118fd) (w 0xe126c5c3eb07ea 0x360c13c46c58d8a 0xcac3318c609b07 0x2aae55583849b1b))) (q (q (w 0x22426c7c1ab0c31 0xa546bc4d9182b6 0x365623388289b27 0x16ba41ac8350555) (w 0xadc5174d9789e2 0xaac4944a2f9a4a 0x29965328a689b33 0x25343698721141d)) (q (w 0x104c26b83930d26 0x2e1c4144a0f8576 0x13ac2a48a229b37 0x35aa511c6fd1052) (w 0x25ac6cd4d6b87ea 0x366e14a86c492d7 0x8926cec1c11ad1 0x1a4c32486d31902))))) (q (q (q (q (w 0x922640cc1f0d2e 0x1d5468c4d9f951a 0x1a3c44d8b929b43 0xa541b58c1f0d1a) (w 0x834222468d8866 0x226c42d852b0712 0x25346928d62841b 0x190432384131136)) (q (w 0x7e413282250e32 0x368e08f88d89727 0x1a6c17285cf17c2 0x25826d2c3cb07ba) (w 0x104c158825b122a 0x2cc05a8da5122b 0x2e4e1b58b929b4f 0x16ec42382950fa6))) (q (q (w 0xa541b58da69b53 0x1b9c1338a8a9b4f 0x18f410b8cdf023e 0x2a2e328871b0d16) (w 0xdac4368da71b51 0x16ec42385590fa6 0xe243df8a8a99bf 0x207466f8d909517)) (q (w 0xadc0518cd299bf 0xe5c1c484410642 0x217445586950de6 0x47c384870f0e22) (w 0xa5447c89e30d1a 0xdac24d8a0307ba 0xe5c1908cd48d1b 0x216c42e88e70dde)))) (q (q (q (w 0x28c05586c10d92 0x1a3428f8b690882 0xdac14a8a0307ba 0x1cec027468d8936) (w 0x35e46d285e9184e 0x844055843d0b9a 0x1bec48c86f30426 0x1c3c388863d10ba)) (q (w 0x56c4f187150e12 0x36440fc836b0fa6 0xd1415889b2887b 0x280c2208da50d92) (w 0x147c24d836b052a 0x1a3405980b5087a 0x20fc21ecd910fa6 0x1a36422881d19be))) (q (q (w 0x29e239dc4c908cd 0x8c434648f9856a 0x358c01a8a248d1b 0xb5c16d834509f2) (w 0xad42bb85790706 0x26dc34788631136 0x13e61b58c1f0d26 0xb2a4d9cb4518dd)) (q (w 0x2fc42d74a7989d6 0x307c3374cd381ea 0x1044295894d0ce6 0x190432382910826) (w 0xdac1128b930e32 0x2e4e132855903f2 0x226c3698b451ac5 0x1a3c349851f0292)))))) (q (q (q (q (q (w 0xad460f84f91382 0x26ca5a2c1f906d6 0x147c2ad81490da6 0x13e45a289c10d26) (w 0x7e41b582b5183e 0x233c68a44f98146 0x214c15886a09367 0xf2c319885d072e)) (q (w 0xdac2e8821307ba 0x17a45e8804e968b 0x17344b08c27065a 0xe2414b8ce318de) (w 0x21744db86f311ce 0x10542e786a2984f 0xe5c4298d250562 0x98c08046a386d6))) (q (q (w 0x2fbc1128211150e 0x1a3c324863d10c6 0x2e2a66ac1f90d2e 0x214c3518c69076a) (w 0x348a1daccd5072e 0x31ba5c5c6590c7a 0x1c546b18a5d0796 0x2cc48a8b8b0d16)) (q (w 0xdac1328b93016a 0x324c53c4cd583f2 0x4ec12e846508d2 0x1a5c3248227044a) (w 0x15241c783cb0d46 0x20a421b8473076a 0x2d1427c80a30156 0x335442381f906d6)))) (q (q (q (w 0x56c6c884390fa6 0x25840ed8ccc876b 0x18f442e86f718a2 0xb5c33686630cd6) (w 0xe0c17283450562 0x36440fc815b17c2 0x18e4613863a89f3 0xf2c27c82130c66)) (q (w 0x7e40ad836b07ba 0x1bbc60244f99b22 0x152421b847308c6 0x20a44cd84a10696) (w 0xac415a8cf705ca 0x1bc2351c7d3055e 0x2f446288a79912a 0x1bc0c487310316))) (q (q (w 0x1f4c0ad8045029a 0xa946a6414d8eee 0xb240a687d5168b 0x10e40b8816f08e6) (w 0x9745c586d682df 0x53409d8c9508c2 0x1f4c0ad88290592 0x11a42d08c92829b)) (q (w 0x152421b815108ca 0x2d120a6c439029a 0x5bc0a687d5025a 0x351c06080c30dfa) (w 0xcb418f8d6b02da 0x20fc3bb8419082a 0x34520a6c8470b76 0x5be34b868f0c7a))))) (q (q (q (q (w 0xe3c351814d12c1 0x5bc2e88be10d52 0xed405a80b309f2 0x335442385bb107e) (w 0x7e420c89910e96 0x56c6c884390fa6 0x14141aa80fe829b 0x314425181db131e)) (q (w 0x1c54388863d0de6 0x182c0a6855b0af2 0x13e42e880ab0b9e 0x20fc1da80b50166) (w 0x56c66a88470b76 0x26443e984390832 0x1a344228d9103f2 0xe041d5414d8462))) (q (q (w 0x5360a6816f871e 0x14ac108843b0aed 0x21b20b8c8cf10c6 0xa545b444159b4e) (w 0x1a360548b128b43 0x2702589c36b16b1 0x2d1615b8a2f006a 0x31ac630885f10a5)) (q (w 0x2ac5f085cf15fa 0x325a5acc3d10146 0x26dc1128c6104be 0x1a2c343811d0c92) (w 0xf145ac838911b2 0x7e414a8b4507a2 0x234c5c7411d86d6 0x2d160fc895911a7)))) (q (q (q (w 0x89a0a6c2310299 0x2bf41c24b598276 0x2e5c34b4b6998de 0x21744db8d80980b) (w 0x231a613c6810d0e 0x212a64bc3dd0796 0x192a4f7c35113de 0x260c15a884b0a3e)) (q (w 0x337e265840d0c97 0x2e4c11281710c81 0x9940fc855906d6 0xdac20a8cd482e3) (w 0x1f4c0ad81710ab2 0x1c020b8cd91108a 0x2e4e0fc841591a6 0x1bf2342c26b0d09))) (q (q (w 0x5b421780c306b2 0x20a266acc350eee 0x1a1c23b86c7153e 0x10e414a898105e2) (w 0xbc4259881c85e3 0x10a427385190932 0x34f466a83c31ad6 0x2df4342818906d6)) (q (w 0xcc2178c777101e 0x6cc1a28ccd09aa 0x18ac33986a303a6 0x17542e782910ab6) (w 0x2f841c28579150e 0x1bbc47387150156 0x18f444a85df0c82 0x314427c89b30c76)))))))) (q (q (q (q (q (q (q (w 0x20741da80b3016a 0x62c178883f087a 0x56c5be86850312 0x211c3bb87d3029a) (w 0x2e4c3a581f902e2 0x5361b58d91108a 0x253a0b8c41902dd 0x5320d9ca5d10f2)) (q (w 0x2f220a6c23102e2 0xf4c6c942f1852a 0xed62a284788663 0x10f647c88dd168d) (w 0x306223cc2af0e75 0x318426ac9a3056e 0x177e6aa827889f3 0x7e414a836b1791))) (q (q (w 0x1cee4dc87b68d47 0x260a43cc1f91791 0x21e463784110abe 0x283c64080b50166) (w 0x2256132836b0996 0x218443b86150295 0x85414b86330b9a 0x237613281f911b2)) (q (w 0x84a01ac03505b9 0x158c12f8d8917c2 0x357429582e50bea 0x5342b9836b119e) (w 0x158e2198d9103f2 0x97c22c89af0a01 0x8940a38227072e 0x158c320868f0dde)))) (q (q (q (w 0x7e41b5840b080e 0x218431644599b22 0x98c66e88c68ac7 0x226c6a48b0d04be) (w 0x1f0a2fac1f9119e 0x97c13185af135e 0x1904377822504ba 0x116441485490bea)) (q (w 0x1f4c1b5840b080e 0x7e40a688470aca 0x3f44fa44599b22 0x1f0e2f182728c5b) (w 0x1cc44d9c0750115 0x1bf43e181cd03c6 0xbec0b6842d0186 0x260434e82f70606))) (q (q (w 0x203c3bb87d31136 0xd2c17249b981a2 0x1a8c4d189f597c2 0x1a3c1128d250722) (w 0x10444dc86410cca 0x1f4c2b9836b0826 0x20fc1328d9103f2 0xfdc2da88470b82)) (q (w 0x177a54fc80f029a 0x196437981d309a6 0x248c391871f0c32 0x173c3058265116a) (w 0x26e417089808bbf 0x52a4dcc0d11136 0x26e4586c6410e36 0x1a7c30a85df0abe))))) (q (q (q (q (w 0x1a8c0558be10b9a 0x1c6421e80b50166 0x1f4c2b9836b153e 0x20fc1328d9103f2) (w 0x56c2da88470b82 0x203c0a683f701a2 0x1d2c0548bc8887b 0x7e41b58295087a)) (q (w 0x3494691443d9b22 0x191c430894d0c9e 0x7e40ad836b044a 0x364405188cf04ca) (w 0xb5c33384fe9373 0xc0c17d85930ccf 0x19c417283850a56 0x2d41c88be118de))) (q (q (w 0x104c0fc836b1372 0x3644051889b0822 0xc0c17d86668b27 0x2f8463782e5070a) (w 0xad42658c81016a 0x36441b580a30b26 0x226c208841304ca 0xe1c148869c8b27)) (q (w 0xdac44d85930712 0x1044209814d0ae6 0xb5c4fa88788ccf 0x2824692839118de) (w 0x1904332868f044a 0xdac20984110cce 0x199e1328d9103f2 0x186438f86f30355)))) (q (q (q (w 0x185413289570296 0x34cc282414b8b9a 0x19144db86f305be 0xe1418182fb0296) (w 0x226c0fc8c0305ca 0x2ac2e485e717c2 0xac44a8814a85f7 0x56c1b582fb068a)) (q (w 0x99438c80b3016a 0x157c5868d910156 0x2ac2e685df0c2a 0x2d46c881f902b6) (w 0x99459d87190166 0x160c41a414b86d6 0x444227893f08a2 0x10dc239814b11ba))) (q (q (w 0x2d40598b3b1052 0x3441fb86670e32 0x1f4c6c8836b0702 0x56c13285c1107e) (w 0x207440785b5108e 0xe1a17dc14d087a 0x28246928c6f079a 0x218442e832b11ce)) (q (w 0x2e3c5e486330c76 0x99417d874b0152 0x16d42e08847107e 0x1f4c0a6836b101e) (w 0x47217dcd9103f2 0xdac4c08c19016a 0x309c6a9443d852a 0xe4430a845903a6)))))) (q (q (q (q (q (w 0x34944d185cd0baa 0x18f442e89b71a92 0x1a2c34086870c92 0x56c1b5840b087a) (w 0x28c1a881f90fa6 0xd221ecd910156 0xadc34989c1136e 0x301442940359a4a)) (q (w 0x10641d5445983f2 0xe3c1c082fb0bbf 0x185614d8d5685f7 0xe241c383e5072d) (w 0x233c44d894d171e 0xdac11286410c8e 0x354427f43e583f2 0x1b0c21986410dde))) (q (q (w 0xb9424e829b0d8a 0x1b163758afd0f9a 0x2f842eb829d1b45 0x27241e88cec853b) (w 0x226c4a68723070a 0xdac32086470c92 0x1c0e3818852906b 0xd5c07e88a50c59)) (q (w 0x18542918a8a927f 0xb846a1461583fa 0x15cc6c8836b1302 0x34044148881029a) (w 0x1f4c0a6836b108e 0xb863a5880f0eee 0x13c63681e3186d 0x1c8c55382df0a3e)))) (q (q (q (w 0x216c6ae89b70c9e 0x191443086491136 0x99417282250c82 0x179c17084130822) (w 0x2f842e4869f0dd6 0xd0414a81f9006a 0x2ac3a583f7085e 0x56c1b580a30152)) (q (w 0xbec3e9814d1b22 0x7e41784035901e 0x36441b5803505c3 0xfa41f986fc806b) (w 0x255c47c8d8e85e3 0x23a437b8847107e 0x19ac6a78cd50c92 0x2d416b866d0cc6))) (q (q (w 0xfdc14a842f0682 0x28c05480ab0e96 0xe443bb87d302b6 0xdac407803505c2) (w 0xd617d814d1b22 0x47421e896b107d 0x103442385650fa6 0x4766c882fb029a)) (q (w 0xaf60a482bd1381 0xb8612f82631895 0x4766c8811d0d45 0x20a443e814709b9) (w 0x1b14423883f170e 0x1a2c340864911d2 0x2bf4172829b070a 0xa740fc87d30dd6))))) (q (q (q (q (w 0x4741c880b50166 0x102c20388470aca 0x36441b58035081a 0xd617d87d3029a) (w 0x52a08ec2cb08d9 0x20fa0a5cd910152 0x1f4c423814b19aa 0x5341fb803505f6)) (q (w 0x364440780a90e96 0xa763bb8d4e806b 0x3644054874b006a 0x364201ac80f029a) (w 0x2bf201ac0350d46 0x15240a2443d97c2 0x179e12f8d0a88db 0x20fa01ac1710069))) (q (q (w 0x2ec43208cd50b26 0x2a43a587d307ee 0x36440a682fb006a 0x164c6a788468b27) (w 0x5346c880a90e96 0xf922c9c80f0eee 0xf7a1f2c41104ca 0xe5c1d98387064e)) (q (w 0x18cc31d885d11ce 0x34da1efc74b171e 0x2df41ef869f87ee 0x164c0fc83e5108e) (w 0x1f4c2b98d9106d6 0x203c0a682fb0eee 0x35c41af8ae287bf 0x199c41f43e59ac2)))) (q (q (q (w 0xfdc14e8cd5108e 0x203c3e980a90e96 0x36440a682fb006a 0x34a42b28c3c853b) (w 0xf0c2098cff108e 0x239c1d9838718de 0x2f2414782130c76 0x7e405a80b3053a)) (q (w 0x1f4c6c8836b07be 0xd440e82fb0eee 0x352c3a5429d829a 0x99431e8847171e) (w 0x1ddc42987030d2e 0x15a469e43b383f2 0x12bc1f28d710a3a 0x52a1efc77708fa))) (q (q (w 0x2f220a5c29d0fa6 0x11cc0888451051e 0x225441488dd086e 0xdac1ef883f0296) (w 0x2d40fc87d302b6 0xa7440783b30166 0xbec6c88035103a 0x302c5c7414b829a)) (q (w 0xf0c1fb874b0152 0x161c0d18d28853b 0x52c42385651172 0xdac0fc829d07be) (w 0x207417d87771b22 0xd6407814d006a 0x9240c484bd1165 0xd20a5cb7d0d0a))))))) (q (q (q (q (q (q (w 0x6c10b403582e2 0xa761188034829b 0x175c6308afd0841 0x226c00d89b70d5a) (w 0xe2446c873b0d0e 0x116405980b506d6 0xd2c34e42fb86a2 0x198c16b83b3870a)) (q (w 0x132c32543df8d02 0x226c4db84d487cb 0xa541b5868f0d26 0xa542eb867088b3) (w 0x13565e48b9f052e 0x216c10685571555 0x9242c5420d9136 0x25042648c2e8b27))) (q (q (w 0x10cc14a820d0d9e 0x832325c54306d6 0xaaa106c433052a 0x23a45264667800a) (w 0x1a8e4ba83948d3b 0xe4a15ec0b50579 0x218442e88e90b2a 0x46414a88d68b2b)) (q (w 0x217467b89388e07 0x2f2426a86330abe 0x1f1a26ac36b0426 0xe146018c6f0e36) (w 0x23541c3487d95fa 0x22e60fc8b769103 0x270230fc61f02d5 0x270246ac141056e)))) (q (q (q (w 0x1194231813b055e 0x13bc19e894891b3 0xdfc0e48b7a89df 0x23e664c842091bb) (w 0x226c57e86ad0929 0x24e415b8c1917c2 0xdac1a88d8d08b2 0xd4c46d4941852a)) (q (w 0xdac44e838692a3 0x11d423d8814913b 0x1b04312869c92d7 0x10cc08c84430d96) (w 0x25d61b58d848d3b 0x216c4db86d31799 0x24e4219868f0d26 0x1dfc3d187a5130e))) (q (q (w 0x1eb24d1c2b506d6 0x26e63d387a319be 0x27263d289871821 0x2c3a46ec4ef11b9) (w 0x149c46f49f597fe 0x287a381c7031517 0xe4c0b382af0276 0x18cc31c885d0b96)) (q (w 0x46414a8702953f 0x269e53589a68e07 0xf0c2c08c090709 0x2a9e2b3858a94d7) (w 0x2b8e16d885f12c1 0x1a8a586c0790311 0x1d2a351c0b50282 0x34142284b3b87aa))))) (q (q (q (q (w 0xf0c55d4b47889a 0xa5444d885b1302 0x2e7e1f8858a96f7 0x139427182f50311) (w 0x14d42b385691666 0x29fa5e6c4b5096e 0x62253fc4e109c6 0x9ac0c44bff896e)) (q (w 0x1dd467084b7180b 0x2f342c54c0995f6 0x1452605c3c30b1e 0x285a608c4b7032a) (w 0xabc5bf4a1783d6 0x30c03386fc96ff 0x26f261bc0e501d2 0x9944838275116e))) (q (q (w 0x10dc60b8b60987b 0x2f6c51d4c1788f6 0x16f4257852d0a5e 0x97c0804bdb88f6) (w 0x192463c81471846 0x22043458113022e 0x50c0fc836b070e 0x22cc59082489103)) (q (w 0x113a625c4af0aca 0x16320c9cbd50326 0x4fa636c56707e2 0x84c29381fd03f6) (w 0x1994473893c827f 0x2c6410682b50d92 0x2084416883b060e 0x13620fec7b506d6)))) (q (q (q (w 0x2c662cd859704c2 0x147c2b084d908b5 0x1b4c3908ceb1632 0x25341e883c50c7a) (w 0x212c31b86970d26 0x1c0c3e0896b056a 0x1a2226cc40d06d6 0x220440a46898232)) (q (w 0x9242c58c090786 0x150c5a287431642 0x205c3b488210aca 0x1ed42de836b0e06) (w 0x1da460488209633 0x23bc3444b218b7a 0x23be2de8499179a 0x159c4688a7f1665))) (q (q (w 0x22cc2c4874f0a6a 0x16f41b58b2111de 0x221a477cb190152 0xdac34481fd0786) (w 0x2c861358d1c910f 0x1da44108543028a 0x16f424c84b7110e 0x22cc0fe48879632)) (q (w 0x16f447781fd910e 0x2fcc36548879632 0x23be08c8295088e 0x1da44108d9f0e85) (w 0x3206293821097e7 0x1a2c57e863d165e 0x318467d8c190bae 0x23bc36d84890cca)))))) (q (q (q (q (q (w 0x1ed41b58119052a 0x2fca477c0a30156 0x2a447788210a86 0x11d40fe4bf39632) (w 0x16f458c8bf3110e 0xdac477870283fb 0x22e645c8874910f 0x24142ce813d1899)) (q (w 0x1a04324885d10ee 0x2ac5f0887d0d16 0xfc455a831f1172 0x115c5e6858b0786) (w 0x1a8c132881709ee 0x23441b5840d03f2 0x2cc2de868d0e86 0xad45dd487d8c42))) (q (q (w 0x14d46078ab49633 0x205443e858918da 0x221c3a188d11632 0x7f434687b50b7a) (w 0x23bc58c896a90fb 0x13660fe887d09b2 0x7043558b7f0089 0x27407684210cf6)) (q (w 0x279406d80570682 0x1cb403981eb010a 0x924206895d01fa 0x26dc49e40db8ed2) (w 0x24e434786931136 0x2f841c18afd0562 0x18840598b1909aa 0xdac20681f90d46)))) (q (q (q (w 0x14f429d80da81db 0x1394076896b1666 0x99458c8249102a 0x221c40b87690e86) (w 0xdac0fe868d09b2 0x12dc6d040db8f6a 0x16f42b2854315f6 0x132409d846683fb)) (q (w 0x26f42ce82af120a 0x192442e88771272 0x994206868b0d02 0x1354605898089ab) (w 0x1ecc4d187a708ea 0x10642de836b03fa 0xabc40541fd8f4a 0x14545e783410932))) (q (q (w 0x6240de81c113ca 0x1dd42188c11046e 0x16f423a810309c2 0x359c6bd8d6489b3) (w 0x27240a18b6707aa 0x1ea43da836b0f4e 0x26d4555453b8f4a 0x119c29a84310276)) (q (w 0x2b8c27282af1666 0x1cdc00c811b0492 0x2cc50e803b1862 0x103431084d5016a) (w 0x14ec23a84d90f66 0x1ea43d2898703fa 0xdac3da80db0eaa 0xf0c344403b8b7a))))) (q (q (q (q (w 0x159457d858b0932 0x118c199851281b7 0x1ae424c843109c6 0xf0c1f88689165e) (w 0x35a20fec2950232 0x1ae40c4833b13d2 0x14d42b38569096e 0x7f42c5858f15ca)) (q (w 0x1d0446887670a8a 0x16f41b587030152 0x99450c880708ea 0xdac2de80db13fa) (w 0x136440341fd8752 0x16f43b388130c96 0xec0fe83a9052a 0x25142188d6889b3))) (q (q (w 0x201c363854508ea 0x844526813b0c72 0x1d040fc89570492 0x187432081190ece) (w 0x13641d486db0d9e 0x1c0c14a80a903fa 0x20120fec03b06d6 0x7f601d81fd0752)) (q (w 0x7f426cc3a90f45 0x304c3b0403b8076 0x28ec29a844d089e 0x7f623d84af0b7a) (w 0x3f439780731711 0x20b4206826512ba 0x1d1412480df1896 0xf0c1b5876d168a)))) (q (q (q (w 0x1a2631e8b6e8a77 0x10c4088810708bd 0x341a083c44d08aa 0x192442e88e9109a) (w 0xa3c1c2868b0d02 0xaf45f086eb020e 0x13dc1b581f90286 0x1ed423d83c3095e)) (q (w 0x14ec15a88b91632 0xe040fe85bd0786 0x204c2ca86808a77 0xa3c3a08c4b070a) (w 0x50c44081070152 0x202440382b503f2 0x14ec3da83a90ece 0x305c1e1843906d6))) (q (q (w 0x2f6c23d84af157a 0x1b52083c3810b7a 0x33f41a0828f1362 0x66c264851d08aa) (w 0x312c1298c11032a 0x2c643d98145046e 0x1e9c3ad83a90f46 0x305c0fe81070eaa)) (q (w 0x12bc23d8abd17b6 0xee2de83810076 0xc7c2c585671a2d 0x2d44c08c190786) (w 0x30243cc862109aa 0x1d443c785bd11a2 0x2d1439a82950f02 0x20d4482410786d6)))))))))) (q (q (q (q (q (w 0x188405a8be10c32 0x28c3cc863504ca 0x2f240d48a8d0156 0x115c2a281070492) (w 0x1e043a8878f071e 0x2d1439a81f9052a 0x24e43cc410786d6 0xad4106864b0d1e)) (q (w 0x11d4083420d86d6 0x41e2de820d0f1a 0x41c129c3a90f11 0x1f407741078efe) (w 0xffc1f882491a2e 0x1e245a2873501ba 0x1e2c55e81fd0752 0xec3bf8751020e))) (q (q (w 0x306201dc36b0702 0x19ac4738c6119f6 0x2512083c29506d6 0x18ec14a86c91902) (w 0xec1194107820e 0xf441e28ad68077 0x1356206863719d6 0x135410985230f21)) (q (w 0x14ee2378b5a89ab 0xf2325cce10491 0x1b265f0862510ba 0x21743288cf510a5) (w 0x8444858633119e 0x1bae0fc811903be 0x5042fa861d12a5 0x101c3628be1016a)))) (q (q (q (w 0x1ed41b586eb0816 0x1a3c01e45f583be 0x103437546c58c3a 0x1b6c32882728e5f) (w 0x1ed45f082e50536 0x50431f8bb08ec3 0x77c1328761016a 0x1d862b48d728c7f)) (q (w 0x202e25d83ff0b0d 0x131a41ac8dd16c5 0x21f65eb850105fa 0x2c3a45cc8bb18f1) (w 0x270421b8545055e 0xaf405a8141100e 0x1d22477c7890062 0x1dcc1b58b450296))) (q (q (w 0xe2414b813e9217 0x206c4858842827f 0x1be249ec36b0e06 0x252c31d46898d12) (w 0x12642c38b6f0786 0x20842b286890a0a 0xd440ef836b0e06 0x252e00289f4928b)) (q (w 0x226c1c4828f168e 0x2d8c2648bd70dde 0x15144a28471086e 0x25161a8836b071e) (w 0x1a5c263863d19d5 0x212c26683d1078a 0xdac381857313de 0x34c44e3496b8f6a))))) (q (q (w 0x20b43a2876d15f6 0x1264264896b18b2 0x251434485050a06 0x24f41a881df11c2) (w 0x242c443881a8d13 0x20ec2fa48879086 0x238c21e45f59042 0x1bbc67d8c610842)) (w 0xa5436d86650d5a 0x242e0ef83510f6a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,767548818697306953360269688836),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(19,130868728892618215167950853),(26,1116985623434682453),(29,9335137967774550909013),(30,103374078441400680801665031),(32,126457663250575),(41,15385147562957692182545),(59,936862533759131793),(75,1270064574820999191),(76,124824616366432827151122451),(86,19949194611137382822494212),(91,11438233373679492153362),(93,1139540462862303411),(109,42540468506039161555984044255034646569),(115,990895284665163916),(118,2576128492271973256371948245917737),(128,3456759802112935745219127364654724322785640452),(129,1148554810352263394),(130,131957302001805),(131,2150185511194673953719776975331364),(142,609138438938087858917432672390),(144,10773132750418941878293),(145,10773348923201055662084),(146,10773348927599370608644),(155,810742502202318980),(156,1026915284316102788),(159,32704890681208193407580510094689386435977228394516),(162,1153061709319946430),(163,170431214927919),(165,9445881522747860074653),(166,1387137823630499845),(170,95668787273862),(171,126455515512999),(172,126455515504774),(174,11807312357147015454757),(182,120957151977626),(183,136354474942549),(184,136345952116821),(185,1860043277261791270),(189,1751958533056086060),(193,1652879341253935148),(195,71335072983978957992132740),(196,102266259734690),(201,71335183677961894102442152),(213,1657386790648406055),(216,93702598165064095688187910),(217,572025878663102551),(219,227053312294950),(227,1860055372158091323),(242,18610368442077862137924355328336510980),(254,9335174030110769184956),(260,102266662445202),(262,348491185613143654847008538520232583929896),(263,169328347742228),(270,572025878663061589),(277,31133049957879183223078934),(282,15385134030717125541914),(287,1108009767241474203),(288,436899744141541393),(289,9224227824150620029085),(292,1139514621251829917),(297,136900472733736),(298,1135011022027194523),(299,138551150149788),(301,210015244755038),(312,13577312604387119980577),(315,238048428556320),(318,80273342496835),(322,216060880781411),(323,887298196832829572),(324,126457663250566),(325,950348591616016516),(326,124804368744580),(334,92915846799445),(335,11953940565911115702276),(340,125358554316997),(341,116561924366468),(342,125358017388676),(350,463918595878305799),(351,12027736550504854511622),(356,126458200178887),(357,117661570228358),(358,981902380739747986),(360,10920792285145970581542),(368,32038969473756369778688004),(369,56494339979131811446129343967487238150),(370,15053020595190753755202),(372,923326993851793540),(374,932334193106534532),(376,1139547060267884750),(377,986377388634980484),(378,119860593524899),(381,18777495616068704370072242432745316372),(387,1144039658134085701),(395,9445872513899875115196),(400,1657386792527716423),(401,180326282944580),(402,115465402853049207104331808),(405,1860056472676393039),(407,1842030525603495980),(408,4612194980717128228946),(444,140202431144134),(447,1144046262788145326),(473,31058292593309239977005590380846243190641512693788),(474,75264155684703894810968198),(475,126035128804232467466305562),(495,37635049961298303108922172128069503263896280514588),(497,9408979020254294057180),(498,4685981958111276752978),(513,1135030266232471708),(514,1585320401456857105),(516,122408425186410819356295234),(522,4612068869479248314397),(538,262474119626695511910847709250),(542,2150175606465360032561456377667590),(549,9445872502353392214173),(556,56992800504789462724704455184754425909),(557,1612349146651181143),(558,1612356293946564646),(563,1071984270166769830),(565,1148557009912176828),(566,1153061709319823550),(572,1044962118283944007),(576,1531279404348096532),(577,1117020816129425449),(584,12987079838376689066064),(585,4612235519711112577072),(586,12987079847173117673559),(587,1062975421309026341),(596,13429734148748914294828),(597,13429788193594314162220),(598,13429788191944442740780),(604,633898146676441616215547707565),(609,77078356174462170833584300),(610,1135039063399170220),(611,307042076661112988414421516332),(618,285874471558487553181172017540643035543290834321743892),(620,136901278040116),(621,13503521126143398363182),(622,13503584177088541343790),(623,13503584176538181550126),(631,139654017638607),(633,1080995317645164718),(634,1144046262788087982),(636,3791573151829925913031905082779657357081722933),(637,945901042652929931547968520241),(638,37480722203630075017445425),(661,1878068121400131634),(669,1085497268072390820),(675,136905774579798),(679,169328750534692),(680,170428463538214),(689,20871364656),(696,1144052860663316666),(713,77380587633858429014261917),(714,1022576859644918008979397189673),(720,3984951637365402255380),(725,140754603065534),(726,1135032458745126981),(737,1531274456680013892),(740,1751936540138848260),(741,3481897),(742,1769950938648330244),(743,1787965337157812228),(744,563000536660877332),(745,14352044320389790793794),(746,1823994134176776196),(747,1842008532686258180),(748,115460868882579),(749,1878069770264682516),(750,3579082725450534387744),(751,136353804877921),(752,14499618272979467206722),(753,1445717610041311280),(754,4686035998007800537158),(755,222108462866476),(757,3350793),(758,3318029),(759,3481873),(760,3514641),(761,3547409),(762,42207613567555757178932686885994438677),(764,3252501),(765,3318037),(766,3186967),(767,238051045842985),(768,3350807),(769,3318043),(770,3350811),(771,2629917),(772,3547421),(774,140706710845975469258202403260083509560653347380889089845454143509),(776,3252517),(778,1416241616613598121519510662701530259516456966),(779,3252519),(780,252559716987521837668862312452),(783,1589797059492610056),(784,572010484829167638),(786,3547433),(787,14942340130748496445506),(788,1783483730447679532),(789,1819512527466643500),(790,1441214009675595793),(791,13209264933140576059430),(792,4612194980717128286240),(794,9371909852130196578344),(795,38386973855493776128655380),(798,3547445),(799,172882219891462710455152836250837700648981),(801,3137847),(804,3547447),(805,77380661434351571055165597),(806,80273342496875),(812,3547457),(813,3219821),(814,3252549),(819,116561924366471),(820,1481734860644696132),(821,3514697),(823,218259904036963),(824,224307217989731),(825,14610298737421724516418),(826,138554573168781),(827,3318111),(828,756685010740740136),(829,1026900988382969956),(830,954843394345042004),(831,1134987379439861884),(833,1535784104560877606),(834,17114292381),(836,191585055379645880397531818170558179133557989051801620),(838,4685909891720541544477),(840,3449175),(842,3449189),(844,1143994578694602878),(845,119688268305299409180672066),(846,486445391383273513),(847,9408979012004332454045),(848,311992929976338370547801489474),(849,3468379744108309454855),(850,1080944183911415920),(851,981902380337037398),(857,23689822240),(858,1035908187637710950),(860,1008926177124515936),(861,810728206269186100),(862,114856402490096809503858780),(863,13134568224770857803817),(865,15385071001765033975876),(866,15348082927576656674823),(867,3481957),(868,589437689198068770153571568779241283944469),(870,2941225),(872,3449191),(873,3481959),(877,1878056574514536489),(883,6247244621162274576897000062631940),(885,34155881069802362948198441),(889,3481969),(890,762603103169222970812420751366),(893,1860053722890649650),(894,136354073264332),(895,563012082606710825),(896,12544348966810663952413),(897,3726625153941189763092),(898,4686035996358532907030),(899,77380144857964065217847501),(901,115460667580563),(902,9445872513899875238061),(907,3137905),(908,4685896380921659506710),(919,314470925859569902986207862825),(925,34155733455314626705260552),(937,163281033904164),(939,9408979020803177095330),(941,1035926876180766772),(942,170977615298596),(943,119998505593084561080893444),(944,9335183035111000359074),(946,238052790673446),(949,1603336999258464292),(952,210015244501051),(954,1148557009375518910),(957,4612235510914549547037),(958,238718271262851104),(961,105015105691788),(968,14093884496543895789647),(974,262468981064678267941168398340),(981,1531292599561445461),(986,67),(987,1477242806694608904),(989,3579082718850914066440),(991,1878047778421514260),(993,508966136889983024),(994,1085480221950582929),(995,1720444883154198590),(996,1062977070777794597),(997,1661888742552256599),(998,123314603042287727034376258),(1000,13577312605488041033805),(1002,136349240836228),(1004,108202661339683947062591529),(1006,61151627840759840220177419432091844640),(1012,981901280825409620),(1021,3579091732649654616072),(1029,9445872513899338244253),(1036,1540300898462031959),(1042,1333121018059104264),(1048,21476401184),(1050,1144051210657784037),(1052,436900847075852320),(1054,13134536697925339521029),(1061,1540287703718486098),(1062,12618036870511105556559),(1063,1477242806694625288),(1064,1720444885033271358),(1065,1540282755446382614),(1066,95118830051482),(1067,14021056788617746849869),(1068,1720444882952806462),(1069,3416421),(1070,3383639),(1071,2810185),(1072,3383607),(1073,3416445),(1074,4612172460519632535584),(1075,37783433354953239219109968),(1076,14093884496544566927422),(1077,1589840493758890006),(1078,4612235513113439019090),(1079,37783433354955438108090450),(1080,1153061709319864540),(1081,1144019320726470803),(1082,1531274456680013844),(1083,3383679),(1084,382851052867067924),(1085,3121521),(1086,500916249433740746661865228331569482399785),(1087,3416349),(1088,17614360279955127799072612647669407764),(1089,3121473),(1090,311992929939422362203222278210),(1091,42540427908996335958347046863384256553),(1092,38387564173824881884545094),(1093,3137889),(1094,38387453493361538668937248),(1095,12148080680),(1096,426024),(1097,9445881516150924607650),(1098,2576145826152975280710186667778068),(1099,1616848896913981462),(1100,13135613059886018633764),(1101,3416405),(1102,38387564173824881884569620),(1103,29319919527919614859722784),(1104,3514721),(1105,2892097),(1106,1445708813008764960),(1107,3579091732649252093984),(1108,2629941),(1109,3449173),(1110,115465033918161135642271766),(1111,9408654724793481052317),(1112,12080021544),(1113,1153061709319864508),(1114,210015244730462),(1115,3137857),(1116,1445712109395943465),(1117,2629943),(1118,175929444081696),(1119,38387564232372776082063408),(1120,3023207),(1121,9445872508951536042172),(1122,1153060608666992819),(1123,262470492037476332793191841836),(1124,631423777865636666867818266786),(1125,1153060607526084765),(1126,175934678630432),(1127,3416373),(1128,9445872508949925167261),(1129,1535774205734699037),(1130,3210102791485448699911),(1131,25692699239112873404039188),(1132,4990062092083231716573771790172182),(1133,1477224662806372369),(1134,139654084813031),(1135,30528992889958886600376340),(1136,3579060210201847570461),(1137,202317723689008),(1138,34155733486841473364394004),(1139,3514709),(1140,3383655),(1141,139102919516317),(1142,1139531666702352538),(1143,41376927454877797768810337816002576391),(1144,118209446625427),(1145,1126020867819806867),(1146,115465033918152339079282710),(1147,34088417542176),(1148,30528956037008634526974032),(1149,238718271262818324),(1150,15348254081408953876528),(1151,3121463),(1152,572025878662783014),(1153,136903425425460),(1154,170432825540646),(1155,69822344118304),(1156,563017030140674077),(1157,2292162378420493910122084283260949),(1158,2287612460464636952584),(1159,169330361147412),(1160,2271904730338006202848682145497134),(1161,21103766337815877488550785764095967295),(1162,572025877991956559),(1163,1724930340168548422),(1164,3449161),(1165,2892105),(1166,3579082725450534092808),(1167,3579091732649788833800),(1168,1153061709319946478),(1169,4686022485557972975654),(1170,118209647976595),(1171,51509735027119074365772026651791638532),(1172,76171182117838041390874820),(1173,1139514621721690274),(1174,3449129),(1175,229256563998812),(1176,1603411766250586148),(1177,4612235510914415722528),(1178,20669964324),(1179,1603349094557589540),(1180,12618144956902162448454),(1181,2793801),(1183,508960090515554321),(1184,21103786607844569405611940987529502741),(1185,170428463489062),(1187,38387896215219308503482400),(1188,17047077006),(1189,609138741206458775317888958597),(1190,3514711),(1191,1720444885033295959),(1192,1477234008655208465),(1193,10920981453922841731110),(1194,11363649242107861958661),(1195,170432825565222),(1196,12544222866021097578525),(1197,23689936928),(1198,436900847075967008),(1199,1531274456545656883),(1200,1540282755446382662),(1201,279252317310844960),(1202,279252317310812180),(1203,4169419077552741957661),(1204,9445818464106941382829),(1205,2821198093689221570797227587722847246002495508),(1206,11879637126),(1207,1148555905367113890),(1208,1333127614860410888),(1209,4169401048307872350216),(1210,38387564191842029508681813),(1211,1711436586065731629),(1212,2695465),(1213,2951794330158475034632),(1214,1585329197751713809),(1215,1531279404817883156),(1216,1531279404817883218),(1217,4686022496006085263447),(1218,14021056788618216644628),(1220,7748194942241286634894017040072748),(1221,15385147574503101579341),(1222,228703787860036),(1223,563012082002665504),(1224,562996686222671901),(1225,4685909893919564873760),(1226,940942028867029695485570678852),(1227,851279847053607069),(1228,77078319285482021289984190),(1229,1878069770264944708),(1230,3023201),(1231,34156139337732942207516704),(1232,34155881083315910609518624),(1234,1157562001888608368),(1235,9261292449083476476045),(1236,1126020867820241053),(1237,1148538865957093533),(1238,8560320698774472466596),(1239,2292182188181463838263381710028846),(1241,114363102265489),(1243,3481929),(1244,594280740356562435908758552628),(1245,990895282651799685),(1246,1720444882952634419),(1247,12544222866021097775172),(1248,3210102802481169088534),(1249,1148553160883396798),(1250,1531332181376016466),(1251,9445881522749001547966),(1253,8560320698775009263749),(1254,69827377725472),(1255,10920927384338228887560),(1256,120958896808083),(1257,117661570228391),(1258,140204243271867),(1259,1445708812874547232),(1260,3579082725449997352992),(1261,1855538577518755910),(1262,508966136084504593),(1263,4169401048307872350215),(1264,8855446074958625775758),(1265,1711436586065731685),(1267,120960977436829),(1268,11745419406),(1269,75264709141079201391853767),(1270,14020088513050473963612),(1271,34155954870293305429254226),(1272,936835043887792261),(1273,10537296014),(1274,609138741206458775317888958598),(1275,436899746758918176),(1276,175924612169745),(1277,16710811732),(1278,139654687866976),(1279,8560320698774472663204),(1280,163282174902280),(1281,4612172462718655832146),(1282,32644723813277031559643172),(1283,37783433377477284535599152),(1284,170430141284371),(1285,3394583760616229994504),(1286,4612235505416387600413),(1287,4685936913318104653886),(1288,15237506057473788264470),(1289,12544348967910376710164),(1290,1477242804882448401),(1291,132505111224465),(1293,4612100396325772959764),(1294,102767107193236858792738836),(1295,1121523316177813670),(1296,990895283725639825),(1297,77078356169950324198047846),(1298,33249260460539738727956502),(1299,9076870067985174544455),(1300,1531277205727518788),(1301,990895283725705373),(1302,18777597050402363529304283675741339692),(1303,391858252121440263),(1304,562164084513662868524595288495664320888836),(1305,34156213174254881468710950),(1306,1855545176266244144),(1307,3800443658184345960468),(1308,9076838540034976899143),(1309,9445872513900143747260),(1310,1035945576267300947),(1311,1080981565830127687),(1312,9445881518900173889726),(1313,3800421137435886665750),(1314,12752117905),(1315,1711436586065502237),(1316,9445881521099733713007),(1317,4685968442362444513312),(1318,108209781791927237704228900),(1319,3136315826187538694152),(1320,9335137994716411764893),(1321,12987079838376621506589),(1322,990895283188768901),(1323,1612345298226176038),(1324,1080961229026295973),(1325,136349105922089),(1326,208915733127260),(1327,792725353370058887),(1328,9076870068535266418886),(1329,1720444885033402430),(1330,9445881518900374765730),(1331,11438134387408771178518),(1332,9445881518895878471842),(1333,6896655642895506239234789079687250),(1334,175928370511901),(1335,5132068656567198230337482188521504),(1336,1153060607593251003),(1337,9445872501803636400285),(1338,1612345298024710185),(1339,1612345298226036777),(1340,3023157),(1341,34897276695312468453238693811207806528288683573292),(1342,1396143375027191815),(1343,8892407130847169839230),(1344,25503432811),(1345,8412706206641659805853),(1346,208915598762076),(1347,208915598639163),(1348,1148555359906619582),(1349,30528513261094473547677716),(1350,1148557009711145135),(1351,307042983687519092713074475052),(1352,1878069770868924493),(1353,1148557009711145198),(1354,13209264929290070769702),(1355,1396143375564267558),(1356,1878056575655616589),(1357,1612345298024325127),(1358,77380661380308928101482672),(1359,51346482229181197478243479200251281416),(1360,119687567288490562035482690),(1361,9445872497403912167588),(1362,210015244607582),(1363,1153060607593504956),(1364,1603406269162233892),(1366,14021128846213328445508),(1367,1477234009393643528),(1368,108312969494662),(1369,1333088032240345093),(1370,1026940575633997924),(1371,14020966716625668907040),(1372,1032519071120181582840877195332),(1373,881490688558689488576652812356),(1374,76473745654667421699965096),(1375,14610325770565971460142),(1376,14093884496543492988990),(1377,633901773896662832675353378978),(1378,1085481321462112396),(1379,1148557009375428796),(1380,2271899778577775274351287710793772),(1381,15053047628335000698926),(1382,1819512527466668073),(1383,1148557009375109293),(1384,572024229194088480),(1385,1771099122801142136840),(1386,1148553160883462334),(1387,63473212927221098099327446318045315116),(1388,2150098843603384418182525842767876),(1389,1139547059999326365),(1390,1139540462862303419),(1391,1932097572630560800),(1392,3800484181232660586504),(1395,9445872508951535780027),(1396,107606942186586264648056868),(1397,4686035998008270356512),(1398,140204444623079),(1399,77380661402830224840515782),(1400,2941239),(1401,572008833883791398),(1402,1148550411231920273),(1403,1535794549719973938),(1404,1387164214124494889),(1405,1148557009912430780),(1406,123314344747336099095494722),(1407,13577366650332836921392),(1408,1080987069898653895),(1409,12987070831177568526368),(1410,1585335794821480477),(1411,9076843046386672386214),(1412,9445881518900173586555),(1413,126035128889805808591347780),(1414,837764099563708551),(1415,74357498236005667501834374),(1416,1589797059492626440),(1417,3800484194429753286741),(1418,29319919527918515347783700),(1419,77380661420850671200813262),(1420,572013784035156009),(1421,5192928282312693481398185753854097),(1422,990904630581108881),(1423,9445881522748665798861),(1424,140200551743650),(1425,96766755176583),(1426,8412665660499171803277),(1427,12987985061900917964832),(1428,1603350193599430733),(1429,1333157302144147464),(1430,70126147164355531113824388),(1432,1396172512689307655),(1433,1121527164670107874),(1434,9408961004756541432034),(1435,70126147096801536703266948),(1436,9445872513900143747292),(1437,1116978476005171285),(1438,29319919527919614859411478),(1439,4686035998008270110749),(1440,4612122919274464043040),(1441,119687567256963715040862274),(1442,436895898602479645),(1443,626467786025566774630070681732),(1444,1661881594988331040),(1445,34156213124709237045723168),(1446,37782510954696409709019158),(1447,936845491127427217),(1448,9335178527112722612397),(1449,120960977641668),(1450,1661888742552027174),(1451,8892375604550803300525),(1452,170435509895190),(1454,616568796932149592303285739560),(1455,37782732329137192617812006),(1456,1121526065091354820),(1457,136905171460325),(1458,140204713124030),(1460,555397317154968036855491457000188584017926),(1461,1085491217066762382),(1462,9224493560170953719986),(1463,20669964308),(1464,1544804497686716438),(1465,21476401200),(1466,1585320401457348637),(1467,187470289715220),(1468,140754603090095),(1469,1032519373351361763072610574418),(1470,17181958319),(1471,15237906891035434999890),(1472,77380587593332631719485585),(1473,1139543211977179281),(1474,13893091503),(1475,1153061709118578919),(1477,8782530966338594028248931724574726),(1478,1153061708514320574),(1479,1387155418031472669),(1480,1148557009375502556),(1481,562996688168853533),(1482,9335178530960543547549),(1483,238047824592916),(1484,1333088032106094600),(1485,238057085599776),(1486,21476401329),(1487,9445872513898667016349),(1488,30528992813381748808515604),(1489,34088216166422),(1490,1441185968370745361),(1491,210015244730478),(1492,9335137996365948010660),(1493,71637304344289428509073540),(1494,238047824592932),(1495,170432825540630),(1496,170432825565206),(1497,77077913146324988097437841),(1498,990904628500709521),(1499,8707908163813707849909),(1500,188574767398950),(1501,4685936918815998263337),(1502,1148550411634647238),(1503,1108003719927685255),(1504,1878068121400131637),(1505,226502952501284),(1506,77380144857966262831538351),(1507,8855504633851362640029),(1509,1153061706366836926),(1511,9408924972660920205478),(1512,202317723713553),(1513,2695489),(1514,71335183677961894102401192),(1515,1657386792661942313),(1516,188571613446212),(1518,77380587588826833874288797),(1519,76473265944715673285705885),(1520,15089819494550180372486),(1521,1878069770600489028),(1522,117110136324243),(1523,981898528690421895),(1524,1720444884026613847),(1525,77380587633858430155210914),(1526,16644743254),(1527,15385147558008279416877),(1528,131957436235919),(1530,138003474981060),(1531,1657386792662081584),(1532,9408947493956518199486),(1533,12544348973408069525524),(1534,193520556802065),(1535,9335137999111840972962),(1536,1080995317645033626),(1537,4649878254950370722153936976326051671744593926),(1538,1148522920018280610),(1539,7748752081750438496603893685411872),(1542,8412706192894945697949),(1545,1153060606586691772),(1546,121510263562405),(1549,9445872508950931742893),(1550,9335079445721964462180),(1551,1540287703248683030),(1552,3800484190578643615766),(1553,170430141087763),(1554,13503584176538181550119),(1555,844307147127315311336815722562),(1556,732948758531360015135107252228),(1557,14315123789751604518916),(1558,140204511649967),(1559,1148557009912512750),(1560,26296571781038489540403204),(1561,9335178530961348853917),(1562,1153054010859167901),(1563,9150575965740274655389),(1564,29058646064),(1565,1657386792527724585),(1566,69825296908320),(1567,124809335447748),(1568,1585320401457225760),(1569,1744982),(1570,9482747966750479745108),(1571,136905304703060),(1572,12876304794493026664514),(1575,2150158272886700134584118252052486),(1576,6247229765881803170348101124898822),(1577,140204713124078),(1578,38387564232374426289029168),(1579,14093884489946423287870),(1580,136905774579814),(1581,262470492037476332790507159556),(1582,1819512527802212393),(1583,1819630178432000032),(1584,1477234009930588228),(1585,562997787881807901),(1586,130306893258909),(1587,116010960257179),(1588,247617931981227830882779701269),(1589,119687567288493311217205314),(1591,262470492295739758674184388614),(1592,9076870067985173766183),(1593,14093884498192760496190),(1594,1148550411634647206),(1595,9076870068535266394247),(1596,1396172513494868009),(1597,262470492369526738817313333252),(1598,175929444253737),(1599,2535581007852476998544656895000622),(1601,1661881595122647120),(1602,208915598770235),(1603,3800484193329906098217),(1604,1477237308465479748),(1605,454892702644117512),(1606,9445881521099197178046),(1607,13429788191944442781740),(1608,1540282755446358035),(1609,13356220551),(1610,12752052359),(1611,2535563671855448907461402672087084),(1613,4686036006804967145525),(1614,13577375657532226019376),(1615,15237582618667923464254),(1616,20737146928),(1617,12986944723789992796192),(1618,14647034586384019038212),(1619,2150190453584401461496005454520324),(1620,1711436585126027349),(1621,15976740411108122673190),(1622,311994441502547770308997775426),(1623,226506979131433),(1624,170981641928745),(1625,1819524075560099884),(1626,15385147574503235821645),(1627,1585320401323032605),(1628,1860043277261791273),(1629,1585335794821341216),(1630,14647106643978392584196),(1631,1783483730783223852),(1632,1441205211233591313),(1633,12545173132139743846429),(1634,15976758422209103831069),(1635,119989023840511190087385094),(1636,17614319630945720442027993338986151940),(1637,17614319690372888063741565640026431525),(1639,15089828501747421822980),(1640,1531279404482338836),(1641,9408965512754752176318),(1643,13577884562641187070032),(1644,1711436584052170821),(1645,25502392427),(1647,4685981958111478079570),(1648,1153061709319823535),(1650,262471398990104467994314973190),(1651,1333091880732368901),(1652,227056332455986),(1653,1387137825308483604),(1655,4605276764553005239723485886665544237253304326),(1656,108862792409223),(1657,1711436585126035515),(1658,175925081989143),(1659,262470492369558261266127536146),(1660,1148555360443424958),(1661,1477228511097069575),(1662,1612349146650951721),(1665,1085497268072390852),(1668,32039855025580842439712786),(1670,1878056576125411410),(1671,9408979013656687059101),(1672,1135026966690889852),(1673,1035947774888738918),(1675,981897982156013608),(1676,77380661420849022000005282),(1677,9408979020803512639650),(1679,882795697455374469),(1680,14020912673430140526628),(1681,53175367061162517051377537936527605766),(1682,188022327492615),(1683,131957436235966),(1684,1153061708446924962),(1685,77078356133923726671913122),(1686,140754603065519),(1687,633902378470293667068635422882),(1690,140754602672239),(1692,9445881522745175875746),(1693,96768768483468),(1695,783720904035377307),(1696,9335043388883439165585),(1698,14315123785353289572356),(1700,1387164214124494893),(1704,110628150043578852197384245),(1708,32039855016569794759639046),(1709,14765236371),(1710,15385048483766427336781),(1711,1153054010859290831),(1716,74357830281905344559308966),(1717,1117016417478754461),(1718,1117016417277452433),(1719,3791299564806799759290253260256839179396358150),(1722,11879702670),(1723,2150158273491421307817314167742470),(1726,76171182117838041390612644),(1727,2150175607069896720337864199553028),(1729,202864056467488),(1731,37783101282035263871696964),(1732,3800421137435886534663),(1733,1013431426018943123),(1734,4685981954812272042052),(1736,1384500),(1737,4612194980716792684626),(1738,9150657044827889516646),(1739,9408965512752537256111),(1740,623994323909329235074583462020),(1741,3984951637365872042066),(1742,74357830281905344559440047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749243,get4 s2749243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10841e1864b17b9 0x2dcc4e3493d8ed2 0x1bcc28189458992 0x24f435b86b10cb2) (w 0x2a42fa890b0e86 0x242e2a281df06a2 0x31a457e848f1781 0x33ec63082d717c2)) (q (w 0x246445084210706 0x2f5c37786f10dee 0x242c21c8b630992 0x242e1a887b506d6) (w 0xad4425838317b1 0x24f61a8836b13de 0x12641e18c830a09 0x261e2b28afb0b16))) (q (q (w 0x261c124826d16c9 0x24f441687450eda 0x221c1a881df1216 0x206a344c6890152) (w 0x94406d8afb097a 0x9b45a28a690e92 0x1dcc421854316ca 0x20d4410488786d6)) (q (w 0x9e420e88749217 0x1be437786591136 0x2d94264825d17ae 0x1c0c4858987985e) (w 0x221c1a881df06d6 0x20d42fa490b8a8a 0x29a2485c90b110e 0x30e437c49a3897a)))) (q (q (q (w 0x2d94264825d17ae 0x151448589b1985e 0x242e44381df06a2 0xaf44e08d770711) (w 0xdac0fc8143184e 0x20ec41689b5856a 0xd44203840b0fb6 0x27242a189869393)) (q (w 0x2da24c3c1df06a2 0x7e461382bd17c2 0x27263da80a306d6 0x101c205883b105a) (w 0x27942a189b093cb 0xd440ef890b130e 0x13e2344c689110e 0x226c1a8836b052a))) (q (q (w 0x13e635789190d5a 0x1e2c275820d0f19 0x2bec1f884bd1a2e 0x29a41248beb08d6) (w 0x1cd46178b650392 0xd442b2854311c2 0x1a243a887930f32 0x2cda235c9fd041b)) (q (w 0x4340038b6d0556 0x2e7c35c468988e2 0x202c344869f0492 0x2cd427684eb0aca) (w 0x36a344c471086e 0xdac40287670c96 0xea43a0469f8752 0x1da460e8bea910f))))) (q (q (q (q (w 0xfcc00a490b900a 0x1d043998beb07d2 0x242c38180a90d3e 0x21d234fc56506d6) (w 0x2fac1e181f911a6 0x15941d487670e82 0x151461784ed16ca 0x221a399c3810d12)) (q (w 0x1a7c34487330152 0x30bc5b284eb09da 0x8341c0854508d6 0x162c3b0858e8d13) (w 0xf0c440469f8492 0x30bc5b281c917d6 0x1ef43b38809100e 0xdac38185430aca))) (q (q (w 0x31bc1ef47338752 0x2bec4d188048e83 0x2c5c278824901b6 0x15941b58767185e) (w 0x2a444383a90a86 0x834344846b0e66 0x36c106825281b7 0x2cc2688c6e81b7)) (q (w 0x188417d86a3117e 0x77c1e281f904ca 0x205c40d889d06a2 0x1ed4206836b0e06) (w 0xbee2c88834841b 0xf9440d420d841a 0x6a426a446b902a 0xf0c31e87210d3e)))) (q (q (q (w 0x212c31b8697129a 0x1dcc4178827056a 0x231a26ac40d06d6 0x18de31e832b19d6) (w 0x227466f882301d9 0x103423587b509aa 0x1d12235c36b0e06 0x834235874919be)) (q (w 0x300a106c36b0d1a 0xb2c43c8641063e 0x4ec02180b312ae 0x2374232846311b2) (w 0x11c421b81f911de 0xdac1c784570a8a 0x201440487bd0b22 0x1bcc675887c88d7))) (q (q (w 0x77c34586870c7a 0x1a2644a880689ab 0x20343de880908d6 0xdac38180db041a) (w 0x624260858e841b 0xaac5a3446b8492 0x8361d4820c8d1b 0x123447187cb1045)) (q (w 0x50c5dc448d8916 0x1cce413884b03f2 0x41a3b0c1f9171d 0xbec083c81b0232) (w 0xbee3da882f101a 0x226c1c281f919dd 0x222435686ab056e 0x12563da836b092a)))))) (q (q (q (q (q (w 0xadc67d885f1271 0xf146c682e517c2 0x1f2e24a838307a2 0x1ed41b5872f102e) (w 0xd1419589da90bf 0x1bac402487d8562 0x104431f488190be 0x201443e88810c7f)) (q (w 0xbee17d885f1012 0xb2c0aa833b13d1 0x237423284630086 0x16441c78471086e) (w 0x36c10682fb0a8a 0x2034206873285f7 0xdac3e5473386d6 0x1f2e0ef848d0f6a))) (q (q (w 0x7e42ca82bd0e81 0xf9420984110b2b 0x12343e58807056a 0xdac17d873303be) (w 0x28c05480db0ae6 0x1baa106c20d0f6a 0x83217dc87d0c7e 0x155c2c3420d8752)) (q (w 0x18f44aa804e8c7f 0xcc34585eb0c2a 0xe244be8afd10a6 0x13e443e84590e76) (w 0xd44206836b052a 0x1e2a22cc89d078a 0x1e2422c84f9906a 0x1e4c3c0878f0b22)))) (q (q (q (w 0x17ae06d820d0752 0x1e3c2f588950f19 0x36c10687930f02 0x1e244a084f88bd7) (w 0x1e4c3c0878f0b22 0x337c12944f98752 0x1e4c2f584f90f1a 0x36e1b580db041a)) (q (w 0x2d1c228858314a9 0xe24535828f16c2 0x13245eb86ef1136 0xdac238843716c6) (w 0x1412106c573134a 0x1a4c3798bf712d6 0xd440ef836b1096 0x102c20389b484a7))) (q (q (w 0x2084106882d04a6 0x20ec3ed836b0e06 0x26941a888e10e9e 0x16c42df88130ae6) (w 0x33ec6308c4e841b 0x94e1c183d1078a 0x31bc67b8049109d 0xe14210840b080e)) (q (w 0x226c48c88a104a6 0xdac37786f10dee 0x17d227cc0a306a2 0x101c4e4458396c6) (w 0x160c416893d099a 0x83427c8bf70992 0x1f6c41d81df06a2 0x16fc2b989a51026))))) (q (q (q (q (w 0x20d4083420d8b62 0x20bc3e7880d0e66 0x36c10685b10b7e 0x9841338636820f) (w 0x2fdc45f86f90dda 0x160e1a8840d03be 0x160c37688771549 0x160e20681df17ee)) (q (w 0xf142c1848b01d9 0x3b63da889d07a2 0x33ac1488be9118d 0x18f43df88770656) (w 0x1bbc376826104ce 0x77c28188bf0df2 0x44454f821684c3 0x11c414782d508a2))) (q (q (w 0x1c6c5f442d5886e 0xb541c487bf09aa 0x1c0c2b98261068a 0x29e410b426186d6) (w 0x114424c81110a02 0x13541c4828f16c2 0x15cc13084130822 0x11c440487bd03be)) (q (w 0x1c0c0768805086e 0x7044a4426186d6 0xb2c19d80f505ab 0x132423184650086) (w 0x11c421b826109ab 0x20142d8838f0a8a 0x1c0c2df820d01da 0x1ef4404868906d6)))) (q (q (q (w 0x3b610685bf01da 0x19b433181130d91 0x94c26884c705ca 0x2f5c28283d1078a) (w 0x15cc1b584f9092a 0x1cbc1a887b503be 0x2a9438b88e284a7 0x94e0ef840d04a6)) (q (w 0x16fc129880905f5 0xcac2688a3484c3 0x62c5ea42fb868a 0x14041a58499098e) (w 0x1672195c1df17ae 0xcac376887704ca 0x77c17d87b50ae6 0x5a40248c6e892b))) (q (q (w 0x1a5c42e862507be 0x1194157813b0726 0xdac24a84c908c6 0x1ed405180a90ae6) (w 0x10dc0ef82fb04a6 0xb4c5958a1e87bf 0x1bcc1c98bd7055e 0x1c7438f86250d22)) (q (w 0x12560ef8be90e46 0x4ec1c987650d2d 0x13242318465055e 0x11c421b83df092a) (w 0xdac1f288070a8a 0xf7e12988051012 0x1ed4054836b0c19 0x217437c86250cb2))))))) (q (q (q (q (q (q (w 0xe445d844958dda 0x160e1a582d689f3 0x246424a829109f2 0xcac37c86f10c92) (w 0x1ed42b98471086e 0x77c17d88051012 0x94c13083df0822 0x8342df810701da)) (q (w 0xad42ca432b81b6 0x28c054857306d6 0xcaa24ac8090f6a 0x1514238843709aa) (w 0xf7c2088495100e 0x94c130880505f6 0x83408381df01da 0x36c2d885bf071e))) (q (q (w 0x1e2c41a878c81db 0xdac22c810799be 0x16c43cc87810f1e 0x1e4c06d85bf0f12) (w 0x2504083420d81da 0x1e4c3cc8789041a 0x16c4076878f0f02 0x36e1b580db0b7e)) (q (w 0x1964379894517ad 0x16c40ef868b0d0e 0x10e450e40ed8a86 0x1cdc07d8278820f) (w 0x19645b2814b04ba 0x2d8c2648bd70df2 0x52e2d881df0eaa 0x2f5c37688e919f9)))) (q (q (q (w 0x1e9c3ad8c2f0992 0x8361a887b30a86 0x1cdc12484ed185d 0x26041e183d50b16) (w 0x1d54076814b0f4a 0x1ecc2a185b10aca 0xdac3d6820d06a2 0xec06d877f09b2)) (q (w 0x127c6598a7a81db 0x1ab45fb8c3b09a6 0x226c31388770de6 0xf441e286810d0e) (w 0x1e6c3d48975020e 0xd4420681df05f6 0x13241328c54820f 0x41c0a5c7a516c6))) (q (q (w 0x10644dc840d03be 0x1eda083c36b0f5a 0x83600c8ce712f2 0x25d41ea86211862) (w 0x52c0ef879b052a 0x26e420681df020e 0x41e1b587ad0832 0x13620a5c3f70d3d)) (q (w 0x36c3bf80ed020e 0x133451640db8076 0x41e452827a81db 0x8ca129c1130421) (w 0x18c0c3426181b6 0xb320c3c067033a 0x84a04dc09b077e 0x194443b88cf137a))))) (q (q (q (q (w 0x5a2195c2730c9e 0x328410943bf8092 0x11660fc826507bf 0x47224ac0b511a9) (w 0x47603e80790396 0x2b20e5c2830f39 0x153458340ad8f6a 0x13e61f08a1a89ab)) (q (w 0x2f9a2cac5331191 0x13ac27745bf8016 0x17ae2448c7e89df 0x36222fac489135d) (w 0x122c076460d816a 0x4760e1811c81db 0x2932000c0010361 0x2a944c441b18232))) (q (q (w 0x9fe13f8c028387 0x1652225c44b14e5 0xbbc2df410d821a 0x36e11780da8b2b) (w 0x321a2dfc26b1585 0x1a0c24046158786 0x12c62d462186d6 0x4f4664434b8696)) (q (w 0x1584482883d11be 0x241231bc5230a3e 0x1684223852702be 0x12c2eb82e505fa) (w 0x192414a8a4f05ae 0x1a1c36389b70d16 0x50c31045a18902 0x163c2b48bfe8d07)))) (q (q (q (w 0xa72344c2490b16 0x8c406d469f9076 0x23a42e581b08d93 0x1c0e18885868dd7) (w 0x982397cb790d11 0x1cce3648833006a 0x5ba39bc8330069 0x1394495473b8d92)) (q (w 0xaac1af8c130a26 0x10dc29d844d026a 0x1d0625785c108de 0x1d963458cab0d01) (w 0xd041b288db0e61 0x6a4495821a86cb 0x44408a85cf0c52 0x149c0ff8445107a))) (q (q (w 0x1ddc3e9883303ee 0xa5424086870d8e 0x111c18284aa8eff 0x12c08d8027104a) (w 0xc16312865b0b9a 0x136c0da877f0445 0x1ccc4b0859f0562 0x1b8c419863710ee)) (q (w 0x1a0442e8d25060a 0x211c13286491412 0x120434586870d8e 0x1b243e9829506d6) (w 0x1dfc11243058ae6 0x104c20885a10722 0x1ccc3e98833060a 0x99434586491412)))))) (q (q (q (q (q (w 0x1a0442e8d25108e 0x1a0c364836b0902 0x12ae01a8794860b 0xc163648833060a) (w 0xe241c383cd1ab1 0x283c11587650166 0x20a415a81430c1a 0x29443a087950e96)) (q (w 0xe04182881d045a 0x1ccc3bb883306d6 0x20fc39d884704ca 0x2bc422f422d8d92) (w 0x87c1688960860b 0x1c74312827f0d22 0x157c45a87230e36 0x2d4059836b1ab2))) (q (q (w 0x1a2a10fc2650e32 0x87c13fc3891872 0xbec132883306d6 0x1b24423822d03be) (w 0x26dc2c182e4843f 0xe2402586870bae 0x2d41c88d59149e 0x9fa168c36b0166)) (q (w 0x282411481411ab2 0x87c20882d10ac6 0x9943e9883306d6 0x211c11681df05f6) (w 0xb4411541418d92 0xad41f281430822 0x1f4c419836b0282 0x8b40ef82fb04ca)))) (q (q (q (w 0xb6a0a0c6c9108e 0x12aa10fc2d70696 0x50636488330282 0x159467085bf0ee9) (w 0x34bc40e422b8b66 0x2e1c41481430c42 0x20fc2d985650eee 0x8b636487330282)) (q (w 0x1b2411687370f29 0x9fe18b88b2845b 0x41a0c1c18309bd 0x288a083c35103be) (w 0xf0c1f483f3190e 0x34ac1f1881d05a3 0x1b243bb8171101e 0x8b427b81410e66))) (q (q (w 0x20cc01a86c90f2a 0x30c07841418d92 0x5be06d816e82e3 0x8b63bb8d2d115d) (w 0x3f41ab89d70c59 0xd2e1368d96862f 0x10dc23884eb1669 0x93c6068aa2879b)) (q (w 0x12451743e987ee 0x3394686865087e7 0x339464344ab84e6 0x356410f4583941e) (w 0x16860a18a428b3f 0x1ed41b58d6f0e31 0x3a44d38c328b7f 0x170412783f7178e))))) (q (q (q (q (w 0xfa6130816f07d2 0x8ac68d86151051 0x36c40e87950eee 0xb441f1422b84c2) (w 0x36c40e879502de 0x3dc5d2422b8456 0x138c19f80750e62 0x1a1c3638abb05e2)) (q (w 0xabc1588ce51302 0x9943a587d31066 0x19441f9822b108e 0x9845bd866506ca) (w 0x207414a879506d6 0x36c0a083e902de 0xf8e6ba894885a3 0x1cc4178807516d6))) (q (q (w 0xb4416d804d085e 0xdac5bd866506ca 0x207414a87950456 0xb4606d826102de) (w 0x161403e8d750a31 0x13940b782f10852 0x1ddc13082d11256 0x3dc13b407d81b6)) (q (w 0x2e0c1b287310cda 0x1f45c18a5b085e 0x207414a87950e96 0x211c1f4816f04ca) (w 0x20a203ec0db0456 0x9941f9807d0b06 0x1d2c3e9883306d6 0xa543ca822b108e)))) (q (q (q (w 0x36c40e814107d2 0x9941f984aa80fb 0x20cc43e829506d6 0xfa43a5881d0fa6) (w 0x1e540ef88470282 0x1f441f827781b6 0x9da03ec0db0456 0x1f42e0883f0b6a)) (q (w 0x22ca03ec0db02de 0x1b4c54a422b9a72 0x9de34b86930c92 0x1d9413b8d6f1095) (w 0x9940a18a0f0c1a 0x1d2c15a822b108e 0x12bc3a08a511052 0x5041b583810076))) (q (q (w 0x1e543bb87d31066 0xee06d816f00fa 0x36c3bb8d2b02dd 0xd6c37e422b80fa) (w 0x4d425d8069085e 0x5f4551858f01d2 0xfdc0a5824f1196 0x157c17140698eee)) (q (w 0x10441c8859e8297 0x34942df814b0b36 0x217443b889b1232 0x9cc32786510ca6) (w 0x1d2c050814b84ca 0x8ac42382fb00d2 0xec41f81df04c2 0x20cc0b7814106d6)))))))) (q (q (q (q (q (q (q (w 0x1f406d87950fa6 0xb7c2af83b28077 0x226c43b866b0b36 0x339c30e861b0c46) (w 0x1c6461880230032 0x61a034c2fb06d6 0x1bcc3224187897a 0xd5424c82251876)) (q (w 0x86c398845303ee 0x4d402b802b1862 0x34410587d3002e 0x645008ce68457) (w 0x24461883911ab2 0x1cc44db8a1485a3 0xabc1cb808b0d26 0x170441f842d008a))) (q (q (w 0x54c07a81bd05a2 0x8ac3ea803100f2 0xe0421b81870312 0x3a403e877706d6) (w 0x93c07280c1017e 0x1a420882fb07ee 0x98410580d104ca 0x1e542e0883f03be)) (q (w 0x50420c88330fa6 0xec2da88470ae6 0x168203cc0db02de 0x1e4414860d05a2) (w 0x99417d80690822 0x5041b5857301a2 0x211c3e988330832 0x20fc3ca81df0b6a)))) (q (q (q (w 0x36c0b7803b0b82 0x21a2034c2610416 0xbec0a5407988ba 0x211c3e9883306d6) (w 0x20fc3ca81df0b6a 0x2840b7803b0b82 0x50406d80690e96 0x76c0e9832e8077)) (q (w 0x20cc01a803a80d3 0xc2415540358d92 0x24ac53881888077 0x165c192891280fb) (w 0x1c8c6208aa510b2 0x36e14185210d6e 0x21c20a0c3770e15 0x9d20a5c5650e1a))) (q (q (w 0x1d407a416f9966 0xfb41fc86fc830f 0x9860de81888457 0x9d413d81db1965) (w 0xb8e18482ac85a3 0x164a178c1db08b1 0x4c14342fb87fa 0xa9c15082f5001e)) (q (w 0xa041418392864b 0x1d7c1948abe8503 0x2162141c399115a 0xa0c45683950372) (w 0x159c1ba89a88373 0x44c080428387fa 0x190c47a41018232 0x10341328bb116e2))))) (q (q (q (q (w 0x217443b81b886cb 0x1ed40fc81008373 0x159467082fa8203 0xece260818885f7) (w 0x1ed42e485f7015d 0x32421f9c01907d3 0x294c55043f786e6 0x832255cc41084a)) (q (w 0x11e449c420d8046 0x241442c859d0276 0x1034430885d10ee 0x3ec453447984ca) (w 0x159e03780868983 0x203a2c1c0b514f9 0xcbc5654585874a 0x167e05285d48b27))) (q (q (w 0x1fb42dac3a70b09 0x328457c45bf806a 0x1f841d485be8b93 0x2be22dac0350b6a) (w 0x7c09145bf83f2 0x6241358b8c8bef 0x2b3c68d8b790456 0xdd42a0426b8eee)) (q (w 0x18562738c528c1b 0x18862b2826d17d5 0x188e52b86cd139d 0x270411385250609) (w 0x18b65ac8468860b 0x111231bc14314ad 0x34d2222c11b0532 0x14d45db464384ba)))) (q (q (q (w 0x12bc59c88c3157a 0xbd4145465b88f6 0xbd62ff86d68517 0x31e203ecc1b00f9) (w 0x132412e8cfd15e2 0x1b2642d8aa88d07 0x1b365c68b791809 0x317a386c3490bc1)) (q (w 0x31041a183c90c4e 0x1c6607d84250846 0xd24399c3d9084d 0x1cee0e782788e6f) (w 0x1345cc474184c6 0xb7c27e816a8eeb 0x175408d804b088e 0x111e313829319f6))) (q (q (w 0x622133c2670e75 0xfdc1f441eb83d6 0x1cee0ca81f489fb 0xf964c1852107c9) (w 0x9ec13a81db0bcd 0x1cce1a787328eff 0x3a23cec3fd1a1d 0xf9a3e5ca83164a)) (q (w 0x7ec57c43e79892 0xff45e38b948fb7 0xa041fb8cce905b 0x21746038424906b) (w 0x1f6c2fa483d90ee 0x6ae61d89530356 0x9ea3edc3430849 0x10dc242484f83aa)))))) (q (q (q (q (q (w 0x1264088845308aa 0x236c282816b051e 0xfa20f0c1e1009a 0x189c3bf48598042) (w 0x21a60598cbc90bf 0x21c6244848b19ad 0xb7416b801d053d 0x7432e8c6a803b)) (q (w 0xabc1c8862c803b 0x1cce399885e8c5b 0x1132397c5b30e5d 0x21f61b3830d0612) (w 0x1182440c3751355 0x221e4748a110442 0x222623189d308c9 0xfa2013c11b004d))) (q (q (w 0xbd431b40918122 0x225607d896285eb 0x1e5441482f50f5d 0x6aa17ac3a7103a) (w 0x1954467892d0de6 0x102c20386510ca6 0x77c1a8810704f6 0x1b1c49b88b48357)) (q (w 0x2276319863910ee 0x211a452c40d07c9 0x203c13588a79776 0x8bc17a888f056a) (w 0x308c2ea488f85ea 0x12432c864918be 0x18dc57086d70096 0xad40ef80fb0286)))) (q (q (q (w 0x1e5440e88330fa6 0x203c225874b107e 0x22fe11782f4915b 0x223e17a888f115a) (w 0x16cc40788a70f29 0x223e44782b50b7a 0x59416b843f1875 0x23a4312866b0dda)) (q (w 0x50c31b86d70daa 0x20fc1a881df056a 0x223c407881d0f2a 0x2b5a17ac2f5045e) (w 0x22fc414466b8686 0x109217ac3a505ea 0x2e1a30fc04d0c3e 0xff431f488f8aca))) (q (q (w 0x21dc24c874b116a 0x258c319889d01f6 0x20740fc82650422 0xbd44478847081a) (w 0x1e5440e87af0232 0x223e132895a8c7f 0x24e456b82d31049 0xd0c42e8877125a)) (q (w 0x193c329865901b6 0x1c6452984251882 0x13dc03e81a9111e 0x111a03ec40d01f6) (w 0x24640598c5f0f8e 0x1964312885b10ee 0x1ab435586af10d6 0x8ac211831f0d6e))))) (q (q (q (q (w 0x15cc132807d0786 0x3ec3bb88330fa6 0x211c206844b0e96 0x1e5440e845704d6) (w 0x41a03ec2f50c7e 0x11e206dc40d01f6 0x994139426b83f2 0x112c3d7826b0c9e)) (q (w 0x20fc0ef80db0e96 0x3ec17d874a81b7 0xf0c4eb426b8eee 0x11b412e862104f2) (w 0x211a135c77704d6 0xd440ef826b01b6 0xbd403e8487107e 0x1aca03ec795101e))) (q (q (w 0x196439940db83be 0x30b449587dd0df2 0x36c212840b080e 0x1ddc41987d301f6) (w 0x211c2b281df06a2 0x203c423879d0e96 0x16442e240db8f2a 0x36e41f80db04d7)) (q (w 0x6ae3e980fb0355 0x15944168c2d0491 0x211c0d5874b0eee 0x20fc06d87af04d6) (w 0x1e5440e880f05ea 0xd4c30f40db80fa 0x2b5a0d5c0fd03ba 0x8ca0e1c1c30abe)))) (q (q (q (w 0x93c3e542338416 0x99c0e1426b87fa 0xac40e1c65910ee 0x247c35b86ab0526) (w 0x99e20684250ff6 0x70e35b81c30d55 0x193c42e88350371 0x189c1728cb304ea)) (q (w 0xd0c1a481c314a6 0x103408d811504ce 0x20cc40e879501f6 0x73c33542938fa6) (w 0x209439b842514a6 0x21dc49688a102d6 0x3ec32786530cae 0x294c313816e85a7))) (q (q (w 0x99c1a183490386 0xb4c42780fb081a 0x207441987d30526 0x5be07d840d0f2a) (w 0x12aa0e1c265108d 0x195c0dc88a110d2 0x12c0e18a6d0c9e 0x20cc3e9845702de)) (q (w 0x3ec423840d0f2a 0x1ebc17a826b0e96 0x36c27b85b30466 0x1f61d3880f00fa) (w 0x3ec13d88a915f1 0x9940fc85c881b7 0x10920dcc1df02df 0xd44133c0fb111e))))))) (q (q (q (q (q (q (w 0x1f61d2807c84d7 0x2d430c811f0421 0x18f44a18a09044a 0x2c2a149c1f90c92) (w 0xef420042d3852a 0x384185842905eb 0x21c217dc08d01d2 0x237a223c82f06a2)) (q (w 0x46414a8ba10a52 0x11e62718a6088db 0x2b62255c90f070d 0x187e1118619827a) (w 0x19cc34d83cf07d1 0x13ea1e7c7b50b9e 0x18cc31e88770e2a 0x15640fc821308b2))) (q (q (w 0x18f4080821088b3 0x36a27dc1f90c92 0xc0425440db83be 0x8f40f881888603) (w 0x61c03a80ef16d6 0x18c211ec359142e 0x329c108462187b6 0x10c0aa463f82ca)) (q (w 0x235a335c46508c6 0x9ba359c117052e 0xd43d0426f8392 0xd43f447198f3e) (w 0x13442ce47338d4e 0xfbc440459d881e 0x16342b285c48f3b 0x11c4231458f8b1e)))) (q (q (q (w 0x31d23e5c545086e 0x9623fdcbbd0086 0x124a06ec0dd0472 0x24d212cc2650ab2) (w 0x155c2bb8499092e 0x7861aa81e08927 0xcbe19786e10959 0x114224bc34f0fa1)) (q (w 0x2d545fb44ad88e2 0x1f4657688488dc3 0x209623685250901 0x35f2416c47b1659) (w 0x15cc37f876908e2 0x1dcc087810902fe 0x21ae118875082ff 0x21c663c8af10c6d))) (q (q (w 0x1b5c059804b09f5 0x3084311826304be 0x7e40a188710c6e 0x1d8c3b782310cf2) (w 0x3411786bb0746 0xb2a311c011000e 0x11d4234846509c6 0x42c311876d0a8a)) (q (w 0x343bb83a3021e 0x21c61d382aa8c47 0x11442278313000e 0x1da4087810908f6) (w 0x1dda084c7770c46 0x1c8c03c46238462 0x31e432286490da6 0x99431186790286))))) (q (q (q (q (w 0x3411786bb0996 0x4243b98011000e 0x158c63c40798eee 0x77c3bb822f0d76) (w 0x1dcc00680070022 0x21a418245638212 0x59412981170c52 0x1dbc3ac861b0c66)) (q (w 0x97c131814303f2 0x34d42304623856a 0x281a440c2b511d2 0x12c2f58a3107ae) (w 0xd444258973080e 0x133428f85250ece 0x308c230845f0b72 0x218442e88e91102))) (q (q (w 0x2d943bc82b50c46 0x158c12e826304be 0x1dbc3ac814303be 0xe8c3b181090ee6) (w 0x8bc35d80790d32 0x3400380110eee 0xed203cc77710d6 0x42e087810b001a)) (q (w 0xd4087c3a70cf9 0x42c33c817f0ef2 0x1aec08480790eda 0x1ddc1d18763045e) (w 0x3600680070022 0x28ea03cc4af0a75 0x2f1a084c5650b66 0xffc563858d0976)))) (q (q (q (w 0x28c05580028217 0xcf45fc400383f2 0x5fe07a854b0676 0xa221dac0a3198d) (w 0x360c5fb42898666 0x18cc375863888c3 0x188e1d187d48ac7 0x314a33ec3cb0af1)) (q (w 0x7e45d146eb8992 0x118c0e2837e8eb3 0xf4c21041c588d2 0x1db602e80e08ecf) (w 0x2cc6ac8669043d 0x249a10fc36b016a 0x17442bc80ab11fe 0x1a642dc8d290316))) (q (q (w 0x193427b84110ab6 0x1aec0a181f904fa 0x1a9c01a867f045e 0xba417682f30c46) (w 0x124c58b4669801a 0x124e2dc863d10c6 0x33f434c86d70d9e 0xa3427b84cd0826)) (q (w 0x2ad415a8457050e 0x19fc11786bb0dfe 0xbcc31186a7006a 0x16e600682e905da) (w 0x9f43268669043d 0x1a9c2dc80b5056a 0xbcc17682e90c46 0x326c3504669801a)))))) (q (q (q (q (q (w 0x16e433483dd0796 0x8bc35d827d0c9a 0x1a9c35c80350cfe 0xbcc17682e90c46) (w 0x124c34745b9801a 0xf941c986990d2e 0x13dc37f8ab50b72 0x1aec1b58287051a)) (q (w 0x115c01a867f045e 0x188c35386b9056a 0x3417982e905da 0x124e14e867887cb) (w 0x188c353864d07ca 0x3417982e905da 0x4dc262845287cb 0x114c0cd8a2a8b73))) (q (q (w 0x87c33c466998ca 0xa3427b892908fe 0xad4143827d0c9a 0xf4c4f784070816) (w 0x1a9c1b580350cfe 0xbcc17482ed0c46 0x361a34cc3e5001a 0x1a6433d82950866)) (q (w 0x19fc15a83e506a2 0xbb431186a7006a 0xf9600682f305d2 0x19fc32686ff0925) (w 0xbb431186a7006a 0x124e00682f305d2 0x24a234cc22f0d76 0x1ad434c8ab508e2)))) (q (q (q (w 0xa1c14684f707ca 0xbb431186a7006a 0xf9600682f305d2 0x18fc1e181110d79) (w 0x77c09f80ab0cd2 0x218c3698701002a 0x1a4c312863d1136 0x307c0c586970d1e)) (q (w 0x1ad433c85b9056a 0x13dc494847108fe 0xa1c13e864d051a 0x19fc11786bb06d6) (w 0xbb431186a7006a 0xf9400682f305d2 0x54249867a802b 0x1f54087822f0d76))) (q (q (w 0x43e2b5860c802b 0xdac1c2893b1911 0x148428f8d9a827f 0x2b342f3827884fb) (w 0x11fe4318d2087cb 0x124e35b86ad0c7a 0x11fa2dcc0fd13f1 0x147c2bc447f919e)) (q (w 0xd41e988488c1b 0x226c42d8ae88c47 0x193616084788c7f 0x19a60a184331409) (w 0x1a6603a835d010d 0x1ae604683370109 0xc1235dc1df02c9 0x179a35ec143056a))))) (q (q (q (q (w 0x1c542be46d783b2 0xdfe0be837e8e03 0x15f23b7c32d09b9 0x95407447738946) (w 0xbe414f425581c6 0x3de07b827a85f3 0x2be2256c4370959 0x347a2b1c1f90ac6)) (q (w 0x331435642a7854e 0x27ac3e547798d6e 0x4da3e5c43718b2 0x16ec54e485590aa) (w 0x22061658b0e90d7 0x21ba447c1df04b1 0x1c3c34a84410a4a 0x2ab2220c55913da))) (q (q (w 0x1b8234ac85b10c6 0x1bae0a181df0dd6 0x1ec41d383a30e31 0x1924368862e8e33) (w 0x1b464348c6a8c5f 0x22762a18a411665 0x1c7211fc09b047d 0x18be2cc87230c5e)) (q (w 0x25b20ebc1d70a09 0x10e23184650086 0x272453c0c101c1 0x153432648a9840e) (w 0x22b62588d028c9b 0x22fe5de87fb0595 0x2cc2461cc010b5d 0x19418e48c99536)))) (q (q (q (w 0x234e2a58a9280cb 0xa444df48d589ce 0x1936237864c91b3 0xb5c16f8037057d) (w 0x103c1a18420857f 0x143e287808c91b7 0x22246ecd590709 0x16cc58f408980de)) (q (w 0x2fac0e4892091bf 0x23862d985650b52 0x1bba471c2651981 0x23be24d84ff0d2a) (w 0xae01583150555 0x98241ec40d1079 0x1dea130c237032a 0x68c10d477b81f6))) (q (q (w 0x1a9247ac131089e 0x25c43fe4015802a 0x43c00746a58f0e 0xd43c3410f89d6) (w 0x2a427c48ff8f0a 0xc9422644f99322 0x20044c8873e9217 0x1052487c7df0f42)) (q (w 0x26443a5441586d6 0x244e3f687af108a 0x24863f680350ffd 0xc944858bab0959) (w 0x2d8249cc471086e 0xeda18dc31b062a 0x231a1dbc36d0796 0x9d42be81ad05fa))))))))) (q (q (q (q (q (q (q (q (w 0x6b655b8a8704f6 0x12bc6818c1500f1 0x1f2e23887ca9277 0x15da49ec5291a49) (w 0xb5a0c7c273031e 0x220c52e49418532 0x251613282731107 0x11e23e5c4570f95)) (q (w 0xffc235447988de 0xcbe244832e88d7 0x34a2244c48b0b25 0x15940854593801a) (w 0x18fe14a863e8217 0x1aca140c2810ebd 0x3f412046b38156 0xe3da80028483))) (q (q (w 0x7820d6ca850359 0x12643e441e182b6 0xa3c1c1857d08fe 0x319412a475f90c6) (w 0x6ec33546758cea 0x2e1a28bc51708ca 0x11923e4c5bb0ad6 0x152429a896f0376)) (q (w 0xcfe1ac833e8377 0x2fc4b5c0090029 0x10d429549718186 0xebc2bc443599d2) (w 0xd43f1452b8ab6 0xd2465149758fea 0x2fbc2f3895c92f3 0x8c61885d503f2)))) (q (q (q (w 0x2d4059889b070a 0x2c0c58a8b3d0d5a 0xba4bec3d306d6 0xc2412a80e90336) (w 0x2a5c0b249838616 0x4ac01d8516930f 0x14ec21b854d026a 0x2e5201dc46f1a06)) (q (w 0xbe416d412b8492 0x20dc14e42f985ba 0xad413b884a853b 0x356228bc36b0286) (w 0x7124c4c4110826 0x2a2c46b49918596 0x30c1f583c09347 0x192432c815c8783))) (q (q (w 0x14cc29c85a482bb 0x269e1d48844934b 0x13d408e81c901e9 0x13d60028d988393) (w 0x10dc0e28b0f05ce 0x11c45b184370392 0x21142a28381071e 0x363457e49a98b22)) (q (w 0xd4446b8be111f2 0xdac3eb88370b5a 0x207c4d38811081a 0x13dc4d4881f0232) (w 0x204420686a31056 0x7e43cb836b134e 0x199c58745ad8f62 0x15141c08961055e))))) (q (q (q (q (w 0x23e621b884508e2 0xe245f087cd09fd 0x1a3c349889b0de6 0xc4c68883ad11f2) (w 0x113c264828f0932 0x11c45b18437095a 0x44408c881f079a 0x1a8c42287d7106e)) (q (w 0x20443cb81f906d6 0x2eb434b47cd934e 0x21243e681f90d2f 0x33d44a948f99056) (w 0x24d4467865103be 0x2f5a3a9c1f90ea6 0xac441a8afd1906 0x2d8c26486b306a2))) (q (q (w 0x25844298753103e 0x1f5c41b87cd11f2 0x1e5c4d3881106d6 0x2124422882b03f2) (w 0x236436883968ea7 0x218442e88e70c5a 0x18b61b586330c76 0xc4c15580051101)) (q (w 0x444256844f0f9b 0x10dc359862d0422 0x1f5c41b83cd08e2 0x1e5c1b58381071e) (w 0x2044422854503f2 0x16fc40f462d934e 0x20ac42487530c5a 0x10f441248358f2e)))) (q (q (q (w 0x239c362843d9302 0x46441a863b119e 0x1d4c205862d103e 0x20dc41585ad1092) (w 0x269c408836b0fae 0x31aa2d6c7b10f2e 0x226c0b9862d91b2 0x1aec1b5861d0c36)) (q (w 0x1af435980b30b9e 0x1e5c0a187d7106e 0x1ec40fc85ad057a 0x1b161b589a71022) (w 0x179c3b2862d0a2d 0xad405988690baa 0x50c3eb88370d7a 0x20440fc82bd0f2e))) (q (q (w 0x45c089836b134e 0x16b4362862d8f2e 0x18b43d845ad8f62 0x1ec40fc875c8c5b) (w 0x31740b246c58c5a 0x175449a86390b96 0x1d4e3eb88370156 0xa5c1488d7f02e5)) (q (w 0x1d4c46b82150c66 0x1f5c41b86c518f2 0x7e415e87970286 0xdac4d388110f62) (w 0x2cc35e41738c5a 0x1ec40fc879702e6 0xabc5e7884882e7 0xfdc1cb813b081a)))))) (q (q (q (q (q (w 0x18cc430885d1846 0xdac05980a3042a 0x11d40fc89a71022 0x10343e8462d908a) (w 0x1b1642289a71022 0xe1c1e28d0912c1 0x18cc31d885d11ce 0xdac41b88d7042a)) (q (w 0x1b140fc89a71022 0x315a3e8c82b0c5a 0x2f3c23388490992 0x217443b8961055e) (w 0x211423a89a71022 0x7e41108bc30d8a 0x1a5c42947d78276 0x20ac36281f90fae))) (q (q (w 0x1d7411146978f62 0x1a5c3e881f90ea6 0x7e41b586a30c5a 0x21040b9882b0d8a) (w 0x18b63cb87b10b5a 0x14ec25684e30f99 0x46440f8b63086e 0x151423a862d0222)) (q (w 0x16b442081731056 0x21141c0838f0f62 0x5ce422822f0f2e 0x230a2d6c4e11635) (w 0x2432316c56b0186 0x8bc422469783ba 0x16dc270889c8d47 0x1d4e2b585a88d8b)))) (q (q (q (w 0x35620b9c29d02e5 0xe2c1c3836d06de 0x9e02a8026853b 0x116a02ac1930a29) (w 0x78c07b445b81da 0x1d7638c87ae81ef 0x1ec63d783a70f3d 0x141437782d309b1)) (q (w 0x13623aec75d0936 0x1ec40ef875d06a2 0xf7443744d98f5e 0xac4557475d894a) (w 0x7ae0f881ea8f63 0x238a3e6c3e11289 0x21a3e8c7230cb2 0xbbc20047d7862a))) (q (q (w 0x228441e482585ce 0x1af241ac64f0cae 0x101c6ac821f0402 0x1d6c4f7813f0816) (w 0xf4c3cd87a90f4e 0x1e8c1a8836b0e32 0x3ec310421f8752 0x3ec1ed89f68c43)) (q (w 0x14a444b8a74906f 0x170a41ec6bd0a4e 0x1f444a745c387a6 0x1ab4290892e8fa3) (w 0x214e1328a6c9093 0x1d6c10f814313bd 0x1e841d487a30f4e 0x87e1d3879f0746))))) (q (q (q (q (w 0x101c1008a670869 0x8c0568c310816 0x21d41c28d250842 0x226c42e88a111b2) (w 0x1bbc37686f70c92 0x2d8c2648bf70df2 0x77c41b821f08ae 0x1c641e9879b06a2)) (q (w 0x1e7c1b583a90f46 0x10e41d187a1074e 0x10d61e688be843f 0x1694259853500a9) (w 0x2d7a02acb7d14d2 0x226c46e479b8286 0x1b3c05a80b310df 0x1542648cfd144a))) (q (q (w 0x50c3cd840b080e 0x1eb421a87a70eb6 0x56c3d48755043e 0xe9c3cf83d306d6) (w 0xea43d183a30f42 0x1eb202ac5550e32 0x321c26c87a715da 0x1e7c1e980550f4a)) (q (w 0x1e8c1d187a1074e 0x1562a987190752 0xea43d1821d0e31 0xe8c3d083a70f3e) (w 0x1ecc02a88b0843f 0x1ab44bc4055843e 0x247a2aac98b09b3 0x136238cc3430562)))) (q (q (q (w 0xacc2ee44d99522 0xdc444f45dd8686 0x87c3d94371880e 0x171a02ac0550a86) (w 0x3f4202421f8aca 0xf6c0d68426880b 0x108417e8574835b 0x98c0bd42fd87ae)) (q (w 0x75e25181d682f7 0x3ec58284070359 0x15602a87ae835b 0xd9a020c33b0081) (w 0x22c042830f0b2a 0x18944c3430f80de 0x2d5a2bac13d0c92 0x1d4a2cac43708de))) (q (q (w 0x9a411a47558a92 0x160a134c56103fe 0x98c65f4561927a 0x18442fd80af1412) (w 0x48e01081230c26 0x22a2fdc3a71039 0x7040de80450666 0x1d6e1f789e6837b)) (q (w 0x23cc10380df0485 0x2ad40c4867b0ade 0x1da403a807300de 0x3d402b805f00ba) (w 0x1da40de8188840f 0x6f40c28948837b 0x3ba0dec7691642 0x17c0de8ab50186))))))) (q (q (q (q (q (q (w 0x19ea0dec05d040e 0x6f602b81bd13e6 0x19ec1be823b0139 0x1bc0758ab50312) (w 0x81c0de807500e6 0x1da402e805f00ae 0x231c0e98ac8837b 0x21dc63987f4840f)) (q (w 0x2974439870911e2 0x108211dc25d0b22 0x77c1a882731146 0x145c40a8aed1036) (w 0xdac24a85cf18d6 0x90e0fc87c1102e 0x20721bec30b0119 0x57449a45178746))) (q (q (w 0x2364345815d8c7a 0x1744055836b0486 0x1fd440e82310f16 0x2ad43ce87e30a2e) (w 0x201411d882106fa 0xf0c6c58055103e 0x38c4cb82610492 0x1da403a807301c2)) (q (w 0x97405f808f037a 0x3c211dc0bf01de 0x140a11dc23b017e 0x1fba1bec2d71472) (w 0xe1a28bc80102e6 0x14240c9438787a6 0x142627087ca8327 0x15be1e983db0e79)))) (q (q (q (w 0x2f5228dc0430a35 0x1314155844f026a 0x54c16582e71252 0x19ac232846302fa) (w 0x124c2114153886e 0xb9c002899088c7 0x12b4494819f026e 0x11c421b854516c2)) (q (w 0x19ae15280088927 0x36623b4c3a91021 0xdac198479b8012 0x1cf401a873e8f3f) (w 0x1b1c1e988988f43 0x1e8e31d88e70c72 0x268a160c2c10735 0x20da236c46d0a4a))) (q (q (w 0x14d464647a586a2 0x1523d3c10309c2 0x46423647a9845e 0xffc3f4446d852a) (w 0xf427e47ad87e2 0x2be410b82990a52 0x189431e86db0d22 0x464391871b0e3a)) (q (w 0x13f634f8802807b 0xc1c4568a7f0f95 0x189c1f24307851e 0x1ed44bc8ab707cb) (w 0xbd4070469f950e 0x204c5bb83868db7 0xd40b9836b0752 0x8bc02a81f91006))))) (q (q (q (q (w 0xaac4168d98870f 0x94c2ba86288f5f 0x26043d1854f0d16 0x2d0a2a7c1f90232) (w 0x217437d89610ab6 0xd40b9836b0f6a 0xa3c18384928f67 0x31ac3d98681070a)) (q (w 0x115c33882f705d6 0xed42a7882117c2 0x1ed41c381f9092a 0x1e6411780550c46) (w 0xd40b9836b09fa 0x1eba183c83b1006 0xc1c23889f5000a 0x153c41084370f96))) (q (q (w 0x1ed42a28495076a 0xd40b983811076 0x7e427e879906d6 0x188c1c3822f00aa) (w 0x94c31543079006 0x1b0431e8575038e 0x4640fc876b0d96 0xe8c18389fc870f)) (q (w 0x124e0fc80da860f 0x126c42d88631329 0x153e37f87a889fb 0xc1c2bac3a70fe1) (w 0x2d415b8398860f 0x126c2508206856f 0x81e0ed857d150e 0x2e8c4b2802110d1)))) (q (q (q (w 0xe660fc87b512c6 0x2d4311c0210ba9 0x8441098d490bce 0x18f44a182271846) (w 0x1b060fc87b50c92 0xa3d9c3b518d5 0x255c10a80038072 0x994324863d1762)) (q (w 0xc5d8421583f2 0x240452e87150c92 0xc11147c184ca 0x1924001c1f9044a) (w 0x99413181828f97 0x204613283068307 0x18f427d80a30425 0x159c3958bd10df2))) (q (q (w 0x2204264887d0636 0x11c40a983cd0f36 0x1acc37f8805086e 0xdac404854503f2) (w 0x1fcc3f080350ed2 0x1e9c3d48789101a 0x15143a983a3074e 0xea412f826304ba)) (q (w 0x287a395c2311022 0x1caa3cdcc93192a 0xc4c27a45538aa6 0xf34256844f1102) (w 0x44421b8471086a 0x151457c8211100a 0x1f843f980350f12 0xe1c402431383f2)))))) (q (q (q (q (q (w 0x203408185090862 0x194450485d518fa 0xc4c31988cf10c2 0x1ed40fc86b3092a) (w 0xdac2c887891012 0x1f843f980350ed2 0x126c14a86948627 0xe9c18987a8870f)) (q (w 0xc4e11885530746 0xe8c2cc84c902a5 0x193c2388877074e 0x77c12c8c7d100a) (w 0x1e242a9854509ee 0xc1c2ac85730462 0x172425441538626 0x244436f8177039e))) (q (q (w 0xebc181832d0c4e 0x9662bb825b0b32 0x57438a872314ba 0x115c117805503f2) (w 0x1e2440485530f6a 0xc4c18385590462 0x16d43f9415382a6 0x54e0a987690746)) (q (w 0x1c8c52e8a8104b1 0x1ed42ac815d0e2a 0xea40a9425983f2 0xc0e054846c82a7) (w 0xc4e18385b70b59 0x10dc1d7c9f516c5 0xf3623a82310a8a 0xf343f1821d0625)))) (q (q (q (w 0x340a9854508ea 0x8ec00a43138ace 0xbc18882f48477 0x1cec52c80e901c2) (w 0x8ec4f8808d00e6 0x1e943a1423b8ace 0x1e2c40d81df0476 0xeba11dc5730832)) (q (w 0x8c42a2843708e2 0x54c11883130476 0x99412c423b8ace 0x8bc183805505eb) (w 0x8ee1d3823a8627 0x65c0fa822f0325 0x27d4037808b037e 0x151421b847116c6))) (q (q (w 0x2e4c3d441938462 0x1d0c1d387e306d6 0x64e11d8193037a 0x253a0dec8710959) (w 0x844183863310ee 0x1543d7810f03f2 0x15140c081310412 0x11c421b85730462)) (q (w 0x444005815316c6 0x6fe1178136821f 0x43e11881bd021e 0x1e6a0dfc231037d) (w 0xb345b685710b46 0x12fc09882091216 0x11c421b81bf0302 0xbac173800b16c6))))) (q (q (q (q (w 0x2c4ff84ac8017 0x8c42a289f5021e 0x2d8c23884370ae6 0x11c45b1894b0017) (w 0x43e1188545086e 0x6062a289f51669 0x9041e983a70fc5 0x64c087878b0e5a)) (q (w 0xc1a087c1530462 0x13ec380419395da 0x5e60bc81770946 0x19240ae858305c1) (w 0x90a0dfc1f90f6a 0x101c25085eb04c6 0x1084543857d0816 0x5e40df86b70e2a))) (q (q (w 0x1ed42e880a30156 0xc1c3d483d3102e 0x54c2fd87e3043a 0x43c118878b0682) (w 0x206c576831282f3 0x8c422b878b02f2 0xb400541798ae6 0x10dc2838b61089e)) (q (w 0xcd443e8b6308e2 0x5e421b847116c6 0x2e0a98419021e 0x12b40de887d0fad) (w 0x1ca408884ef00de 0x196431e85b9126a 0x27d45fb80050df2 0x11c421b84190a8a)))) (q (q (q (w 0x54c3fa8b630992 0x1ff40ef822f00aa 0xb6118800b0f0e 0x13dc08182f5060d) (w 0x154016857308ae 0x1e1c3fa8437045e 0x64a005c2310016 0x1e1c2b9845704b2)) (q (w 0xc1a016c4f70462 0x11d412e82650d8a 0x43c01687a8821f 0xb42a787fc805b) (w 0xb600582310f0e 0x5e608c87a30b7d 0x2c016879f02a5 0x6f61d387848327))) (q (q (w 0x2c11886ff0326 0x15da0c9c22f00aa 0x64c62341f5926e 0x1540c9879302f2) (w 0x2c0a98231045e 0x6cc1e987848017 0xe9c576830704b2 0x15cc0a9823108ae)) (q (w 0x1ea40878193005a 0x1c0a005c3a30016 0x8bc3468b470976 0x145c00285650b62) (w 0x10dc23883a70302 0x1f8a016c00b0462 0x1fd4087c03500fa 0x8c41d1802d103e)))))))) (q (q (q (q (q (q (w 0xe9c4ba402d8016 0x2d8c0bcc81f0746 0x5e20c0c00b09de 0x238c39341798016) (w 0x1c8c18486590ace 0x23fc25d8c5716c2 0x99400585170fbe 0x2d8c264802d060e)) (q (w 0x10dc238888102a6 0xc6c2a281810462 0x64c11789388327 0xe8c4408005001e) (w 0x10dc0c082310a8a 0xdfa0c9c17908e2 0xc441178bd5157a 0x145c39984bb16c2))) (q (q (w 0x604016800b0462 0x5e45b18471086e 0x6061d181930702 0x2d8425781c90389) (w 0x141d385170556 0x2c11885451102 0x60417582ef005a 0x5e45b18471086e)) (q (w 0x77c645402d8746 0xd3c6654179805a 0x17d428f85050886 0x1bcc3e388b50ee2) (w 0x134c268887710b6 0x193c32886550916 0x77c3da82791496 0x1bbc61d418184ca)))) (q (q (q (w 0x192c57d8ab90932 0x23fc0dc87a88327 0x1494560843c8367 0xb7c3b580490a3e) (w 0x19b434586cb0e46 0xa5413287b5042a 0x1b2c35f41b98232 0x73428e82150932)) (q (w 0x6e41a085c90232 0x16f4117805503f2 0xa540d987fd08ea 0x23fc01689fb0ff2) (w 0x2c1d183a70a2e 0x6ce0a982650462 0x1eb4060807501dd 0x2e0450b86890312))) (q (q (w 0xd446238c4508ea 0x145c00681530682 0x6e600583a3074e 0x1ab428d84990d91) (w 0x15a424884e30b12 0x1a240c483c30f5a 0x71601a8b81142e 0xd743d68aa70fd1)) (q (w 0x311423a88d1038a 0xb40068545188e 0xe9c28b803502a6 0x23fa0e2c00b0746) (w 0x145c016823102de 0x5be00583a3074e 0x22d428a851f1261 0x57401e84e50d96))))) (q (q (q (q (w 0x31140e284750492 0x5bc0e681df188e 0x6ac3d087270372 0x340fc8119112a) (w 0x54c206803504ca 0xe8c1d3851711fe 0x240c01682310016 0xe9c28b81b3006a)) (q (w 0x240a01ec00b0746 0xe8c1d38517006a 0x1ae43d6416f8016 0x130c2c581050332) (w 0x1c9c670824915f6 0x124c0bc87a1009a 0x10e4006815309ee 0x159411888ff005a))) (q (q (w 0xd401e83070b62 0xe9c00583a30a2e 0x2bb4623410582de 0xe9c28b8035020a) (w 0xf4183800b0746 0x1dac2ff86ca820b 0xb408c81030862 0x1ff41a881928207)) (q (w 0x54c18187a10206 0xf418385b1001a 0x2c1d3851711fe 0xb44fd82950462) (w 0x2e3d483a3020a 0xb6039826d01e5 0xb445789970ed9 0x174457403d817e)))) (q (q (q (w 0xa2a081c02d01c2 0x65c03541058012 0x25aa035c08b010e 0x362c1f58153801e) (w 0x4c0a9416f87ea 0x5e624d844082a7 0x19941a2832105ad 0x134444641938dde)) (q (w 0xf4c14a8178832f 0xf1c2ad886682f3 0x14a44824199880e 0x41600781048357) (w 0x20c20d9c5591211 0x9745b241b98cb2 0xfc41ff8152838b 0x1b1c38a81f48393))) (q (q (w 0x7d610886390c7a 0x8260fc826512c9 0x5ea10ac1430d75 0x284c0b9417b84be) (w 0x7ac045422f806a 0x90e3ab80548477 0x9661a3840b0841 0xa2e2748bc50b4d)) (q (w 0x1f6a166c3c706e1 0x11ec3af42e18816 0x1a3c3c9878b17c6 0x31ac42589ef1626) (w 0x1e040fc82bd076a 0xbdc005878d0f1e 0x1e1c1e985d106d6 0xe9c3c287970746)))))) (q (q (q (q (w 0xbbe09a802e85d7 0xed2175c2eb1121 0xaf43d942f5857a 0x17441b581f912fa) (w 0x1e343c7878109f2 0x152181c3d30016 0x2d0444f4205840a 0xc2605f85d8860f)) (q (w 0xc4e3cb83d30379 0x17467883330acd 0x1e641368b2102ae 0x1d4433c80f5043a) (w 0x1d407d87350016 0x1e2a18dc0fd0e4a 0x4fc3cf828f05de 0xd740ca879304aa))) (q (q (w 0x26ec4f880850682 0x20946ad831b00ae 0x1e3403a83a70f0a 0xe8c3c384190016) (w 0x3ec39a83130f2e 0x212177c0fd0e4a 0x18b2079c0f304c2 0x1e642a187530b6e)) (q (w 0x1d440c48237043a 0x18b211bc7350016 0xc6e2d787530a1a 0x81c15e814703c9) (w 0x150c18d825d04e6 0x2a1c2bc86350a46 0x1ab4389884d0842 0x239c32886410d1e)))) (q (q (q (w 0xa3c1a085c31336 0x66c0ca802f011a 0x174405182370316 0x3cc039899700aa) (w 0x15c07180e10776 0x1d443c78781002e 0xeb4392800b0f1a 0x1e1c1b587350186)) (q (w 0x280c2528c6a81c7 0xaac229878b1626 0xed402e80e10346 0x21cc15e85d11642) (w 0x15442a81f70a7a 0xee433c8309013a 0x3bc0b6806f00e6 0x1e141b580e302e2))) (q (w 0x1e343a8878f0f02 0x30c07e87250016 0x1e1c07d87351a2e 0xbac3cb82ef074e) (w 0x4ec3130746 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11438305440071300743187),(1,11437368682001281228821),(4,119860593524869),(5,2040039),(6,163),(7,119860593524871),(9,119860593524883),(10,131951194325124),(14,446468079699696563647250194224706793029698),(19,4828476134962264234462901205556925385846882309),(21,14228693133),(22,140199477854353),(26,16979255381),(29,596759038729724023150615363765),(30,9408654718195404529809),(32,15436669071),(33,9076870068535266394289),(41,15385147562957692182545),(42,1474612),(50,71334740861516989099909253),(52,1842034377115516977),(53,7674764354758795968644),(59,936862533759131793),(60,1139543212379906212),(62,1139536064345866327),(68,936845489248239751),(72,3099179117818564100100),(75,1270064574820999191),(76,124824616366432827151122451),(77,117661972979867),(78,9298280501822315888673),(86,1918587496001439842308),(91,11438233373679492153362),(93,1139540462862303411),(109,34155881083294467783729181),(110,1135028614817218715),(115,990895284665163916),(118,279808000370424893023302664236),(123,175929443983377),(128,51509734987502575367690101888523583492),(129,77075957791444928212189329),(130,981900731069595794),(131,508960090515382304),(132,1148557009375502524),(133,1148557006959247517),(134,9408924949567820423340),(135,1139536061325410391),(142,9076838540038198648975),(144,10773132750418941878293),(145,51509735019697782244991319918399160341),(146,10773348927599370608644),(149,76473782525628771802038429),(155,810742502202318980),(156,1026915284316102788),(159,3800443658184346435652),(160,117109935022227),(162,1153061709319946430),(163,170431214927919),(165,1153061709319733421),(166,1387137823630499845),(169,131956026753228),(170,95668787273862),(171,126455515512999),(172,126455515504774),(174,238048428597289),(182,120957151977626),(183,1080987620459790493),(184,14698397853),(185,138546787311701),(188,4686036006804833181781),(189,213862125658156),(191,140202162643134),(192,38387564191842029642522656),(193,33551602663459633196646444),(195,13893091473),(196,102266259734690),(199,14020966716627682312237),(201,1873559574641500228),(203,314470925711982435748956061728),(204,4612172460519565484112),(213,170432825810982),(214,7708187255893969360899243682316317),(216,13209201878897367883817),(217,572025878662856733),(219,227053312294950),(220,29059702816),(221,631425288912419899384035377314),(222,136900472635432),(223,1072088113765331289533491331076),(225,17047683135),(226,140204713123903),(227,1860055372158091323),(228,1139542661952815261),(229,32039670540121858879045636),(235,13577366650331427348521),(240,7464738912279247243005853398540305),(245,1085469776657268881),(250,4612172462716038299684),(254,9335174030110769184956),(258,12013690932),(260,69822545395732),(262,4169401036213244305413),(263,169328347742228),(266,1333127619021185060),(270,572025878663061589),(271,9482775009797043257568),(277,1139547059999383758),(278,77380661411837420672221341),(279,1531271707766267924),(281,16644374581),(282,15385134030717125541914),(285,8892267494515951149198),(286,1085491219147276433),(287,9076816015442857910427),(288,53332488298513),(289,9408979020803176939572),(292,1139514621251829917),(297,1387137825644060713),(298,9298149904035226034316),(299,138551150149788),(300,12987016787981905879119),(301,210015244755038),(304,105016045478050),(307,572010485298888733),(308,229256697700378),(309,572019281593352221),(311,139654017310906),(312,13577312604387119980577),(315,1544791301735039014),(318,554002134573219925),(319,9445881522749269713084),(320,14648255077280829849604),(321,139102919499933),(322,216060880781411),(323,887298196832829572),(324,126457864577158),(325,633902378359595188228338614447),(326,124804368744580),(329,8782535928677774487155115175559208),(334,102762605791365006471888902),(335,11953940565911115702276),(339,8449568142650095313029),(340,125358554316997),(342,125358017388676),(347,188022797295623),(350,463918595878305799),(351,99143944944950097314693188),(352,1108012516356276431),(356,126458200178887),(357,117661570228358),(358,4612122917624860950560),(360,14906410433264648798240),(361,15385147569556373119061),(362,139650795888782),(368,1585320400987480096),(369,125358352932996),(370,15053020595190753755202),(372,923326993851793540),(373,9298280522168046198824),(374,932334193106534532),(376,572019278640160788),(377,986377388634980484),(378,8052371654595078839085860039049237),(380,99143871148965503038455812),(381,76170148901982388362551436),(382,114860939934234693262360653),(384,13429734148748914237484),(385,41375629123133249507349257950496882720),(386,3800421130838011592726),(387,37782510954696409709330464),(391,8855446058464609181831),(393,9298280501822316322856),(395,508960090381336593),(401,180326282944580),(402,1031444175731146949),(405,4685896367175616561172),(407,37480722248663321169739820),(408,4612194980717128228946),(415,8892402623948269338766),(421,1148555360443424943),(434,572010484828905494),(444,140202431144134),(446,61151141045592451034640000539163131952),(451,1878069771674361941),(460,1787976884983078944),(473,9335119967121145446562),(474,14647097636781151133702),(475,15385147559110341468186),(479,1333091880732508167),(480,1126023616599310493),(487,2535563671855190644012429787316228),(495,279252317310943252),(497,17047101582),(498,53171269989667405922270524238647861280),(499,2515281262251981731506388558430236),(500,3099179116718851145732),(505,3099179116718851170310),(507,188022797295635),(513,1135030266232471708),(514,193520556818449),(516,122408425186410819356295234),(522,4612077878327770497053),(546,1603336999258103813),(547,202326246514785),(549,1153060607123431581),(556,4686036006802215575572),(557,59485244978705468047377955252112670764),(558,1612356293946564646),(560,4169459609947844509728),(561,37782510954696407427350560),(563,1071984270166769830),(565,77380587431177754084917405),(572,9076883578784258318534),(575,1878069770264682532),(576,1531279404348096532),(577,1117020816129425449),(580,33854018585804027250196524),(582,1035890043883544624),(586,391858250913751047),(587,13577312605488041173069),(596,13429734148748914294828),(597,12545173129390964776980),(604,633898146676441616215547707565),(608,3579091732649252093981),(610,1135039063399170220),(611,307042076661112988414421516332),(618,1044962121572991142),(620,4612140935321771155488),(621,13503521126143398363182),(622,13503584177088541343790),(623,13503584176538181550126),(633,1080995317645164718),(636,68725181423645),(638,15385147569556373078084),(647,9482711949501822804108),(651,138552828133500),(661,208915598663771),(669,1085497268072390820),(675,136905774579798),(680,170428463538214),(682,37783433305407045442838560),(688,1540401502701821959),(689,56631627259945),(691,114358941220999),(695,954848891298914397),(698,139654687866964),(705,1396163716596441095),(706,16644743264),(711,76473708756679523212951740),(713,140754603081900),(714,1085494519158710445),(718,14093884491595690663998),(719,122406174444905658178486278),(720,3800421137435886690326),(725,140754603065534),(732,175928370339857),(735,169331569106985),(737,12544348973408069525572),(741,3481897),(742,1769950938648330244),(743,1787965337157812228),(744,563000536660877332),(745,14352044320389790793794),(746,1823994134176776196),(747,1842008532686258180),(748,115460868882579),(749,1878069770264682516),(750,3800466178930859606048),(751,136353804877921),(752,14499618272979467206722),(753,1445717610041311280),(754,4686035998007800537158),(755,222108462866476),(758,3318029),(759,3481873),(760,3514641),(761,3547409),(763,10773348923201055662093),(764,3252501),(766,3186967),(768,3350807),(769,3318043),(770,3350811),(771,2629917),(772,3547421),(774,208915598696540),(776,3252517),(778,1148557009912471759),(779,3252519),(780,262463237744544753136515039236),(783,51509734935510302828009201757075947524),(784,563012082607071261),(785,14942159957622517809158),(786,3547433),(787,14942340130748496445506),(788,1783483730447679532),(789,1819512527466643500),(791,4686022494356817559590),(792,4612194980717128286240),(794,9371909852130196578344),(795,1612345298226176041),(798,3547445),(799,1878056576125411364),(801,140754602025023),(804,3547447),(806,1085494519158989007),(812,3547457),(813,77380587629366377950445736),(814,3252549),(819,116561924366471),(820,3984960646211441074212),(821,1031444175261311109),(823,218259904036963),(824,224307217989731),(825,14610298737421724516418),(826,9298240007367076249757),(827,3318111),(829,1026900988382969956),(830,1711436586065551445),(831,1134987379439861884),(833,8818403911391540322345),(834,17114292381),(836,77380587593326032367927453),(840,3449175),(843,2287580933617575141384),(844,132505043869836),(845,119688268305299409180672066),(846,486445391383273513),(847,4237620758465098473318042452438281733003354144),(848,311992929976338370547801489474),(849,16912916604),(850,89469366052500624518725640),(851,981902380337037398),(857,3136315816840482070533),(858,1035908187637710950),(860,113811265822860),(862,463918593730748438),(864,15975357804924149080102),(865,15385071001765033975876),(870,9445881516149313994914),(872,262472608284899501994368229380),(873,3481959),(875,1819512527802212369),(877,623989487800145833646370300044),(880,34156213151733582917926950),(883,6247244621162274576897000062631940),(885,631425893780622077590462054441),(889,3481969),(890,762603103169222970812420751366),(893,1860053722890649650),(894,136354073264332),(898,4686035996358532907030),(899,77380144857964065217847501),(901,115460667580563),(902,118780872923779590154469442),(907,3137905),(908,3579091736498683510792),(919,9408979020803512483997),(921,9335034403677772824780),(923,1585320400316006429),(928,175925014896672),(937,1153061708849963198),(938,1153061707843330238),(940,34088417493014),(941,120410818969757),(942,4612235513112969232461),(943,1032512118910716580204273639445),(944,169330495365149),(946,1535784102480298022),(947,12987070831177568526416),(951,13503584177088541483054),(952,210015244501051),(953,1711436585461579821),(954,162730472669201),(956,1589824000480419869),(957,563017030140936221),(958,238718271262851104),(959,1819630178902294560),(961,105015105691788),(968,14093884496543895789647),(974,140202431127709),(975,4612194980717128245333),(980,2039860),(981,1531292599561445461),(982,9335047913376740253780),(984,1477234009930588168),(986,67),(987,1477242806694608904),(989,3579082718850914066440),(991,1878047778421514260),(992,314474552489432275736162902037),(993,508966136889983024),(994,1085480221950582929),(995,1720444883154198590),(996,1148550411634614491),(997,15975267724133830926357),(998,572025877857435677),(1000,4686035998007800176657),(1002,136349240836228),(1004,108202661339683947062591529),(1005,1585320401457242144),(1006,61151627840759840220177419432091844640),(1021,1148550411634647175),(1029,9445872513899338244253),(1036,1540300898462031959),(1042,1135030266232471759),(1050,11843381705806361255968),(1051,563003285104361501),(1052,436900847075852320),(1054,463918595072925718),(1060,194072191664211),(1062,12618036870511105556559),(1063,175924880678944),(1064,1720444885033271358),(1065,175930384064541),(1067,14021056788617746849869),(1068,3099219652963989602310),(1069,3416421),(1070,3383639),(1071,792315781208162599688567537696),(1072,3383607),(1073,3416445),(1074,4612172460519632535584),(1076,1787976885251268612),(1077,77077913376038260135559344),(1078,4612235513113439019090),(1079,8458027275819689715325074676006918),(1083,3383679),(1084,382851052867067924),(1085,3121521),(1087,3416349),(1089,176480140107868),(1090,311992929939422362203222278210),(1091,15237506057473788264511),(1092,74357719601440902302318798),(1093,3137889),(1094,38387453493361538668937248),(1095,572025879736918057),(1096,426024),(1097,9445881516150924607650),(1101,3416405),(1103,29319919527919614859722784),(1104,3514721),(1106,572019281996030039),(1107,103366643654796),(1108,115461271535763),(1109,3449173),(1110,1085494519158907076),(1111,9408654724793481052317),(1113,1153061709319864508),(1114,210015244730462),(1115,3137857),(1116,1445712109395943465),(1117,2629943),(1118,175929444081696),(1119,9408924972111030304974),(1120,3023207),(1122,1153060608666992819),(1123,262470492037476332793191841836),(1124,13209264929291949719559),(1125,1153060607526084765),(1126,175934678630432),(1127,3416373),(1128,9445872508949925167261),(1129,1148557009375576279),(1130,1148557009375387855),(1132,1531277205324841037),(1133,1585336894333091919),(1134,6896281736338511092681136326983686),(1135,1148557009375371469),(1136,9408979023553701314722),(1137,1441221706256818193),(1138,34155733486841473364394004),(1139,3514709),(1140,3383655),(1141,139102919516317),(1142,1139531666702352538),(1143,4612194985665198948420),(1146,8560320698772861894829),(1147,34088417542176),(1149,238718271262818324),(1150,15348254081408953876528),(1151,1139528367697362984),(1152,572025878662783014),(1153,136903425425460),(1154,170432825540646),(1155,69822344118304),(1156,563017030140674077),(1159,76170222797047273213313074),(1160,2271904730338006202848682145497134),(1161,9298276022417515315250),(1162,572025877991956559),(1163,1724930340168548422),(1164,3449161),(1165,2892105),(1166,3579082725450534092808),(1168,139104865665236),(1169,4686022485557972975654),(1170,118209647976595),(1171,51509735027119074365772026651791638532),(1173,1139514621721690274),(1174,3449129),(1177,4612235510914415722528),(1178,20669964324),(1181,9335137995816192155860),(1183,508960090515554321),(1184,1477236208484007941),(1185,170428463489062),(1187,38387896215219308503482400),(1188,17047077006),(1190,3514711),(1191,1720444885033295959),(1192,1477234008655208465),(1194,11363649242107861958661),(1195,170432825565222),(1196,12544222866021097578525),(1197,23689936928),(1198,436900847075967008),(1199,1531274456545656883),(1200,1540282755446382662),(1201,279252317310844960),(1202,279252317310812180),(1203,4169419077552741957661),(1204,9445818464106941382829),(1206,11879637126),(1207,1148555905367113890),(1208,8855365009064546492550),(1209,4169401048307872350216),(1210,1139536064413335652),(1211,1711436586065731629),(1212,1585320400853245984),(1213,2951794330158475034632),(1214,2535563673064706809012201162276892),(1215,1531279404817883156),(1216,1531279404817883218),(1217,76170038298081338793754757),(1218,14021056788618216644628),(1220,314468810017979611403778146310),(1221,15385147574503101579341),(1222,228703787860036),(1223,563012082002665504),(1225,4685909893919564873760),(1227,851279847053607069),(1228,77078319285482021289984190),(1229,1878069770264944708),(1230,3023201),(1231,34156139337732942207516704),(1232,34155881083315910609518624),(1234,140754603065523),(1238,8560320698774472466596),(1241,114363102265489),(1243,3481929),(1249,1148553160883396798),(1250,1531332181376016466),(1251,9445881522749001547966),(1253,8560320698775009263749),(1254,69827377725472),(1256,120958896808083),(1258,140204243271867),(1260,3579082725449997352992),(1262,508966136084504593),(1264,8855446074958625775758),(1265,1711436586065731685),(1268,11745419406),(1271,34155954870293305429254226),(1277,16710811732),(1280,163282174902280),(1281,4612172462718655832146),(1284,170430141284371),(1285,3394583760616229994504),(1286,4612235505416387600413),(1291,132505111224465),(1296,990895283725639825),(1299,9076870067985174544455),(1300,1531277205727518788),(1305,34156213174254881468710950),(1307,3800443658184345960468),(1309,9445872513900143747260),(1310,1035945576267300947),(1311,1080981565830127687),(1314,12752117905),(1315,1711436586065502237),(1316,9445881521099733713007),(1321,12987079838376621506589),(1322,990895283188768901),(1324,1080961229026295973),(1326,208915733127260),(1327,792725353370058887),(1329,1720444885033402430),(1330,9445881518900374765730),(1332,9445881518895878471842),(1334,175928370511901),(1335,5132068656567198230337482188521504),(1338,1612345298024710185),(1339,1612345298226036777),(1345,8412706206641659805853),(1347,208915598639163),(1348,1148555359906619582),(1350,1148557009711145135),(1351,307042983687519092713074475052),(1356,1878056575655616589),(1357,1612345298024325127),(1368,108312969494662),(1369,1333088032240345093),(1371,14020966716625668907040),(1378,1085481321462112396),(1379,1148557009375428796),(1382,1819512527466668073),(1383,1148557009375109293),(1384,572024229194088480),(1385,1771099122801142136840),(1386,1148553160883462334),(1389,1139547059999326365),(1390,1139540462862303419),(1391,1932097572630560800),(1395,9445872508951535780027),(1397,4686035998008270356512),(1399,77380661402830224840515782),(1400,2941239),(1401,572008833883791398),(1402,1148550411231920273),(1403,1535794549719973938),(1407,13577366650332836921392),(1408,1080987069898653895),(1409,12987070831177568526368),(1410,1585335794821480477),(1412,9445881518900173586555),(1414,837764099563708551),(1416,1589797059492626440),(1418,29319919527918515347783700),(1420,572013784035156009),(1422,990904630581108881),(1424,140200551743650),(1425,96766755176583),(1427,12987985061900917964832),(1428,1603350193599430733),(1437,1116978476005171285),(1439,4686035998008270110749),(1444,1661881594988331040),(1445,34156213124709237045723168),(1446,37782510954696409709019158),(1447,936845491127427217),(1448,9335178527112722612397),(1449,120960977641668),(1454,616568796932149592303285739560),(1458,140204713124030),(1463,20669964308),(1466,1585320401457348637),(1468,140754603090095),(1470,17181958319),(1471,15237906891035434999890),(1474,13893091503),(1475,1153061709118578919),(1477,8782530966338594028248931724574726),(1478,1153061708514320574),(1480,1148557009375502556),(1482,9335178530960543547549),(1483,238047824592916),(1485,238057085599776),(1486,21476401329),(1489,34088216166422),(1491,210015244730478),(1492,9335137996365948010660),(1495,170432825540630),(1496,170432825565206),(1497,77077913146324988097437841),(1498,990904628500709521),(1502,1148550411634647238),(1503,1108003719927685255),(1504,1878068121400131637),(1509,1153061706366836926),(1513,2695489),(1515,1657386792661942313),(1518,77380587588826833874288797),(1519,76473265944715673285705885),(1520,15089819494550180372486),(1521,1878069770600489028),(1522,117110136324243),(1525,77380587633858430155210914),(1526,16644743254),(1527,15385147558008279416877),(1528,131957436235919),(1530,138003474981060),(1531,1657386792662081584),(1533,12544348973408069525524),(1534,193520556802065),(1551,1540287703248683030),(1553,170430141087763),(1554,13503584176538181550119),(1556,732948758531360015135107252228),(1557,14315123789751604518916),(1558,140204511649967),(1562,1153054010859167901),(1563,9150575965740274655389),(1564,29058646064),(1565,1657386792527724585),(1566,69825296908320),(1567,124809335447748),(1569,1744982),(1571,136905304703060),(1575,2150158272886700134584118252052486),(1576,6247229765881803170348101124898822),(1577,140204713124078),(1578,38387564232374426289029168),(1581,262470492037476332790507159556),(1583,1819630178432000032),(1584,1477234009930588228),(1585,562997787881807901),(1586,130306893258909),(1587,116010960257179),(1589,119687567288493311217205314),(1592,9076870067985173766183),(1594,1148550411634647206),(1595,9076870068535266394247),(1596,1396172513494868009),(1597,262470492369526738817313333252),(1598,175929444253737),(1602,208915598770235),(1603,3800484193329906098217),(1604,1477237308465479748),(1606,9445881521099197178046),(1607,13429788191944442781740),(1611,2535563671855448907461402672087084),(1614,13577375657532226019376),(1615,15237582618667923464254),(1618,14647034586384019038212),(1620,1711436585126027349),(1622,311994441502547770308997775426),(1623,226506979131433),(1624,170981641928745),(1626,15385147574503235821645),(1627,1585320401323032605),(1628,1860043277261791273),(1629,1585335794821341216),(1632,1441205211233591313),(1633,12545173132139743846429),(1640,1531279404482338836),(1641,9408965512754752176318),(1644,1711436584052170821),(1645,25502392427),(1653,1387137825308483604),(1656,108862792409223),(1657,1711436585126035515),(1660,1148555360443424958),(1662,1612349146650951721),(1665,1085497268072390852),(1668,32039855025580842439712786),(1670,1878056576125411410),(1671,9408979013656687059101),(1673,1035947774888738918),(1675,981897982156013608),(1676,77380661420849022000005282),(1677,9408979020803512639650),(1679,882795697455374469),(1680,14020912673430140526628),(1681,53175367061162517051377537936527605766),(1682,188022327492615),(1683,131957436235966),(1690,140754602672239),(1693,96768768483468),(1695,783720904035377307),(1696,9335043388883439165585),(1698,14315123785353289572356),(1700,1387164214124494893),(1704,110628150043578852197384245),(1708,32039855016569794759639046),(1709,14765236371),(1710,15385048483766427336781),(1711,1153054010859290831),(1716,74357830281905344559308966),(1717,1117016417478754461),(1718,1117016417277452433),(1736,1384500),(1737,4612194980716792684626),(1738,9150657044827889516646),(1742,74357830281905344559440047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236460f80230da1 0x226c42e85c317f6 0x8e1b586ad0d56 0x15468c824b0205) (w 0x1c943c983030b6e 0x109c5fe897906a2 0x17943cc8b5d0ea2 0x8c005878d056a)) (q (w 0x179444f87990ad6 0x1e343c78781056a 0x1e141b580c30016 0x38e68b8787074e) (w 0x1c9402a8bb30a31 0x109c5fe83030682 0x31944be85550046 0x2e342d28b210aae))) (q (q (w 0x1e3c3c084e70b6e 0xdac005878d0ea2 0x109a079c54301a2 0x1e044be83510046) (w 0x1e4c005878d0f1e 0x2baa011c0d101e6 0x209401187990c6a 0x38c3c384190702)) (q (w 0xbac1d18313013a 0xad418340238f2e 0x48a079c00b0f1a 0x11fc2be8ab7094a) (w 0x196432488630bb6 0x48e21386b70d5a 0x796448878f0692 0x263c3c985b71719)))) (q (q (q (w 0x189c1cc825d0bce 0x18d40f2840718d6 0x1e1c3c7878101e6 0x8c0688891063e) (w 0x1e5c1d182eb01c6 0x6f2011c09d0626 0x1e5c011873509f2 0x148c4b240239122)) (q (w 0x261204ec90901f6 0x152071c68b0e2a 0x4bc02a40f38496 0x6f610d8054825f) (w 0x1520f2c20300a9 0x91c02a4203848a 0x4c60988054840f 0x4da09ac13500a9))) (q (q (w 0x82c12b41378416 0x86610c80548437 0x15211bc24f00a9 0x265c02a4245849a) (w 0x92e4958054848f 0x152126c92500a9 0x176402a424f959e 0xaae5f2805484af)) (q (w 0x152175cbb300a9 0x112c02a42ef9196 0x43608680548607 0x152183cd1b00a9) (w 0x343c02a4309915e 0x8b611680548627 0x244a12ac20b04a9 0x23d402a431b8416))))) (q (q (q (q (w 0xcd6105890e8643 0x19d21a2c20b1305 0xec02a420b8416 0xd1e35180548077) (w 0x1521a7c59500a9 0x40c02a403d807a 0x40e1b1808c80ab 0xdc63f6800b0fc9)) (q (w 0xb760b48c7105b9 0x15242d7821f0b55 0xdc401a87f6843f 0x15b40f2854086ff) (w 0x231c14d84fc8733 0x126c4318ca9192e 0x91c5108308875b 0x79410181bc875f))) (q (q (w 0x154016824683cb 0x18641df85d4805b 0x80e290877a80ab 0x23a4111852714e9) (w 0x152c2b585a48773 0x5ce01a81728777 0xefe467889b0955 0xf363c381431201)) (q (w 0x1ffa1f5c1df1939 0xf361e687f70016 0x1e1a1fac5630f51 0x1fd400587f70ac6) (w 0x117221ac7ff0462 0x132c322862f0da6 0x1ffa21ec26512ae 0x1f042e844418752)))) (q (q (q (w 0x1bcc138444387a6 0x219438a87110f96 0x9c61e985d10afa 0x1ffa225c17b1a89) (w 0xd2c124446d8462 0x15942c385890392 0x78c07e846088e3 0x6c493821288eb)) (q (w 0x18f40b286a50226 0xae437c86490c4a 0x1ee43fc86e117ee 0x1fdc0a184410fe6) (w 0x77c3ff81f90016 0x6e23687870ffa 0x271c12e8cb118f1 0x1fdc3fe801b0992))) (q (q (w 0x151c23687870016 0x6e3ff88030b62 0x9864e382610a29 0x3ec05481c512c9) (w 0x98427482490e7e 0x28ec23d84af13f6 0x7162d885650ec6 0x6c0e285630fe9)) (q (w 0x2c3fb88030a8e 0x1e1c22087f30ffe 0x1a9a00dc1f908da 0xfc406f81cd158a) (w 0x15fc39f82731016 0xe9c4fd81fd1986 0x1ca40d887f50cb6 0x1b4c32785bd11c6)))))) (q (q (q (q (q (w 0x1ff4467889b0b96 0x10f4320864510c2 0x50c00d826512ae 0x1fcc3ff800b0fee) (w 0x6e23687870882 0x23a44a1825f0fb1 0x16fc253863310c2 0x117206fc1430d3a)) (q (w 0x15e412e85571492 0x218447487151286 0x9520d8c6330c7a 0x17c0f884550622) (w 0x2f8a0e2c7c50962 0x7f61e985d10ebe 0x9740c387530d4d 0x7140fe86411286))) (q (q (w 0x1ca40d889350222 0x27ec19a83d30482 0x200c2db847b074e 0x6c40083cd0a8e) (w 0x50c21a84410fe6 0x2c3fb846d0f0e 0x1a920d8c1f90ffe 0x190430e89270092)) (q (w 0x1e1c0a187b90ff2 0x2fdc460845c8093 0x2a1c2bc855b01da 0x128c250804910c6) (w 0x17441a880ab04e2 0x1fcc3dc89fb07a6 0x50c00d88010882 0x7e43ff800b0fee)))) (q (q (q (w 0x1e1c0d887fd03be 0x6e3ff87a908da 0xba024c2050281 0x3b60998453034a) (w 0x4161bb83750209 0x3652099c52f15a9 0x85a0a0c13b0286 0x21fc46780d5003e)) (q (w 0x3560da8488803f 0x6f20d2c0370bad 0x17c1a241b18262 0x7161fd8b1c836b) (w 0x1e52130c3a70f29 0x1d9a138c7890752 0xe8c3ca433586a2 0xa441a482d6868b))) (q (q (w 0x1e540118270879b 0x8e130834511fe 0x1b6a130cc6302e5 0x9c6201802b0622) (w 0x11fa188c21d02e5 0xf4c2be8be3087e 0x1014027434590c6 0x173433985e90646)) (q (w 0xb5c01b80a3076a 0xd4451487b707a2 0xf5407d88e4809f 0x1bf40058d128647) (w 0x1ed402a862a87e3 0xe94118892080ab 0xdc41fa89208807 0x110401a807d021e))))) (q (q (q (q (w 0x51203ec4030046 0xe94490410f8b66 0xfd66ad87d4828b 0x12dc2c087770d99) (w 0x10d62a58a648807 0x1ddc201822b1242 0x212201c4b70b02 0x156c33e4441839a)) (q (w 0x11b6026869688bb 0xb7c16b80190349 0x6401b80ac834b 0xdc201bc2df05ae) (w 0x115c005884507a6 0x2c59d83708923 0xd4401437188ae 0x3e421344938fe2))) (q (q (w 0xaf433740f986ae 0x1174339843b079e 0x2f0449a857714ba 0x15644678863196a) (w 0x28c05581f906d6 0xd3403f82d886af 0x182c3398d5901fe 0x22d443484110722)) (q (w 0x9d41398bb11a4a 0x1904332868f0e36 0x2ac05183570ca2 0x8742ac8a0d06d6) (w 0x63c180407f922a 0x1b6424083890aee 0x174c47386510e2a 0xf7431d88cf0c7a)))) (q (q (q (w 0x17445b784590796 0xdac2ac891500fe 0x3fe5788a7480ff 0x16cc56384031165) (w 0x193c34f421d868e 0x191c43088631142 0x109a1a6c3d30c82 0x1bc045834112b6)) (q (w 0xd5e0e681dd0e62 0x100e4bc88850845 0x25430085e7016d 0x236435486770a52) (w 0x105e3da8885082e 0xa4404a8203006d 0x218c44d885711b2 0xa74543841707ca))) (q (q (w 0x226c4318919156e 0x1adc35686af0cb2 0x20cc3da834d0806 0xde1e985910062) (w 0x28a404982970159 0x2c54356889b076e 0x156c1e984230ef6 0x218c295409386da)) (q (w 0x7c459040938126 0x1cc403780f50116 0x2562138bfd0682 0xde0188093006d) (w 0x202049c35704f1 0x1bc39881dd009a 0x24c12e80f500da 0x19642f980370686))))))) (q (q (q (q (q (q (w 0x3404a86b70d5a 0x1bf201bc89107a6 0x22c061809386ba 0xbac3e2802d00de) (w 0x3ec07e874b0e62 0xe84407800d006e 0x87400d839d0fda 0x2fdc3218278806f)) (q (w 0x3644379802303be 0x109c35b86b10cb2 0x100204ac83f06a2 0xebc06185670616) (w 0x164c5be802d00ba 0x3ec07e874b0e62 0x15cc1e985c7012a 0x25640787ed001a))) (q (q (w 0x14fc52f8a590379 0x2c841cd804500ba 0x1bf407a82c30696 0x42c4758d9100de) (w 0x3ec07e874b0e62 0x1162b2854b001a 0x3d40ef825d14dd 0x8766c8806f0046)) (q (w 0x24fc1e283d11959 0x1bda161c475062e 0x13240408bd70be2 0x97407a85af00da) (w 0x1644011804d0586 0x1cc46c881e306a2 0x152c41987b5043a 0x1142b2883f06a2)))) (q (q (q (w 0x1fb401b8095068e 0x6c1d0880f073a 0x1162e18172806f 0x285c1758b4f0611) (w 0x2060a1897a80db 0x24204ac5630cf5 0x159413f40918042 0x9fe1fe87ac843b)) (q (w 0x1bf2143c00d050d 0xba417982ed074e 0x152c1cd434d801a 0x1ccc1d186fc86af) (w 0xba433f82f3069a 0x357a174c00d05da 0x2c0c0b942ed8b76 0x1e003823a85e7))) (q (q (w 0x70a11dc00b1331 0x122c48841c38016 0xede2058718869b 0x5ca0c1c48b0305) (w 0x4401e43e5922a 0xf6005821e8023 0x11c200fc0a5003d 0x45c080421f801a)) (q (w 0x45e11880228203 0x8a0f6c1ed0045 0x49c01141ef83de 0x8c623e8022824f) (w 0x8a200c4730045 0x7cc011440388ee 0x7a60f4802283e7 0x8a0f3c1e70045))))) (q (q (q (q (w 0x544011414f829e 0x4a6094802282a3 0x8a096c12d0045 0x56c0ab402382ea) (w 0x5560ad815482af 0x4da09cc15b0271 0x56c243413782b6 0x105e0ad848482eb)) (q (w 0x7820adc15b0465 0x67c09b41e189ee 0x55209bc44d08a2 0x45c3ea419f8382) (w 0x4dc06f867a8467 0xa3414382e90f52 0x8cc3ea800b0d6a 0x4de3d487d481bf))) (q (q (w 0x4dc00580950d69 0x5406f847b0466 0x4a401140958faa 0x7b404640df83de) (w 0x3c2119c059026f 0x7cc08142878196 0x9b4276803c8207 0x7bc0f48188851b)) (q (w 0x14dc020839a83d3 0x7be2a58cd301ea 0x3482174c3d30af9 0x1a2c473863d0e26) (w 0x3c00480948877 0x31445440098026 0x85412f8100801f 0x172c1118c23028e)))) (q (q (q (w 0x7e4319863910c2 0x183453a40138286 0x18cc31e88e90e2a 0x10dc09689ca818b) (w 0x3fc63c41018802 0x1fe03f817281ff 0x2c3404a422384ca 0x3c407a80bf0182)) (q (w 0x201c2b18116889b 0x15ea22cc7a90016 0x113c19684990d36 0x147c218896119fa) (w 0x3fc13b88630da6 0x179c08886410c8a 0x2dbc1298935124e 0x3fe0b981f90286))) (q (q (w 0x51c4b0876f19f9 0x4c430885d11d2 0x2032196c1f90c66 0x179c23d8861195e) (w 0x2dbc12980ff124e 0x2cc37285d5065a 0x1acc35e849510d2 0xad440487bd03f2)) (q (w 0xdac00588070286 0x45c1d387e10f52 0x3fe22c88050b22 0x6600c8a011565) (w 0x9cc49a816305f1 0x2dbc55985d70cbe 0x233c2e589b70c9e 0x191443080b50166)))))) (q (q (q (q (q (w 0x255c03f86bd0c82 0x50c2b1826503f2 0x201c15a88090f7a 0x3fc40987a90016) (w 0xe5203fc80f022e 0x169a07fc397064e 0x289a0b1c50b0a22 0x154217cc25d0266)) (q (w 0xc9e0ea8acd0bce 0xa2a196c1430879 0x8742c3824b0616 0x35a210ec565096a) (w 0x7a2145c403029e 0xe5628985190906 0xea0a4c1490539 0x11bc383429d895e))) (q (q (w 0x21ac4b481ba872f 0x4a44d6443189c2 0x15b40a984ed0312 0x342d487550b56) (w 0xd640044459886e 0x11ce03f87f288e3 0x13a034c06905c9 0x84225404f8706)) (q (w 0x90e00682428707 0x10d223ac7c50011 0x22128c8d104a2 0x2f8a23bc17f02e2) (w 0x1c40a9447b851e 0x1c6044808b00be 0x1c41b0835b02a5 0x22603a800880e3)))) (q (q (q (w 0x54e12e8d35110d 0x11f60b881870011 0x1206227853d0379 0x117433984a10af9) (w 0xc341b344838d36 0x17404686b9034e 0x60e12f8182861b 0x16cc10e83bb0011)) (q (w 0x17409b421d91aa 0xeee2a48aee826f 0x152414585351859 0xb1c0a88cf08517) (w 0x185c00085ce890b 0x11662008458890f 0x224c1dd81e90971 0x100c270854913aa))) (q (q (w 0x14021ddc5bb0f92 0x132436c8bd7191e 0xece1d9858c8943 0x6240b2811103c9) (w 0x2a22252c13b0382 0x213c12e817b0942 0x6f2250c1df04f2 0x3cc0d844a794aa)) (q (w 0x12ae2d285390363 0x252016c0c30059 0x5ec61544ad80de 0x2f8c180857c82f7) (w 0x67a180c3d310c6 0x10d20cfcc750ff6 0x7e41294435801a 0x874274824a896b))))) (q (q (q (q (w 0x8ea10ec54b0212 0xec25880090ad6 0x12e6270864d033e 0x16ec3e483970011) (w 0xfb4004439789c2 0x130e02080f487db 0x22a265c05f0205 0x7cc044c7c50112)) (q (w 0x123c2458ba689d3 0x123e1ae80088917 0x2260f987c50112 0xeca0fdc1fb12c9) (w 0x103c0cb43b38492 0x85c21f832e832f 0x76c0e984ff0f7e 0x1c7c62a863d0de6))) (q (q (w 0x167426887230e36 0x1a4195432f86a2 0x10741e883c5065e 0x11040398d408657) (w 0xf7e1ef832f801a 0x15c02e8b210899 0x2284027443f801a 0x195c44d8919009f)) (q (w 0x110605586510ca6 0x10fc19783df04e6 0xf0c1c782c30e62 0x45c419884703f2) (w 0xecc23b42c38f6a 0x9740f78c2d0d0a 0x45c42385650586 0x1182161c00d0786)))) (q (q (q (w 0x1a603488c709a6 0xcbe22387170915 0x11040fd82f100d1 0xf140cb862705a2) (w 0x1c8a034c35107a2 0x7e41958771172e 0x26dc0274197883a 0x190432286471136)) (q (w 0x1a40cb80030156 0xcbc132838f0f6a 0x20fa027c5730586 0xa027c04f022e) (w 0x82413282751176 0x2220cbc38f00d3 0x7ee07e873111d6 0x65e02783a3032e))) (q (q (w 0x235447582510df9 0xe8c0cb88470b66 0x2072027c00d009e 0x135c44641978462) (w 0x1cc2128c40f0686 0xb0e1a0835309d2 0x1fb20d7c1af0911 0x13e02782d1873a)) (q (w 0x13a178c4eb0079 0xf54168404f822e 0x13e08b804f0e96 0x13c42283d305a1) (w 0xa3c477881c809f 0x56c08b804e8657 0x5f46a0404f8746 0xd84004432f801a)))))))) (q (q (q (q (q (q (q (w 0x15c04a434386b6 0x22038c6b900e2 0x35b4038808d00be 0x16ec61a800880e3) (w 0xe8440742ed85da 0x13c1d9c3a306c3 0x1041448086809f 0xf160f38d3a8513)) (q (w 0xf4642083d30fd5 0xf7e41583d30fc9 0xb7214fc025053d 0x2216ec5cb136e) (w 0x3921f7c3fb07de 0x6221fdc00d1a7e 0x344b74189801a 0x9260068248883b))) (q (q (w 0x92a123c00d048d 0x34534424b801a 0x11860068bea8883 0x2f7a175c00d05d5) (w 0x340b64489801a 0xc1e006830682db 0x11aa184c00d0611 0x34344446b801a)) (q (w 0x13460068d408917 0x2c8211ec00d0479 0x3447044e9801a 0x6ee00681ba89df) (w 0x4aa0f5c00d03d5 0x341d7412b801a 0x13d6006872e875f 0x1b32036c00d00d9)))) (q (q (q (w 0x3422644f9801a 0x7a600681e8889b 0xe52218c00d0861 0x341dd4395801a) (w 0x129600684a48777 0x872016c00d0059 0x1de43f6400d801a 0x13c1c78c43084e)) (q (w 0x20fc407835101f6 0x1a4168421d8e96 0x8761d0821c80d3 0x232422f82b30395) (w 0x256414b82910a4a 0x1b3c31d88e70716 0x7e41df87610c82 0x4a421a42d18152))) (q (q (w 0x211c2d984af08aa 0xa3c1df865110a6 0x25fc40e82310716 0x13c3b0863b11ce) (w 0x1d2c1ce87ed0152 0x7e418d40a9843a 0x2a40a182d08637 0x13c1ce87ed0636)) (q (w 0x20a41b0874b1066 0xc2c1bc86fc8153 0x106042808d0082 0x1a61c78069108d) (w 0x87403484e111a5 0x1d2c40780fb0152 0x2a41ce831a8153 0x33c43ea40a98742))))) (q (q (q (q (w 0x1e0c04580570666 0x3bc4a483e3017e 0x11aa10ec075030e 0x17c1e2824901ce) (w 0x23ac10e8adb0dfa 0xc5c422813b0e62 0xe3c1328443087a 0x1fb40548847009e)) (q (w 0x203c414883f073a 0x20a4423832d0b8a 0x3ac0b6405f907e 0x7b435c8041010a) (w 0x13a418b8731087e 0x2a402781ef04ba 0x56c407805f107e 0x1e4444588da8083))) (q (q (w 0x39e0b886fc80bf 0x255c12880030291 0x1ab4324889b04ca 0x23ac16184270d6e) (w 0x20cc027838f03f6 0xe743f688471052 0x110c42240eb8152 0x211c1c780eb0293)) (q (w 0x3ae0ad839d0fda 0x23ac546846b0df9 0x7be2a588d50b66 0x2fbc23f83450895) (w 0x7e435b86ad0f96 0xa22168c5d10156 0x22421f83791646 0x2ff218dc68503d2)))) (q (q (q (w 0xc6c39882d185a2 0xe3c34281ef108a 0x3ac0548833009e 0x3ae0ad839d0fda) (w 0x7be23f81130601 0xe8440780eb0081 0x1004198881c8083 0x15341cd84d506d2)) (q (w 0x622075c151058e 0x5461e28249114e 0x9240f681270619 0xc0602b83c502a2) (w 0xb040e48bb50df9 0xc043ea837b017e 0x99418b8731090a 0x23ac41f880f0a9a))) (q (q (w 0x211c02780a90082 0xe3c1ce87ed0292 0x72205fc847101e 0x4dc0f68085066e) (w 0x1a140c4843f09a2 0x5fc1ff8c36810b 0x214398414988ee 0x6240a4825d062e)) (q (w 0x13c14686850492 0x20fc40780410152 0xc2c1fa4085817e 0x4dc35c8367036a) (w 0x1df20a4c1ed087e 0x78c18b86310896 0x1cc20bfc1f901fa 0x1744055817f0292)))))) (q (q (q (q (q (w 0x13c14684410316 0x2fc2a680a91066 0x21442280eb0b8e 0x203c41f839d0fda) (w 0x7ec03440858082 0xe3c4238443108a 0x1a61ce87ed0152 0x2fe147847b1319)) (q (w 0x17441a286410005 0x115415780be8007 0xde40d1819b0682 0x22417d8137103a) (w 0x10fc23e825d0006 0x211416887310996 0xa2c46981e90312 0xe3c03484e10d0a))) (q (q (w 0x100c0548833009e 0x1fb40208085101e 0x7f440e4003873a 0x1bcc0f04041868a) (w 0x1ac426482dc809f 0x13407e8bfd1696 0xa034c1df06a2 0x13a2001c3a102b6)) (q (w 0x23344e34085897a 0x2d2c35b84c90cb2 0x218c24140a9884e 0xae4159861d076a) (w 0x2fe0ef897302d2 0x176c23f838304e9 0x109c35b86ad0cb2 0xe8c00140eb931e)))) (q (q (q (w 0x5ac14f82de8007 0x1be437886251232 0x12fc18e41378a06 0x62c220406780ce) (w 0x1064205828d118e 0x1c4398416b8a92 0x1c641f81cd03c6 0x13d20bfc5e304f5)) (q (w 0x1d4035419b87fa 0x7e40a1830480d7 0x30b429a811c8347 0x356409f41b58a92) (w 0x108442489ee839b 0x291426841e986a2 0x1c4c12c848283f7 0x1145f188e70d5a))) (q (q (w 0x245c2cb41fd87a6 0x96629c8cf88493 0xccc6788d5b0029 0x79c0a7808b13c2) (w 0x56c26880730602 0x1cc4133874b07fa 0x22941a8893f1052 0x24844238265081a)) (q (w 0x20fc00187ff108a 0x157c62d40158832 0x2b4441a8349014a 0x3ec42982670412) (w 0x2d40598265081a 0x256c202414f86ca 0xfcc16c41e781fa 0x327c3198663041e))))) (q (q (q (q (w 0x19b2104c265056a 0x119c15782d71716 0x8c08882091052 0xa3c15684390462) (w 0x15c1a08375071a 0x285c044826f0382 0x132c0fd8185078a 0x79c39881f309a2)) (q (w 0x5cc13281f9081a 0xd9405a80b3002a 0x1d2c422892107fa 0x1ffc3e98833029e) (w 0x560ad88470006 0x2dbc10880b50121 0x1c8c188863d06ca 0x99400a894f167e))) (q (q (w 0x1ffc423840d03f2 0x78c47d40158006 0x23b2011c1f901f6 0x2e340c486fd0472) (w 0x13bc230814b0a62 0x2de446f8565158e 0x6e435b41858b66 0xf0c1158bfd171a)) (q (w 0x173a0dcc5b3030a 0x34c6358083008e 0x17bc45080f90e6e 0x27c05286550cae) (w 0x20fc0f1802304f6 0x5441987d30372 0xd4c07d80030ffe 0x9d4052844a8047)))) (q (q (q (w 0x19642ed847f00a6 0x1adc356855d118e 0x2ff449981d903a2 0x8c42283db106e) (w 0x101c07d88330fa6 0xd4c00187ff0816 0x3d40f684e88047 0x125a023c06f061e)) (q (w 0x179a029c737133a 0x21a446787591a92 0x217c63586270ca2 0x102c20381f901f6) (w 0xf412e82928107 0x267c35b84c903a6 0xf6439b849d00a6 0x20a4080881d0106))) (q (q (w 0x106400a88330fa6 0x1ffc13087ed01f6 0x5c41f83510006 0x334119818880a7) (w 0xe3415186fd06ce 0x3d4078853100e6 0xd9a041c18719a6 0x49c35c802f0546)) (q (w 0x27e0f6823300b2 0x13a40c3822b0105 0x15940298457013e 0x106400a80230e62) (w 0xc3ff82610fda 0x20e030808c80a7 0x1bf419282e303da 0x324065838d0312))))))) (q (q (q (q (q (q (w 0x3d4078822b00e6 0xb6204fc377030e 0x173c14780a5029a 0x1cdc1e18c6b071a) (w 0x233c48c88a1084e 0xe4432886530cae 0x9745d18275016a 0x1f540478377013e)) (q (w 0x20fc1a8804700a6 0x106400a88330fa6 0x1cc40fc80fb01a2 0x1ffc13087ed0046) (w 0xd744d940478006 0x11c0f981850456 0x1fb40118731002a 0x11e00187ff04c2))) (q (q (w 0x3ec1a8862101d5 0x16c081405387b6 0x69c24c8864813f 0x8cc02c81270682) (w 0x1cc066818881a7 0x61c07a80f10dfa 0x34c075c4e9019b 0x7cc42283db013e)) (q (w 0x35c3038274813f 0x3bc028825d0172 0x1460378b2301ea 0x62437e80610205) (w 0x3c403980c90196 0x3142030c18701ea 0x233c42d8c6b1652 0x2d432880a50b9e)))) (q (q (q (w 0x9d404e818b0a3e 0x97427489091746 0x14404a808f00c2 0x14c41f81f3013e) (w 0x11c422821b07b6 0x20cc3e980230e62 0x7e407d80d1002a 0xc3ff82610fda)) (q (w 0x2f41e480d88047 0x7c30882170bee 0x175431480a512aa 0x180c131825f03b6) (w 0x29b413d83f7056e 0x18f4304885d0efe 0x1adc35686ab0cb2 0x7e407d8351084a))) (q (q (w 0x257412e8b8c803f 0x16cc0c283c30456 0x18f43608c50808f 0x2cc05a8221031a) (w 0x257441c84630d6e 0x21141ed8b05169a 0x8c00f883f008e 0x3ec00a88330fa6)) (q (w 0x1ffc13087ed03f2 0x8546a840238006 0x178426386e30226 0x1bcc4508bf70e6e) (w 0x20dc0bf8861125a 0x193c32986550cae 0xd4445e80db03be 0x8a023c1f901f6))))) (q (q (q (q (w 0x80c44f402382b6 0x1bf2028c0fb07b6 0x78c17b8731030e 0x1f4c3bf827b0c4e) (w 0xbc441440539066 0xbdc17f86fd1912 0x2464450842707ce 0x20cc3e986530cae)) (q (w 0x101c41f83510832 0x102c20380530816 0x20fc14180350ae6 0xc49080150ffe) (w 0x4aa029c0230e96 0x14c274826d18ca 0x5449083fd0aca 0x14e011874b0006))) (q (q (w 0x1bf41c682a10655 0x24cc248879d07de 0x8ec27585370aae 0x542d584c91a4e) (w 0x20fc1a880230e96 0x18642284190b8e 0x24446782d318a1 0x62c32880390166)) (q (w 0x23dc4b1875912ca 0x18412e84e904ea 0x543e98053108a 0x1ffc41f81f90046) (w 0x10fc0a840538006 0x18649083fd065e 0x356c5fa82a30129 0x2fc41f786fd0476)))) (q (q (q (w 0x1e7407a806f00ea 0x1841d585c70b56 0x106400a80230e96 0x2c8c0a4408f8006) (w 0x23c274805d03da 0x17607e873100c2 0xc00a841900a6 0x1dfa029c0230e96)) (q (w 0xadc5b789350c46 0x196431e885d07ee 0x1f4c21286b70d56 0xd4400187ff1066) (w 0x1d2c02e8053107e 0xc20c80150046 0x8342ea405382b6 0x12d45b785e707ee))) (q (q (w 0x18f40ae885d0b06 0x77c37c86ed0c92 0x66c490405d83f2 0x9d436b827a80c3) (w 0xdcc60f8000811f 0x24d40108869015e 0x218442e88cf16de 0x185c047864f0ca2)) (q (w 0x101c63586270bf2 0xf5c09140018816 0xfdc15b88588043 0x18f442e8b6f126a) (w 0x421286b70d56 0xb0c01080890e62 0x20cc3e983810f3a 0x14c011874b002a)))))) (q (q (q (q (q (w 0x65a000c0030ffe 0x860298041068a 0x32ec1da8c6b05e5 0x8434786ad1a4a) (w 0x1fb41b583d30ba2 0x1ffc41987d30002 0x184422815b0006 0x14c011874b002a)) (q (w 0x1e741d540018006 0x1d2c20c80150112 0x1cc400180530046 0x60ad800101fa) (w 0x564c081190875 0x1fb2010c8690c51 0xc3ff8261074a 0x8e3a58001101e))) (q (q (w 0x3142020c0010b09 0x21744678a091a4a 0x9cc327865110c2 0x152422c405383f2) (w 0x9742d58bcb09e6 0x62c061807100a6 0xdac5be859302da 0x88c423842f1ab6)) (q (w 0xc3ff88330fa6 0x203c01180410fda 0x348a030c4390002 0x193c1098d250146) (w 0x191c43088cf129a 0xdac0fc82250c82 0x1a6c08f84868113 0x64c0fa8c891a4a)))) (q (q (q (w 0x364c32086650d1e 0x207414a83870936 0x7e4217834100c2 0x203c3e9836b107e) (w 0x1ffc0b988330002 0x18602087ed0006 0x21a45c587150905 0x5cc0fc8089016a)) (q (w 0x16ac19e80f48113 0x28c055808904ba 0x5bc2e88d93063e 0x8c41f80610786) (w 0x1f4c111884706d6 0x5cc4198001101e 0x1043f680030ffe 0x194002897080c3))) (q (q (w 0x624015844d170a 0x14c0c5825509d2 0x82c0b680c300e2 0x10b41b589210d0a) (w 0x211c030842b1ab6 0x440787d30446 0x1fb400187ff1066 0x2712029c0230082)) (q (w 0x112c0178c970876 0x5c09680630316 0x1ec5c280950312 0x98c12e8439063e) (w 0x19c226407184be 0xed443c406580ca 0x1f540c580310c52 0xa3c015866b04aa))))) (q (q (q (q (w 0x3d403886fd00ca 0x356c1b5868502e2 0x974105825f04c6 0x211c216843900a6) (w 0x5cc41987d30446 0x18421587ed0ffe 0x24840118001101e 0xa02011c0030082)) (q (w 0xf2c34d885d0d42 0x2dbc2e8863307ba 0x217407f403182e6 0xdac5b780310c66) (w 0x349408f83b510d2 0x1a3c0c981f50d36 0xa541c3849b1b26 0x20fc0fc8001103a))) (q (q (w 0x1ffc111817306d6 0x8c3e988330006 0x1152011c0410fda 0x4a425981590cce) (w 0x5b2018c23101be 0x1bea029c2ed0186 0xe54340849904fa 0x35ac214898109ce)) (q (w 0x207421980530786 0xdac34281890062 0x30d45bc83bb1052 0x1f4c11188470b76) (w 0x440780231066 0x5cc0fc84150e96 0xc3ff80410fda 0x8e0b78c368003)))) (q (q (q (w 0x1a6a000c15b0001 0xad4040403190d2 0xe1440c8d588083 0xad41b5876504ee) (w 0x774020882880c3 0x1cc43e48341009a 0x16ec57a82ed085e 0x19e0ca808c80cb)) (q (w 0x1c613988b714c5 0x1d243a288a50e9d 0x226417814e8103 0x101c2058047022d) (w 0x6c206826a811f 0x6c3da80890006 0x1ed404740898006 0x41c00f408f9076))) (q (q (w 0x210c41d87b5011e 0x400580810112 0x20407d80030036 0x400580030036) (w 0x7e001801b00fe 0x13a405483c30295 0xd4408b8b6503be 0x2c2d88543104e)) (q (w 0x22e413a40818002 0x20408b8b6504ba 0x20607d8001003e 0x1d1415a86eb022d) (w 0x6c00f80810e92 0x11cc000800b0006 0xc00d40818006 0x23e08b80008113))))))))) (q (q (q (q (q (q (q (q (w 0x1234203840b008d 0x2c04781df020e 0x7c07d85910002 0x8200fc0890f6a) (w 0x12d4131825f014a 0x1af406288f716de 0xf6c07d81170286 0x209c4178841147e)) (q (w 0x1ed400181f9003e 0x400580810112 0xaf41488c4e803f 0x4fc2e884070816) (w 0x15bc39e81e906d6 0x7e41a887470e72 0x1d340058745074e 0xc00f873f0e92))) (q (q (w 0xc23980810002 0x861d48000803f 0xe9c000401f803e 0x20615a81a2808f) (w 0x133c1f48ceb0dcd 0x2cc00986e10096 0x77c0a180b50082 0x2041a882b50f6a)) (q (w 0x25d40428b648103 0x150c2d8821f0b7e 0x23c19680130926 0x11c3f7837f0fce) (w 0x6c0b9801f0016 0x5cc62380030002 0x4e00180010036 0x21666d887b088d)))) (q (q (q (w 0x28da040c0d10101 0xdac0fc886905ea 0x128c28f845a8113 0x1b4c1748579150e) (w 0xa44347869310c6 0x27bc2038351027e 0x6fa048c3d306d6 0xcd402e86b703ae)) (q (w 0xed40fe829118d6 0x28c1a881f9092a 0x1f9451e85d10156 0x1ed4023857307be) (w 0x2c04280030036 0x7a02ec0130002 0x17400980850102 0x2fa00fc0030036))) (q (q (w 0x101c0e680330072 0x27bc4268c1f0146 0xdac1e980910ba2 0x6c3da8351003e) (w 0x17400980850006 0x7e0018473011e 0x249c36e81ef0c81 0x50c062808904a6)) (q (w 0x2ac1b581f9057a 0x209c51f8c870ba2 0x20bc3e780010016 0xc3fe87eb07a2) (w 0x11c0098573101a 0x4e010808f003e 0x1854546827f0915 0xaec124401f8a86))))) (q (q (q (q (w 0x24d2019c41309ae 0xe60fc821310b2 0x11c0058b190fc9 0xc00d808f0002) (w 0x2062ba800080bb 0x12d437a859f0bcd 0xf6c47b80c504c6 0x72042c14301f6)) (q (w 0x174040401d8836 0x2c1d387e480bb 0xf5c00e40818002 0x1a0c087401d936e) (w 0x42a1801318a6 0x18e400e80c48113 0x22428b80850072 0x1f9c15a805d0f6a))) (q (q (w 0x1af405a80b30ac6 0x11c04081f9011e 0x1cf200ec0030036 0x2e4400f83c316ea) (w 0x21401c401f8b6e 0x18cc355801f0a2e 0x2cc05a801d1972 0x7e42b186bd0fc6)) (q (w 0x20415a80470fce 0x4c000805d011e 0x76001801b0f6a 0x7400fc02108e5) (w 0x57c21d401d8006 0x342446c8a0b044e 0x101c635841f0722 0x194462f8641076a)))) (q (q (q (w 0xf4c2e880a30baa 0x23c24a87b50d66 0x740b9836b03f2 0x2bda010c0030036) (w 0xb3c33980450ab6 0xac401084210692 0x5cc1e985d1076a 0x7e404784950f6a)) (q (w 0xc00d801d06d6 0xf3463540218d5a 0x17441da802112c2 0x12543da817307a6) (w 0x741b581f9011e 0x1a3c33280030036 0x4c27b81ef0ce2 0x17441da86dd17c2))) (q (q (w 0x12543da817307a6 0x741b581f9011e 0x2c41180030036 0x137467e40018002) (w 0x1b3c15a8147109a 0x7bc00086410d1e 0xed436e86e5002a 0xc4404784950ba2)) (q (w 0x1ed400984f703f2 0x6c0b983d306d6 0xc00f801d0006 0xafc0d286608003) (w 0x4e1af84708007 0x294c20487db0c4d 0xb5a00ac0fb0e6e 0x761a483d719b2)))))) (q (q (q (q (q (w 0x25200fc3f907d9 0x10c45c34021977e 0xe62dd839706b2 0x11e3ad81c50011) (w 0x1ea202ec0011121 0x2de412540818002 0x2e52042c5b30212 0x2ac2044c001046e)) (q (w 0x274429684e518ee 0x2241fe82370912 0xf0c4ae408f8002 0x14845bf409181f6) (w 0x2b44272864f0282 0x10341258853187a 0x27600080fb04ca 0x2742c6855715a1))) (q (q (w 0x23c3a580fb0122 0x10dc1a780791a06 0x12bc206882908de 0x402e8b1904ca) (w 0x70c260408f8102 0x229418188290e96 0x20fc2e281df06a2 0x10342c8841900ba)) (q (w 0x43d48001011e 0x2040428846811f 0x3a2042c001011e 0x41fe8237087e) (w 0x27607d817e8123 0x91412584e91489 0x27e00084190b1e 0x9e4427817b0429)))) (q (q (q (w 0x109c35b86590c4a 0x27424c809f0786 0x1cc4048874b01f6 0x10e4020804b009a) (w 0x1741a881df1066 0x23c4238085107e 0xd2c1fd40918002 0x8dc08586fd097a)) (q (w 0x15943ce808907fa 0x13ac082409d8002 0x13a40c4803d0732 0x92c2c78b510976) (w 0x10dc2b28419051a 0xf204fc0010a92 0x109c27586b71736 0x3ec04f83c3003e))) (q (q (w 0x20a42a4809d0e96 0x211c0ef83510122 0x23c20c805d107e 0x43d4801b010a) (w 0xf41d28472807b 0xf60008347073a 0x2b9a042c54d0581 0x122047c001040e)) (q (w 0x1f1404940498002 0x25241f180c3142e 0x24e037809181de 0x2760008135054d) (w 0x27404a85910125 0x31f441f409f8092 0x2284582874b013e 0x1c8c39087310cb2))))) (q (q (q (q (w 0x1034132894f0fa2 0xe9403f409f807a 0x27e02e8c43013e 0xbac03687c5091d) (w 0x3232036c0010f3a 0x91c5fa84ed04da 0x1e74023832507de 0x77402040a38002)) (q (w 0xee2052c353009a 0x29b432780a990c2 0x1c3449940ab8286 0x29d426e851f0dc6) (w 0xb343da88e9110e 0x7446340af856a 0x193c3848663109e 0x2ac131825f015e))) (q (q (w 0xf6c02882cd0816 0x1cc4036874b01f6 0x20cc3da82b5014a 0x3d200ec4f7108e) (w 0x2ef40cf88bf0676 0x211c01e801d1052 0x33c2028c38f08e6 0x55c2b381c51602)) (q (w 0x45be843f048e 0x1cc404e8049012a 0x15cc2e38457014a 0x11cc1a888370e96) (w 0x20fc0ef803d071e 0x309456984de8093 0x189c32e86e9026e 0xedc1eb83c70ce6)))) (q (q (q (w 0x1ed402680fd00d2 0x8b2034c35103be 0x1cc405184eb0956 0x20a421b854900d2) (w 0xd4441b874b0092 0x1442e3883f03be 0x15cc1c0843908e6 0xe3c4238833007a)) (q (w 0x17462183a50002 0x20f201ec081013e 0x9416d4049856a 0x198c30d804b02ce) (w 0x1461e98a5c804b 0x14a41008a9b11b9 0x241411487c70a4e 0x192447488771156))) (q (q (w 0x99438a87090e1e 0xf4c0a1805f00a2 0x14600083470ab2 0x12c40c48d9d01cd) (w 0x153421b853b03ca 0x4237834f0c9a 0x139401f894880bf 0x2541638c7708d2)) (q (w 0x1534237805f026a 0x9340288829086e 0x156413289090e96 0xd1c3f68833108e) (w 0xfe000805d007a 0x14607d801518bd 0x134458e848f142d 0x62202fc001046e))))))) (q (q (q (q (q (q (w 0xd3c272821915ba 0xf449d829d00f2 0x1cc2034c001095e 0xac4db89510d72) (w 0x144456d8645051e 0x2ec4828ba908a6 0x6f40fb853d118a 0x401e84af046e)) (q (w 0x196445080508057 0x80415c886e80f3 0x241c05586510a52 0x3ec4c9825110a6) (w 0x20cc015874b07aa 0x50c01e87ed04ca 0x27607e846c8057 0x4d412680930129))) (q (q (w 0x50c04e87310056 0x211c13280691052 0x5419340938002 0x218449688a102ca) (w 0x214c32786530cae 0xac08880930e96 0x211c03488290286 0x1743da803f1066)) (q (w 0x7745888bfc8057 0x2b1423a403f809a 0x7ac0168069887e 0x6da049c00103ca) (w 0x242413a864f0a46 0x8e40de409d81f6 0x130c1ab853f18ce 0x1d2c04e825d01e2)))) (q (q (q (w 0x1da049c0010126 0x6243e2800906ba 0x95c00780c703d6 0xd5a007c00106f6) (w 0x1d2c04e825d0986 0xdc04a837b001e 0x24c09881350432 0x20a40a1803f0e62)) (q (w 0x1fb41a384b907a6 0x106401e802b001a 0x363ff800100ba 0x14b429b81350041) (w 0x23142c481c9037a 0x411b824d0b1e 0xf4c4418c7c801f 0x87431284a48043))) (q (q (w 0x30ec00486f9019a 0xbbc24c84bd0976 0x1cc407d874b001e 0x20fc0ef88e304f2) (w 0x10642c885c504ca 0xdc465b402b8002 0x20a424c800f0e96 0x1bcc45083eb1876)) (q (w 0xd1c01586550cae 0x164413285c50042 0xd4401e87ed0832 0x30da007c001107e) (w 0x25419c80ed04e2 0x14fc01b85a506ae 0x6c407985390a7a 0x152c01e824d0b26))))) (q (q (q (q (w 0x20dc3a580010ffe 0xd4420c83470b8e 0xa22010c001107e 0x14fc3988357010a) (w 0x13a40de8cc100c6 0x2423b813504ba 0x93401b810b012a 0x43ff823711d6)) (q (w 0x3ec5a484a08057 0x10e4015874b07aa 0xf43f687ff1066 0xae2b2857306a2) (w 0x1f741ea82370e95 0x105a03bc001084e 0x25b4147844906fa 0x1ae409a8d1f0902))) (q (q (w 0x42c21f80950012 0x8dc475824d006e 0x126403b80fb0e96 0x22840f08c3b0e62) (w 0x195c48c892d0de6 0x159401586530caa 0x3c423854b0042 0x1ffc41f81df06a2)) (q (w 0xf402e800d0fda 0x284001400d8002 0xf42ef40038716 0x2a22006c00d071e) (w 0x13a4184800909e2 0x3e000856511d6 0x240a010c1730035 0x257a015c001007a)))) (q (q (q (w 0x1de32889071136 0x3600087a90019 0xae01e802b0fd9 0x4ba042c00101e5) (w 0x40de40938002 0x27e0008204813b 0x492051c0010161 0x409840ab8002)) (q (w 0x2c60008134815f 0x8da05dc0010431 0x412340bd8002 0x30e000824a817f) (w 0x93a062c0010499 0x412140c78002 0x33600082aa8197 0x2b2068c00105d5))) (q (q (w 0x418140ad8002 0x35e0008c2881a7 0xc1a06cc0010219 0x418440db8002) (w 0x39e000831281bf 0xea079c0010641 0x41a3403b8002 0x3fe000834e81f3)) (q (w 0xeba008c0010021 0x401b41018002 0x40e0008120806f 0x129a082c0010361) (w 0x401641078002 0x5cc1d9801a8003 0x203a016c00d0056 0xf3a084c00d0102)))))) (q (q (q (q (q (w 0x1841c483dd0032 0x9dc3b283931312 0x20cc15a80b50166 0x50c1d480330b42) (w 0x6c132855906d6 0x41427389a48033 0x2de402980df1ad6 0x14e1d488470b76)) (q (w 0xbc18c805901d5 0xb2467880950162 0x2a2075caf5047a 0x12a467940a98286) (w 0x43636f81d5159a 0x62c06e84e901e1 0x59408880ab013a 0x2bd4075809f021a))) (q (q (w 0x186c06b804d0e62 0x175430980a90e12 0xe14053828f0522 0x115c21c8765045e) (w 0x20cc1b581430ae6 0x2cc05a83e1056a 0x8e404e40ab8092 0x5940c480d90222)) (q (w 0x17542f38acd0316 0x54c078861b004a 0x55c055825d04be 0x12405a80b316f2) (w 0x211c3a582b50b76 0x6402983a91066 0x1ed400d814308ae 0xb402e81090742)))) (q (q (q (w 0x9401840198056 0xcc13280a900c2 0xad41b581430ab2 0x9602480b3016a) (w 0x64016c081107d 0x201c005880e8033 0x622018c019001a 0xf407f803b09ca)) (q (w 0x6c047839f1052 0x3e40b984af0b82 0xee088809c8067 0xc5407480bb0a75) (w 0xfc46b584b1115a 0x252029c0811052 0x18629985310e16 0x138c03d82c5067d))) (q (q (w 0x14c41e0805280f7 0x77461c40538a5a 0x8f42bb87310e2a 0x184058853b0932) (w 0x211c2ac805300f6 0x204414846f0072 0x2fc11f80e480a7 0x35ac44484e50312)) (q (w 0x11bc07f8437007a 0xcec4f4815480c3 0x138c23c807b08ca 0x99421b805300c2) (w 0x1742378039108e 0x14e1d080811052 0x6bc3718285038d 0x2144531841309b6))))) (q (q (q (q (w 0x73c0ea870910ee 0x1d2c1f087cd14ba 0x10e4132805d00a6 0xcc1d0801b06d6) (w 0x11bc01c88470056 0xc404080191052 0x209c005883e8057 0x37a005c0190056)) (q (w 0x25c5d7401996f2 0xb940ff82690c0a 0xe84084402b918e 0xaa019c7ff0063) (w 0x218c4c5897708ba 0x193c32884d310c2 0x9942ac8c7d00e2 0xdac1f281df0f9a))) (q (q (w 0x24843f688330a2e 0xc43da803d0066 0xc6040800b00ba 0xe602683550081) (w 0x1d4058866b1a3d 0x10fc2b38087012a 0x1cc400080110686 0x172008c1df0072)) (q (w 0x13a020c00b18fa 0x194c32a8919125a 0x2c02e8041009f 0x41412c80228083) (w 0x3d408e80df017e 0x21a029c549086e 0x1cc403a835b087e 0x13a402080850046)))) (q (q (q (w 0x44414805304ba 0xe3c00584f700ba 0xcc0068847101e 0x148c30f40118062) (w 0x291c5438773052e 0x2184431899b1412 0xf8463e864f0ca2 0x3cc0c4402382e6)) (q (w 0x1312020c09f0192 0x113c31482a50316 0x5c058886908a2 0x14e00584f70f6a) (w 0x4cc02980410129 0x3d45f8806f00e6 0xe420b873101e2 0x77c01a84570092))) (q (q (w 0x97c131825d108e 0x20cc008874b0046 0x2c02e87ed09ee 0xf401880330f6a) (w 0xe602780f6806b 0x29c0b4862501c5 0x62c2f385d50096 0x3d411f811d0312)) (q (w 0x2d4059822101e2 0x5cc1f0838f007a 0x19a020c43704ba 0xa1c04e83430342) (w 0x28404c404f813e 0x7dc30e868100aa 0xa3c2a0899b070a 0x33c00b80ed0ad6)))))))) (q (q (q (q (q (q (w 0x62c057804f012a 0x8fc08e806f0312 0x3c407a80b90136 0x98c12e83e106d6) (w 0xe4398843704be 0x20a42a4804102e6 0x1d2c4238023006a 0xe3c41981df0022)) (q (w 0x3440780330016 0x17401e80310fda 0x1fb2005c0810f6a 0xff4541400d9886) (w 0x2522008c00b017a 0x5e1ae8075142e 0x40c05b85fd0c1d 0x18fc294836f0322))) (q (q (w 0x226c1c2838b0d86 0x1adc3568649052a 0x1ab42908d0c8047 0x23ac56d805e8063) (w 0x3e41e989cc8067 0x11b439880170066 0xd62c882650286 0xe64718bd312a1)) (q (w 0xcc07c84911399 0xe0401a8829002e 0x207414a80390e62 0x6aa01ac00b0b22) (w 0x1adc3568d5d0c92 0x317a00ac0150812 0x50c61e801500ee 0x108a00ac3d5052a)))) (q (q (q (w 0xa018c9470062 0x2a3c54c87371236 0x226c31f86c3022a 0x142001c3d5052a) (w 0xa01ec6510d5a 0xc4207803d0366 0xd43a583d5002a 0x99441987b51326)) (q (w 0x2c41f805d103a 0xbec06081ea8007 0x2fc04a805701c2 0xcc048807300de) (w 0x3ec3a580c5002e 0x17401c87310006 0x207414a85910702 0x872001c00b107e))) (q (q (w 0x2b6c03a818705aa 0x17401c873117ba 0x2c27b8591017a 0x27640ef8022802b) (w 0x1d2c1ea80fb084e 0xd442e280f9002a 0xa5400184f702f2 0x203c132881d001a)) (q (w 0xe3ff800b0b22 0x3614d849d0d85 0x2072001c0810005 0x12dc09c40158016) (w 0x14fc044809d020e 0x2f41fe80110a6e 0x20d463d40118016 0x257413a8ba307b2))))) (q (q (q (q (w 0x148c28f855f088a 0x216c07d8265081a 0x1e43904017807a 0x1d2c00b88b50e46) (w 0x2074419840d0022 0x3e40058003107e 0x1fb2008c05d0f6a 0x46001801102e6)) (q (w 0x28c0258299004d 0x18ac2fc88690bda 0x5e05987b50c52 0xec40b087b10055) (w 0x7fc11a8a8704e6 0x1f443da801715e6 0x63c38e89190c92 0x1c6c43187230cb2))) (q (q (w 0x9942ac840d04b6 0x5940fb803a802f 0x73c09e80bf1246 0x228417e80170352) (w 0x1c84382862510c6 0x96c13287230e36 0x1dec3a583811066 0x2c2ac840d103a)) (q (w 0x4402e80178006 0x8e18887ec8023 0x4604080110006 0x34c3a580fb0301) (w 0x103407c801500ba 0x4427b85c50006 0xc0b987ed0b22 0xc011805d002e)))) (q (q (q (w 0x1fc00140118102 0x20400a40038022 0x5e1d080028023 0xf8443640238036) (w 0x298c0ff80d4804f 0x218443b8baf0452 0x67409c403184ca 0x2c0748107013a)) (q (w 0xe3c0a280028067 0xe61d28002806b 0x18c61b807b0129 0x39407480c10312) (w 0x21a201ec0bf1ab6 0x189401881690096 0xf0c4c0868b0d02 0x5dc0e7813d007a))) (q (q (w 0x1044339834d0352 0x994001859b174e 0x15643ae83e50e96 0x94414801106d6) (w 0x3e441980390fda 0x1f4c011805d006a 0x2b409e8ab2804b 0x33443d585610056)) (q (w 0x218c348818f1412 0x196432486251136 0x94391871b0e3a 0x1f4c41983e50eba) (w 0xd407c80110ab2 0xe43f6836b04ca 0xdac013802300ba 0x442ac80390fda)))))) (w 0x46011803501f2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140202430668945),(1,1835135),(3,8892267494514810273925),(4,14631420108),(5,229),(6,15385093519763170828365),(7,9408979006508787663005),(8,136355616120944),(9,132506252427473),(10,2031716),(11,1761407),(12,1153061708514033821),(13,1753174),(14,5030634333184498855423582837334057),(15,139103053717710),(16,14362312789),(22,1966192),(25,990895284061184041),(27,1148554257038893142),(29,12617924645),(31,436899744141590545),(33,9076870068535266394289),(34,1531277205459083332),(35,959379982945329297),(36,56630687637526),(46,40),(50,631424382328704121608363237417),(52,9408924964960647487633),(53,7674777891946695368836),(54,1148550410426097809),(62,139103523578070),(64,249),(65,936861434247487633),(66,12684992669),(73,11611185285),(74,9798992004),(82,463924093771915281),(94,16980091037),(95,12685000861),(97,16980091054),(98,14429692051),(99,140204713058477),(101,140204713058519),(102,14295449747),(104,1148550408010178705),(109,140204713058524),(115,1148557008503013533),(124,2064508),(128,1148538862936760465),(133,1148557006959247517),(153,140203706310846),(170,95668719894569),(177,77078245480487479785537713),(181,23386869869016715198364324568217461891353148866606),(185,8322211925),(186,1117024664621449257),(193,499955638966149164),(204,4612172460519565484112),(214,7708187255893969360899243682316317),(218,1148544912935215247),(221,77078282337941882249027756),(227,1860055372158091323),(229,32039670540121858879045636),(245,132503634845841),(288,53332488298513),(326,1148549861878792367),(340,125358554316997),(342,125358017388676),(357,117661570228358),(361,15385147569556373119061),(366,8620633219990898017962821345943560),(368,1585320400987480096),(370,15053020595190753755202),(380,77078097870500591034753087),(395,508960090381336593),(401,4169401056556021424148),(417,123709689569425),(470,567611759503734255396903468784800263159852),(526,140204578291884),(563,1071984270166769830),(571,1148536116171227293),(598,80274080784516),(620,4612140935321771155488),(628,17114325164),(636,1153061708514320556),(647,9482711949501822804108),(691,114358941220999),(732,175928370339857),(746,1823994134176776196),(747,1842008532686258180),(750,3800466178930859606048),(786,3547433),(787,14942340130748496445506),(788,1783483730447679532),(795,1612345298226176041),(812,3547457),(820,3984960646211441074212),(844,132505043869836),(889,3481969),(928,175925014896672),(954,162730472669201),(959,1819630178902294560),(975,4612194980717128245333),(986,67),(989,3579082718850914066440),(993,508966136889983024),(996,1148550411634614491),(1006,61151627840759840220177419432091844640),(1051,563003285104361501),(1071,792315781208162599688567537696),(1073,3416445),(1078,4612235513113439019090),(1095,572025879736918057),(1101,3416405),(1104,3514721),(1118,175929444081696),(1139,3514709),(1140,3383655),(1150,15348254081408953876528),(1164,3449161),(1166,3579082725450534092808),(1184,1477236208484007941),(1192,1477234008655208465),(1203,4169419077552741957661),(1216,1531279404817883218),(1229,1878069770264944708),(1231,34156139337732942207516704),(1232,34155881083315910609518624),(1243,3481929),(1249,1148553160883396798),(1258,140204243271867),(1260,3579082725449997352992),(1262,508966136084504593),(1265,1711436586065731685),(1281,4612172462718655832146),(1291,132505111224465),(1305,34156213174254881468710950),(1339,1612345298226036777),(1345,8412706206641659805853),(1391,1932097572630560800),(1407,13577366650332836921392),(1412,9445881518900173586555),(1427,12987985061900917964832),(1445,34156213124709237045723168),(1449,120960977641668),(1475,1153061709118578919),(1486,21476401329),(1526,16644743254),(1530,138003474981060),(1553,170430141087763),(1558,140204511649967),(1567,124809335447748),(1583,1819630178432000032),(1584,1477234009930588228),(1602,208915598770235),(1603,3800484193329906098217),(1618,14647034586384019038212),(1629,1585335794821341216),(1679,882795697455374469),(1737,4612194980716792684626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749243 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xca011c00b00f9 0x42012ca830a7e 0x46040883f0102 0x3e400180170045) (w 0x2074447805c8007 0x204001800b0022 0x1ab400681ca8007 0x177421380a70572)) (q (w 0xf544b383231342 0x36a006c351052a 0x16cc06384f9003e 0x1abc48c8c608023) (w 0x217c2ea82e10532 0x2cc05a80fb0efe 0x175a00bc3c907b2 0x109417283911282))) (q (q (w 0x195c48c88a105c2 0xf641e480170ca6 0x2cc05a80fb06a2 0x7e0688068802f) (w 0x11a011c74100b9 0x2044234027817e 0x58c021402b8006 0xc540458bf5187e)) (q (w 0x13842a4856700de 0xc54046403186c6 0x334064838d03d6 0xd8c018809506ee) (w 0x7ac06480cc8063 0xc642b3808d012a 0x270c00483630062 0x20a018c4e10a92)))) (q (q (q (w 0x3ba019c1f106c6 0x2d4c1de80cd095a 0x13a401982ad0012 0x1aa018c00b0062) (w 0xc601882e706ba 0xbe151805b005d 0x55402c850f08cd 0x30b45c384e903d6)) (q (w 0x242b589c313aa 0x1427085490596 0x2754003400980ba 0xbc004835d00ea) (w 0x1e27085490062 0x55420e816308cd 0x241b18a17011a 0x1427085490596))) (q (q (w 0x24c34c805d09d2 0x1600380310052 0x1e02e800b0049 0x24744ec813b05f1) (w 0x7741a9804d007e 0x2602e854901fa 0x13a432a813305b9 0xf0c00380850b72)) (q (w 0x20a42a484e10012 0x1341a981dd014a 0xe74398880f0036 0x1e02e806d0102) (w 0x90441480050e61 0x1d2c00d83db003a 0x3e4040839d101e 0x1c001805d0022))))) (q (q (q (q (w 0x2043f640058056 0x9a002c005000f 0xb2004c4eb09da 0xe940034005800a) (w 0xc4234005800a 0x2c1fe80e68007 0x1b5400b8ade8023 0x1741a886370092)) (q (w 0x228406187dc802f 0x195432b828d0de6 0x77c00b8829117a 0x20cc2b2835109ee) (w 0x443a580fb00ba 0x203c0018bed002a 0x20407c87b5000a 0x8c65d816a8023))) (q (q (w 0x9745844015884a 0x1cc400487c313c6 0x20a42a4801501fa 0x23a44508c850c6e) (w 0x1bb437b865910c6 0x2bfc0cc86f90dde 0x20cc40e874b0936 0x77c5f688370006)) (q (w 0x15cc27b85c70f6a 0x1440783510022 0x1c040800b00ba 0x1604087ed074a) (w 0x1343dd40078702 0x400f400980ba 0x1cc407e80088023 0x32c42283d30022)))) (q (q (q (w 0x14001881d052a 0xdb443640098016 0x317c59386270ab6 0x266c32886650d5a) (w 0x3ec065884509b2 0x20cc004874b07aa 0xc40e82950fa6 0x26005805d000a)) (q (w 0xf5407c80e70e95 0x1400583c307a6 0xc5c68f8730802b 0x11dc007825d0126) (w 0xdc08580950552 0x31400a80f9017a 0x1e003800b0ffe 0x141a882d311f9))) (q (q (w 0xca424f8182801f 0x26844cf8b4b13b2 0x1c3a580fb001a 0x77c1a88015001e) (w 0x20744198009107e 0x17400280030ffe 0x5ca003c80f0016 0x1d2a004c005035a)) (q (w 0x254439880090022 0x26dc356871318c2 0x226c473883f0cb2 0x1143cf868b0d0e) (w 0x1f4c14a800702e6 0x174001880f103a 0x29da003c00b000a 0x1b3c6118169194a)))))) (q (q (q (q (w 0xeb431486410c3a 0x133433481150236 0x10cc0a18a33099e 0x26002805d0936) (w 0x2464281c70e11 0x126c0ef836b0866 0x1a004c00500ba 0xec3ba400d8742)) (q (w 0x1a2c5c386250a72 0xf0c64389811052 0x4403280850e62 0x1ffc1b5881d0032) (w 0x1c00185bb001a 0x3e005800500ba 0x30b40da81bb0115 0x4041a1817d09da))) (q (q (w 0xdac6c983c30002 0x20cc3e980091052 0x8424d89dd0e62 0x143ff881d052a) (w 0x5d441f800b00ba 0x340018007001e 0x169a000c00b00ba 0x16ec0098519173a)) (q (w 0x19442a487c909c2 0x155c24c8829107e 0x280c6438d931336 0x43a583e110da) (w 0x343ff802106d6 0x1c001881d052a 0x204005805d000a 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h27 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h92 h100 h108 h111 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749243 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4131,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2376,Z3430⟩,⟨Z378,(R u37 (R u1 Z1672 1) 37),Z2691,Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),(R (R Z2881 u52 52) u64 64),Z3861⟩,⟨(R u85 Z1062 85),Z2117,Z3198,Z4020⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1358 27),(R (R Z2456 u44 44) u64 64),Z3512⟩,⟨Z466,Z1755,Z2767,Z3752⟩,⟨Z904,(R u37 Z1959 37),(R u57 Z2924 57),Z3885⟩,⟨(R u85 Z1110 85),(R u108 (R u76 Z2256 76) 108),Z3246,Z4040⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1493 85),(R (R Z2562 u52 52) u58 58),Z3574⟩,⟨(R u79 Z647 79),Z1808,Z2799,Z3775⟩,⟨(R u27 Z944 27),Z2011,(R (R u121 Z2945 121) u122 122),Z3952⟩,⟨(R u85 Z1166 85),(R Z2325 u111 111),Z3304,Z4087⟩⟩,⟨⟨Z289,(R u32 Z1557 32),(R (R Z2619 u52 52) u59 59),Z3651⟩,⟨(R (R Z718 u74 74) u80 80),(R u37 Z1873 37),Z2837,Z3817⟩,⟨Z995,Z2052,(R u57 Z3118 57),Z3997⟩,⟨Z1201,Z2348,Z3338,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1282 u91 91),Z2385,Z3458⟩,⟨(R Z403 u80 80),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3713⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z2889,Z3873⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2141 u44 44) u58 58),(R Z3206 u122 122),Z4025⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4151 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u108 Z2472 108),Z3521⟩,⟨Z478,(R Z1759 u100 100),Z2776,Z3757⟩,⟨Z922,(R u37 Z1970 37),(R u57 Z2928 57),Z3908⟩,⟨Z1129,(R u108 (R u76 Z2268 76) 108),(R Z3260 u111 111),Z4044⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4167,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1536,Z2570,Z3579⟩,⟨(R u79 Z656 79),(R Z1812 u100 100),Z2806,Z3782⟩,⟨(R u27 Z956 27),(R u36 Z2022 36),(R u121 Z3036 121),Z3957⟩,⟨(R u85 Z1170 85),Z2333,Z3317,Z4091⟩⟩,⟨⟨(R Z296 u69 69),(R u27 Z1566 27),Z2644,Z3656⟩,⟨(R (R Z723 u74 74) u80 80),(R u101 Z1890 101),Z2841,Z3824⟩,⟨(R (R Z1014 u28 28) u52 52),Z2064,(R u121 Z3138 121),Z4002⟩,⟨Z1215,Z2358,Z3352,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2394,Z3491⟩,⟨(R u1 Z408 1),(R u36 Z1723 36),(R u101 (R u85 Z2736 85) 101),Z3719⟩,⟨Z883,(R u101 Z1936 101),Z2903,Z3877⟩,⟨(R u21 Z1083 21),Z2188,Z3211,Z4029⟩⟩,⟨⟨⟨Z88,Z4155,Z88,Z88⟩,(R u92 (R u76 Z1440 76) 92),Z2488,Z3547⟩,⟨(R Z482 u12 12),(R u36 Z1770 36),Z2791,Z3761⟩,⟨Z927,Z1983,(R u121 Z2937 121),(R Z3915 u60 60)⟩,⟨(R u21 Z1140 21),(R u37 Z2285 37),Z3291,Z4048⟩⟩,⟨⟨Z247,Z1546,(R Z2591 u122 122),Z3615⟩,⟨Z671,(R u36 Z1822 36),Z2814,Z3787⟩,⟨Z972,(R u36 Z2028 36),(R u92 Z3096 92),Z3982⟩,⟨(R u32 Z1190 32),Z2340,Z3322,Z4096⟩⟩,⟨⟨Z333,(R u32 Z1614 32),Z2675,Z3663⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R u101 Z1896 101),Z2852,Z3828⟩,⟨(R u92 Z1030 92),(R u57 Z2076 57),Z3155,Z4008⟩,⟨Z1224,Z2365,Z3397,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4143,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1325 92),Z2435,Z3505⟩,⟨Z429,(R u36 Z1728 36),Z2753,Z3735⟩,⟨Z898,(R u101 Z1940 101),Z2909,Z3881⟩,⟨(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z4033⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4159,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1481 85),Z2541,Z3568⟩,⟨Z618,(R u36 Z1775 36),Z2795,Z3767⟩,⟨Z932,(R u101 Z1996 101),(R u121 Z2941 121),Z3947⟩,⟨(R u21 Z1144 21),(R u101 Z2307 101),Z3296,Z4083⟩⟩,⟨⟨Z285,(R Z1550 u96 96),Z2613,Z3619⟩,⟨(R Z697 u30 30),(R (R u36 Z1840 36) u44 44),Z2824,Z3810⟩,⟨(R Z988 u91 91),Z2045,(R u57 Z3106 57),Z3991⟩,⟨(R u32 Z1196 32),Z2344,Z3328,Z4100⟩⟩,⟨⟨(R u79 Z343 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2682,Z3670⟩,⟨Z792,(R u37 Z1906 37),Z2862,Z3832⟩,⟨(R u21 Z1046 21),(R u121 Z2102 121),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4014⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2372,Z3415,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 Z1268 121),Z2378,Z3447⟩,⟨Z379,(R u37 (R u1 Z1677 1) 37),(R Z2697 u100 100),Z3708⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R (R Z2884 u52 52) u64 64),Z3866⟩,⟨(R u85 Z1064 85),Z2135,Z3199,Z4021⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3514⟩,⟨Z469,Z1756,Z2768,Z3753⟩,⟨Z906,(R u37 Z1960 37),(R u57 Z2925 57),Z3886⟩,⟨(R u85 Z1111 85),(R u108 (R u76 Z2259 76) 108),Z3252,Z4041⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1496,(R (R Z2563 u52 52) u58 58),Z3575⟩,⟨(R u79 Z648 79),Z1809,Z2802,Z3776⟩,⟨(R u27 Z945 27),(R u36 Z2016 36),(R u121 Z3026 121),Z3953⟩,⟨(R u85 Z1167 85),Z2329,Z3307,Z4088⟩⟩,⟨⟨Z290,(R u32 (R u27 Z1558 27) 32),Z2641,Z3652⟩,⟨(R (R Z719 u74 74) u80 80),(R u37 Z1879 37),Z2838,Z3820⟩,⟨Z1001,Z2053,Z3129,Z3998⟩,⟨(R u32 Z1202 32),Z2349,Z3339,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1288,Z2387,Z3471⟩,⟨(R (R Z404 u68 68) u80 80),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3715⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z2892,Z3874⟩,⟨Z1076,(R (R Z2143 u44 44) u58 58),(R Z3207 u122 122),Z4026⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u27 Z1367 27) u59 59),(R u108 Z2473 108),Z3524⟩,⟨Z479,(R Z1760 u100 100),Z2777,Z3758⟩,⟨Z924,(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3909⟩,⟨(R u21 Z1130 21),(R u108 (R Z2270 u100 100) 108),(R Z3261 u111 111),Z4045⟩⟩,⟨⟨(R u36 Z157 36),Z1543,Z2586,Z3591⟩,⟨(R u79 Z657 79),(R Z1813 u100 100),Z2811,Z3783⟩,⟨Z959,(R u36 Z2023 36),(R u121 Z3037 121),(R Z3958 u60 60)⟩,⟨(R u85 Z1171 85),Z2335,Z3318,Z4092⟩⟩,⟨⟨(R Z298 u69 69),(R u79 Z1595 79),Z2645,Z3658⟩,⟨(R u79 Z764 79),(R u101 Z1891 101),Z2849,Z3825⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2067 57),(R u121 Z3143 121),Z4003⟩,⟨Z1218,Z2359,Z3359,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2399,Z3495⟩,⟨(R u1 Z411 1),(R u36 Z1724 36),(R u101 (R u85 Z2742 85) 101),Z3721⟩,⟨Z894,(R u101 Z1937 101),Z2906,Z3878⟩,⟨(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),Z3225,Z4030⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4156 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),(R u57 Z2490 57),Z3563⟩,⟨(R u27 Z528 27),(R u36 Z1771 36),Z2792,Z3762⟩,⟨Z928,(R u101 Z1985 101),(R u121 Z2938 121),Z3942⟩,⟨(R u21 Z1141 21),(R u37 Z2287 37),Z3292,Z4049⟩⟩,⟨⟨Z262,(R Z1547 u96 96),(R Z2592 u122 122),Z3616⟩,⟨Z689,(R u36 Z1825 36),Z2815,Z3789⟩,⟨Z981,(R u36 Z2029 36),(R u108 (R u92 Z3097 92) 108),Z3983⟩,⟨(R u32 Z1191 32),Z2341,Z3323,(R Z4097 u60 60)⟩⟩,⟨⟨(R u79 Z334 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2677,Z3665⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u101 Z1898 101),Z2855,Z3829⟩,⟨(R u92 Z1033 92),(R u57 Z2080 57),Z3158,Z4010⟩,⟨Z1227,Z2369,Z3399,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4144,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1339 u74 74) u122 122),Z2437,Z3508⟩,⟨(R u65 Z450 65),Z1729,Z2764,Z3742⟩,⟨Z899,(R u101 Z1941 101),Z2910,Z3882⟩,⟨(R u85 Z1107 85),(R (R Z2222 u75 75) u111 111),(R (R Z3234 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1484 85),Z2548,Z3569⟩,⟨(R (R Z640 u5 5) u15 15),Z1782,Z2796,Z3769⟩,⟨Z936,(R u101 Z1997 101),(R u121 Z2942 121),Z3948⟩,⟨(R u85 Z1156 85),(R u101 Z2310 101),Z3298,Z4084⟩⟩,⟨⟨Z286,(R Z1552 u96 96),(R (R Z2615 u52 52) u59 59),Z3620⟩,⟨Z705,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2829,Z3811⟩,⟨Z989,Z2046,(R u57 Z3111 57),Z3992⟩,⟨(R u32 Z1197 32),Z2345,Z3331,Z4101⟩⟩,⟨⟨(R u79 Z344 79),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2684,Z3672⟩,⟨(R u32 Z793 32),(R u37 Z1907 37),Z2863,Z3833⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R (R Z3183 u30 30) u58 58),Z4015⟩,⟨(R u57 Z1242 57),Z2373,Z3418,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1271 121),Z2381,Z3449⟩,⟨(R (R Z400 u68 68) u80 80),(R u37 (R u1 Z1678 1) 37),(R Z2698 u100 100),Z3710⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1915 37),(R (R Z2885 u52 52) u64 64),Z3868⟩,⟨(R u85 Z1066 85),(R (R Z2138 u44 44) u58 58),Z3204,Z4023⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4149,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3515⟩,⟨Z476,Z1757,Z2770,Z3755⟩,⟨Z908,(R u37 Z1961 37),(R u57 Z2926 57),Z3900⟩,⟨(R u85 Z1112 85),(R u108 (R u76 Z2262 76) 108),(R Z3258 u111 111),Z4042⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4165 u60 60),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,Z1532,(R (R Z2565 u52 52) u58 58),Z3577⟩,⟨Z650,Z1810,Z2803,Z3778⟩,⟨Z946,(R u36 Z2017 36),(R u121 Z3027 121),Z3954⟩,⟨(R u85 Z1168 85),Z2330,(R Z3315 u96 96),Z4089⟩⟩,⟨⟨Z291,(R u32 (R u27 Z1560 27) 32),Z2642,Z3653⟩,⟨(R (R Z720 u74 74) u80 80),(R u37 (R Z1888 u5 5) 37),Z2839,Z3821⟩,⟨(R (R Z1011 u28 28) u52 52),Z2057,(R u121 Z3132 121),Z3999⟩,⟨Z1205,Z2353,Z3341,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1296,Z2388,Z3475⟩,⟨(R (R Z405 u68 68) u80 80),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3716⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),Z2893,Z3875⟩,⟨(R u21 Z1077 21),(R (R Z2168 u74 74) u122 122),(R Z3209 u122 122),Z4027⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4153,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 (R u76 Z1434 76) 92),(R u108 Z2478 108),Z3525⟩,⟨(R Z480 u12 12),(R Z1761 u100 100),Z2778,Z3759⟩,⟨Z925,(R u37 Z1972 37),(R u121 Z2935 121),Z3910⟩,⟨(R u21 Z1131 21),Z2276,(R Z3262 u111 111),Z4046⟩⟩,⟨⟨(R u36 Z160 36),Z1544,(R Z2588 u122 122),Z3613⟩,⟨(R u79 Z660 79),(R Z1814 u100 100),Z2812,Z3784⟩,⟨Z968,(R u36 Z2024 36),(R u121 Z3039 121),Z3959⟩,⟨Z1182,Z2336,Z3319,Z4093⟩⟩,⟨⟨Z300,(R u79 Z1599 79),Z2646,Z3660⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u101 Z1894 101),Z2850,Z3826⟩,⟨(R u92 Z1020 92),(R u57 Z2070 57),(R u121 Z3144 121),Z4004⟩,⟨Z1220,Z2361,Z3378,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4141,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1312 u28 28) u58 58),(R Z2406 u15 15),Z3500⟩,⟨(R u1 Z415 1),(R u36 Z1726 36),(R u101 (R u85 Z2745 85) 101),Z3722⟩,⟨Z896,(R u101 Z1938 101),Z2907,Z3879⟩,⟨(R u85 Z1104 85),(R (R Z2193 u44 44) u59 59),Z3231,(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4157 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1470 u30 30),Z2511,Z3564⟩,⟨(R u27 Z532 27),(R u36 Z1773 36),Z2793,Z3763⟩,⟨Z929,(R u101 Z1987 101),(R u121 Z2939 121),Z3943⟩,⟨(R u21 Z1142 21),(R u37 Z2290 37),Z3293,Z4081⟩⟩,⟨⟨(R Z271 u5 5),(R Z1548 u96 96),(R Z2593 u122 122),Z3617⟩,⟨(R Z692 u30 30),(R u36 Z1831 36),Z2816,Z3791⟩,⟨(R Z983 u91 91),(R u36 Z2030 36),(R u108 (R u92 Z3098 92) 108),Z3984⟩,⟨(R u32 Z1193 32),Z2342,Z3325,(R Z4098 u60 60)⟩⟩,⟨⟨(R u79 Z335 79),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2678,Z3666⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R u101 (R Z1904 u69 69) 101),Z2856,Z3830⟩,⟨(R Z1038 u68 68),(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64),(R Z4011 u60 60)⟩,⟨(R Z1230 u96 96),Z2370,Z3401,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4145 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z1353 27),Z2439,Z3509⟩,⟨(R (R Z455 u74 74) u75 75),Z1732,Z2765,Z3746⟩,⟨Z901,Z1957,Z2911,Z3883⟩,⟨(R u85 Z1108 85),(R u108 (R u76 Z2253 76) 108),(R (R Z3236 u59 59) u64 64),Z4037⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4161,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1487 85),Z2551,Z3570⟩,⟨(R (R Z644 u5 5) u15 15),Z1785,Z2797,Z3773⟩,⟨(R u27 Z941 27),(R u101 Z2000 101),(R u121 Z2943 121),Z3950⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3301,Z4085⟩⟩,⟨⟨Z287,Z1553,(R (R Z2616 u52 52) u59 59),Z3635⟩,⟨Z707,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2830,Z3813⟩,⟨Z990,Z2047,(R u57 Z3112 57),Z3995⟩,⟨(R u32 Z1199 32),Z2346,Z3333,Z4102⟩⟩,⟨⟨(R u79 Z346 79),Z1659,Z2686,Z3680⟩,⟨(R u32 Z797 32),(R u37 Z1908 37),Z2875,Z3835⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4016⟩,⟨(R u57 Z1245 57),Z2374,Z3422,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1280 121),Z2383,Z3452⟩,⟨(R (R Z401 u68 68) u80 80),(R u101 (R u65 Z1692 65) 101),(R Z2699 u100 100),Z3712⟩,⟨(R u21 (R u1 Z849 1) 21),Z1931,Z2888,Z3870⟩,⟨(R u85 Z1068 85),(R (R Z2140 u44 44) u58 58),(R Z3205 u122 122),Z4024⟩⟩,⟨⟨⟨Z61,Z4150,Z61,Z61⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3517⟩,⟨Z477,Z1758,Z2771,Z3756⟩,⟨Z921,(R u37 Z1969 37),(R u57 Z2927 57),Z3907⟩,⟨Z1128,(R u108 (R u76 Z2265 76) 108),Z3259,Z4043⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4166 u60 60),(R u36 Z148 36),(R u36 Z148 36)⟩,Z1533,(R (R Z2567 u52 52) u58 58),Z3578⟩,⟨Z651,Z1811,Z2804,Z3780⟩,⟨(R u27 Z954 27),Z2019,(R u121 Z3028 121),Z3955⟩,⟨(R u85 Z1169 85),Z2332,(R Z3316 u96 96),Z4090⟩⟩,⟨⟨Z293,(R u32 Z1562 32),Z2643,Z3654⟩,⟨(R Z721 u80 80),(R u101 Z1889 101),Z2840,Z3823⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2058 u100 100),(R u121 Z3137 121),Z4000⟩,⟨Z1214,Z2354,Z3351,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4138 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1309 u28 28) u30 30),Z2390,Z3488⟩,⟨Z406,Z1712,(R u37 (R u21 Z2720 21) 37),Z3718⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1935 101),Z2902,Z3876⟩,⟨(R u21 Z1080 21),Z2170,(R Z3210 u122 122),Z4028⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4154,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,(R u92 (R u76 Z1436 76) 92),(R (R Z2485 u80 80) u111 111),Z3545⟩,⟨(R Z481 u12 12),Z1765,Z2790,Z3760⟩,⟨Z926,(R u37 Z1974 37),(R u121 Z2936 121),Z3911⟩,⟨(R u21 Z1133 21),(R u37 Z2278 37),(R Z3263 u111 111),(R Z4047 u60 60)⟩⟩,⟨⟨(R Z162 u12 12),Z1545,(R Z2589 u122 122),Z3614⟩,⟨(R Z669 u69 69),(R u36 Z1819 36),Z2813,Z3786⟩,⟨Z969,Z2025,(R u92 Z3087 92),Z3960⟩,⟨(R u32 Z1187 32),Z2339,Z3321,Z4095⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1601 u91 91) u96 96),Z2674,Z3661⟩,⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R u101 Z1895 101),Z2851,Z3827⟩,⟨(R u92 Z1024 92),(R u57 Z2074 57),(R u121 Z3150 121),Z4007⟩,⟨Z1221,Z2362,Z3395,Z4122⟩⟩⟩,⟨⟨⟨⟨Z35,Z4142,Z35,Z35⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2408 u15 15),Z3501⟩,⟨(R u1 Z417 1),(R u36 Z1727 36),(R u101 (R u85 Z2746 85) 101),Z3724⟩,⟨Z897,(R u101 Z1939 101),Z2908,Z3880⟩,⟨(R u85 Z1105 85),(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),Z4032⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1475 85),(R u121 Z2516 121),Z3566⟩,⟨(R (R Z534 u12 12) u15 15),(R u36 Z1774 36),Z2794,Z3764⟩,⟨Z930,(R u101 Z1988 101),(R u121 Z2940 121),Z3944⟩,⟨(R u21 Z1143 21),Z2299,Z3295,Z4082⟩⟩,⟨⟨Z284,(R Z1549 u96 96),Z2594,Z3618⟩,⟨(R Z695 u30 30),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2823,Z3792⟩,⟨(R Z984 u91 91),Z2031,Z3105,Z3989⟩,⟨Z1195,Z2343,Z3327,Z4099⟩⟩,⟨⟨Z336,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2680,Z3668⟩,⟨(R u32 Z791 32),Z1905,Z2859,Z3831⟩,⟨(R u21 Z1044 21),(R u121 Z2100 121),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4012 u60 60)⟩,⟨Z1235,Z2371,Z3412,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4146,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z1355 27),Z2444,Z3510⟩,⟨Z465,Z1737,Z2766,Z3749⟩,⟨Z903,Z1958,(R u57 Z2923 57),Z3884⟩,⟨(R u85 Z1109 85),(R u108 Z2255 108),(R Z3237 u59 59),Z4039⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4162 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1490 85),Z2560,Z3572⟩,⟨(R u79 Z645 79),Z1791,Z2798,Z3774⟩,⟨Z943,(R Z2009 u111 111),(R u121 Z2944 121),Z3951⟩,⟨(R u85 Z1159 85),(R u101 Z2320 101),Z3302,Z4086⟩⟩,⟨⟨Z288,(R u32 (R u27 Z1554 27) 32),(R (R Z2618 u52 52) u59 59),Z3641⟩,⟨Z717,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2832,Z3816⟩,⟨Z992,Z2051,(R u57 Z3117 57),Z3996⟩,⟨(R u32 Z1200 32),Z2347,Z3337,Z4114⟩⟩,⟨⟨Z370,(R u37 (R u1 Z1666 1) 37),Z2688,Z3683⟩,⟨(R (R Z799 u12 12) u15 15),(R u37 Z1910 37),(R (R Z2880 u52 52) u64 64),Z3854⟩,⟨(R u85 Z1061 85),Z2112,Z3194,Z4017⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2375,Z3427,(R Z4130 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
