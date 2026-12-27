import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925283) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 127008023109831) (lf 15906676941)) (node (node (lf 92918464454789) (lf 136353669906516) (lf 92918464454789) (lf 92918464454789)) (lf 7315234853) (lf 1071971074416623758) (lf 8255135803)) (node (lf 14295408787) (lf 29140480991253) (lf 16711885013) (lf 3211543)) (node (lf 120956615032972) (lf 68723570810925) (lf 1153045214430691536) (lf 3277151))) (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 22542538801160) (lf 647245) (lf 16040911023)) (node (node (lf 1171471) (lf 15301697636) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 1008921229322190992) (lf 563017030879117372)) (node (lf 1252047976952643590) (lf 34638307680295) (lf 53332555817045) (lf 3227941)) (node (lf 319523) (lf 1564859) (lf 128108474179749) (lf 3285391))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 101716168319113) (lf 1679437) (lf 17248886961)) (node (lf 114908697059465) (lf 8781505959783715618958) (lf 51132995510293) (lf 17249050873)) (node (lf 118209782145159) (lf 855784546461073558) (lf 139103322218709) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 680003) (lf 131407143297191) (lf 116557896908816))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 876603) (lf 15906480269) (lf 2056371)) (node (lf 10403094675) (lf 1466419) (lf 51682885648454) (lf 3293443)) (node (lf 155037179535378) (lf 4501284810151336230938) (lf 53332690051153) (lf 3162443)) (node (lf 1368103) (lf 117111747289221) (lf 1117020816129425576) (lf 1597475)))) (node (node (node (node (lf 286727) (lf 98967321215016) (lf 286727) (lf 286727)) (lf 127005875298439) (lf 1035945575865442498) (lf 15906480301)) (node (node (lf 1207006484530069517) (lf 126458199326806) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 11879686285) (lf 53331750412305) (lf 16980598971)) (node (lf 1745045) (lf 29140413874196) (lf 6376104027) (lf 3326231)) (node (lf 10403111055) (lf 16980091067) (lf 15504023779) (lf 3162467))) (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 101716168335525) (lf 745539) (lf 16040911055)) (node (node (lf 11745239183) (lf 15435915366) (lf 11745239183) (lf 11745239183)) (lf 7449600047) (lf 5704933395) (lf 139104127525053)) (node (lf 1237127) (lf 34088551858214) (lf 68725987057749) (lf 3162407)) (node (lf 1368227) (lf 1564847) (lf 1044961022799544484) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 12214689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289417) (lf 6241755205) (lf 1153052362329948336)) (node (lf 936845489248256140) (lf 3288703017) (lf 50583239688212) (lf 17249018081)) (node (lf 14564139159) (lf 12416639145) (lf 16980386013) (lf 3277117)) (node (lf 125905692598437) (lf 1728707) (lf 1071984270166769830) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 6376005711) (lf 137454121795762)) (node (lf 7748434236364146507923) (lf 3959873587) (lf 118211661586583) (lf 3211529)) (node (lf 1794203) (lf 12819325083) (lf 53332622934096) (lf 3293515)) (node (lf 30239321546759) (lf 954875284410613892) (lf 876643) (lf 14228414548)))) (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 5436399685) (lf 139104127393965)) (node (node (lf 112709673787525) (lf 138552827412566) (lf 112709673787525) (lf 112709673787525)) (lf 15906218149) (lf 12396644407632502292496) (lf 2072701)) (node (lf 12147925125) (lf 103916265447589) (lf 8255168603) (lf 3326235)) (node (lf 10335993998) (lf 16980091053) (lf 59930162520101) (lf 3178861))) (node (node (node (lf 4630683653) (lf 126455917625396) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 1794253) (lf 16040960233)) (node (node (lf 13892706439) (lf 16643981419) (lf 13892706439) (lf 13892706439)) (lf 11879702671) (lf 14698586323) (lf 1139548160517701820)) (node (lf 14429642887) (lf 105015777091751) (lf 12839492372788973043788) (lf 3309863)) (node (lf 29140078370853) (lf 4094042145) (lf 56631493189671) (lf 3342715))) (node (node (node (lf 4764803079) (lf 14227767363) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 14027432133) (lf 1007699)) (node (lf 1543675923) (lf 97318524493969) (lf 990910679573217428) (lf 17249018081)) (node (lf 101165137297544) (lf 16711622825) (lf 16980353229) (lf 3309887)) (node (lf 99517413499013) (lf 6778626117) (lf 128108608659625) (lf 138548129792016))) (node (node (node (lf 22541129293829) (lf 16912449603) (lf 22541129293829) (lf 22541129293829)) (lf 1532067) (lf 7449862223) (lf 140754200363224)) (node (lf 1243022085866012676) (lf 12550840499) (lf 118761685827734) (lf 3211535)) (node (lf 12684845205) (lf 9224227824150620029082) (lf 123709890961617) (lf 3293521)) (node (lf 56628540137479) (lf 5839118407) (lf 1925347) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 5369282628) (lf 1648378493627318318)) (node (node (lf 13758472325) (lf 15772418144) (lf 13758472325) (lf 13758472325)) (lf 1433647) (lf 15101206733) (lf 68726792364093)) (node (lf 1237015) (lf 828761849185206420) (lf 14832853147) (lf 3293473)) (node (lf 6509830161) (lf 4228309039) (lf 59380406698020) (lf 3342701))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 128104447402121) (lf 1925327) (lf 16040927441)) (node (node (lf 44532435656713) (lf 138555109113976) (lf 44532435656713) (lf 44532435656713)) (lf 16040452263) (lf 14698569875) (lf 140754267521214)) (node (lf 118209782145171) (lf 855785096552530086) (lf 139103053766869) (lf 3244331)) (node (lf 55528088969221) (lf 4026925088) (lf 60480052314150) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 15033172035) (lf 9597689991) (lf 9597689991)) (lf 385069) (lf 14832738501) (lf 679987)) (node (lf 1812127763) (lf 11879686313) (lf 1761367) (lf 3219847)) (node (lf 118759605059720) (lf 8254890043) (lf 1576312652513886286) (lf 3293509)) (node (lf 6641602578041397330052) (lf 55531042086981) (lf 16712016101) (lf 12080930868))) (node (node (node (lf 9731907719) (lf 125358553464916) (lf 9731907719) (lf 9731907719)) (lf 3288703013) (lf 14027448463) (lf 1153058409375531192)) (node (lf 1220755) (lf 12550824083) (lf 136904298930391) (lf 3277077)) (node (lf 14832607387) (lf 68723570860085) (lf 123709823844560) (lf 3277149)) (node (lf 100617059377319) (lf 6912794631) (lf 68726792429613) (lf 15436374118))))) (node (node (node (node (node (lf 155653) (lf 16644333688) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 118211393151111) (lf 15906676909)) (node (node (lf 11342520453) (lf 138552693194836) (lf 11342520453) (lf 11342520453)) (lf 7315365933) (lf 1712209) (lf 13946297033705294348346)) (node (lf 117110136283283) (lf 33538661720085) (lf 16711950553) (lf 3227927)) (node (lf 120958896783508) (lf 11658900734477227950124) (lf 1859683) (lf 3293535))) (node (node (node (lf 1597587) (lf 100067638165556) (lf 1597587) (lf 1597587)) (lf 26391030841352) (lf 745549) (lf 1958095)) (node (node (lf 1215997189231337478) (lf 15772450916) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3154436111) (lf 1728595) (lf 68726725247036)) (node (lf 1237139) (lf 34638307680279) (lf 68725987057755) (lf 3260709)) (node (lf 417827) (lf 12819292335) (lf 130307497435301) (lf 3309935))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 5436448837) (lf 1153052362330144976)) (node (lf 114910844559501) (lf 1450033) (lf 50583239802948) (lf 2105597)) (node (lf 14563860629) (lf 101717107974313) (lf 15101305045) (lf 3227955)) (node (lf 88255274414894044026257412) (lf 811075) (lf 1071984270166999238) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 1859795)) (node (lf 14161191059) (lf 3691421747) (lf 51682885648406) (lf 3318163)) (node (lf 155037179789339) (lf 12819341499) (lf 53332690051105) (lf 3195211)) (node (lf 30239724216359) (lf 125907840311429) (lf 1925227) (lf 1335363)))) (node (node (node (node (lf 548871) (lf 100066832859176) (lf 548871) (lf 548871)) (lf 6715398561535624495238) (lf 963883583311200390) (lf 139104127590605)) (node (node (lf 1207006484530044932) (lf 14362173526) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 15906250925) (lf 6510223437) (lf 2056411)) (node (lf 12147925125) (lf 32988905898004) (lf 6241869907) (lf 3162395)) (node (lf 12819062935) (lf 12685058221) (lf 8634112179769926238370) (lf 3228003))) (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 12175328519692063703106) (lf 16040911023)) (node (node (lf 13892722831) (lf 15772467302) (lf 13892722831) (lf 13892722831)) (lf 4058562945784431820814) (lf 6107619411) (lf 1153060609606910172)) (node (lf 1499287) (lf 34088551858198) (lf 68725987057741) (lf 3211559)) (node (lf 1466531) (lf 4228358193) (lf 1062975421309026468) (lf 3219847))) (node (node (node (lf 1105927) (lf 15772074038) (lf 1105927) (lf 1105927)) (lf 128105521160329) (lf 7315497029) (lf 1153052362061512880)) (node (lf 936845489248256136) (lf 3288702993) (lf 121510599237843) (lf 2105569)) (node (lf 14563844233) (lf 16711622839) (lf 139103053717709) (lf 3326269)) (node (lf 99517145063557) (lf 1859779) (lf 1071983720075411622) (lf 9664552976))) (node (node (node (lf 7305658333200028598407) (lf 1925315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433763) (lf 7449747535) (lf 2039929)) (node (lf 1220629) (lf 3691405331) (lf 118761685926086) (lf 3293449)) (node (lf 12550627475) (lf 16845889723) (lf 53332622934048) (lf 3342667)) (node (lf 56628540153895) (lf 1026932878448541828) (lf 1007723) (lf 14362001443)))) (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 4765294601) (lf 9298226494919463764140)) (node (node (lf 11611021453) (lf 125359358771296) (lf 11611021453) (lf 11611021453)) (lf 12684992653) (lf 15101206735) (lf 68727732019293)) (node (lf 14295408773) (lf 101716973625493) (lf 4501428942933745877018) (lf 3178785)) (node (lf 12751945878) (lf 1135011022429913260) (lf 55531981545509) (lf 3195245))) (node (node (node (lf 4630814725) (lf 12080472116) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 1925325) (lf 17248936173)) (node (node (lf 13892968591) (lf 16644923512) (lf 13892968591) (lf 13892968591)) (lf 16040468655) (lf 14295916691) (lf 1153060608667254972)) (node (lf 14429905047) (lf 101717107859607) (lf 123709890978005) (lf 3326247)) (node (lf 55528357437477) (lf 4161241136) (lf 60480052543558) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 14228676692) (lf 2617434119) (lf 2617434119)) (lf 8560118005452542083208) (lf 14832771277) (lf 1007667)) (node (lf 1812111379) (lf 11879702697) (lf 972894631594852500) (lf 3162371)) (node (lf 118757323341960) (lf 1116994424628740264) (lf 9298167940976811344076) (lf 3350935)) (node (lf 125906229502117) (lf 6778691653) (lf 16712016103) (lf 11274616867))) (node (node (node (lf 2751537157) (lf 16913031292) (lf 2751537157) (lf 2751537157)) (lf 1925307) (lf 4058707078566841466894) (lf 140754200363192)) (node (lf 1243039678052057092) (lf 12148170899) (lf 118211594469526) (lf 3178773)) (node (lf 14832328853) (lf 1548349) (lf 141302345474265) (lf 3178845)) (node (lf 88858040197222780681601030) (lf 6912860231) (lf 2056427) (lf 15301640227)))) (node (node (node (node (lf 1204359) (lf 11275165736) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 4698177544) (lf 1648378493627121710)) (node (node (lf 112711552835717) (lf 136354475212896) (lf 112711552835717) (lf 112711552835717)) (lf 3288719399) (lf 123709085556881) (lf 68727664902236)) (node (lf 47832446984211) (lf 846776247694688404) (lf 14698569883) (lf 3326241)) (node (lf 158336117121040) (lf 1432179320012849198) (lf 55531914428452) (lf 3211631))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (lf 101716705222821) (lf 1794243) (lf 16040927409)) (node (lf 44533509398537) (lf 12819226767) (lf 8043744303020015894674) (lf 17181917374)) (node (lf 12282159239) (lf 855785096552530070) (lf 14832853205) (lf 3260715)) (node (lf 55528894341157) (lf 1597507) (lf 495452590436827174) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 10134560903) (lf 10134560903)) (lf 368675) (lf 15906480325) (lf 67076786634802)) (node (lf 3422740499) (lf 11879686289) (lf 52232641470535) (lf 3227907)) (node (lf 118759605043336) (lf 4228341811) (lf 1576312652513853518) (lf 3342661)) (node (lf 8412526040113757855906) (lf 55531042021381) (lf 15638241449) (lf 12214255651))) (node (node (node (lf 92918464454791) (lf 126458065109076) (lf 92918464454791) (lf 92918464454791)) (lf 4094042157) (lf 16040714439) (lf 2056315)) (node (lf 12147925139) (lf 1482805) (lf 15101272279) (lf 3293461)) (node (lf 14832607381) (lf 4094074925) (lf 140752589652184) (lf 3342685)) (node (lf 96218610196615) (lf 56630687948871) (lf 13429720636300764741676) (lf 876579))))) (node (node (node (node (node (lf 548869) (lf 16912449571) (lf 548869) (lf 548869)) (lf 127005875364007) (lf 127007486173319) (lf 16980484301)) (node (node (lf 11342585993) (lf 123159664394326) (lf 11342585993) (lf 11342585993)) (lf 11879686309) (lf 6510223439) (lf 2072827)) (node (lf 1220741) (lf 32988906012708) (lf 1117015867454570708) (lf 3277079)) (node (lf 120958896783500) (lf 12685107381) (lf 6913040483) (lf 3318163))) (node (node (node (lf 873787397950718084) (lf 12080144436) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030824968) (lf 647235) (lf 1958063)) (node (node (lf 9731956871) (lf 136354743648356) (lf 9731956871) (lf 9731956871)) (lf 7449468967) (lf 5839167571) (lf 141304224653533)) (node (lf 12282159251) (lf 30239992635415) (lf 68725718605909) (lf 3309861)) (node (lf 811043) (lf 12819292335) (lf 1062977070778040516) (lf 3342703))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 101716705222793) (lf 6241787981) (lf 1153052362330144944)) (node (lf 792713258540826760) (lf 3288719401) (lf 50583239802900) (lf 17249050849)) (node (lf 12416376969) (lf 12416639157) (lf 139103322218701) (lf 3277107)) (node (lf 99517413531813) (lf 1614019) (lf 1071984270166999206) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 876611) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 1695823) (lf 1859763)) (node (lf 14161207443) (lf 3959857203) (lf 47834259308566) (lf 3326211)) (node (lf 1269907) (lf 12685107355) (lf 53332689952801) (lf 3244363)) (node (lf 25841275035655) (lf 125908377182341) (lf 893035) (lf 1597603)))) (node (node (node (node (lf 286739) (lf 11274838056) (lf 286739) (lf 286739)) (lf 8486322024707362447522) (lf 1035941177349128326) (lf 139104127590573)) (node (node (lf 9731940485) (lf 15772336214) (lf 9731940485) (lf 9731940485)) (lf 12684992677) (lf 53331750395921) (lf 2056379)) (node (lf 14295408773) (lf 101716973740197) (lf 8255152219) (lf 3195163)) (node (lf 12819062927) (lf 139100905971885) (lf 1876069) (lf 3309923))) (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 128104447402149) (lf 1695949) (lf 131407143362735)) (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 5839151123) (lf 1153060609606910140)) (node (lf 1761431) (lf 30239925518358) (lf 68725718556749) (lf 3227943)) (node (lf 1859747) (lf 4228358177) (lf 1062977070777794724) (lf 3277179))) (node (node (node (lf 1543577607) (lf 136351656640566) (lf 1543577607) (lf 1543577607)) (lf 6789194545579406164104) (lf 7315628109) (lf 1153051262549885104)) (node (lf 936845489248239752) (lf 3288670225) (lf 121510599237829) (lf 17249050873)) (node (lf 14564139157) (lf 12416622761) (lf 14832804045) (lf 3211583)) (node (lf 125906229469349) (lf 1613893) (lf 15638257893) (lf 15771762704))) (node (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 6375989319) (lf 141303956185273)) (node (lf 46732801122323) (lf 92484965266054652776169490) (lf 118761685926038) (lf 3293453)) (node (lf 14698111123) (lf 12550824091) (lf 53332622835744) (lf 3178833)) (node (lf 56627600613383) (lf 1026937276495052932) (lf 1941739) (lf 14362632278)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 5436399625) (lf 1957999)) (node (node (lf 13758505101) (lf 126458870415456) (lf 13758505101) (lf 13758505101)) (lf 15906349229) (lf 123709085573265) (lf 68727732019261)) (node (lf 14295670933) (lf 846777897163571364) (lf 14832853203) (lf 3211553)) (node (lf 12751945870) (lf 1564735) (lf 59930162274341) (lf 3244397))) (node (node (node (lf 2508919334607006007301) (lf 15772057652) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716168335497) (lf 1695939) (lf 16040960209)) (node (node (lf 927837190414786694) (lf 16912449643) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 14698602707) (lf 16846282943)) (node (lf 12282159251) (lf 100617327796375) (lf 139103322218715) (lf 3162411)) (node (lf 29139809902597) (lf 4161241120) (lf 60480052543526) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 14362001475) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 15906513101) (lf 811091)) (node (lf 3422724115) (lf 11879702673) (lf 990909030104334484) (lf 3187075)) (node (lf 118759605059732) (lf 4228358203) (lf 53332690034775) (lf 3178821)) (node (lf 125905692565637) (lf 5704818693) (lf 15638257833) (lf 11275624488))) (node (node (node (lf 2751602697) (lf 117661971955796) (lf 2751602697) (lf 2751602697)) (lf 1053944579064430754) (lf 14027448519) (lf 140754200232120)) (node (lf 1243039680132456466) (lf 12550856883) (lf 136903762043093) (lf 3195157)) (node (lf 12684845197) (lf 4094124085) (lf 141302345474257) (lf 3195229)) (node (lf 88859811084653856798556166) (lf 6912925767) (lf 1941613) (lf 15302156388)))) (node (node (node (node (lf 1335431) (lf 15771959336) (lf 1335431) (lf 1335431)) (lf 216195324652584968) (lf 5369282568) (lf 1958119)) (node (node (lf 13758734477) (lf 138553498501216) (lf 13758734477) (lf 13758734477)) (lf 4228259887) (lf 14027432081) (lf 68727664902204)) (node (lf 47832446984199) (lf 846777897163456660) (lf 1126020867820241050) (lf 3178789)) (node (lf 1335331) (lf 12819325111) (lf 59380406452260) (lf 3244399))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 1925339) (lf 17248936145)) (node (lf 2951695242168969052172) (lf 16040583343) (lf 1744981) (lf 17181819070)) (node (lf 14429642887) (lf 828762948696850582) (lf 16980353243) (lf 3309867)) (node (lf 55528894275589) (lf 565315) (lf 131407277777095) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 15301640259) (lf 11208302727) (lf 11208302727)) (lf 483373) (lf 13758931085) (lf 2056419)) (node (lf 3025491222364862709779) (lf 11879653521) (lf 52232641470487) (lf 3252619)) (node (lf 1269787) (lf 4228341787) (lf 1576312102422495310) (lf 3211591)) (node (lf 8412490009117514285188) (lf 97926681115943859833552900) (lf 136904835899561) (lf 12215148598))) (node (node (node (lf 11342520455) (lf 14227955796) (lf 11342520455) (lf 11342520455)) (lf 7315267629) (lf 13893165199) (lf 8389615707)) (node (lf 14295408787) (lf 33538661834789) (lf 16711885015) (lf 3326229)) (node (lf 14832607373) (lf 8389107765) (lf 140752589652176) (lf 3211615)) (node (lf 127005338443943) (lf 56630687883271) (lf 13429788191944845393964) (lf 1925155))))) (node (node (node (node (node (lf 155655) (lf 16912769148) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 127008023044231) (lf 16980484269)) (node (node (lf 756683911430455428) (lf 125358687682646) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 5436465169) (lf 16980599003)) (node (lf 1482901) (lf 32988906012692) (lf 1794139) (lf 3293463)) (node (lf 120958896734348) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3342687))) (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 745551) (lf 16040714415)) (node (node (lf 113809185431687) (lf 138553766936676) (lf 113809185431687) (lf 113809185431687)) (lf 4228243471) (lf 6107603027) (lf 141304224653501)) (node (lf 14429642899) (lf 34638307581975) (lf 53332555767885) (lf 3326245)) (node (lf 1351843) (lf 1564855) (lf 1062977070778040484) (lf 3252619))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 128105521225897) (lf 7315529805) (lf 1071986469257216176)) (node (lf 936828446616682632) (lf 3288719377) (lf 46734747664404) (lf 2105593)) (node (lf 14563860617) (lf 136901614297269) (lf 15101305037) (lf 3309875)) (node (lf 95119098552453) (lf 1630403) (lf 1044962122311188646) (lf 125353990062096))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 5436465223) (lf 1728691)) (node (lf 14161240211) (lf 3557187603) (lf 51682885550102) (lf 3350935)) (node (lf 1532059) (lf 16845873339) (lf 53332555735073) (lf 3260747)) (node (lf 56628003282983) (lf 1026937276964839618) (lf 909419) (lf 14227767331)))) (node (node (node (node (lf 548883) (lf 13087604776) (lf 548883) (lf 548883)) (lf 8486285992611741450374) (lf 1035945575395639430) (lf 130307497500845)) (node (node (lf 95117487743109) (lf 136353804124246) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 6510223377) (lf 16846119099)) (node (lf 14295670933) (lf 99517816152213) (lf 6376087635) (lf 3293467)) (node (lf 104463940632718) (lf 16980091061) (lf 59930162520133) (lf 3342691))) (node (node (node (lf 2483200005) (lf 125356405981236) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 1679555) (lf 16040714415)) (node (node (lf 11745222791) (lf 138553901154406) (lf 11745222791) (lf 11745222791)) (lf 12819243183) (lf 14430150867) (lf 1153060609606779068)) (node (lf 12282159239) (lf 34088551759894) (lf 12839492374438441861196) (lf 3260711)) (node (lf 1351717) (lf 4228259873) (lf 1892455) (lf 3309947))) (node (node (node (lf 2617319431) (lf 138550679928886) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123428) (lf 7315496973) (lf 1007715)) (node (lf 1204243) (lf 11215841098488869093392) (lf 990910679573217476) (lf 17249050849)) (node (lf 14564139145) (lf 16711622837) (lf 16980353237) (lf 3277119)) (node (lf 125905424130181) (lf 5704884293) (lf 136904835916005) (lf 136349106503696))) (node (node (node (lf 2751537159) (lf 16644595832) (lf 2751537159) (lf 2751537159)) (lf 1925295) (lf 7449731143) (lf 136904835801273)) (node (lf 46732801122309) (lf 12282405043) (lf 972895731106496662) (lf 3326221)) (node (lf 10403094669) (lf 16845856923) (lf 53332488618016) (lf 3211601)) (node (lf 56628540203047) (lf 1630279) (lf 1958123) (lf 15033172003)))) (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 5436383241) (lf 1648378493627318350)) (node (node (lf 11610988677) (lf 15033262176) (lf 11610988677) (lf 11610988677)) (lf 15906218125) (lf 14027448465) (lf 68727731888189)) (node (lf 117110136283269) (lf 846777897163571348) (lf 16846135515) (lf 3244321)) (node (lf 12751913102) (lf 4228341815) (lf 59380406698052) (lf 3309933))) (node (node (node (lf 9463472261) (lf 136351522422836) (lf 9463472261) (lf 9463472261)) (lf 128105521160359) (lf 1794255) (lf 17248936169)) (node (node (lf 1187857) (lf 16913358972) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 14430134419) (lf 17181917422)) (node (lf 14429642899) (lf 105015642742935) (lf 15101305051) (lf 3195179)) (node (lf 55528894308389) (lf 4161142816) (lf 56631426072614) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034107016) (lf 14027432077) (lf 811059)) (node (lf 5570207763) (lf 97318390276241) (lf 990910679573102740) (lf 3195139)) (node (lf 972878684649324680) (lf 4094124083) (lf 53332690001999) (lf 3227973)) (node (lf 125906229436549) (lf 6778560517) (lf 136904835915945) (lf 12080021539))) (node (node (node (lf 9740061023700435124228) (lf 123159530176596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1417261) (lf 16040730831) (lf 136904768684216)) (node (lf 10182981059645083369476) (lf 12282388627) (lf 14564384981) (lf 3227925)) (node (lf 14832328845) (lf 8389107771) (lf 1153045214430691536) (lf 3244381)) (node (lf 88859811120685952352403462) (lf 5839052807) (lf 68726792429645) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 136350717116456) (lf 1597575) (lf 1597575)) (lf 26391030841380) (lf 5369266184) (lf 16040911055)) (node (node (lf 918828891648401540) (lf 126459138850916) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 15101206673) (lf 68727664771132)) (node (lf 1252030384766599174) (lf 1499191) (lf 1810525) (lf 3195173)) (node (lf 303139) (lf 12819325111) (lf 130307766132901) (lf 3260783))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (lf 128104984289445) (lf 1053962173398220994) (lf 17248886993)) (node (lf 114908697059469) (lf 16040452239) (lf 51132995624981) (lf 16779165886)) (node (lf 14429905047) (lf 855785096552431766) (lf 123709890928845) (lf 3326251)) (node (lf 88253503491431971867082756) (lf 581699) (lf 128108608413863) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 15302418532) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 15906611405) (lf 2056403)) (node (lf 10134659219) (lf 797232803100295312) (lf 52232641372183) (lf 3260675)) (node (lf 155035032051730) (lf 8254906427) (lf 1843297) (lf 3227975)) (node (lf 8412526040113556504708) (lf 125908377247941) (lf 16712016041) (lf 548899))) (node (node (node (lf 9731907717) (lf 15772319828) (lf 9731907717) (lf 9731907717)) (lf 4094009381) (lf 16040714383) (lf 8389615675)) (node (lf 12147925139) (lf 33538661834773) (lf 15101272277) (lf 3162391)) (node (lf 103364428988556) (lf 8389107757) (lf 140752589619408) (lf 3244383)) (node (lf 100616656707719) (lf 98531217821735768159698950) (lf 16980484325) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1382341c5eb0d05 0x155c27048bb87ea 0x153c35848bd87f6 0x7441c5831c917f) (w 0xbbc19d48c18222 0x4440e5831c9187 0x231e25284e2918b 0x2326146828f02fd)) (q (w 0x232e34d86510985 0x106a466c45d013d 0x195c19648cf87ea 0xfd427348d18b6e) (w 0x235615f80b491a7 0x1ada46bc6650b89 0x1141f548d98cbe 0x1aac26784d10bfe))) (q (q (w 0xcaa46dc4b10d0e 0x196427148dd8ca6 0x238632f84d091bf 0x1aaa471c2e30655) (w 0x129426248e58d0a 0x23a609684ec91cf 0x90618d8241062d 0x23ae0b280ff02fd)) (q (w 0x23b609181290049 0x2392397c7a10e5d 0x23be41b88390d82 0x23c644185ff10f1) (w 0x1342479c5850b65 0x129427048f5821e 0x23e631282c091ef 0x1d8a47dc5ff11c9)))) (q (q (q (w 0x13fc40a48fd8f56 0x1a1435748ff9022 0xd341a7881e9203 0x1a141c686ae9207) (w 0x9d2483c6c5120b 0x1b0433849098752 0x24361d3833e9217 0xcea487c6550b35)) (q (w 0xd4441b4911874e 0x1ab2481c9031012 0x80c03549138d0a 0x245e3628900922b) (w 0x47a386c7ab0e19 0x1c0409049198e02 0x247608381509237 0xa8e15382a30651))) (q (q (w 0x1aca153c2e30611 0x1b8c383491f8bfe 0x1c1e33086ac8dc7 0x1da2490c1e10651) (w 0x98c215873d0f0a 0x17bc31282749247 0x249e0ff833c924b 0x40c494c2f3062d)) (q (w 0x24b60e2831c9257 0x147c497c3730d5d 0x98c373873e9263 0x24ce25784d08e7f) (w 0xcea49ac1ff067d 0x195c2cd493785ee 0x24ee1c786ae9273 0x24f608381091051))))) (q (q (q (q (w 0xc5a49fc54f09a1 0xd24411494185de 0xd1440549439012 0x1dfa4a1c943069a) (w 0x1c22381c7030f4e 0xa1413a47098dce 0x200c4378024928b 0x206c1a4884890df)) (q (w 0xd241a8884c928f 0x252e30286b29293 0x1294263494d8aa2 0x153c342893a929f) (w 0x254e1c7831692a3 0x19ca4aac39f04e9 0x6a412949578d82 0x17d43594959834e))) (q (q (w 0x2576333833c92b7 0x1aba4afc6870a39 0x196426349618a3e 0x1cf639e826292c7) (w 0x14724b2c5491275 0x23b24b3c4b902da 0x25a609687ed10ae 0x23b642987e911d9)) (q (w 0x6a40d5833d0fb9 0x254e177895292d7 0x134a4b6c2e3060d 0x197c35f496f87ca) (w 0xd2c1a7882292e3 0x25d60db830492e7 0x1cd24bbc10502b5 0x3cc13186f30f52)))) (q (q (q (w 0x25ee347866892f3 0x25f621588fd0f35 0x10624bfc1af043d 0x1a1435b4981879a) (w 0x26163d386da9307 0x9d24c3c0110e72 0x147c26a4989871a 0x26261c389889317)) (q (w 0x10ac00889850ec9 0x26360198220930b 0x4436b86d91231 0x263e33086be8db3) (w 0x16624c8c2e30609 0xbbc18c49938c9e 0x5a429e851c932b 0x26661b98316932f))) (q (q (w 0xca24cdc6570651 0xe4413a499d85c6 0x26860c3899f8712 0x1b924d1c1b70b35) (w 0xbcc07446e58dce 0x130c32a85968dcf 0xe741468274934b 0xbbc4618319062e)) (q (w 0x269e17a8668873b 0x26a626183cd0b49 0x87a494c0ff1251 0xbd413a49ab836e) (w 0x1314069815e935b 0x57e32a84c681a7 0xc1a4d7c1af0611 0x182421f49b186fa)))))) (q (q (q (q (q (w 0xf1c325864508ea 0x192c14586429367 0x26de3218613136b 0xee24dcc68d04e9) (w 0xf4c26449bb86fa 0x26fe1e984c2937b 0x1b6e36e86db0021 0x25ea36ec1670325)) (q (w 0xf4c417497b896a 0x270e39f87a49383 0x1a6a4e2c3d31089 0xbbc18a49c78896) (w 0x261e4c382629393 0x27224e5c5f50d35 0x123c2b749c983a6 0x1ce639c8262939b))) (q (q (w 0x10aa4e7c64f0b2d 0xe1413a47658eca 0x194434f49d18716 0x10624eac4c313a7) (w 0x198418d49d787a6 0x276e1c789d99276 0x1a2c4eec1690a39 0x2786146831693bf)) (q (w 0xc6a4f1c08d030d 0x59c1b849e585c2 0x27a630685a693cf 0x424f5c5270985) (w 0x1afa369c6d50da6 0x17cc4dc46d5874e 0x27b6294856a9373 0x130a4f7c68b0d7d)))) (q (q (q (w 0x1a1435c49f1879a 0x27d61e3840a93e7 0xcb24fbc2e30659 0xf942d449f98cb2) (w 0x27f632c84e493f7 0x8824ffc37d0d39 0x5940c14a01836e 0x281603489f49407)) (q (w 0x1a7a503c0930191 0x282e1838a098ca6 0x102a385c7a90e15 0x322205c3c709b2) (w 0x158420c4a0d85b6 0x284608c8196941f 0x404509c16501d1 0x285e1d086be942b))) (q (q (w 0x31a50cc12b02a1 0x1b1c3394a1b80fe 0x287e1a585bf143b 0x260a510c0850195) (w 0xad40cb4a238d82 0x52410582b7144b 0x1b1c339867106a2 0x287c2df80690352)) (q (w 0x289e25784ec943f 0xdb61b7836d0cd1 0x13921b7c2cd0771 0x1b40a84a298232) (w 0x1df2516c1191457 0x23f62ae842b11fa 0xe4a50dc08d1435 0x6041438a2f86ca))))) (q (q (q (q (w 0x1a363468a169463 0x2d250bca29032d 0x5940c84a33856e 0xe9c4c78910946b) (w 0x6642b7498f8256 0x28e62fa86a2946f 0x288251dc67b0d3d 0xd443394a2185ba)) (q (w 0x28fe1a58672947b 0x19c2520c5010ce1 0x116c2d34a4389fa 0xf3426b4a458b52) (w 0x292623a8578948f 0x292e18486570b31 0x293632584550c89 0x293e27286550b65))) (q (q (w 0x32a528c0b30329 0x24c0c34a538152 0x295e315827494ab 0x131a52cc4b509d5) (w 0x16aa52dc3d3121e 0x16142da4a5d879a 0xbc40ee831494bf 0x1a419e426784ce)) (q (w 0xa3c0c34a6180ce 0x299632a85b694c7 0x16e2533c5890b89 0xec18c4a6983d6) (w 0x16e2535c10b02b6 0x17d43564a6d8c2a 0x29c64e084c694df 0x124c2bf4a73894a)))) (q (q (q (w 0x29de099896a94eb 0x172a53cc5370af5 0xe40aa4a7b87de 0x41c18e4a7d82b2) (w 0x2a0653284e494ff 0xc72541c3ef0b6d 0x82a01cc0390076 0x2a1615a833700ca)) (q (w 0x2222543c5ff0d59 0x1392544c87b094a 0xabc4a24a8b87ea 0x2a360578196928b) (w 0xc52547c10f09a5 0x199418c4a918cca 0x2a562578a8e9527 0x16aa372c6e50021))) (q (q (w 0x1d420f4a978516 0x2a6e1fa85b89533 0x255254ec0a9032d 0x75c18c4955874a) (w 0x2a8615c8338953f 0x2a8e34283a50d72 0xbbc46182b50679 0x27864f08318954b)) (q (w 0x65a553c3670cd1 0xe8e1d1833f056e 0x332554c9551185 0xfc0c34aab893e) (w 0x2abe2c285b6955b 0x2a941ce4ab187ea 0xbbc5518988873b 0x29de18f8a769567))))))) (q (q (q (q (q (q (w 0x170a55ac54109a1 0xf42694ab78b12 0x2aee09581549573 0x1af435d86251371) (w 0x2afe1ca86ba957b 0x2b06177812b1221 0x187434689091579 0x2b1632e85aa9587)) (q (w 0xe8435d4ac78d56 0x229a564c9b904ea 0xa3c0ee4acb87a6 0x11fc46a4acd807e) (w 0x233602088cc91ab 0x2a12519c0611465 0x69c5664a858352 0x8360d4820c959b))) (q (q (w 0x1032204c3c70811 0xf2c2c5440d878e 0xf9e1e283e68b17 0xfa225dc3c90975) (w 0xf141f543e9878a 0xfb61e283ec87d7 0x842105c1a90415 0x6a410742118352)) (q (w 0x103e1e3840e841f 0x772309c5ed0c25 0x69c0ec41dd834e 0x77e0d381de83b3) (w 0x2b020edc1a703b5 0x13dc54a4ac1868a 0x25160d38944952b 0x17ea2fec5e50bf9)))) (q (q (q (w 0x6840f945fb8bca 0x7de0d081f683e7 0xbb20fac1a103e9 0xef41ee42ed8346) (w 0xffe1df83fe87bb 0x186a0dfc19f037d 0x179c30b461b8bce 0x18662f386188c2f)) (q (w 0x7022c3c5e90b0d 0x67c0e141c1833e 0x26ce13489b28387 0x236a133c27104cd) (w 0x1b8400842718876 0x1b5e36b80108dc3 0x98a008c6df0021 0x1cdc13146df8e6a))) (q (q (w 0x98e39d82628e6b 0xbb239bc74305d9 0x1d1c176473b8e8a 0x1d0e3b0842a85db) (w 0x10aa3a2c7630855 0x1da421547478ece 0x10ae3b5842a8ec3 0x161a3b1c78b0b0d)) (q (w 0x1e342c347678f1e 0x161e3c485868ed3 0x1a0a3b5c7ad0d05 0x1ebc34147898f62) (w 0x1bfe3d486fe8d07 0x1b7a394c7a90e51 0x1ea43a146df8f52 0x161e3d485868e87))))) (q (q (q (q (w 0x1c7a37ac7ab0de9 0x1eac3ba471f8f56 0x1e2e3d587928eeb 0x1cd236bc7ab0dad) (w 0x1eac3a247358f56 0x1bde3d386f68e8b 0x1cb2390c7a70e41 0x1e9c3ab472d8f4e)) (q (w 0x1d7e3d3875e8eaf 0x1d8a39bc7a70e6d 0x1e8439147638f4e 0x1e363d0879e8e47) (w 0x98a008c7a10021 0x1e843a342638f42 0x1bae3c286ea8e8f 0x1bea376c7850dd9))) (q (q (w 0x1e1438746fb8f0a 0x1c663c287188e1f 0x1dc23acc7850eb1 0x1e143c147718f0a) (w 0x1b863c286e08f07 0x1c9a3b0c7850ec1 0x1d4c38847278ea6 0x1cce3a987328e23)) (q (w 0x1d2a37ec7530df9 0x1d4c377474b8ea6 0x1c6e3a9871a8ddf 0x923a9c86b0049) (w 0xf240124435886a 0xf161e280248793 0x923c2c7e10049 0xeec012478f90d2)))) (q (q (q (w 0xf1e1e380248777 0x921e5c3cb0049 0x10ec012442f885e 0x1e4e40780248877) (w 0x923cfc85f0049 0x21cc01247a190a6 0x1ea642b80248f4f 0x923d5c83d0049)) (q (w 0x216c01247ad90c6 0x1ec641380248f5f 0x10fa012c7bf0049 0x1f9421f40238046) (w 0x6600c843e8f7f 0x1efa00fc01f087d 0x20043a9443f9002 0x162e0d6858a8ea7))) (q (q (w 0x1e3a3c2c19d0f09 0x1f8c1dd478f8ffe 0xf2e0d683ca8777 0x1da23b3c1a50ecd) (w 0x6942c34769834a 0x1d8e0d287628b0f 0x1e7a3c9c7d50f25 0x1fa43d0479f8fea)) (q (w 0x1e9e40387a68f43 0x1eaa3d4c7ed0f51 0x1fe43d647ab8fba 0x1ebe3f887ae8f5b) (w 0x923d8c7d90f61 0x10c413840258f6a 0x1ed632b830884e3 0x16aa3dfc1b71495)))))) (q (q (q (q (q (w 0x198c3f0c6a30bea 0x1f9626b84d30a3e 0xc12407c1b70b39 0x20f60db88279272) (w 0x214e17382e5130d 0x6400f802310dd 0x4941e248579166 0x494437485b825e)) (q (w 0x8042e3485f825e 0x180424c864290c7 0x21ae14a86ae90d3 0x734439c2f30631) (w 0x236e4aa833a9167 0x24e607e810d0f25 0xc62525c3f51061 0x124c2bb4acf8396))) (q (q (w 0x2b4e25983c495a3 0x251256ac4d711ea 0x9541298339073e 0x80430e85d511ae) (w 0x2b5e1e68596928b 0x4bc56cc1250f61 0x2b7610085c495b7 0x31256fc3cd09a9)) (q (w 0xc52570c2af0576 0x99e13382f10086 0xc74566cacd030d 0x2b96327869a95c7) (w 0x129c4c24ae78b32 0x6bc2cd49858952 0x130c0758655063a 0x258c1834ae98992)))) (q (q (q (w 0x79c0f6898695d7 0x2bbe34286ba95db 0xc5a578c1e1043d 0x16d2133c2f104ce) (w 0x3640b04af383d6 0x2bd60f58a5e81b3 0x1ada57bc2f113cd 0x67c10f4af98c2a)) (q (w 0x12d44cb4afb8342 0x4dc07449978d0e 0x3fc0b282f3096e 0x2bfe290842a95fb) (w 0x131a580c2eb0655 0x14842614b0381d6 0x256e28f895a960b 0x1aba583c6590655))) (q (q (w 0x98c3a44b098d12 0x2940cb47498706 0x2c360f585b69617 0x332587c11709a1) (w 0x7a41964b11811a 0x1ac428f84c49627 0x2c5e04980c4962b 0x3ac4c54b19814a)) (q (w 0x17ac34e88b49637 0x1041f54b1d8bca 0x4540c384d508ba 0x2c862f5869a963f) (w 0x1a7a591c2e90cb5 0x4f44374b258cfe 0xef42614b27826e 0x1e442fe4b298782))))) (q (q (q (q (w 0x9f4595c5e50e86 0x2cbe0d78220965b 0x1db2598c0310b39 0x9f42fe476d8e86) (w 0x2cd636189829667 0xe9c5774b378c3a 0x27960d789e49673 0x2bba59dc5e90b31)) (q (w 0x1cdc39c4b3d8d86 0x195c2db473786b6 0x50409c87a6967f 0xa7414d832e9683) (w 0x2c862f28b209687 0x2d160d0819f0441 0x26925a3c27b0d45 0x2c925a4c5f707b2))) (q (q (w 0x273c34d4b4b86ee 0x16da5a6c5f70886 0xa6c52f4b4f80aa 0x16142cc4b51853e) (w 0x13241ec898496a7 0x16ca5aacb29098a 0x2d3a5abc46d08e2 0xe541944b4f80a6)) (q (w 0x2d6e30e864a96b3 0x2cc25aec5850b2d 0x11342ce4b318372 0x1cfc3cc4b5f8892) (w 0x165a5b0c5e51666 0x187435e4b63889a 0x2d9e2c28b4e96cb 0x2cea5b4c5f50d55)))) (q (q (q (w 0x164432d4b3b8bca 0x273c34e4b6b8d26 0x2db6242841c939f 0x16725b7c0470789) (w 0x12fc32d4b718d32 0x2dd6017822096e7 0x64011801f0f3d 0x2d1e13e8b4696ef)) (q (w 0xd025bcc61d0d7d 0x45426a4b7b8412 0x2dba5bfc4af16fb 0x19ec35f4b6f834e) (w 0x17942f485969703 0x2e1631189829707 0x244a5c3c61d0b95 0xe361c68b898c0e))) (q (q (w 0x3225c5c4590091 0x12025c6c0ab092e 0x2ac24b861f0802 0x2e463618900971f) (w 0x232e22184471195 0x2e4e3b087970bf5 0xcde35f833709e5 0x1a7a5cac5f50c99)) (q (w 0x2b5c26a4b978cfa 0x2e6630e85c495af 0x2e6e16282c90e79 0x1ea25cec6c30719) (w 0x22340118019003e 0x2e861cd83b4973f 0xeda5d1c74f0735 0x197435f4ba58732)))))))) (q (q (q (q (q (q (q (w 0xe344aa86ba974f 0x130a5d4c6850d86 0xf5c20d4bab894e 0x2ebe2c2859a975b) (w 0x161457a846f0b6d 0x2b40654bb183d6 0x134c22c83ea815b 0x540818bb389a2)) (q (w 0x2ac24b80c6976b 0x2ee634486ac976f 0x2bbc4c182bd1591 0x181c356438d871a) (w 0x88a5ddc2751312 0x641f54bbd83ca 0x13442698459177f 0x1adc32e85c49783))) (q (q (w 0x174c363861d1787 0x1adc32e85c2978b 0x2f1430e8a1f178f 0x2af25e2c6c70ba6) (w 0x2a0c2794bc98752 0x2c162538b049507 0x2f2e25784f509a1 0x244a5e6c13f1221)) (q (w 0x147c4d24bcf8d82 0x1a145e786af0bea 0x2f4623d86be934b 0x15b2246c48d0add) (w 0x17cc35b4bd3891e 0x6ac0d3831497ab 0x2f562f78bd497af 0x13ca5ecc6610631)))) (q (q (q (w 0x213a5edc11907de 0xdcc4ea4bdd8a52 0xee25f0cae917bf 0xae41054be386fe) (w 0x162a5f2c5c70b86 0x15440c3458b8be2 0x2fa628f893a97cf 0xf22537c37314dd)) (q (w 0x188c4db4beb896e 0x2fb604a8186936f 0x23925f7c52311f9 0x3225f8c6050a96) (w 0x1ae25f9c2d50152 0xc5a5fac6250752 0x3125fbc11513a2 0x1b1c3384bf9814a))) (q (q (w 0x1064236856c97f7 0x270c30d4bfd890a 0x2d441db49c383de 0xf442fb859696a3) (w 0x3006594885097ff 0x1a3416c82d304e9 0x116c1f54c038c8e 0xefc1de8418980b)) (q (w 0x30262c28b56980f 0x300a605cb570ad9 0x2ff447e4c038c3a 0x303e3ac8796981b) (w 0x30461cc81ef0651 0x16ca609c1f10659 0x302c60ac46b08ce 0x300e2ea8c029817))))) (q (q (q (q (w 0x186a60bc3ef0831 0xb2c1dc4c198f36 0x307614081be9837 0x287e2e18a1f0b89) (w 0x16f460fc47b0819 0x308e27e86749843 0x19d2612c107062d 0x4a43c94c278d92)) (q (w 0x12ec3344c298246 0x30b62a084d69857 0x2f82617c5ff0d55 0x17dc3504be187a6) (w 0x30c61e9841a8d43 0x16b2619c4fb11d1 0x140c6134c358c02 0x30de2fa8596984f))) (q (q (w 0x56a61cc13309d9 0x25742774c3b80fe 0x1b1c33c4c3d8266 0x310625b84ec987f) (w 0x4a4621c07f0f25 0x16c0ad4c458246 0x2a4c2d44c4782aa 0x312e46a86be9893)) (q (w 0x313618c89e103b9 0x1352627c0930199 0x19846254c518962 0x314e53288ba9897) (w 0x315630181d30b4d 0x169a62bc5d30ce5 0x1bf42154c598b12 0x19ca62ec48518b7)))) (q (q (q (w 0x31863638c5f8bb2 0x542631c4a51175 0x1692632c10500fe 0x312633c5cf0b12) (w 0x31a610580a9055a 0x2ac2550c2bd1541 0x1b3462f4c6b83c2 0x31b6032820e98bf)) (q (w 0x26e2637c2811655 0x255435e86bb1542 0x31c61e9859a9543 0xab41074c738b0a) (w 0x27261c589c898eb 0x15aa63bc2870189 0x31ee2918c798aaa 0x31f61bf8b470771))) (q (q (w 0x143e284850f0989 0x31fe0d081a30651 0x2ca24bbc08312ed 0xbcc5b74c818a52) (w 0x1354641c31d062e 0xef41df841a990b 0x38607083ba990f 0xf0c1e082e30cb5)) (q (w 0x322e31286bc9913 0x323635e82bf032d 0x23d2070c10d01c1 0x1b0c3554c8f89fe) (w 0x17fc2cb885c9923 0x324e1e183bd0bea 0xef42cb4c959922 0x127c2be4c978786)))))) (q (q (q (q (q (w 0x16ec5bc88609933 0xf0c21283bf0c36 0x327639f87a51937 0xe5443287df18fa) (w 0x118a64fc3970732 0x642a683e1093a 0x1a8c04680ab0bea 0x327c0cc83ad0f7a)) (q (w 0x327e1ca819710ce 0xb2c13a80a90f79 0x327443387e304ee 0x327c2b186970772) (w 0x59c0b281970776 0xc8c193865b0cf6 0xefc27284e10232 0xf0c43287df0782))) (q (q (w 0x32761cb8399072a 0x1f8c04680a91341 0x1b0c35e49a190ce 0x285c4d088d4993f) (w 0x5942a783bb193e 0x3841ca83c1077e 0x3864288c9d10e2 0x196c3b5878d1935)) (q (w 0x1a142728323064e 0xe5c0708c8110e2 0xf041df83950732 0x65a070c4290786) (w 0x9d400c83a90166 0xeec0c380970132 0xed40b3816506e6 0x139428f85630232)))) (q (q (q (w 0x253c0758c0111ee 0x219c3f183bf10a2 0x1dae07083bd0782 0x285e2a786851929) (w 0x32561a681cd0639 0x1daa64dc61d0d6d 0x327641d8169142e 0x158c5a3829b12f1)) (q (w 0xed41d983070cfe 0xb8c1be899d0cb6 0x1443287df0782 0x301a4bcc3c3001e) (w 0x127400c4c9f8aca 0x23406280cd0156 0x219c16687bd00fe 0xd344624ca18586))) (q (q (w 0x5941dd8ca1101a 0x327c1db83b506e6 0x21c42708979104a 0x3843b584bd193a) (w 0x20ec0b483c1077e 0x300428f8b9081c3 0x21c41da8373142e 0x285e1ac8b228ed7)) (q (w 0x327625784f711d1 0x21543b58c8110a2 0x327e16a80c48ed7 0x147c0c389a1133e) (w 0x214464088711802 0x23403f815309ee 0x1ef40b283bb020a 0x4b443387e30332))))) (q (q (q (q (w 0x328659e88709343 0xe5464e88511902 0x215442c89a10ed6 0x1392070c85901c2) (w 0x106a3b5c3c1077e 0xef41df89a180da 0x329624184189947 0xef41df86cb0afa)) (q (w 0x3002654c0e1194f 0x1712655c51f09fe 0x188c35e4cad844e 0x32c6365857e995f) (w 0x2142659c51f1651 0x3846548cb30a86 0x32a623c819681c3 0xef44d14cb38afe))) (q (q (w 0xa440ec4cb58786 0x32e631485ca996f 0x32ee1e183bf1619 0x196a65ecaaf10c1) (w 0xf0c1e08cbf8cf6 0x330e3428bf49983 0xc5a660ccc10d55 0x2140a84cc5869e)) (q (w 0x33263608aee998f 0x332e268845909a5 0x333603f89cd0f79 0x1fc66681990f79) (w 0x333e6408858999b 0x16ca668c37d0769 0xb341db4cd38c2a 0x335e29f84d699ab)))) (q (q (q (w 0x13b266cc6c90ce1 0x13c266dc4eb00ce 0x203266ec13d0806 0x13d466d4cdf9976) (w 0x25341f44ce1895e 0x33961f485a899c7 0x65a673c06509dd 0x3ac3f24ce98252)) (q (w 0x1f961828307035e 0x32c14483691211 0x1ef405280c7032e 0x106c241848f00da) (w 0x219c3f183bf180e 0xa263b58119077a 0x1b0c438490981c2 0x42449f4ceb9902))) (q (q (w 0x54a676c4af09ee 0x2c0e1de83c11606 0x215464e8ceb10a1 0xb8c66049099212) (w 0x324c359838f104a 0x32044388b290a3e 0x242441d8c9d10a2 0x242414488549213)) (q (w 0x120c2b4428981c2 0x324e32f8cda9213 0x4c4660c76b10a9 0x4244284ceb8232) (w 0x2c0e0a98b0319df 0x15f2651cceb1946 0x329a675c4830d96 0x21646518ca79956))))))) (q (q (q (q (q (q (w 0xc62070c0e10512 0x3ac4a74289839a 0x33c603a8c869957 0x2182679c6cb0b01) (w 0x12dc0744cdf99be 0x33d609380fb05e6 0x337a67bc4b309a1 0x2ee266fc5cd0bb6)) (q (w 0xabc3244bb98bfe 0x33ee2c485a899f3 0x330608c812d1981 0x2c0a67ec06d02a5) (w 0xefc20d806d1982 0x329e6538b03877a 0x19d2660c4770d79 0x12d466d4cff869e))) (q (q (w 0x340e07e83ba9a03 0x1382682c37d0d45 0xc12683c3c1077e 0xe540c94d0986fa) (w 0x340e0868d029a17 0x2f2a686c1190655 0x2540664bcb8212 0x2a1a688c49d1a1f)) (q (w 0x1912689c685071e 0x330a68ac64d08ee 0x1b0c1c64cc38d86 0x345e075896c871b) (w 0x191268cc1af0b59 0x84c2f046278c4e 0x4c409383ba9a37 0x16cc0dd89c29a3b)))) (q (q (q (w 0x196c2cd867f155e 0x1f7c1e08425077e 0xb8c1e183bd10ca 0xe544bc49c39076) (w 0x329c42c86bf12f3 0x270c430861d0cf6 0x21524e1c83b1912 0x347e2708c89993a)) (q (w 0x12f41e083bf1386 0x347a4e1c54f10e2 0x25ba68fc3c1077e 0x12bc2768d1d021a) (w 0x25e442c496f89ee 0x4640c9883b194e 0x25bc42a876b12f3 0x21c425e80e11a3e))) (q (q (w 0x25be4e1885d0a9e 0x13dc1f28ca30775 0x270e54a80e119ea 0xfaa651c12d02a5) (w 0x332c4e18ca3007a 0x13dc67ac4af152a 0xf041df84e110aa 0x43c67a4d1d821e)) (q (w 0xeec25986e699eb 0x6440a98059199a 0x33d442a876b0232 0x43c653885901c2) (w 0xd34678880c99eb 0x16405281510f7a 0x203467887bc9a3f 0x544024834d011e))))) (q (q (q (q (w 0x347c1dd8ccd03a2 0xea41d082750dce 0x1dac08c81930322 0x13dc26584cd10aa) (w 0x25bc412810f19ea 0x216407088670fc6 0xeea047c51f194e 0x2142265c07d0106)) (q (w 0xf0428f808f0986 0x22cc265408f877a 0x132e1a681cd04ae 0x2a468f820b0b89) (w 0x1dac08c81910c3a 0x21844e1858910aa 0x43c070880d1976 0x106424787bd19be))) (q (q (w 0x21641df83bd1076 0xb74265496f994e 0x106424787bd12de 0xef41df810f19be) (w 0x132e65388591076 0x333a3dec5290985 0x15941da496f994e 0x19fc36f8c070732)) (q (w 0xc7438e83730d3e 0x1f7c109834d037e 0x43c17d800510ca 0x165c2fc859b035e) (w 0x132c42e83bd0786 0x329c42c883b1a3a 0xeda41dc96f10a2 0x1dac10d81191a16)))) (q (q (q (w 0x301c42a8c870aca 0x20ec4068cf509ee 0x21642cd80e11a3a 0x21741de83c3194e) (w 0x20ee4b788510996 0x321c2b3821b0771 0x20346538859180e 0x1a641708319069a)) (q (w 0x165c0d7883b16d6 0xf0c1de83c10b36 0x2144265885d021e 0x33ba265c87112de) (w 0x329c42c88711902 0x4643b58c889077 0x2144643806d02a6 0x21c465388591902))) (q (q (w 0x25e4270483b9076 0x20ec27b88550ed6 0x214407083c1077e 0x21c426588251902) (w 0x325a070cca710b2 0x1b0c47244cb8bea 0x132c047c0e1011e 0x43c27b89328997)) (q (w 0x132e265885c9077 0x38426585ff011d 0x38625a84ec811f 0xcf2265c34b0ced) (w 0x32dc2d2493385ee 0x5624b7c6630b52 0x21524bccc8700da 0xefc08c813309ca)))))) (q (q (q (q (q (w 0xe9c1a049c38782 0x325e1ca83b29913 0x47a653c10902a5 0x2c21285590e06) (w 0x23c18f8429001e 0xf041df84e509c2 0x10a642c84fb10aa 0x3ac0a847039606)) (q (w 0x247a65bc4c71607 0x1bac3984cbb8d9e 0x86405d81f300ee 0x23c18f800b000a) (w 0x1a142ff8c90800b 0x333664088711923 0x12f4600851f0852 0x3006152861a8853))) (q (q (w 0x1c143c685b70b66 0x10941df84e5023e 0xf0c007800b0782 0x13dc42a808f063e) (w 0x19d2212c42910a2 0x80465e44298d82 0x18744c7478d83c2 0x19d24c7c861011e)) (q (w 0x147c5b44cbd8a02 0x32d44064b698b2e 0x333e1a28349104a 0x4cc513c4f7144d) (w 0x33be166822499bf 0x20f265bc06d196d 0x33d64068cf186fa 0x34762a086c511c9)))) (q (q (q (w 0xc6268fc2010679 0x17c61e4d21821e 0x325c19f4c3d80ba 0xd2467a8824992f) (w 0x33d604783bd068a 0x7841528005192d 0x321c2d985b7180e 0xf0c1df85d510c2)) (q (w 0xefc3c64005811e 0xb0c1d9478d811e 0x1e3419f824f072a 0xf0c1de859b035e) (w 0x32d44068005011e 0x43c1ce400599ea 0x219c3f18005104a 0x2502002ccf5011e))) (q (q (w 0x23c1be8825127a 0x33d40028373097a 0x2174212898e800b 0x2dea002c979000a) (w 0x16dc1d98861072a 0xc1c10b821b05c2 0xefc0758d030616 0xd14412837d0786)) (q (w 0x141a4880d190e 0x321c0368153011e 0x2d2c5cd83b8884b 0x47c2b085650dc6) (w 0x216442a876b09c2 0x301c21284ff09ee 0xd24412880d06fa 0xf041df8005068a))))) (q (q (q (q (w 0x3c00588650fbe 0xe9c650808f063e 0x1604789c3011e 0x321a005c5d312ad) (w 0x21441de83c1196e 0x3e04789c3000a 0xefe0e680fb0631 0x3a212c61513e5)) (q (w 0x7da007c08f199e 0x147c666476b8e5a 0x1442887030986 0x3c42e83bd0782) (w 0x3e14781d8800b 0x1cc2381c16d01d1 0x26da3b8c4910ee2 0x1e36365842d0926))) (q (q (w 0x1e82430c8df0659 0x21fc00f80190046 0x25061d08af690cb 0xb5413a89b913a2) (w 0x101c5f5497985b6 0x24524c7c4f109da 0x1e8248ac407014a 0x261a4dbc0f9020a)) (q (w 0x3044196839701a2 0xbc418a49c38652 0xb4c3224af7839a 0x2dee359899f0c42) (w 0x10aa5f5c4a509c9 0x1722603c44d0a12 0x11c0ec45c98c3a 0x169c2d2828d190f)))) (q (q (q (w 0x17fc48f86ab0cba 0xa940f94c978d9a 0x218a650c5b30b6e 0x3bc37248638b12) (w 0x14a44ea4cb781da 0x14d425a895e999b 0x333e4aa89f292bf 0x9d246fc8df0655)) (q (w 0x1aac14a8cf586c6 0x1b946034d038d5e 0x1a7c183869d005e 0xdc1264d23860a) (w 0x214c1834037807e 0x3496094815290a7 0x552693c3810d3d 0x10442b44d298a0a))) (q (q (w 0x14a44ea84e11a57 0xcc36c4d2d894a 0xc1c18582e305ce 0x13ec27846d98982) (w 0x183c2d54d2f8266 0x218e2e888629a63 0x1c8408e8b130381 0x34ce39e87390dc2)) (q (w 0x1a8a69ac5110f11 0xe041828d378502 0x99413683929a73 0xcb402b84e484db) (w 0xfd42db4d3b823a 0x67c0d18d089a7b 0x35063b086829a7f 0x1ff63fe819d0739))))))))) (q (q (q (q (q (q (q (q (w 0x1f6a69fcd3f0fad 0x68c0d0812b065a 0x12945454d438232 0x6940d08d3c9a8b) (w 0x351e2808a8e9a7b 0x2b3a277c13309dd 0x5044934acf822e 0x6940cf8c70924f)) (q (w 0x352e09f833c9a93 0x1ff61a1812b0ff9 0x1ff407d810b0f09 0xbbc095833d03fe) (w 0x81453347fd8686 0x884036891c94cf 0x1ff43e9819f0342 0x34f43fb47fd868a))) (q (q (w 0x1ff609587fc9a9b 0x2d126a7c6670631 0x127c2bf4d5180da 0x31fc33d8abe9aa7) (w 0x12940d281a30cb6 0x35561ca8aee957f 0x35346abc61d13e5 0x356e6aa8c7e9ab3)) (q (w 0x24526aec7fd0fb6 0x1b0c6ae491580f6 0x357e1a78c229abb 0x28726b0c6150d79) (w 0x116c1f44d638bbe 0x359e32f84f29acb 0x174c6a64d698d7e 0x35ae29488e69a9b)))) (q (q (q (w 0x2014075810f0fce 0x5943734d6d9aba 0x1e143f38d6f8966 0x15bc041807d0a52) (w 0x1ecc0cc848f02a2 0xcb408c834d198e 0x1ff43ed8d5d100a 0x1afa3d9c1a30342)) (q (w 0x6940d184dd197e 0x35c62fd869c997f 0x13842cd87970ca2 0x105420b85230ec2) (w 0x15b42b584850916 0xebc1d5861d197e 0x34f45a28afb0fee 0x67c6b687b30fa6))) (q (q (w 0x1fec3ef825b034a 0x31fc1ca81a3065a 0x1f6c0d08d5d100a 0xd34663425b8ffa) (w 0x1b2c5b287f6882b 0x1f6c63f83951a7a 0x96e12d87ef0ffa 0xe5430a83ef1ad1)) (q (w 0x31fc2da85b70232 0x68c0d087f7065a 0x1fac3fe87db034a 0x11a42ae47b384b6) (w 0x129c1d6856b0ade 0x2de433d865b0d3e 0x1c243f387870a52 0x31fc1ca8121193a))))) (q (q (q (q (w 0x68c0d087ef065a 0x20140d2800d0012 0x1ecc3fe87db1aba 0x882004c25b0fd6) (w 0x54c3e9800d80da 0x263c53e810b069a 0x67c0ce81a1025a 0x96c3f584fb0f66)) (q (w 0x25f430d40098012 0x96e23d89f4833b 0x1f40a8455d8b8a 0xbdc3c247b3825e) (w 0x1ecc0a8833d0106 0x1364207812b0402 0x2469f440f8f66 0x1f7e1f78a288f0b))) (q (q (w 0xce23f7c61d143d 0x24bc18247fb85ea 0x243eb819f0346 0x1e1440285490d8a) (w 0x6940d1865b0cf6 0x218c3f947fd894a 0x34f46a4840f0fee 0xcb408c8d28881f)) (q (w 0x68c0d0840f0fb6 0x872207c4bd09b2 0x4640a8806d0756 0x68c0d08c7f065a) (w 0x354450c421d833e 0x1f4c182821d0fb6 0x1f5c0cf81a3081e 0x14140a9421d8012)))) (q (q (q (w 0x3425e84d9081f 0x1ff40cf81a10256 0x2410e87d306a6 0x1b0c6ac400d8ffa) (w 0xd243ed8c7f072a 0x1e14402821d001a 0x68c184400d8ffa 0x87600487d7033e)) (q (w 0x1f6a006c00d01d6 0x35340068abf147e 0x3600686c7001a 0x1ff61b9854f0d5d) (w 0x291a497c65f09a9 0x1ff4182497d81d6 0x1e14402819f0d0a 0x243eb800d0fce))) (q (q (w 0xb44529400d8346 0x2014361800c9433 0x1114298400d8f0a 0x291e3638c569453) (w 0x256a3f7c5d30fdd 0x8843e9495b86e6 0x54c0aa806d0692 0x67c10e80eb0342)) (q (w 0x350c6aa8c7f0fb6 0x1f4e02383e8843b 0x1acc2d385a50aa2 0xdcc55fca870cba) (w 0x35243f985ff060a 0x68c10e84f70fce 0x1f5c00687eb033e 0x2a0c3fb4afb8012)))))) (q (q (q (q (q (w 0x1fcc54385cd0cbe 0x4cc1828d4906e6 0x68c0d08d5b0fb6 0x243eb81a5033e) (w 0x1fac27b87e715f6 0x1e14402821d001a 0x1e1436188048013 0xf0c3b440098012)) (q (w 0x67e1e18762801b 0x161a0d0c3c30ecd 0x1b0c6ab41a38786 0x8763658ad0834b) (w 0x24521e1c6c31a25 0x17946034587827a 0xefe1a683be8ec7 0x9c23b3c3490f65))) (q (q (w 0x14b45a442718a72 0x1e1621c878c8ed3 0x2dea3c6c10f15a9 0x1b044d247b38baa) (w 0xefe17983be8faf 0x325a3edc4b31769 0x11145a647e78bb2 0x1fce29688ca8fd7)) (q (w 0x130a3fbc1b7054d 0x1bc4c28cb715fe 0x106420d848b090a 0x10aa402c00901de) (w 0x268a465c5210a4e 0x256c40749158b0a 0x261a4adc83d137e 0xa741aa80d1169e)))) (q (q (q (w 0xcb410f8309060a 0x240f582e3133a 0x87c13d8304930f 0x261e0f582e3130e) (w 0xb8c4c380290611 0x179c4c3c31f011e 0x16140f5822115ea 0x26960d0865a9347)) (q (w 0x26fa541c1bd0611 0x1b144c14ad1894a 0x2bee3658c9895ab 0x24ea57fc1eb0659) (w 0x19d25a2c6870a7a 0x11643e94b49868e 0x232a5b2c5a7169b 0x244df84c7196e))) (q (q (w 0xd541ab832896f7 0x266e4cd85b486ab 0x16ca5dac29f053a 0x31fe2c28c0787ea) (w 0x138420c84a315bd 0x2dde4518b7695bf 0x354a64bc6850cd1 0x19542624c9989f6)) (q (w 0x344e02781f2997f 0x20e469ecac1109d 0x350e1a68c249a7f 0x35263a2877d0ab1) (w 0xcb26a6c4b509e5 0x130a6a8c11b05d6 0x3c24e3c52d138e 0x354e00486d30de6))))) (q (q (q (q (w 0x10726abc34d1a51 0x35661f888f708d2 0x70a6adc2790385 0x42c61d4d5d8e3a) (w 0x49c07d81549877 0x35ce31586be9adb 0x1eba6bac1250f5d 0x295a6bbc1290246)) (q (w 0x17f252bc5cb0bde 0x19542cd85970502 0x6401180249af3 0x354a012c7cd003e) (w 0x1ac26bdc11b023a 0x151c2be4d7d8a92 0xdfc34f4d7f8932 0x29461d48a509b03))) (q (q (w 0x60c15d829319e9 0xa4e0c981910302 0xcac19480530241 0x40c45987da8577) (w 0x19403484f09167 0x16c02f84f099eb 0x5409b898e9b07 0x1b1459c4d858042)) (q (w 0x362633184d49b0f 0x362e2b684450ad5 0x1b4a576c00915d9 0x2400846d38012) (w 0x1b5e00486d68023 0x1b924c2c0091309 0x2436d46e58012 0x1b8600486e08db7)))) (q (q (q (w 0x1cfa39ec0090e79 0x2439c473f8012 0x1b7e00486de8e73 0x98a39ac0090e69) (w 0x245aa42638012 0x248e004892296ab 0x2e6a39bc0090e6d 0x243a44b9b8012)) (q (w 0x2d860048b608e93 0x1b624e1c0091385 0x2442946d98012 0x348e0048d2290a7) (w 0x34ca65bc009196d 0x120c32640098012 0x12144914d338586 0x140427b888e9b1b))) (q (q (w 0x364607c886e9b1f 0x364e2eb85dd113d 0x21ba6cac4fd10e9 0x7d26cbc0f9020a) (w 0x213a6ccc6e10e62 0x1d1c3bc4d9b8692 0x367e370873c9b3b 0x2d3c370873103e5)) (q (w 0xfe42db4da181a2 0x369636d879c9b47 0x36563358d8f1b29 0x204a6d3c8d70679) (w 0x1f426d4c887036e 0xa143234dab891e 0x1b843924dad8522 0x1cb40f94daf8382))))))) (q (q (q (q (q (q (w 0x14346a04db18e72 0x1eba6a0c65b16aa 0x22640118019003e 0x36d6372842a9b67) (w 0xed41dc83971735 0x12141f884189b6f 0x36ee0db83089b73 0x19fc33e85f71245)) (q (w 0x1aaa6dec69f0d46 0xa540c34dbf8cc2 0xd145524dc1852e 0x4c46c18152954b) (w 0x263c20684f09b87 0xc1c0178dae9b8b 0x32dc0d04dc7860a 0x24626e4c3f507ee))) (q (q (w 0x98c5d149198dae 0x372e0dd83049747 0x1d926e6c0d11aa5 0x26b26e7c5570aaa) (w 0x26b619f88db03f2 0x37460858345153d 0x117e22f84550af1 0x36d26e9cbd50031)) (q (w 0x78453d4dd5879e 0x17b42f986ac9baf 0x16943e985a69bb3 0x1f4e2f885ed0866) (w 0x27d26edc1e10b95 0x16b44514ddd80be 0x37862e685c49bbf 0x2a3a6f1c1b70449)))) (q (q (q (w 0x311c18b8c830cce 0x8fc6564a8f821e 0x170a641c5f10bde 0x17c42f785c500d2) (w 0x82453085ca995b 0x56a6f2c5f10bde 0x1d4a6f3c15901be 0x26726f4c125025e)) (q (w 0x6bc52e4deb83d6 0x37b62a9818694bb 0x88a6f7c3391095 0x31b419d4df183d6) (w 0x4a43a94c6d8672 0x37d6086815a9be7 0x17c42f984af0cd1 0x22fc45b4df785de))) (q (q (w 0x169c64385a49bf3 0x17c42f68269190f 0x37f6256865a9bf7 0x24da6ffc10502a1) (w 0x138a49bc7531bd2 0x147c2b74de98236 0x3ec08587529c03 0x19c03181969c07)) (q (w 0x19403081969c0b 0x382635888b69c0f 0xf4c4514e0b8a3e 0x17cc25186689c1b) (w 0x10e42054e0f8be2 0x127c36586428817 0x9a416f85ed0bde 0xf4c6ef42df84de))))) (q (q (q (q (w 0xc626efc5ed079a 0x3ac41a82ef068a 0x261437284c701da 0x122c58284850856) (w 0x13dc43f8ddf0832 0x87c0378073035e 0xfbc43385e30446 0x384421c89f49c23)) (q (w 0xb7c44c881d0586 0x9bc656820b03c2 0xb7e2f785f10b8a 0x38462f785f30da9) (w 0x384e2f885ef0b85 0x20d40db8dfb1145 0x32b42054e15868a 0x41407c83c68817))) (q (q (w 0x88c036813302a6 0x784105840b111a 0x384c16f85c5195a 0xb0c2f888010bde) (w 0x22da16fc26f103a 0x2464272440b871e 0x385e06a8b6a9c27 0xb7c70cc64117a9)) (q (w 0x386e65689f485bf 0x38761ca82c3076d 0x387e2f785f30d7e 0x20d408c81070829) (w 0x784425899d065e 0x1afc2e28395074e 0x1f342f885ef0be6 0x175416f8e1f0332)))) (q (q (q (w 0x2b7270fc89905be 0x20d256ec5f10bde 0x380c18e4e2194fe 0x1afc1ca83b306e6) (w 0x80c16185ef0be6 0x171416f8227045e 0x22da101c5f10bde 0xecc1b9837d1afa)) (q (w 0xb0c2f685f31c07 0x17cc1ca86be9c47 0x388c41a4e258bde 0x80e7128e1f0406) (w 0x13ec0a88cab1119 0xf4c4eb84830af2 0x4642a488bf10fe 0xb8c1be832b116e))) (q (q (w 0x38841b985ed0be6 0x17bc64185cb07de 0x8cc1248e1f0be2 0xdcc2e888a3048e) (w 0xb0c16f82030766 0x257427642039c4a 0x80c09f884a8493 0x320c27d82489907)) (q (w 0x2b7412382011c3e 0x320e16f82031096 0xbbc1ca8e031069 0x27d40338de5067e) (w 0x2b742e582471906 0x387c101884b0402 0x17b421c85ef0be6 0x80e16f82c30be2)))))) (q (q (q (q (q (w 0x350a123c64f180d 0xdf46fc42df86e6 0x2b762f685f306e6 0xc1417082e31bdd) (w 0xe542d381af0476 0xb0c2f885ed0766 0x8ec56e87d28477 0x320e6ef887e8477)) (q (w 0x1062655c8671655 0x32ac6efc3f3182a 0x113410188ab0b0a 0xc0c26384c9094e) (w 0x22ac2c2859b0b2e 0x21fc1be837b0406 0xe644914cab95ba 0x21fc1e98caa9bcb))) (q (q (w 0x8ee11d88a315ba 0x8ec6f7ce250765 0xb0c6f7423b8586 0x37e608c8a8a9bdf) (w 0xd0c177833d1c1e 0x380e44682031156 0xd340a8830f04a5 0xb7c170832b0232)) (q (w 0x20d46f78e031096 0x1f43a9430f8476 0xc3a701c2450072 0xb7c1798e031c4a) (w 0x8ec41a8def06e6 0x9fc141859885bf 0x37be0968150861f 0x20d4701c34d020e)))) (q (q (q (w 0x29fa16fc2df0476 0x38941d98e0f86e6 0x20d416f8245047a 0x28f211dc2c30476) (w 0xdf41d9423d8d82 0xdd41bd873e848b 0x387e083831885bf 0x388617282e715d9)) (q (w 0x248a484c51f1211 0xf4c48a4e2386fe 0x2b74451887f1c4f 0x22ac17788351bf6) (w 0x246a714c81d0406 0x385419f4e2b8dae 0xc1441a4e15903a 0xd041a282e11c52))) (q (q (w 0xe9c0958e15067e 0xfd448d4e158476 0x195c17585b70dae 0x219c1ca832f0652) (w 0x246e42582031156 0x1afa629c3f518a5 0x88c03780731236 0x17cc70a884b03d6)) (q (w 0x22ac40e82c30bde 0x2a0211dc23b0406 0x314a48dc3fd023a 0x3e43a94e1583d6) (w 0x3e40918cc69c53 0x8ee70c823a9c5b 0x1a6a70cc7210e71 0xca2717c67d0a4a))))) (q (q (q (q (w 0xd14170884b03d6 0x20d4083831d0636 0xdcc6ec88b706fa 0x80c45582c30766) (w 0x17bc1ca86bc9c63 0x7ac59f83289c67 0x38d61b986ac967f 0x13c2611c34b1845)) (q (w 0x3b448c4e37825a 0x174118820e9c73 0x339e0348ce69c77 0x339c108840d066d) (w 0x10e413785ef0be6 0x13dc25782030476 0x1afc5ac884a866f 0x7842f785f31c22))) (q (q (w 0x89c2d34ce78476 0x195c6734e3d8466 0xfd411d81e10b6e 0x38f2673c2031156) (w 0x38f611d85f10bda 0xcde19b8ce71119 0x339e27d83f51119 0x6bc3658e331c61)) (q (w 0x8ec0f082c3043e 0x38c471e881c9c63 0x34bc1084e319146 0x339c1fa888d19ea) (w 0x9bc7188aaf07de 0x80c455823b03c2 0xfa42d54ce79132 0x83c10f8013035e)))) (q (q (q (w 0x10cc1378233103a 0x78416185f10bda 0x1f4c19b82030476 0x32ac45147d3866e) (w 0x66403b4cab8fa6 0x1b5c1dc841f0dd2 0x26142548cab0916 0xfe42cd8b7b037a)) (q (w 0x219c2f1821307a6 0x161419b887f0586 0x339c5578a5f08de 0x80c45587d31146) (w 0x26ac40e823b03c2 0x228c11d81e10586 0xcdc6414cab8fa6 0x8ce11d8233044e))) (q (q (w 0x26f428f85291c11 0x17b42f9831d01d6 0x1f4c451833710fe 0x8bc655883519ce) (w 0x102a3e9c23b044e 0x1f4c1b98233199a 0x20d4673833710fe 0xd1448e42339956)) (q (w 0x9bc101823b1c76 0x8cc107820d00ca 0x80c1378cab106a 0x6dc5a942038476) (w 0x8ee08783168467 0xc2a19bc6c717a9 0x1954603440b835e 0x129426147d39176)))))))) (q (q (q (q (q (q (q (w 0x32ae1e985969907 0x22ea673c67d1245 0x7ac5584e098cb2 0x38ce28f8ad09c63) (w 0x38ee0968a7d131d 0x103271ec1eb1535 0xf4c2634e3f80c6 0x390e29185689c83)) (q (w 0x165a722c52917c1 0xc1260ec59b183a 0xba41944e4785ca 0x2eae2928baa9c93) (w 0x1b7c3c84e4b87a6 0x393e3708b9a9c9b 0x39460d982c90449 0x28523b6c76d0921))) (q (q (w 0x285625982f7026a 0x394e0dc83db0b35 0x39560f683fd155d 0x122c20f84490add) (w 0xf445b1856e9caf 0x1b5c3a04e598916 0x1ce40f486da9cb7 0x397e0f588aa9cbb)) (q (w 0x398633e85090d35 0x398e33f83790d39 0xd821a1c3431185 0x149c2b7416182c2) (w 0x17c42f685aa9ccb 0x58e1ae81629ccf 0xd760fa87350e55 0x2faa734ca33032d)))) (q (q (q (w 0xac36d4e6b96ce 0x354410f8223023a 0x39be25289c69cdb 0x61a738c03d02b5) (w 0xf426b4e73813e 0x39de03c8d249ceb 0x2f5273cc3f5167d 0x29744514e7b8d96)) (q (w 0xfd455882210836 0x37742e588ab03d6 0x17c42f684390bde 0x226252ec06d09b2) (w 0x1b2c35b48999cf6 0x39ee0838d569bbb 0x354273ec3d31079 0x1d420e4e7f83d6))) (q (q (w 0x386e70d85c29d03 0x37626ffc0831bfd 0x3a0e41a86c3071e 0x32a742ce151155) (w 0x27d40318e878c7e 0x9a452b85c514ba 0x10e413988010bde 0x212c26c82030be2)) (q (w 0x18474340639c22 0x18c105805d195a 0x2074708820304de 0xb343e68e8500c7) (w 0x38444258e250766 0xd43704a5d903a 0x333407a82150432 0x1bec1948d3b0236))))) (q (q (q (q (w 0x194c46e844b089e 0x1a7c3518b9b1246 0x15542b18b4b13a6 0x22dc43385e30aae) (w 0xecc16282c91d06 0x2264708884b076a 0x172c1748920889f 0xfd41f888ab1246)) (q (w 0x14ac2918adf07de 0x192424185690a3e 0x113c6968a5d10fe 0x38941d982c9058a) (w 0x17c42f685e30bde 0x3844425820310ce 0x207474188b7020e 0x3632227c8351132))) (q (q (w 0x14a44df49218a46 0x3a140318bd494bb 0x384442581990f9a 0x302a656c81d1132) (w 0x18c27088ab0caa 0x248c3e6864908ce 0xb3416284830a46 0xedc2b6856b1b16)) (q (w 0x17b42f185ef195a 0xddc44c820310ce 0x32b640e8e2506fe 0x7ac19489e5043d) (w 0x1f3435b80631156 0x17bc2f981990762 0x22640838e111096 0x18e40e8e2506e6)))) (q (q (q (w 0x2796295848b0add 0x18c1db82c51246 0x389465685570aaa 0x178c227837706fe) (w 0x22dc44c883510ce 0x37ca031c81d1d06 0x10541c78e2d118a 0x248a227c34d020e)) (q (w 0x113c2504cad8aaa 0x10cc2f786c30c92 0x157c10185ed0872 0x1754108444f9132) (w 0x1d4c0e58257049a 0x21420a8e2d0252 0x9bc0cc87cd082b 0x34b61a688990406))) (q (q (w 0xd34101826f0829 0x10565e9889884df 0x248a246c52b0919 0xed414e82cb072e) (w 0x212c43385e30772 0xb1c5d24d8d9c22 0xddc1bf873f174b 0x1554246842b1b1a)) (q (w 0x9bc3e684150aae 0x113c45b81071a5a 0x226443385e300c6 0x18e41a8e111096) (w 0x1ce2137c11d0db5 0x8544ce4415872e 0xc14712844f8766 0x1b0c3564d2d85c6)))))) (q (q (q (q (q (w 0x36361b9837d116e 0x17b42f9881d1a5a 0x34b60318e111096 0x10e42f785d51c35) (w 0x6641674df38be2 0xecc1da874104f2 0x234c08d83270dae 0x22ac6088c5303e2)) (q (w 0xc1c182802f1be6 0x212c17184d910ce 0x34b410980631c22 0x3bc26247419132) (w 0x1cfc39e88cb0dc2 0x219c2f18c11117a 0x22f625282e31132 0x8e46f9c50502b1))) (q (q (w 0x22ac52b85c3046e 0xfbc08c811b117a 0x129447b88c71a76 0x2b741bd837510fe) (w 0x20042f782690e82 0x13642af85f104e6 0x18c708884b05c6 0x8de69683371132)) (q (w 0x702139c1f11235 0x1ce429587211b7a 0x226443385e31246 0x34e42b183b88e83) (w 0x1b0c45b874104f2 0xe541cb83990d7a 0x1d0644c82e30bde 0x47408d8e5b059d)))) (q (q (q (w 0xcac14d82790332 0x1d041d983b5133a 0x219c1838305005e 0x18c708884b05c6) (w 0x15542ab8d2d0426 0x17cc6c68899046e 0x16d2031c0630bda 0x1d4a11bc2a10552)) (q (w 0x17403f82cf95fa 0x66408381510f9a 0x254c45b47419132 0x22f60f68da29003) (w 0xc1c3a982e1124d 0x331c71680eb020a 0x22641da81990f9a 0xd24031888d0266))) (q (q (w 0x1a7c1e78ce695bb 0x219c2f18ccd1696 0x15a424288990a52 0x21fc36188b70a52) (w 0xb241628c9d17aa 0x223471288990766 0x8541824bd580c6 0x339e17183b3133a)) (q (w 0x34b615d80110e09 0xc1402980d1005e 0xb8c4b688e3133a 0x1f340428e03106a) (w 0x226443383b50332 0x3636031888d1c4a 0x38444258bd5103a 0xf4c2e688a297ab))))) (q (q (q (q (w 0x172c2e283ef0836 0x17bc0f081eb1156 0x383420f4da38be2 0x1f343a9848f077e) (w 0x1b4041808500fa 0x41c4004dbd9132 0xcf43a0856b0a52 0x37dc177834510fe)) (q (w 0x1d22400c8990266 0x15ac13d82c50a52 0x207444c85e3076e 0x61c48480cc84f7) (w 0x101c57e8753011a 0x1b403a85cb0f9a 0x7840f58da31156 0xdcc10185f10bde))) (q (q (w 0x212c40e889917aa 0x41c031888d1002 0x1bc0398e2a8e93 0xbac13d83b10446) (w 0x1d24197832906aa 0x389440e8bd510ce 0x223441a88011096 0x1e4167427b80c6)) (q (w 0x6640a987cd007a 0x2a5441d851f0ad6 0x223413d887f09ee 0x20d4083889900c6) (w 0x9ee031888d025a 0xf4c5748e451c15 0x17cc1f58a9510fe 0x223444c85ed0866)))) (q (q (q (w 0xc740e588a300c6 0x2f541b98107192a 0x9ee41a827b069a 0x17b42f984a31629) (w 0xdcc3618dd8859f 0x2f541aac37d116e 0xb844d7427b84f6 0xd240ff8927049a)) (q (w 0x284a3a4c07d0406 0x1322400c4b705ee 0x261c110490987aa 0x3092493c1b70b0a) (w 0x1d041da898786e6 0xd14461833d072a 0x1d06031888d05de 0x26be0318afd1119))) (q (q (w 0x132445183cd1ccd 0xca40298dcd137a 0x219c170830d0656 0xf4c487430d906a) (w 0x75c451890f937e 0x9c186831b035e 0x17b441a86b10a3e 0x397c194430d8be6)) (q (w 0x19a427982e1080e 0x18c44685f10be6 0x354c6e68b0095d3 0xb3c58ac4c307aa) (w 0x1ac428f88670946 0x12c57485f30bda 0x41c4d7830d0ea6 0x1f32167c8351c4a))))))) (q (q (q (q (q (q (w 0xca40468da300ea 0x17cc33482e1030e 0x75c451430d8be2 0x199c251831b137e) (w 0x154c7128107061a 0x157c21984bd087a 0x212c16788b70a52 0x226440e88350e82)) (q (w 0x219c58a84c4861b 0x2c542518ae8962b 0x26bc18687530096 0xb3c45b85291c4a) (w 0x207441a87411096 0x14c19442cf9132 0x274c32988dd162a 0x158c1c788b70d3e))) (q (q (w 0x226413d8373076a 0x368a13dce25106a 0x1cc727430d9456 0xba417588b780de) (w 0xc341948221043e 0x219c2f1831d035e 0x9ec16781071c4a 0x207441a87411096)) (q (w 0xd0433384f284f7 0x18c4468e071c0a 0x178e0828e28859f 0x37ec0ed83e70091) (w 0x1fc06686ad0c7e 0x10cc2f98269011a 0x20043a982030bda 0xf9e031888d0bc6)))) (q (q (q (w 0x37b22f6c19919a9 0x20043a9808d07ce 0x157c21e84330bc6 0xf9e031888d1132) (w 0x12f41f383a7059d 0x38942f687cd05f6 0xb3e44c881d04f6 0x1fc066863f1ba5)) (q (w 0x178c4008753011a 0x80c21e84390866 0x399a101c063111a 0x80c00981d907d2) (w 0xdcc73e88a31bf6 0x38942f687cd059e 0x12f440e843304d2 0x80e13d82fb1132))) (q (q (w 0x22ac2f184070b95 0x26746f581e1061a 0x80c42583531c4a 0x17c42f7827b05f6) (w 0xcdc40e8063111a 0x9ee513887e8407 0x80e031888d0406 0xd340838dbd02a1)) (q (w 0x1d242f142cf8406 0x123c700430d81d6 0x27c3e681870332 0x9a40a88083010a) (w 0x24da04fc8990866 0xdcc56e83950ece 0xc340a8809f0106 0x80c031888d0692))))) (q (q (q (q (w 0x1954181859a813f 0x3632134c9bf137a 0x80c04f884b06aa 0x223413d82cf106a) (w 0x18c446812d00c6 0x27e07786da80c7 0x231c27080551b99 0x892101c005094a)) (q (w 0xb3e014827b8372 0x1b92186c46d09c9 0x1b145774337823a 0x88c0268bea86ab) (w 0x25920f6c1ed07fa 0x2d8c26143e78d9e 0x15244ed443387b2 0x143432d44398d9e))) (q (q (w 0xff61fe8e6a887b 0x178e3a387790a5d 0x14ba2f7c61d1305 0x129472045f1884e) (w 0x1d0636586bc8be7 0x1d1e427861d074e 0x1a723a4c525172d 0xa6c0fb47538bf2)) (q (w 0x8823bcc221044a 0x1dcc29747cd80ae 0x20761e188449003 0x1e4441ac67f1ae1) (w 0x212e29287431246 0x213c433c2ef1911 0x223633f869c90ff 0x70c111825903ed)))) (q (q (q (w 0x200244cc7791ab6 0x20d2400c7431096 0x112c261483586ee 0x228e341865a9097) (w 0x1b8439587251131 0x356c11148ab8dae 0x17ac4ff49378442 0x361c41649658bca)) (q (w 0xbb24d7c8231072 0x6ec18542ed8dc2 0xdfc3a949db86f6 0x18ac1d489f28ea7) (w 0x28ae10a8a5e944f 0x226256ec38b15c5 0x1d0c3b2871d0e5a 0x41c1a2895295d3))) (q (q (w 0x196c192893692a7 0x1c743998898962b 0x210a5b1c1a30342 0x14345744bd59582) (w 0x22ac06d8b630cb6 0x1c942868b1495d3 0x1b842158b158342 0xfd4574811b0dca)) (q (w 0x1425283f10826 0xcf2612c0550892 0x1b1447d4cd5868a 0x20b441c882f1ae3) (w 0x368e371811e9b1b 0x138446383d51849 0xddc4004c25894a 0x2232400c5251246)))))) (q (q (q (q (q (w 0x20d439a4dbd86ee 0x1de4395878b8f16 0xa6c164880107f6 0xb401982250442) (w 0xfc46da48358892 0x30942634db587aa 0x30962f984a5098a 0x36d437286e11629)) (q (w 0xfd420984a507aa 0x2c5622480550236 0xd1411083251091 0xdcc18d8317035e) (w 0x23ec45a869d020e 0x131428f88c70d96 0x17a432d82e10bca 0x228420985eb094a))) (q (q (w 0x17cc61288971066 0x309625284e1098e 0x24ea3b5c76b0e71 0xd6432d493b8d86) (w 0x104c58a8ae89ba7 0x129445d83d507e2 0x141e980550892 0x2ba646384a509c2)) (q (w 0xc940d784130441 0xe3c17088490636 0x22d432d8953020e 0x2ba42f585e91066) (w 0x131c2708c250a52 0x2ba625288c7098a 0x2dd258ac2090b8d 0xbc1124b758052)))) (q (q (q (w 0xd144274c258052 0x368e6d18b9a9bb3 0x37b634283e71085 0x7844334df790ce) (w 0xfc43b6841e9bf7 0x14946fd88491c07 0x7846fb887f0a5a 0xbc6128221059a)) (q (w 0x130400282030052 0x129427088c70232 0x37ee1c78b909bef 0x381e44e8afb0fa1) (w 0x382e2f585e90cb5 0x381c29685251c06 0x88416683251bf6 0x80c014802f184a))) (q (q (w 0x231c260851f000a 0x37de6fb84a509c2 0x21fe08c8dfb10fd 0x380e0d8837b0615) (w 0x14706c0ef1c71 0xc41e988aa9c23 0x386e00289189157 0xfd43bc4e2580aa)) (q (w 0x1547064e298826 0x2940354e0d800a 0x38e647d89c49c5b 0x173472dc61d156d) (w 0x21146c388929cbf 0x140da89189ccf 0x368c1124e6b80aa 0xc241728e25005a))))) (q (q (q (q (w 0x138426380551cd6 0x16aa6d1c8c7094a 0x160c1e68e670bfe 0x3896252850d0cb6) (w 0x22741fa8747115d 0xdf40db81af1c4a 0x1dcc1f887428e8f 0x1d1c712c4490a5e)) (q (w 0x323a3c00506fa 0x39ae1f883f50ec2 0x112471286970cb6 0x39ac3b088a29d07) (w 0x1d1c1834e8587e2 0x131c6d182e70612 0x1d1e25284e1098a 0x368e58e837d1169))) (q (q (w 0x1efc45086cb11f6 0x147c3a385e5112e 0x1d1e2528ae9098a 0x3a1e29685250ec9) (w 0x267a744c5491125 0x17fc54385ab035a 0xde47234e8b80c6 0xfd420988aa9c8f)) (q (w 0x17c621085f09157 0x12942708e0d0e8d 0x11143b84e0d918e 0x309420f8779059a) (w 0x130c1018029005e 0x12941f883f51156 0x34470d4771800a 0x1d1c06887709c37)))) (q (q (q (w 0x231c25284e100aa 0x3421e47479c1a 0x131c0db84491b6a 0xb8c70582a7098a) (w 0x107a3b8c3f5094a 0xe5c222899d042e 0x196c28687890a5e 0xb8c25281b71b92)) (q (w 0x1ce2706c4c10ef6 0xaaa746c21f03c6 0x2e6c1cc81e30546 0xf3c6da86810012) (w 0x38346e484c30cb6 0xfc41fa86170ee2 0x1e9437084a51c16 0x6c40db82e30dca))) (q (q (w 0x185e0f589c28547 0x1a0628683590f11 0x383607781b5054d 0x1dc670686e10ee1) (w 0x46c08e8e0d0545 0xdd45cd8e8c8547 0x3a36171830506f6 0x3a1c351884b0855)) (q (w 0x3a3418182a30e92 0x1b9425282e31c16 0x1dc470686e10db6 0xa8e1f8811b023a) (w 0x1ce23b8c2171339 0x196c1d9835f0732 0x185c0cd800d059a 0x3a341be81b11b6e)))))))))) (q (q (q (q (q (w 0x1c5c1718e0b000a 0x3a3e22586a29097 0x227a151c0050545 0x3a4603187f51586) (w 0xc8c19282ab0e71 0xd7c32d42ab85d2 0x80c57443238652 0x231c25284e10546)) (q (w 0x194c34d4e938e8e 0x1ee457d882c9d2b 0x130c28f82cd1bee 0x2ba47498031184a) (w 0x1d1c46384e10546 0x382c74242a3894a 0x148436c82fd06ea 0x10441e782250ad2))) (q (q (w 0x138402a80050826 0x324445a42fd894a 0x1d1e65b88cb1142 0xbf426184c70a3e) (w 0xfc44638055000a 0x1b6217ec4a509c2 0x14208856d0762 0x1d1c2634df780aa)) (q (w 0x14252851f1bee 0x130a3a3c3f100aa 0x12943a38d2b9a56 0x3a146e983068e8f) (w 0x12947358db505ce 0x232c65b84c71ba7 0xfc425285210a4e 0x13843a382fc9bef)))) (q (q (q (w 0x34aa17ec4a5118e 0x129427082fd0a52 0x324441c42fd8546 0xd646db4747905e) (w 0x39ac3b085670cb6 0x382c1f8841f1d0a 0x7843a3887f064a 0xa4017822109c2)) (q (w 0x1425288c70406 0x14a429385210a3e 0xbf457484c10546 0x130c018820286b3) (w 0x2ba41ac887f894a 0x3a3448c42fd85fa 0x138402a86e10db6 0x3b400288c7094a))) (q (q (w 0x6dc59d8e4101de 0x15b21acc2fd094a 0xc9c06c83610762 0x1e44385872903ee) (w 0x2cb45998b6108ce 0x161413e829b00aa 0x2cc411086570c9e 0xa401782cf1ca6)) (q (w 0x1429085270406 0xd6457482fd0546 0x21fc25284e1118e 0x21fa06cc35915d2) (w 0x2ba415180d90a52 0x324473340d986b2 0x120c74041f78a3e 0x1b2c57d857d0fa2))))) (w 0x137c0fb889d0407 0x2a38a3e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1182075622925584638699248678375628351238979588),(5,139104932913336),(6,222108194734179),(7,810740302977540228),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,981897982155816976),(27,6789194545579405975685),(28,846777897163235461),(49,235),(71,1491011),(79,119989023840511190087385094),(86,7674777876554807648392),(105,10404378035472652779547),(108,51682885673001),(112,120411020517526),(175,54431530385428),(176,698235057715145910666859528210),(177,155037179830299),(206,33551602609416438540681262),(207,218259904036963),(208,224307217989731),(209,213861857525859),(210,16980435134),(223,10773132750418941878276),(224,10773348923201055662084),(225,10773348927599370608644),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682631049348),(246,3800421139084214607879),(249,10846928735012546469894),(250,10847144907794660253702),(251,1139465687749337142),(257,9298172444020373504041),(261,819750800968704134),(262,1035927981531660455),(263,1035923583082487942),(264,1035927981531652230),(270,123709823844559),(281,486445391383273513),(283,56631426015279),(285,959370087072440498),(286,139104932921513),(288,6936791021115222950025),(290,68723637919792),(291,67627347927127),(292,7969961814929762992278),(301,131406002446470),(305,1806001728584532012),(307,8412562077158187901096),(308,3726656680788855595061),(310,138551150149807),(311,119989097627488584571437060),(312,1153060607526371541),(313,56630687752199),(317,454889953395015685),(324,8449437547608159887508),(329,8634067107484869509268),(337,2515266407878389179632141717544983),(339,30240126828564),(341,8032106581893267862889342724923406),(349,10256777048639016419346),(359,454889953395122181),(367,1842030525804879918),(374,163425616602537183589726994436),(390,427889798859579414),(391,55531914371117),(401,3615931166055800913958),(411,123615875086332472095555588),(417,855784546662424726),(426,16980385982),(430,262474118076930293647676858374),(438,124258908332187),(439,32988100558865),(454,139103925870754),(462,70728949673533180319285396),(465,101167352111254),(477,80273342496835),(479,125906229469331),(481,16980418741),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(494,11953940565911115702276),(499,139104999973045),(500,116561924366468),(501,125358017388676),(502,125358554259588),(510,463926292795531271),(511,12027736550504854511622),(516,126458200178887),(517,90713736257556),(518,126457663250566),(519,74961665921338909268279432),(522,14610298722576773791788),(530,140754468454511),(532,139104932790456),(533,15053020595190753755202),(535,923326993851793540),(537,454917444139106381),(538,932334193106534532),(540,1139534412930908308),(541,986377388634980484),(542,441403896880578610),(543,119860593524899),(551,2287666511357753499685),(559,130307229155533),(582,563003284902903825),(605,981902380739747986),(613,136904768684215),(631,972895731106496695),(647,52232909922324),(686,70126220951341722831732870),(707,1040449722765156487),(709,15436906723),(740,127558852591782),(753,307041169819187842248950251586),(758,53330475032593),(759,17181941991),(760,1567320846489067599),(761,55531176370196),(765,1639370194458083372),(766,1639378441399271468),(777,1135037413527748780),(779,17614360195764021198591595849390800900),(780,201218077802542),(781,201218077605934),(787,9445795942808591663279),(832,1837536825943236669),(833,1819522427433730106),(838,1949883),(848,4612235513113438953532),(873,1751936540138848260),(874,16779165879),(875,1769950938648330244),(876,230282539526695494737429979142),(877,1787965337157812228),(878,12752216214),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,7748447747163028619411),(885,3318025),(886,3318029),(887,3350797),(890,3219733),(891,3252501),(893,3318037),(894,3350805),(895,3186967),(897,8080619758073133826195),(899,1153060608666992819),(900,3350807),(902,3219739),(903,3318043),(904,3350811),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(913,3285285),(915,3350821),(918,3252519),(919,3285287),(921,3350823),(922,1769972931565568044),(923,262462330902642123870004674578),(924,1783483730447679532),(925,14757656497436332810258),(926,1819512527466643500),(927,1842030525603495980),(928,15973753022),(929,14352044320389790793794),(930,14499618272979467206722),(931,990890882390327348),(932,68725584339004),(933,3350845),(937,68727664844845),(939,3252549),(940,3318085),(943,3252551),(944,14942340130748496445506),(945,15053034108739421585474),(946,14610298737421724516418),(947,100616656552071),(948,68726255427661),(949,262474118076966323544475885574),(950,262472305868950137102397882384),(952,2287643992259299680265),(954,3219805),(956,88859811120683203371794438),(961,3318111),(962,1135034664748851407),(964,1837536825943212090),(965,118781573940592284986097708),(966,66498890031610684440100996),(967,80273342496875),(969,756685010740740136),(975,1026900988382969956),(976,954843394345042004),(979,1134987379439861884),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(983,1008886589873487968),(984,810728206269186100),(985,633901773380122498155723169954),(986,54429382639636),(990,563003285440184388),(991,486444288650321940),(998,319778115947659271),(1001,60480052510807),(1003,9335174000965120073796),(1005,1026939476591943827),(1007,109411541114962),(1008,69219341984054532276715580),(1010,567041827846159105529970335794),(1011,9335174023513095176360),(1013,68726255394893),(1015,16711999714),(1017,68725181653069),(1019,454893802491289620),(1021,855786745887121574),(1022,1153060609606721597),(1024,170158797759892054830374718422154322755628),(1026,2150175604046954945973990468165653),(1031,486444289657053225),(1038,1139510773430386742),(1043,454900949786730532),(1050,93545788352693047806337957259047083709053101808861189),(1053,120960709206197),(1054,454900949786730537),(1061,4505289558143604553925289309093195095476322308),(1065,2150098844208105591415719610859524),(1067,1117012568181407864),(1069,887309742778802308),(1071,1116993323036344440),(1072,423386197419933718),(1073,1040457421293019305),(1074,981901280825409620),(1075,100617462005910),(1076,9445804950009323200717),(1077,9445872513899875238061),(1079,1116972980930379896),(1081,828761848245551251),(1087,3468402264857574277141),(1094,68726724984891),(1100,48855051561269917769169213553247305732),(1105,122106083015010073623085106),(1109,118432388176163737550362455125525771993094),(1113,7969952807730374058131),(1115,32038969451241121964507145),(1117,56631157776466),(1118,56631425835015),(1119,1139548160517644476),(1120,101167217877125),(1121,855785096552554646),(1122,846777897163497605),(1123,51682885672982),(1124,95118830026900),(1125,123314344747336099095494722),(1126,108313439240333),(1127,56630687858696),(1128,463909248217432086),(1129,56631157776406),(1130,131401304367238),(1131,1071984270166614182),(1132,17181819091),(1133,70728949673531531723030678),(1134,67624126308374),(1135,423386197889835030),(1136,1130524467246309524),(1137,34088551882774),(1138,140754468831452),(1139,50583374045204),(1140,14497276114),(1141,103366240919692),(1142,116558367064148),(1143,8707854093673298853940),(1144,1067469668241670228),(1145,60480052568134),(1146,990910679573217461),(1147,51682885673030),(1148,855780697969049742),(1149,140754468774108),(1150,32040039506532928642973762),(1151,977373484559269928),(1152,140754468700348),(1153,101712879058984),(1154,1153060607593193645),(1155,1139534415548293293),(1156,50583239294981),(1157,139104932921560),(1158,101167352037526),(1159,55531511914532),(1160,101167352135830),(1161,140754468831420),(1162,463926291520200745),(1163,139103322210492),(1164,2435213424755130548228),(1165,463918594066268167),(1166,101167217688712),(1167,1153060608197492924),(1168,20771337609745775726571586984662646828),(1169,262470492037476332793191841836),(1170,131404123177122),(1171,32040334703960659788636198),(1172,103366442524819),(1173,959370087072440467),(1174,6936804533563641110676),(1175,1130524467044843668),(1176,1153060609605738557),(1177,828762947891413139),(1178,7010591510957722353799),(1179,88255274414892394825711620),(1180,959359089606967336),(1181,139104999932085),(1182,9999908916),(1183,1139529467276443796),(1184,137451571470517),(1185,101708449873960),(1186,8634116659177344802952),(1187,101712006660136),(1188,101716167950390),(1189,1153060607593390268),(1190,140754468577468),(1191,47834460618772),(1192,140754468642997),(1193,16980041909),(1194,1053947328447479970),(1195,139104932921528),(1196,1044936279962443912),(1197,633901768398830479985848262697),(1198,950360688727212182),(1199,1139534415481462938),(1200,1153060609606516829),(1201,46733808001044),(1202,8389484597),(1203,137453719216275),(1204,10134519894),(1205,101166009729078),(1206,32989040254996),(1207,70126147096801536703266948),(1208,15973638334),(1209,136901613240372),(1210,454896551270432809),(1211,118759605215365),(1212,1053941830486605969),(1213,1017933926738911410),(1214,990910679572062229),(1215,90712930852902),(1216,13221101638),(1217,17181941998),(1218,262468981064678267941168398340),(1219,101167217918013),(1220,9335106447525834768546),(1221,959382182505381981),(1222,310770916827136005),(1223,8523368657781697724548),(1224,32989040255012),(1225,67627213692964),(1226,828762948898160788),(1227,16980336855),(1228,828761849185075261),(1229,495452588020785190),(1230,34088551882790),(1231,1139539361270186146),(1232,9194487876),(1233,3800484172986658922532),(1234,15053092659383337893938),(1235,1126024165750956215),(1236,71335183677961888196108370),(1237,454892702644117542),(1238,579413369151215735964855189654),(1239,810716109090504756),(1240,68723033915412),(1241,77380034150470326601253037),(1242,1153052362061512877),(1243,116558232862804),(1244,138000387637410),(1245,68723033899040),(1246,55531511914516),(1247,55531511914578),(1248,1026919676791791668),(1249,17614360195764021198591594200123359236),(1250,1026920776303419446),(1251,563017029335531597),(1252,1031425482020004013),(1253,130300517498972),(1254,53332488224785),(1255,563009333827764284),(1256,1053946228801650850),(1257,68725651431484),(1258,563000536661000252),(1259,55531042111558),(1260,77380587498732848476881044),(1261,55528894341140),(1262,137453719216338),(1263,14765744338),(1264,828761849185280148),(1265,990895282047819909),(1266,68725986926624),(1267,1126004373065261234),(1268,9335097462319832473764),(1269,436895898602676292),(1270,563003286044188704),(1271,15973703870),(1272,108308070047826),(1273,140754468847806),(1274,117661570228358),(1275,30240126844950),(1276,45633423851542),(1277,8560320698775009263749),(1278,47833453846550),(1279,68727664902197),(1280,454892702174330888),(1281,120958896734355),(1282,117661570228391),(1283,936845491127328910),(1284,68725651243059),(1285,563000534983155732),(1286,936843839980814476),(1287,436901396898955332),(1288,12751847447),(1289,945853788350218387),(1290,14295687315),(1291,441397847553171511),(1292,936844941103079560),(1293,114358941237381),(1294,16712007864),(1295,1121527164670107874),(1296,114360551874702),(1297,16980582638),(1298,96218475839630),(1299,140754468790447),(1300,12839492372788973043793),(1301,4058747622506346389541),(1302,101165002055689),(1303,1135011022027194523),(1304,76170444054393367708205196),(1305,113260906021007),(1306,10067533966),(1307,53332488618001),(1308,130300517253180),(1309,137997098647612),(1310,140754200363177),(1311,140754200363191),(1312,140754200363221),(1313,140754200363223),(1314,1044961022799618212),(1315,16711999672),(1316,1013430876934627527),(1317,1035926876180766772),(1318,1153052362061488304),(1319,495452589698629654),(1320,13892968602),(1321,936845491261546632),(1322,990895283725566097),(1323,69823804902881143901438114),(1324,120411020517574),(1325,55531041751060),(1326,563005485268770898),(1327,60480052568102),(1328,896317493198864519),(1329,990895283725705364),(1330,56630419439654),(1331,8781695141208258961583),(1332,495452588557656105),(1333,972878686729945221),(1334,131398552305702),(1335,1153060609605869629),(1336,8412525992279229759508),(1337,8412525993378942713876),(1338,140752589619407),(1339,118209849516195),(1340,140752589643992),(1341,1071983720075149383),(1342,118759605059717),(1343,103366442524836),(1344,463918595072901142),(1345,454892702778163205),(1346,105014636109975),(1347,1153060609606852796),(1348,1035945576267300947),(1349,56630687973398),(1350,104465349918855),(1351,972894630118359221),(1352,1022420481855627428),(1353,1022418282630906004),(1354,118211795779765),(1355,8449626707038779580580),(1356,43985028849681),(1357,60480052453414),(1358,104465349918865),(1359,8449437547608159715461),(1360,77379886360325711948251298),(1361,9445872477612367298735),(1362,100617462079638),(1363,1017928977191755954),(1364,70728949673533180990472342),(1365,1013406682913538184),(1366,990895283188695173),(1367,56631627399206),(1368,56631627538470),(1369,633901773306132834036647108770),(1370,9335065929974743187604),(1371,1071984270167023814),(1372,7969952822021810364549),(1373,118759605330068),(1374,140750240448674),(1375,77380587570814634992238780),(1376,1499317),(1377,1153050162970853538),(1378,1130533264211607716),(1379,77380587570812985120686244),(1380,1153050159145648290),(1381,1135032458745126981),(1382,8412706192894945697940),(1383,7859141737249454235781),(1384,55531511930965),(1385,7859263343234412232836),(1386,16980492513),(1387,66498779337617297734672482),(1388,6752319061932744146996),(1389,824257697989820468),(1390,68916889114188144010657940),(1391,66498779058364432614293574),(1392,860283745827127432),(1393,68916889132204192324452500),(1394,68726725304412),(1395,563009333827960868),(1397,382843355748802580),(1398,2150190453584585897409895756611588),(1399,17181941950),(1400,91812442480676),(1401,495452590436704297),(1402,495452590638030889),(1403,8449455565305607004329),(1404,17181917295),(1405,15101296785),(1406,14429888659),(1407,463901001544704022),(1408,34088551628819),(1409,101165137199125),(1410,53332421550148),(1411,45633893752854),(1412,1153060607593251003),(1413,104463672156295),(1414,463924642386993193),(1415,8117540287063797440645),(1416,936845489248206981),(1417,247725470047715335),(1418,8560329705973257527431),(1419,792728651904958600),(1420,792728651904909447),(1421,959382182504931349),(1422,16912310332),(1423,8412706206641659805877),(1424,8389484636),(1425,549493036112371767),(1426,68725651243067),(1427,1117010915222388856),(1428,6174711875),(1429,37480722203628425615786028),(1431,90712461066248),(1432,486444287844851717),(1433,1639378441399271473),(1434,2072814),(1435,2072807),(1436,17181941943),(1437,7181475876),(1438,2072766),(1439,463909248687333417),(1440,9298127387684947132540),(1441,30239858483222),(1442,140754468692149),(1443,68725651152941),(1444,1153058408301519029),(1445,8389361723),(1446,121510263562405),(1447,56631425687559),(1448,463926291117498400),(1449,59380540940324),(1450,262473817100029646078455365636),(1451,56631426277455),(1452,105007051849766),(1453,1153049063459520688),(1454,59380540940356),(1455,55531578957860),(1456,37480722140567033904218156),(1457,2069053397503233977329353310126084),(1458,71335183677961896854192325),(1459,56631627014151),(1460,77380587633793002971570244),(1461,37782953708079925550268453),(1462,53331616120840),(1463,108312969494662),(1464,4612140933121606918180),(1465,4501446957881608257557),(1466,22542538678277),(1467,1026940575633997924),(1468,16779108542),(1469,17614319707706164455336192668613386246),(1470,990909030104334517),(1471,990910129817288885),(1472,15973466235),(1473,7181475908),(1474,17181941967),(1475,127008761233574),(1476,140754468438189),(1477,66800715437450194964250757),(1478,113811265822860),(1479,127008023109777),(1480,16980345020),(1481,269902968788186869195566759980),(1482,1153049061915754605),(1483,68725651497020),(1484,127558852821158),(1485,1819512527466668073),(1486,16980025517),(1487,981902380337037398),(1488,11732399478746378518560),(1489,3910993502292410744876),(1490,30239724142609),(1491,15973769406),(1492,1139539360867590306),(1493,68725584339012),(1494,55530034888709),(1495,56631627382820),(1496,463926292258414633),(1497,8412688192243149996164),(1498,463901001477644326),(1499,113809185407112),(1500,1153060608197230779),(1501,633901773896631307477961785506),(1502,216198623388565511),(1503,8634103167071704154309),(1504,579424855201029313284707827860),(1505,1153052362061701286),(1506,2040039),(1507,1153052362061701318),(1508,140749233815714),(1509,136903963369685),(1510,118209849516210),(1511,139104932954300),(1512,137452846637246),(1513,53332622442513),(1514,123157449801782),(1515,103366442524835),(1516,1130504673687797908),(1517,118211593429015),(1518,9297978721614351212598),(1519,851249055224471620),(1520,6789217039383924539477),(1521,68722698330144),(1522,70126220951332925597876358),(1523,1139523418284261516),(1524,1153060609606459485),(1525,47834460635158),(1526,990904630581035153),(1527,2535563673064743729522496907083842),(1528,140754468643021),(1529,114360954527884),(1530,17181917359),(1531,70730019589193056174588066),(1532,792713258406576263),(1533,16712007896),(1534,53331616104480),(1535,68726255534157),(1536,201218077605927),(1537,8707917172111266095266),(1538,130307430326404),(1539,60480052543575),(1540,56631627604047),(1541,463924644199129120),(1542,2150175607070007445843803644641312),(1543,2990405),(1544,56628540227631),(1545,463901001544548359),(1546,56631426162767),(1547,13355319364),(1548,215511728767022),(1549,32988368994321),(1550,88255311515560969450618884),(1551,131407076188294),(1552,131407277514886),(1553,140754200223927),(1554,26391030702085),(1555,16711950520),(1556,92369111253032),(1557,75566202636138020875944082),(1558,9335065929974743072916),(1559,1153060609606852828),(1560,55531042029576),(1561,15101255890),(1562,1044961021390258340),(1563,130298906689604),(1564,118761685926071),(1565,972878686729674885),(1566,7969961814929762754695),(1567,136904768684216),(1568,118761685434515),(1569,6198763614035793461288),(1570,756687760258048040),(1571,118759605043335),(1572,70126147029240945290018964),(1573,855782345155928198),(1574,68915560935102388437680260),(1575,936845491127328904),(1576,990912328840544404),(1577,56631157776422),(1578,1044961022799421613),(1579,140754200355000),(1580,1062977070912282788),(1581,10219973647878851231810),(1582,83722024154955344087973954),(1583,139104932896952),(1584,16711983288),(1585,56631157776469),(1586,101165137272965),(1587,1121526065091354820),(1588,55012323650655255618715782),(1589,91816133959767),(1590,69520245219352135872135336),(1591,37480722203628425615786021),(1592,55531914567716),(1593,56631627522084),(1594,1035925232349929606),(1595,6973648462321869226120),(1596,436899747497435168),(1597,563003285842878496),(1598,68725651120160),(1599,60480052568151),(1600,68725986992195),(1601,50583374045252),(1602,544758000333941088814342766726),(1603,71335183677961894102401192),(1604,100617260679318),(1605,17181425839),(1606,140750240473238),(1607,1013430876733325493),(1608,16980418780),(1609,138003206561927),(1610,1031427680908943508),(1611,139103389237426),(1612,140752589611153),(1613,17181917415),(1614,1761493),(1615,788209658913456264),(1616,88859848212345678522023942),(1617,118761685418120),(1618,14026326084),(1619,118761551216776),(1620,114912858194070),(1621,59380406698069),(1622,17614238573116594006839822205619388460),(1623,17181565118),(1624,15101264080),(1625,9445746394416597680278),(1626,55529833930793),(1627,15089819494550180372486),(1628,1040455772629680294),(1629,1139536614907412668),(1630,140754200207544),(1631,54432000286740),(1632,140751515803838),(1633,2072751),(1634,1121499673456427156),(1635,828755250236260497),(1636,16980582590),(1637,972894631594926228),(1638,563003285440069692),(1639,77380587579822930671272098),(1640,68723637919776),(1641,131398552535110),(1642,824258249557852310),(1643,8302007727800557535380),(1644,136904768757976),(1645,118761685926023),(1646,118761685901447),(1647,14430150839),(1648,136903627808903),(1649,9445872493006469693572),(1650,70126147164364328817426564),(1651,279256165937225769),(1652,12751847559),(1653,15101296721),(1654,16980304085),(1655,22542404427784),(1656,563005483322351657),(1657,123709823844560),(1658,118761685573767),(1659,990910679572709523),(1660,9445804952206936891567),(1661,1044962122512498852),(1662,118757323341833),(1663,140754200232117),(1664,120411020517511),(1665,633901773896631326170330546338),(1666,68726725247029),(1667,6308945987),(1668,68723033915428),(1669,10335993919),(1670,83017289097266),(1671,936861434247258248),(1672,112711754195080),(1673,10846928735012546469897),(1674,1153051262549876912),(1675,81917643251765),(1676,1062977070777794597),(1677,1117020816129425449),(1678,139104060448981),(1679,8523224525002509721750),(1680,959367887847833764),(1681,170161456337575601869779096912309474443270),(1682,118757189025927),(1683,563017029805056045),(1684,74961665921338911549997204),(1685,3579091739247865643079),(1686,212945636320753039272520499204),(1687,123709488152759),(1688,8449626711987856973988),(1689,1153051262548844593),(1690,1837536825943253050),(1691,563000534983090213),(1692,563000534513369133),(1693,391858251249369095),(1694,138550612820022),(1695,138546787041332),(1696,92797499525532719041088924540588278242945100880592900),(1697,103366241173673),(1698,56630687997974),(1699,1121513419298078901),(1700,32040076422541273222185026),(1701,968375087236792486),(1702,120410953269398),(1703,950360688592978068),(1704,47832447107091),(1705,2435204416456364179460),(1706,17181941823),(1707,614085967227608361769584738452),(1708,47834460708872),(1709,10773348927599706152964),(1710,14315123789751604518916),(1711,140754200223925),(1712,17181425775),(1713,16711614633),(1714,130306356584580),(1715,138003139313814),(1716,1071974922103275670),(1717,563003285574426644),(1718,972895729361526931),(1719,959366236499771539),(1720,139103590686940),(1721,137454457176239),(1722,8264965586775809491040),(1723,123155436830816),(1724,13429788187545255379012),(1725,26296571794562482562048004),(1726,1139548160517742780),(1727,17181712589),(1728,68727664771117),(1729,118761685328007),(1730,127008090284179),(1731,16980385975),(1732,1022438075987951764),(1733,53332622811168),(1734,8117378108541561995316),(1735,119311306784854),(1736,1116974630197821560),(1737,1121524411662123108),(1738,136903760986196),(1739,136349442162808),(1740,252559716987521837668862312452),(1741,1135008822265348150),(1742,12876304794493026664514),(1743,262463237744553761983627837444),(1744,17115798285296357108853676720672382980),(1745,16912310325),(1746,1652857348336697348),(1747,71939646596753318401589398),(1748,8412679160296561352741),(1749,1134986279256858705),(1750,1071984268623061157),(1751,247607956756593339174915981316),(1752,262460819745340580137078677510),(1753,1008926177124515936),(1754,17614096576441723279861470218716069894),(1755,14905446626106859135008),(1756,53332153065540),(1757,454892702778335252),(1758,8389492795),(1759,1153060608667254963),(1760,130306893258900),(1761,118761685418119),(1762,65289927286972264288927876),(1763,2028404386586195586886435954900998),(1764,247617931981227830882779701269),(1765,454896551270432813),(1766,2435204417556077133828),(1767,119687567288493311217205314),(1768,1031424932129947781),(1769,11327819764937922087213132832123817218855250591750),(1770,2150158272886700103058918511525892),(1771,1071983720074371111),(1772,1135008823070654518),(1773,1071983720075411495),(1774,16779165921),(1775,56631426146372),(1776,1071983720276967590),(1777,454892702644117512),(1778,2150158270771006118244577152786476),(1779,118759605035144),(1780,423386199232012307),(1781,463904850171043881),(1782,1139510773430353974),(1783,118209849229448),(1784,463901001410486280),(1785,74961665921338911549997192),(1786,972894629849530501),(1787,168797668292210776856673609251720498946054),(1788,83020040822866),(1789,16980345013),(1790,549493036447842323),(1791,101166412382341),(1792,121502545084448),(1793,29140078370836),(1794,13356220551),(1795,1135028060698705936),(1796,56631157776435),(1797,7181320242),(1798,382836208453361669),(1799,101167217803325),(1800,3136189716049103593478),(1801,215426352397799705313294729220),(1802,463922444504588329),(1803,309517956776590750106926620691),(1804,1319612968828518444),(1805,243207025671061508),(1806,12819243040),(1807,101167217918116),(1808,2150190453584401461496005454520324),(1809,2535563670948496279326199804018734),(1810,2515281263158786803708347927797826),(1811,463926292661051433),(1812,727935039856128656355845505030),(1813,3173137230899041058820),(1814,7305658333200229924999),(1815,68726725238869),(1816,463926292795285545),(1817,121502813577301),(1818,1153060609606910013),(1819,14497276102),(1820,77380587498729543498768438),(1821,1040450275608297634),(1822,495452589698506793),(1823,126457663250575),(1824,55531042127892),(1825,563003286044237904),(1826,6789217039383924580437),(1827,68723436593188),(1828,34088820334630),(1829,68726255476821),(1830,1643872141999194156),(1831,262463237744567271133242507268),(1832,55528357437448),(1833,454917444138770437),(1834,463926292795170823),(1835,53331481591816),(1836,454917444944371744),(1837,127558852845766),(1838,17613609726801645310645872814238875652),(1839,15504023750),(1840,68726725271643),(1841,68726724976693),(1842,436895898468458528),(1844,927845988051370128),(1846,982950687764386498554651525143),(1847,563017029469773901),(1848,972885833756606597),(1849,66498447197157975984832644),(1850,8117540287059636330629),(1851,118757189099655),(1852,463918594536169513),(1853,74961665921338911348826262),(1854,454910295635566633),(1855,463918594066292755),(1856,43985163067409),(1857,1182075624421513838254412732019336950718111794),(1858,168797668292193443882550376532794407338034),(1859,119688268305299409180672066),(1860,1139536064882180192),(1861,77380587633863378293080228),(1862,122116118079795725238345764),(1863,563000536124137532),(1864,1153046860475973732),(1866,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d417ec3f71ba5 0xa8c27281f706b3 0x1314224850f000a 0x2ce20fbc4a5098e) (w 0x1c2e42282a38d86 0x18410747299922 0x189430e834115d3 0x2cb635d86bd0cc2)) (q (w 0x374e0528e810fa1 0x41420e850519f9 0x65c0b28dd30f4e 0x1ca442783a70326) (w 0x136425e811909be 0x33f62b0855f0a3e 0x33f4272872906b1 0x143c002866b03ee))) (q (q (w 0x131c26284490a3e 0x102c56341f7894a 0x17fc65d86cf06e6 0x102e026841c86b3) (w 0x1aca563c51f0e51 0x15f43128635133e 0x224c3fa8e8915aa 0x225a65dc0630d86)) (q (w 0xfdc6da4cfd8a92 0x18947454db5879e 0xb0c0d784830c92 0x1341118221083a) (w 0x1426f891900a6 0x38a26e9c5ff0d0a 0x1b5c32d872b0602 0x36d46e483f70a22)))) (q (q (q (w 0x142528dd309ca 0x33f41e680ed01de 0x32ee3618cbb11f6 0xfbc6da8e5f1151) (w 0x1b0c6e984e51516 0x33f61e68005094a 0x37260cb847f0d7d 0x32ec2aa8cfd0e15)) (q (w 0x3bc2528ac70986 0x2cb40cb470b81da 0x2cb6365812b074e 0x10743d3807f1b55) (w 0x14140a9806d00b2 0x22d426c84bd1b6a 0x201265dc0eb113a 0x130c4658cb707ee))) (q (q (w 0x64c0cb81651976 0x155c2aa812b074e 0x22d44278b2d113a 0x14252866b0e16) (w 0x7de06c81f701da 0x1f32385cb391085 0xf4c4ad47cd80a2 0x256e25286c3100b)) (q (w 0x88265dc09d030d 0x16345654cfd809a 0x2d7c1bd8b2a9ba7 0x374c261880f107a) (w 0x2cb444e85570aaa 0x6dc252895b109e 0x33f2407c00501b2 0x1f363e684e500a6))))) (q (q (q (q (w 0x3a0fbc80f03ed 0x6a419c400f807e 0xb9c372480f8356 0x1efc18483db0ec6) (w 0x1d8e0db84c5098e 0xb9c3dfc46d1c25 0x131c184876307b6 0x1d8e0db8005094a)) (q (w 0x1dcc272811b0da5 0x14be224852f1c4a 0x139206ec11b01b9 0x1b6c17e87738236) (w 0x143c224852f1b9e 0x382c70684c5098e 0xbf625282e31a76 0x11a41cb87710839))) (q (q (w 0x1e1c2ac878908da 0x185c0d0865b0a22 0x32dc7058e8d0362 0xbf407686db0dc2) (w 0x1425282e31a76 0xd7c3c4452f9c1a 0x26742dc81a10cb6 0x14bc06c461785c6)) (q (w 0xf3c261452f83ee 0x32dc2ab88cb0ee3 0x3b436d8e0b1b9e 0xb8c69d8e0d05fa) (w 0x364002852f094a 0x1b6c74642fd83ee 0x6dc15380ed0dc2 0x38347058d3b05fa)))) (q (q (q (w 0x1425281f705c6 0x1b4c3c885fa83ef 0xb9c18581b51c06 0x2e6c5de42fd860e) (w 0x14be3b0892300de 0x88c3c882c50dbd 0x139402680530bf6 0xbf4297c52f08da)) (q (w 0x2c7432982e50d3a 0x1a441be8e03060e 0x16e410b841c85fb 0x14b417e47898342) (w 0x129400284c50a1e 0x246471484e485fb 0xc043e686d70e56 0x1407680ef094a))) (q (q (w 0x1b6c3df8e8692b7 0x3b407784a50f9a 0x130c58e87bf800a 0x1a4418082ff12b6) (w 0x17ea17fc2fd094a 0x2cb6351895b8896 0x2ef63cc837d1a72 0x378267ec5110cb5)) (q (w 0x2ef26e9c5890c3a 0x130417f8005196e 0x112c2974de185fa 0x12945a587490d46) (w 0x37843e681b10606 0x129417f8e0b0982 0x1406c81f705fa 0x11b408f84e48a5f)))))) (q (q (q (q (q (w 0x32dc008842b0e0a 0x3b40778005094a 0xfdc037841a9bc3 0x14242948d489c27) (w 0x66c5d04e258a5a 0x1cf413187190e9e 0x17ec0cf87949743 0x19fc446865b1c53)) (q (w 0x16e416682c51742 0x139402680530446 0x14712846d08e2 0x14b429484a51c16) (w 0x196c714869c9c4b 0xc0c7128de09c53 0x142429687bf0362 0xbfc705852f0986))) (q (q (w 0x12940fb80d905fa 0x1d8c3df89be85fb 0xbf40db8b3b0f9a 0xbf60fb80d9094a) (w 0x11a423886e50f11 0x196c2728d490236 0x14a429686971d06 0x131c153850f060e)) (q (w 0x34ec7058e0d098a 0x212a17fc4a505c6 0x3b436d86e10a52 0x12941718d3b05fe) (w 0x130a297ce0d000a 0xbfc65b852f177a 0x34ec0fb80d9000a 0xbfe17e84a505c6)))) (q (q (q (w 0x78c4d5829d1339 0xde41c086e10e7a 0x6dc153830501da 0x38347058d3b05fe) (w 0x12940fb82fd05c6 0x104c44c41f7800a 0x1de217ec4e51516 0x4bc3d742ff8e5e)) (q (w 0x11a420584e48a5f 0x14c272476388da 0xfdc3c4c06f126e 0x43b187610e4a) (w 0x129456384c48f7f 0x1e9a425c1f71a7e 0x69c5548125025e 0xbbc4ca8a9f13c2))) (q (q (w 0x20e4453884f1bb2 0x1cc417e489980c6 0x139217ec0d10e4a 0x1425289191156) (w 0xf9c5ea48ab8062 0x22644d78bbd8d0a 0xbf4455489981d6 0xc41e787bf0ec2)) (q (w 0x1f3217ec005094a 0x3541768995035e 0x141308e0b068a 0x19742d2426181d6) (w 0x129413082fc85db 0x399e42482fc9c4b 0x226642581f71131 0x3892735c2a31045))))) (q (q (q (q (w 0x399c01885550aae 0x130a712c5550aae 0x39ac2528e25158e 0x36442588991a7e) (w 0x18ac56a484b83ee 0xa546178e909133 0x1b0c34286af0d56 0x38962e685a4958f)) (q (w 0x11b42388a69158d 0x22846b88896958f 0x2c02563cac71a92 0xb41104b018236) (w 0x35c66a886e50066 0x112428f850f158d 0x1425284c5098e 0x35242368202958f))) (q (q (w 0x2b1c101c89d116a 0x131c287851f0892 0x2b1e00284a5098a 0x399e4178dd31061) (w 0x3a0e4508dd31151 0x24da745c029083d 0x4740f484e500a2 0x3632746c71f0dae)) (q (w 0x36360fb882d0a92 0x2b0a748c68507cd 0x1fc444a86c3173a 0x129426f8a8b1d22) (w 0x2d6435e4e9380c6 0x29a42db86150cae 0x7dc6bd4e9783d6 0xc400284a509ca)))) (q (q (q (w 0x212c56380d91d26 0x37ea749cd8d01b2 0x12942618e998a3e 0x3a7623484189d37) (w 0x36366c68e931d35 0x24dc749c1e11ba5 0xfdc20986d30e3a 0x3a4c6a84e9b914e)) (q (w 0x22ba749c8a71d36 0x129426f8e931516 0x6bc2e685a89d27 0xba41928b9b043e) (w 0x22bc0d085890cb6 0x3a5a74dc8a7116a 0x15642888e9b0d96 0x3a3437286e10efa))) (q (q (w 0x3a4c27280d1023a 0x363444e8005094a 0x212c5638031079a 0x1ada749c0d903ee) (w 0x1b2c30e8e9b0cf6 0x34445786e50dc2 0x11c43b184e514d2 0xf340188e9308da)) (q (w 0x22745638005094a 0x2b1e06c884b1b1a 0x80c2228a991c0d 0x2b1c261851f0a12) (w 0x36400284a51b1a 0x36362c48e24958f 0xe7213ac06304e9 0x18c4cf439d80c6))))))) (q (q (q (q (q (q (w 0x274603189d0933f 0x2552561c0631585 0x18c4c4495580c6 0x2b260318ac89313) (w 0x2aa2559c0631565 0x18c46d4aa980c6 0x2516031894491b7 0x7a00cc0630031)) (q (w 0x18c011401f80c6 0x2ea60318ba88047 0x2eea1c6c0630719 0x18c5e04bbb80c6) (w 0x2efe0318bbe9783 0x300a5fbc06317ed 0x18c5504c0380c6 0x340e0318d029543))) (q (q (w 0x1eca667c063199d 0x18c4bc47b380c6 0xa4e031829292f3 0x2b1a031c0631359) (w 0xc8a4d6c2130d22 0x179c71e432385d2 0x35445ba80f09c0f 0x3a4e0028d529c4b)) (q (w 0xf3c3df4e9b8062 0x140fb84a51d36 0x26b410980d90aaa 0xe5c1e78e849d3f) (w 0x35458084e51d43 0x142528e9f0236 0x26b42aa86911096 0x22a274fc21301b2)))) (q (q (q (w 0xc8432d4ea3966e 0x285c5cd8683076e 0x346db8e25142f 0x149c46587610dfa) (w 0x129474f84c30ac6 0x15542ab800503ee 0x1a4442589ad1d46 0x35c274fc21301b2)) (q (w 0x1efc0068db7142e 0x158c29388cb0ec2 0x3a8c74f84c5098e 0x212c00281f7094a) (w 0x3642aa85570d22 0x354a50bc9ad0426 0x10aa74fc00516ea 0x131c2938d711c0e))) (q (q (w 0x354448d8e9f098a 0x155c2aa8a1703d6 0x1294348884b135a 0x84c00281f701b2) (w 0x26b659088b49237 0x285e37c87230385 0x14ba703c2810385 0xd5c39d452f824a)) (q (w 0x1c7439181a30cb6 0x144473087491c0e 0x13044258b2105fa 0x1d8c3e680070062) (w 0x129410980d903ee 0x196c2098b628347 0x22ac06880d509ca 0xc410981f7094a))))) (q (q (q (q (w 0x7dc06c82fd0a22 0x21221abc1a30426 0xc32130c83304c2 0x3640d183571c36) (w 0x84c0fb803104c2 0x374c3fc41a3894a 0x1e22186c1a90fea 0x1be43a1872308da)) (q (w 0x407882610de6 0x1e9a130c005000e 0x19fc59143578246 0x2a2c06880f08e77) (w 0xc4002842b0dfa 0x7b43918d5a8f13 0x3c46a986f90f9a 0x84c00281f7094a))) (q (q (w 0x1c8e5ea882c83db 0x1ec2455c0051b69 0x7dc17e4b238032 0x26b406c85550aae) (w 0x1ef410985291236 0x39fc0f642fd894a 0xcbc0f48e9a97ab 0x381c3514d5b9602)) (q (w 0x2e6c209837f044a 0x373c3b089230e42 0x381e5a585550aae 0x112c2b783ad0d45) (w 0x356c1cc8e070886 0xc417e8d7b09ca 0x129429487bd135a 0x246c00281f701b2)))) (q (q (q (w 0x285c07842fd8426 0x2a2a3dec0070f9a 0xc40d181ed01a2 0x35220d1c4a50986) (w 0x37340f6c4e508da 0xbf400281f7094a 0x14b410980d90a12 0x47c3c58700942f)) (q (w 0x200423684e50e03 0xc61282c50592 0x14242968261142e 0x7dc06c84a50346) (w 0x68e17e8213000a 0x2c7417083451331 0x68c4198e0b1092 0x84c48d81f7094a))) (q (q (w 0x33f42ac41a381d6 0x98c39c8781033e 0x354c06a8d5103c6 0x35ec272846d0f7a) (w 0x112c6a44261800a 0x9841bf87490d46 0x11b45ea8b4b05fa 0x130c0188d7b09ca)) (q (w 0x12940d1800503ee 0x7b2130c21301b2 0x140fb84a51af6 0x36428481a305fa) (w 0x1e2e130852d0426 0x1a5c39c819f0cb5 0x1c645cd419f86ee 0x38a41da867f0336)))))) (q (q (q (q (q (w 0xc961928327033e 0x7ac400846d09ca 0x2dd416282c9059a 0x984296878b184a) (w 0xbf400280d9094a 0x2bec73941a38346 0x1b2c0e981d71afe 0xb8428f83730636)) (q (w 0x228444b8b21163a 0x12940d188331c16 0x3ac109891b03ee 0x66c1db41a385fa) (w 0x87c03a82a104c3 0xb14393871b0386 0xdfc5b1819f0342 0x9820cfc6970cb6))) (q (q (w 0xe6c20e80750432 0x1cf413187190e9e 0x36c0cf85b903ce 0x11a423884e51232) (w 0x143df8d4908da 0x2e820cfc37f06ee 0x66a130c2c5059a 0x1c9438c82fd80ea)) (q (w 0x1a5e10f82230386 0xee434b82a10ed5 0x38a433f82610766 0x1a5e0cd83b884c3) (w 0x1c6c20e80750432 0x193c34e85fb0f32 0x98613085b30b72 0x1d4438c8e810335)))) (q (q (q (w 0xb241d983b90736 0x36c130825d04b2 0x11a423884e51232 0x143df8d4908da) (w 0x36428781f7033e 0x68c262852d1ad6 0x1c0206dc213094a 0x89427282c50592)) (q (w 0xc019802d106a 0x14b426387bf1ad6 0x7dc0d1850f098a 0x1294109800501b2) (w 0xd144c340db81b6 0x382c4248b1d05c2 0x7dc25280db1066 0x1cf206dc2131236))) (q (q (w 0xedc1bf819f8732 0x1cec0cd8b9b1b6e 0x356438a800d00ea 0x7dc3df8e8d0dc2) (w 0x139408d847114d2 0x35ac2878d4908da 0x140d184c50a5a 0x36c252821301b2)) (q (w 0xb24166832484c3 0xb41128221058a 0x139453482610066 0x131c6a4846d08e2) (w 0x13142968d6b0a1e 0x3640d180db094a 0xea467440db800a 0x75c13a878f015e))))) (q (q (q (q (w 0x59c0b2831b03a6 0xb841b981070306 0x20cc70588a1163a 0x131428f80db0ffe) (w 0x246c0fb84a50346 0x35474240db8426 0x356c1cb84e51156 0x22d400280311af6)) (q (w 0x155425284c50986 0x7dc48d8ac701b2 0x68e10980db1096 0x68a130c61d0b85) (w 0x68e25284c3079e 0x7840f58dd3115d 0x35c2380c8a7064b 0x1c0471284c70f7e))) (q (q (w 0x68c29388cb0dfa 0x22d456385570aaa 0x129448d80db1096 0x84c00281f701b2) (w 0x88c02684e481b7 0x1c6656880da8347 0xbc72985850ef1 0x1c6e07880010052)) (q (w 0x36c3a7c4a514b9 0x1de606881ec8ed7 0x2e6c23681e50345 0x1bcc37d87430dbe) (w 0x68e00280f11aa6 0x1de20f2c3d301b5 0x1cb438d47798a12 0xbfc382471b8dee)))) (q (q (q (w 0x1f346a9811f0052 0x1cdc1da42ff800a 0x273c1668b6b0336 0x13412f83770446) (w 0x6cc6a981a300a6 0x139447982ff005e 0x1c5c743846d08e2 0x79426387790e36)) (q (w 0x1da400281f7094a 0x1c64284876b01b6 0x383a12fc21301b2 0x2cec58e8345035e) (w 0x7dc12f88331092 0x97e34880db0426 0x14252811b03d9 0x14a406d825f0ed2))) (q (q (w 0x36217fc0d90a12 0x36c3b480051a92 0x1c340b087348e0b 0xc9c1da819b0e2a) (w 0xb34382846d09ca 0x354c1678b75058a 0x7dc2cd87cd0cae 0x3642848529000a)) (q (w 0x79426382ff0426 0x17e4349825f094a 0x58638c869901b6 0xbc5b582e90345) (w 0x1da40fb85f902c2 0xbfc10980d90a12 0x12940f284c70e32 0x68a0b0c0db04be)))))))) (q (q (q (q (q (q (q (w 0x273c598837706fe 0xbfc0f284c702c2 0x36425287190a12 0x36c3b4821303ee) (w 0x68e1e98b8282c3 0x39aa0b0c0db02c2 0x34fc38c851f1bf6 0x97e109816103ee)) (q (w 0xb3e1678b331661 0xe5c2ce82830705 0x3c420f8b01042e 0x7942638e25059e) (w 0x1bf43a587971b6e 0x158c29388cb0ec2 0x155412f87190ac2 0x7dc06c84a50aae))) (q (q (w 0x84c0b080db000a 0x5840fb8d3e83cb 0x8c3d5425f8426 0x50c2bd42cf8032) (w 0x69c0d4831919aa 0xbbc36289071542 0x2ef412f42ff868a 0x5840fb89af03ca)) (q (w 0x1e9a12fc21303ca 0x98c3c043838046 0xcac2ac8399072e 0x6cc26386571af6) (w 0x2d7c1ec84330372 0x140fb84a50bc6 0x97c0f2816101b6 0x97e10980d90a12)))) (q (q (q (w 0x142412f84210405 0x1406c87190a3e 0x2b0a06cc1e502c2 0x7c3d64161973a) (w 0x20b2101c0190046 0x18d456a425f9d32 0x1a1436286ab0afa 0x1c6428f81e504be)) (q (w 0x68c10981f701b2 0xb8c69d40d981b6 0x68e2368e9c81b7 0x31220f2c0db196d) (w 0x2c8a0fbc1cd0bb6 0x98e011825f803e 0x176c0e486030b4d 0x6ac0d383188867))) (q (q (w 0x1a6669c8dc68bc7 0x176c0e486030b59 0x2a4c1b987e08e0b 0x18a386c1cd063a) (w 0x1aea031c12b074e 0x4ac1d389110cc2 0x331c62581968e2f 0x1d9c09583a71222)) (q (w 0x108421185588e33 0x6401187928e37 0x1d2e5fa8ac88e6f 0x26243b5c3a91915) (w 0x1e2e1d482748ef3 0xc740e28cc31591 0xbc449286be8f7b 0x12940f247bf8cc2))))) (q (q (q (q (w 0x1b6c08e8b4283cb 0x1f861cc8b01076e 0x20065a58c7d0e79 0x208440588358fc2) (w 0x1f844008aca9097 0x3ac42581f7138a 0x3282425c031079a 0x2b0442548ab969e)) (q (w 0x110c2b28dcf0ec2 0x239c2aa855701b2 0x212e25284c31652 0x4a43c985051875) (w 0x24663db8d290246 0x7d248dc5f90d45 0x2c046a883990f12 0x1bdc39680f1000e))) (q (q (w 0xc42aa85571b9e 0x249604680488f13 0xf3c3c48ac11389 0x15bc0cc891903ee) (w 0x136425e82fb1096 0xf3459480eb01b2 0x19ac47384a50986 0x16540e041f78abe)) (q (w 0x373c1828d390e42 0x1a8c34f844b0ca6 0x212e410880906fa 0x20041dc829d0769) (w 0x2466411884f06fa 0x7943f088011071 0x130c0188b291232 0x1d8438c88e7094a)))) (q (q (q (w 0x110c2b28dcf0856 0x212c07585550aae 0x130c59488e70062 0x56a3f0c0d9094a) (w 0x12f43dd80850a0a 0x7943c4480181d6 0x136421588011233 0x15542ab855f0cd6)) (q (w 0x66425284c31652 0x208c682884e9003 0x1a8c1d688dc930f 0xf3c40049999cde) (w 0x130c59480311096 0x1f842b78719094a 0x3ac06c81f71096 0x129426180311652))) (q (q (w 0x35ec46e41f791ce 0x39bc2b786a3075a 0x20843c484430896 0x2ca417d834d1286) (w 0x1e2625284c30062 0x34e418285950bf5 0x261c1be869f0ca6 0x24641a489431b36)) (q (w 0x155c21587610f2e 0xc43c4884b0aaa 0x12942618b2911ce 0x130c0fb83cf01b2) (w 0x1c3442241f7894a 0x112c4cc470d909e 0xc123c4c4a50986 0xf4c38647e18ca6)))))) (q (q (q (q (q (w 0x239c07580d91016 0x1c3625284c3079a 0x544400c06d1ab1 0x11b46bd84e49097) (w 0x130c01882fb1233 0xcba4ccc8e7094a 0x1bcc02b86df0732 0x6824d7c0f11aa6)) (q (w 0xe642c785b10e7e 0x3545808d510cb6 0x36046bd84e5135e 0x163e6a485111cc2) (w 0x7dc5a5870d1332 0x130c01882fb011e 0x2a2a386c8e7094a 0x16a42e888af1af6))) (q (q (w 0x213c56581cd1526 0x23c06c870d1042 0xc41e680eb05f6 0x1c3647384a50986) (w 0x1e243bf87831069 0x10840188d7b0ab2 0x108e25284c30846 0x1c3638684a50ee1)) (q (w 0x129426180311231 0x250c2c7c58f11ce 0xbec04781f701b2 0x239c25284c30062) (w 0x130c1e78b4b0e1a 0x174467d4771894a 0x3641a688208eff 0xe0a386c7710e1a)))) (q (q (q (w 0x211a1c1c019003e 0x11c42d685b30ba2 0x16546a4884508da 0x194c3278305035e) (w 0xdf42fa869f0e92 0x3644058823130e 0x130c1e6808f03ee 0x371a3b8c4a50e1a)) (q (w 0xdf469c83050b2a 0x3b406d82e31a0a 0x1e2625284c3098a 0x7dc06c87710b1e) (w 0x13142618031011e 0x108a2c7cb4b094a 0x163c22589871a0a 0x130c262808f03ee))) (q (q (w 0xeca211c4a50e1a 0x163e1828dc704f2 0x1ce432d81ef0019 0x163c1ba837b0d06) (w 0x2b2c2c68617064e 0x3524236847109ca 0x1b8436d80d9094a 0x185e3c382e30e36)) (q (w 0xcb41cc85b103e9 0x16e22d8c4df0656 0xb8c2c783270c36 0xdd41bd873c8d07) (w 0x3460886830ee3 0x16c42728acb0b1a 0x185c21385110cb6 0xb8c3d286e10e62))))) (q (q (q (q (w 0x20e407681e501b6 0x7dc06c8423109e 0x13142618031011e 0x2b04006c4a50e1a) (w 0x109e3f0869e8847 0x1d246f087631a91 0x2024682837d0896 0x130c2118b29063e)) (q (w 0x7dc00688e7094a 0x3ac38c41f781b2 0x340fb834911ce 0x3ac6cd871883ef) (w 0xc7c0fb8821098a 0x3606c84a5001a 0x7de2ed85ff0b59 0x13942d883971145))) (q (q (w 0x35ec00380d51602 0x32211c00501e2 0x16c606c88170786 0x185e08e83f709c9) (w 0x32522d8cad10b61 0x2c02341c845071e 0x139434880d51d42 0xc400282fb1af6)) (q (w 0x36d425288e70986 0x1417d8d7b09ca 0x239c25284c30062 0x3ac56885b10d06) (w 0x16c6006855511ce 0x1a0e2f187791929 0x1ab2386c3a91919 0x1c344c48ac90c1a)))) (q (q (q (w 0x2a1a356c6c50d0a 0x3a4440a47638ef2 0x1a9c2d5483581b2 0x73464a86831526) (w 0x2fd44c44683869a 0x1a0c44986c50f7a 0x20d41a685e30d0a 0x131426183cd01d6)) (q (w 0x3425285b115a2 0xea46b945b19582 0x1c140d3874a8d07 0xf4c42286c303ee) (w 0x130c1e680d91016 0x108a0fbc685094a 0x10ac37b872d03ca 0x155c2528dcf0ec2))) (q (q (w 0x3641e786a78aaa 0x130c018808f0d22 0x340fb84a5098a 0x20d608e8a8a83ef) (w 0x2404451cbf5133d 0x1fd474486c51233 0x343428ad11126 0x1c34564498783ee)) (q (w 0x26be2a488fa9333 0x285e06c88150d8a 0x1a1436187050e95 0x285c36189af0fe2) (w 0xf3400681f7130e 0x1c620fbc4a50986 0x250c38c49878692 0x2f9a50bc31f1012))))))) (q (q (q (q (q (q (w 0x1e4c4cf8019011a 0x235469483490faa 0x3782563c47f057e 0x2b1c025801f0882) (w 0x136425e816502d2 0x11fc09580eb063e 0xe9c0c981970d7e 0x15542af86850256)) (q (w 0x239c0758a17158f 0x240250bc0d90cd6 0x14f46d94b1d933e 0x267c303894d0d66) (w 0x1b0c3f889550c46 0x261c40a4b23874a 0x239c6c380eb01b2 0x7dc2d8800d142e))) (q (q (w 0x1e9c0138422801b 0x213c6ab81230252 0x3ac33584d91042 0x36425284bd1bf6) (w 0x1d84294855f0a3e 0x1bf439985270a12 0x155c006808f1196 0xac4519803683ef)) (q (w 0x2341d48a51032a 0x231402489d102ea 0x1e9c00b80830396 0x41c6ab81230252) (w 0x350201bc821069a 0x1de45c84175872e 0x37ec01b42b18d86 0x12f40fb84c7079a)))) (q (q (q (w 0x36433584a509b2 0x34294855f0a3e 0xc7c4a98d3e806f 0xde0068529006e) (w 0x7de13a83a91519 0x11a42728a2d0839 0x41c2968d4908da 0x14242528ded1a7e)) (q (w 0x3644a1808f001a 0x3a2c21145b1806e 0x1e0c37a872f098e 0x1114224877d0f02) (w 0x12946a485590a5a 0x23c006850901b2 0x2052211c0370b62 0x643c945b19aae))) (q (q (w 0x5a43658d7f003e 0x3643ea829302ca 0x2fac08c84650a3e 0xd3442546f588da) (w 0x12f408385b10dea 0x46406c866b09b2 0x34211846d17d6 0x1c344c44423806e)) (q (w 0x1bd61bb83b48b63 0x2252397c1cd0efd 0xce40f082010b72 0x35241d3846d08e2) (w 0x34284852d10b2 0x2054211834505de 0x2272399c03701b2 0x3428f87331bf6))))) (q (q (q (q (w 0x272456e4733806e 0x1de43658aa08ef3 0xbbc06c87d5020e 0x11b45f5477d868a) (w 0x23141dd87819a92 0x46409a81f913a2 0x244409d880f0672 0x1df42968509074e)) (q (w 0xbbc1a2800d0a3e 0x25544e8892c8277 0xdc09d477d874a 0x1eb201bc4230e66) (w 0x13944e888c507ea 0x46409281f90402 0xbbc3be83430672 0x41c3b385e3020e))) (q (q (w 0x34fa09dc345094a 0x147c399803705fe 0xde211831f001a 0x14b429485090f01) (w 0x20046a442ff801a 0x142417f811902a2 0x34294852d104a 0x3e409487b085ff)) (q (w 0x1c144cc4423820a 0xf3421189c10d96 0x129417f80eb098e 0x20b43ec80d91012) (w 0xbfe01b800d0a52 0x1424252811903d9 0x34294852d104a 0x1c1438682748847)))) (q (q (q (w 0x59c1e689c10d96 0x147c6a482930346 0x1f6440488250a12 0x34294882d0a5a) (w 0x108e01b842301b2 0x534399c6cb0af5 0x14a441682ff0846 0xbfe01b800d0a3e)) (q (w 0x267c211c2d10189 0x2340c081870312 0xbac0ba8b008313 0xf6c41886db0b0a) (w 0x20943a386c31936 0x129426388390d0a 0x4143d8804b02eb 0x1d9428f80eb01f2))) (q (q (w 0x20942ab85090a4e 0x1e06006803705fe 0x1b0c64d83fd1061 0x9c353874702ea) (w 0x147c09181290f62 0x142429387650d0a 0x20e406c88250aae 0xdc416800d05fe)) (q (w 0x203e05480c49003 0x136425e8083081d 0x1e0406c88090cd6 0x103e4008037105a) (w 0x1a9c0178baf1061 0x5d43618c9b0982 0x155c3b286850e8e 0x3642848527104a)))))) (q (q (q (q (q (w 0x1ec402582ff1072 0x20041498165081e 0x343ec87810a3e 0x1c320bac037105a) (w 0x22644188a8b0232 0x2c72207c6c5094a 0x14246a446a78d8a 0x5d420786a68f03)) (q (w 0x3428f82ff1072 0x9320bac0370fb2 0x19944e081c9152e 0x1f419f833d12aa) (w 0x2b6c3d883cd03fe 0x3ac07c8105098e 0x1c6417fc3490fb2 0x36440484a50692))) (q (q (w 0xde01b81751046 0x1eba0bac12f1269 0x1e02207c0f9020a 0x3429488590a5a) (w 0xb4c16c82748f03 0x36c36c81a29003 0x1394294837d10b2 0x103a425c4a508da)) (q (w 0xd244c383a702ea 0x20543c0884b1086 0xdc00680d90a52 0x2c040b180dc8f03) (w 0xc2426380330db6 0x129406d82e303ca 0x326c42340dd8e22 0x1a1439483fd0d86)))) (q (q (q (w 0x1c644104163909e 0x2b1c0f2c8211b36 0x32dc0b180d90cd6 0x149c3b280dd01d6) (w 0x142400285571196 0x3428f80370f02 0x16141ba8d4087fb 0x326c1738847060e)) (q (w 0x1ca41ed86c30db6 0x213c34284c7000a 0x1c660b382748e23 0x267c0c381830126) (w 0x147c25287108e53 0x1d9406e878107fa 0x142ab88cb0a4e 0x58c01b800d0a12))) (q (q (w 0x1d9406e87810a3e 0x142ab88cb0a4e 0x58e0068509006e 0x5d417b81050f4d) (w 0x4ac1d3891103ca 0xa8c0f2c8211b36 0x149c3b280dd02c6 0xdc00285571196)) (q (w 0x3643c0800d0a12 0x2274361870a82c7 0x1c2e3c0816307fb 0x11243c38cb7098d) (w 0x15662848d490ab2 0x17c43bd80dd0eed 0x129406d85090ab2 0x58c385800501bb))))) (q (q (q (q (w 0x58e01b800d0f02 0x68a385c71d0381 0x102c36c47118982 0x11a42728711098e) (w 0x14242528d4908da 0x14b40b180050abe 0x102e01b837d001a 0x1c46427851f1c71)) (q (w 0xfd43538899108d 0x15f424187110832 0x1f74205884f0d8a 0x1c4600681630a3e) (w 0x1c442058d8703c9 0x202a0f2c16301b2 0x1c4606c88211b0e 0x157c006840b01b9))) (q (q (w 0x79418f808f02c6 0x1f46f9400d806e 0x350c33083e6806f 0xf4c6fb40dd871e) (w 0x164c340865a82c7 0x58c5bd41e58dca 0x14a42528df707e2 0xc1c54181e482c7)) (q (w 0x13820f2c4c70612 0xd0a1f3c4a51a56 0x213c41c81070efa 0xd0e4a18821100e) (w 0x102e40589531011 0x157c33584d91cf5 0x1ec40ff890c8b27 0x208c694810501f2)))) (q (q (q (w 0x19ac26c84bd0b26 0xd0c20581190abe 0x20e21a1c1191286 0x46426c88211cf6) (w 0x1a1449d88088817 0x157c3358e7a8b27 0x17d43d988308d03 0xbc2cd859d0b0a)) (q (w 0x147c00284c11aa6 0x1b0c47d8a710fb2 0x129427080550e8e 0x102c2c986810236) (w 0x14a41a1866b0abe 0x4641f3851f01b2 0x12f426c800d118e 0x102e054818e8687))) (q (q (w 0x164e0fd80af00d5 0x1541f381630685 0x129400288c709c2 0x5941494163801a) (w 0xf9e241841e8687 0x1a06252887f0989 0x136425e8e7b1029 0x8c432547478cd6)) (q (w 0x5442ea861d0b92 0xfd420f88470906 0x8c609d86cb07de 0x8c440587791551) (w 0x3ac2608dcd0052 0x25ac28f8055000a 0x8c608c80d91286 0x202c55481070ef1))))))))) (q (q (q (q (q (q (q (q (w 0x17442e1477792d6 0x211c54989d10c56 0x27141fa81cd192a 0x1ddc4b583ef0276) (w 0x8c4263810701b2 0x46406c84a51286 0x33ac20f413b8a3e 0x4640a8806d0463)) (q (w 0x1b6c01482308eef 0xfc46da8e87129e 0x1d1c09d811b0463 0x15408c800501b2) (w 0x147c46384a509c2 0x1ec209dc6810a4a 0x292c0418d1f05ee 0x208c17f876702a2))) (q (q (w 0xbfe40484a51286 0x149428f80050461 0x4ec41682ff0236 0x46427080550d02) (w 0x4ee06c84a5118e 0x36446381190e8d 0xbfe2e885a88463 0x20844df86ad102d)) (q (w 0xbfc45746818faa 0x2b2c0e683f51526 0x16c43de42ff879a 0xbfc1a685e30d8a) (w 0x13840758681069a 0x231c08c84c50986 0x4ec06c84a50462 0x13822d8c00d02c6)))) (q (q (q (w 0x18342d585891496 0x130c1e689c10392 0x20e406c8809094a 0x231c08c870d1592) (w 0x1f6441688390d8a 0x340b1813b0b62 0x1b1448389988b63 0x1dda340c7d51042)) (q (w 0x464340834d05fe 0x3a4408380d90a3e 0x129411888c709c2 0x16c400681630276) (w 0xbfe38686a68463 0x20e436288c70232 0x147c11887d9105a 0x58c006813b0b62))) (q (q (w 0x131c1738db48277 0x8c63a484a5060e 0x38443c483f11d0d 0x8c406880ef0db6) (w 0x15406c885906fa 0x129427083fd0b63 0x3409d8163118e 0x34a401b840e87fb)) (q (w 0xde33584d9097a 0x2252340c37b1b95 0xfd412582350b92 0x12f4075850502a6) (w 0x36440a866b09b2 0x1b944d2423587de 0x36d401983f50a1a 0x131426382a703ca))))) (q (q (q (q (w 0xb8c08d8037046a 0x138402a85b107fa 0x216440a88c70232 0x58c00680d9094a) (w 0xdcc48b40378276 0x2b2c43188ae82c7 0x92e2a482fe846b 0xfc46da8e870985)) (q (w 0x3b407786db094a 0x141be87490462 0x1b14125423180aa 0xbfe3ea88210497) (w 0x175430e82d90c89 0x201c3868ac91b82 0x2b2c0e4877e87fb 0xff428f84c3079a))) (q (q (w 0x201c365870d1592 0x46425283f5115e 0x92c64d87f887fb 0xff434286c507ea) (w 0x46406c823105fe 0xdc25284e101d6 0xbfe09d800d118e 0x1c421fec01f0e6d)) (q (w 0x231c25284e10462 0x16c609d8037001a 0x213a167c01f059d 0x58c36c4235846a) (w 0xfd411a851f000a 0x131c262805507de 0x138411885b1094a 0xbfc01b800d118e)))) (q (q (q (w 0x36ba01bc13b094a 0xc1c0f2803306f6 0xdc171811b054e 0x8c417f84c5098e) (w 0x1446384e100aa 0x3406c84a50276 0xde15081f4801b 0x54209dcd511602)) (q (w 0xd0a0b1c07d0252 0xf546ea41e58246 0x106211ac3bd0463 0x840f242a7888a) (w 0xd0e140830485ff 0x1b3c1dec4930af9 0x255436e8274888b 0x176c2ff82ec8b63))) (q (q (w 0xa4413a42ed985e 0xc1c13f81c08d4f 0x16d4454427f8612 0x17a42f381e10402) (w 0x1b6665588a08d5b 0x179460388a910c6 0x3440d85e90bce 0x1cbc450471181b2)) (q (w 0x179c60388a907a6 0x364006881b0bd2 0x3ac144472f879a 0x1cbc5c184c71142) (w 0x17a42f5865b05c2 0x20cc25280d91036 0x206c419834d001a 0xcf2144c00d01b2)))))) (q (q (q (q (q (w 0x1ab417087110fbe 0x17ac32d82e31092 0x206c14485e9094a 0x3644a3800d01b2) (w 0x12942f5865b05c6 0x3600682890bd2 0x171a06cc12b0739 0x140c0aa42898aba)) (q (w 0x93414389548abb 0x46446346ad8672 0x1cbe42f8aa88e23 0x131239bc09702fd) (w 0x175c33947478a52 0x1d9e0e489e88baf 0x9340fe8a8b1159 0x231404189d105a6))) (q (q (w 0x48c094886f0396 0x21ba3bbc1191006 0x17123bcc1230252 0x2ebc456477d8c42) (w 0x6bc121822b0efa 0x198c120831913a2 0x21bc179816501d2 0x41c0b181510106)) (q (w 0x14dc42b42419006 0x15ec6bf84930eff 0xf4c12047818afe 0x1b2c3c04241801a) (w 0x125424d88568f0f 0x342528776892b 0x9d44dc89408937 0x90624d82408eef)))) (q (q (q (w 0x93224dc1991399 0x1afc04182b90566 0x19840b183a910de 0x41c18e831913a2) (w 0x22940e68803077e 0xfd445642b9801a 0x544041886e8f13 0x90415c416382c6)) (q (w 0xae603d8b188483 0x30ba3d9c38f14fd 0x176c2d347bd8d9e 0x27a413a47df8bfe) (w 0xab44c48af71522 0x1eaa425c25304ae 0x1b4433c485f8246 0x358c12046798bbe))) (q (q (w 0x218e4e887768483 0x21fe041807d0f4d 0x1e7a44cc02f1af5 0x35942d348c58246) (w 0x274418e48e78b52 0x147c4df48fb820e 0x24b61d48cc8920f 0x212e0e689591095)) (q (w 0x16a42d380451ac9 0xbc40e28274926b 0x274449dc317063a 0xae616b82b89283) (w 0x1ec24a3c1ef0b69 0x140c33c49538246 0x14dc2a380228cf3 0x261e2948c8292b3))))) (q (q (q (q (w 0x20da4d2c1990f71 0x906120800d1ac6 0x240a4e6cb690985 0x90600682410426) (w 0x1224f4c16910ad 0x29543bb4a17812e 0x18bc35f477793a2 0x29c65e48ac8945b)) (q (w 0xf2a53fc483182d 0x212c3ef808300fa 0x212e0e683bf0bb6 0x1dfa548c62915a9) (w 0x256412f477f8a8e 0x330c4cf425f8a6e 0x131c180859a952f 0x4a41ab4aa18cb6))) (q (q (w 0x200c0f2816286af 0x7960f0832c82c7 0x344368db513a9 0x2b6e0198aea958f) (w 0x333242fc12910bd 0xdf44528add87a6 0x1b2c44d82411172 0x396c3c44af7801a)) (q (w 0x129408c84e507de 0x126c3e747898bb6 0x14140a980851633 0x3444d84d9097a) (w 0x1e24594ca0b01d6 0x226c1be852915ee 0x1b2c120800d1172 0x2b761be8adc8f13)))) (q (q (q (w 0xfdc34c4af78482 0xb8c50580ed09ca 0x141098af7108a 0x9041be81190a52) (w 0x1b1c3c44b31894a 0x298653083c68f13 0x2cce65b8db91195 0x131a5afc3971bc9)) (q (w 0x12941e986171666 0x2da625289bf16c7 0x904427887116c5 0x8425b1c4a5137e) (w 0x95c1298ba1855a 0x2f2624d87c8977b 0x84c6a2811d0d31 0xdf450580ed05c6))) (q (q (w 0x331c5e485290482 0x9041be8a0b01d6 0x149449146998a52 0x39342fd4bc98a5a) (w 0x2f9e1a4871697ab 0x27d42e14beb8f12 0x326c30e87850cba 0x16346a288ad0baa)) (q (w 0x2b0a60bc00d09b2 0x73c5de825705b2 0x20c60b88a50bb6 0x3440187790252) (w 0x3444d87890232 0x2ef40a48780977b 0x2fac006889b0f12 0x1b761d086dc977b))))))) (q (q (q (q (q (q (w 0x131c075890702c5 0xfa438288a507a6 0x35fc25284bd1bfe 0x215a60bc00d1136) (w 0x15f40b48c498926 0x312e6bf88030526 0x19244df86031149 0x147c3bf85710c46)) (q (w 0x200460b814d1896 0x1b7413a84a50f0e 0x34401889b0e1a 0x2b1a3c3cbbd0f12) (w 0x3b427288c70aaa 0xdf425281191416 0x2ca2563c5290482 0x14a42af824106fa))) (q (q (w 0x3445c8787158e 0x160624c85808f0f 0x1e1c33cc3510cf1 0x2ca60b48180958f) (w 0x46426389a11605 0xd441e98d4507ea 0x1e1c57b84a5112a 0x26841a88a469343)) (q (w 0x177451e49a18f0e 0x19ca57bc893147b 0x28f44224b038bba 0x1a645818b30947b) (w 0x23c3c3878906a2 0x1e1c4d08af7147a 0xd442eb46998f12 0x1e243c386991343)))) (q (q (q (w 0x227234ccbeb158e 0x1a645f58ac716c6 0x28f458188a6947b 0x1a643c3878906a2) (w 0x1e1e3968dce8d33 0x34323c4c6650b95 0x6645e94a3d85c6 0x34a403e8d90958f)) (q (w 0x14144bb877902b2 0x1a6426c84bd0d8a 0x1b1444d4977801a 0x1f3a57bc00d0d32) (w 0x2da2598c085158e 0x9040068b6390da 0x2cc4388815296d3 0x8c459984c2977b))) (q (q (w 0x3b42aa8557094a 0x2cce12084a50c2e 0x2a2c6e7872d0275 0x185c4a783cf0462) (w 0x344368213094a 0x131a5e9c5550aae 0x2f4c08e811b0462 0x21b42ab85551666)) (q (w 0x54a118c00d094a 0x3ac5de4b319662 0x1c7413f4bbd801a 0x46c4a783d50da6) (w 0x8c45de88c7023a 0x2bdc2af850516d2 0x1364109886d097a 0x344bb894905c6))))) (q (q (q (q (w 0xb4413a42318482 0x38640e042d785ae 0xd2409581629293 0x17c42ac41638a92) (w 0x1a4412084a5137e 0x1dec006886d0d32 0x58c4268617196e 0x1a6412084a501d6)) (q (w 0x17cc006889b10da 0x2ce45b1884c82c7 0x90400682310d32 0x1566463816382c6) (w 0x92a2f8c9f50b95 0x226c34c81191006 0x2cc23bdc559001a 0x231e2af84bd0a0a))) (q (q (w 0x231a0cfc397033d 0x3426c80eb0232 0x58c3bd85590be6 0x22944d7889a82c7) (w 0x3434c81630462 0x1a1440189188ab3 0x21344368b328ef7 0x156411886991672)) (q (w 0x18344894559801a 0x1b744cf8275118f 0x156426249198e1a 0x1a64252877b0a3e) (w 0x189a2acc00d0462 0xe261c4899f1002 0xe245dc88011a29 0x24621c4c5db0bfe)))) (q (q (q (w 0x200c34c85590e22 0x340b188a50462 0x8c634c86c102c7 0x1f7442f81050311) (w 0x140c2bf4189810a 0x2a8433d89cc8ab3 0x1c4625283d30b0a 0x246629a8545059d)) (q (w 0x253e5f389a1108d 0xd4458187111089 0x58c120894f17ce 0x1aba4a7c2310d32) (w 0x175c44a4977933e 0x224a4d0c351184e 0x1c441a88c271606 0x267c3eb49a19342))) (q (q (w 0x175c3fc892d07a6 0x364c4ab492d86a2 0x58c1188351125a 0x2ccc45d492d8d32) (w 0x2684252831f011e 0x58c118894f125a 0xc1a496c2410d32 0x129449684c51262)) (q (w 0x904118894f05c6 0x1f7a118c6990d0a 0x4c1f44699834e 0x24b623a857c8fbf) (w 0x227a498c48f1531 0x30aa4a7c5d30bb2 0x1c1a4d0c0210356 0x167e18e8cc50b3e)))))) (q (q (q (q (q (w 0x167a383cad1105d 0x29a22cfc34f020e 0x1a1435c89af8c2a 0x231c56449cd87ea) (w 0x231e57783a91312 0x9d2222c44513d1 0x1942e349e9815e 0x187c21f82749543)) (q (w 0x1a1c3448a1f0c42 0x188630286070cba 0x181c57bc3a104e9 0x289e5e781a5144e) (w 0x2cc630382870c89 0x333a529c2d514a5 0x2cce4cf83910c4a 0x17642c48b6518cd))) (q (q (w 0x1a14451891296c7 0xa142d348a38bfe 0xab43234285990e 0x18c63188a2296cb) (w 0x2da63668a3f179e 0x1aac599853d1341 0x162c3428b690c62 0x13643668a3f0ba6)) (q (w 0x1fd45134631897a 0x25844df49a18d9a 0x268448986cd0c42 0x2402310c6cd094a) (w 0x240625289bf0a3e 0x27343c5c3a10f15 0x24043fa8845113e 0x240648986cd0c0e)))) (q (q (q (w 0x2a5a310c6cd0c42 0x25861b98e7d0fea 0x258431085d31201 0x1f5c41746218d9a) (w 0x30dc32247d79382 0x2cc41b18275055e 0x1fbc30e81a50b06 0x2a2a3f7c6cd0ba6)) (q (w 0x20c46398a731132 0x20bc411808f094a 0x20bc4e087d70fde 0x188631886210fb2) (w 0x20f2318c549122d 0x1b3455f47d786e6 0x228a3f7c5d90bfe 0x1f7445148998ff2))) (q (q (w 0x16942c185b69147 0x129445181eb13e2 0x1b342ec851f0bfe 0x176451f889907ea) (w 0x17fc3f38b630d9a 0x25540cb4899897a 0x188644c86209147 0x2a5c3ea86cd144d)) (q (w 0x1b3438888190faa 0x2cc0c848999012 0x154429e899f07fa 0x317c338814902f2) (w 0x205c2ec87e70fde 0x1b3431087d51132 0x384c5bd4621897a 0x22c41e984a51b72))))) (q (q (q (q (w 0xf4c3eb47e790da 0x253422281828faf 0x152436780eb0fae 0x129472087e71136) (w 0xa340238ce2888b 0x162464385a50b4e 0x244a3ebc5ff0b9a 0x1f9e22288a50bfe)) (q (w 0x5523f7c12b02a5 0x139408c877b02f6 0xfd43f38b3906a6 0x229425287d7115a) (w 0x141441b881f088a 0x1b0c26c8621097a 0x22942a4891e82f7 0xd623bdc6cf088a))) (q (q (w 0xd6625284c7079a 0x3ac54581191895 0x321c2e688ad06b2 0x15241c88c2f0cba) (w 0x111445285ff094a 0x207c0bd877b0d9e 0x31620bdc621106e 0xd2c33a43598b9a)) (q (w 0x188614b817e888b 0x56233ac4890ad9 0x1544355477b8256 0xe546f547d78c16) (w 0x9d430886b28fcf 0x18ac5334611933e 0x240604a84629133 0x278a48fc1b10609)))) (q (q (q (w 0x146c25d4961820a 0xbd44d3837101ce 0xdc6037822281cf 0x17c228dc07910dd) (w 0x268605980af057e 0x37424d3c109136d 0xd240ba49b785de 0x217e095885e82eb)) (q (w 0x32624f1c6c51709 0x6b434c4a278d96 0xf061e089848d33 0x37324c2c27d16c1) (w 0xd240314a3f800a 0x25062f1894080c7 0x24ea425c34d1095 0x1b0c599493b97ae))) (q (q (w 0xe762f1839c94e7 0x2ed24d0c2b71341 0x1c09d4a9783de 0x268e0db89a28277) (w 0x168c64280131809 0x1984358866709aa 0x45418e854f062e 0x13ec71d45a3871e)) (q (w 0x1efe0d587be957f 0x62217fc0f905fd 0xd3c00541898256 0xe9c636400b82f6) (w 0xbbc1a386c11546 0x2eea598c00b02f6 0x231c4224b338742 0x1a143ee8be915a2)))))))) (q (q (q (q (q (q (w 0x99c5dd4b618d82 0x1fe43428bf51312 0x167e1c7859e96c7 0x1b041a7895716c6) (w 0x2cce1d48b3296c7 0x167c5b4c6850fea 0x1b044e6834f12ae 0x167e5b08b630be6)) (q (w 0x1f542f988c7102d 0x2c59886c10b3e 0x11d42e1400b82f6 0x278c48c8c908b3f) (w 0x255e45082309233 0x255a11ec23d0015 0x2c2f9823d0bba 0x8f633083408017))) (q (q (w 0x1c3413a899f1711 0x2c724abc6c30dba 0x58c0bd49cd8ed6 0x16c2598c00b1162) (w 0x5822d8c955153a 0x1d8c45241618d86 0x1b0c34288030be6 0x1a9a005c00b1662)) (q (w 0x2acc18a891304ce 0x64a18ac3451546 0xbbc18a45f382d2 0x189421f8ac8862b) (w 0x1a9e36089830c46 0x2eea1c3c38704cd 0x3ac2f186851986 0x260e1a783870d82)))) (q (q (q (w 0x178c4c186c1118d 0x5ec00580eb069e 0x178e1d48a2c8017 0x5ec4528e331bf5) (w 0x1b0c3b148c78016 0x1cba3b1c8030d0a 0xd1417789b713c2 0x1fc0a9472f9006)) (q (w 0x5ec3b188c69307 0x18a450f400b8016 0x27620bdc5890b9e 0x1b3c2a4838f159a) (w 0x22a438888a08b9f 0xd442eb8b030462 0x2c120800b0d82 0x17942f486d88baf))) (q (q (w 0x1c464c4893a8db3 0x175c45881630015 0x58e22883e88017 0x2502005c00d0015) (w 0x2c2413a45d7820e 0x6b45cc47639312 0x4a44a948c78352 0x254e2598a129277)) (q (w 0x276c18581bd10a5 0x14e42a583fc93b3 0x284e02184d693b7 0x21ae342886b11c9) (w 0x287e0468113030d 0x2192516c0ab032d 0x9d254ec5350a8a 0x26142cc42af855e))))) (q (q (q (q (w 0x2b3622883ea9567 0x280a581c2e5060d 0x15c2734a038202 0x25da584c11d065a) (w 0x8c1e24b318a9e 0xf941ef843f003e 0x8c1e484d496c3 0x10fc00f8019177e)) (q (w 0x2dee1e68d8896c7 0x61c04681650f41 0x12c44ee4bb58306 0x224eec54f0d0e) (w 0x23c17181b70362 0x29cc4a64009863e 0x2ef625584e29773 0x1436986f301e5))) (q (q (w 0x2f4c017830497a7 0x2f9e2568de897af 0x2f4c70d84ad09c5 0x1fbe01e87ee97d3) (w 0x10142e5847f00d5 0x3f408687ae97d7 0x30ae03a8222982f 0x2c4a61bc0a5018d)) (q (w 0x15042bd4b13823a 0xc2a625c6cf09fe 0x25f60db883d12fa 0x25d22cfc59f0c8d) (w 0x4ac4864c5985c6 0x23e605488f898cf 0x19a2636c3a1195d 0x6ac0d6843f0962)))) (q (q (q (w 0x321421b86a6990b 0x1a144358cc91a06 0x1a9e2a78cc317e2 0x340a642c6231445) (w 0xce2643c6850752 0x29bc4ba4c6b98d6 0x2d82537c2e30466 0xbb661782ed0d0e)) (q (w 0x166a617c1e50b8d 0x22ea645c1b907ae 0x12c456b4c8d8956 0x32bc44a8db30b0a) (w 0x1fc40848c87034a 0x224c47285f517e2 0x152c6d94ad78a9e 0x9d22a5c2ed0a72))) (q (q (w 0x1a243b388010c4e 0x189e2ed85ff0cba 0x1af2344c72d0f39 0x189c176472d990e) (w 0x81c20285ca85db 0x140422242078c5a 0x1fc41c4854a8c4f 0x152e21f83c88713)) (q (w 0x9d424986070c91 0x321c1d08a9d1002 0xe863f4876b0d7a 0x1d8a316c6591515) (w 0x182c4324763920a 0x7ac493460b8d56 0x1aa6354872c8ecf 0x1f54354854f11c9)))))) (q (q (q (q (q (w 0x32bc3b58af68d53 0x1abc30389db0e5b 0x31fc30a86a91226 0x1aa63428a6f0faa) (w 0x37ac53483951ac1 0x1aa6354881707ea 0x1e6c0f38b570c35 0x1b5c5588c7f1176)) (q (w 0xc2c32c80d50062 0x17d4489837312ea 0x395448a8cb516a6 0x31fa06ac585036e) (w 0x202c212c3a7084a 0x2ce442240d581aa 0x35635480d51003 0x1aa640c87fd12e9))) (q (q (w 0x325c2588b850405 0x1a142c586a905c2 0x1f34370458b97e2 0xb9417380311736) (w 0x25d441e830b0cb2 0x162a354c1b71676 0x162e06a86851936 0x3542c585ef113d)) (q (w 0x162e4a8880881ab 0x162a3fecb330d79 0x31b4101458b9c62 0xac43b585391776) (w 0x2fc434287f91062 0x162c472cc9b0407 0x14e4158458b8d0a 0x20bc5b48caf16ee)))) (q (q (q (w 0x14e65f8858b0fea 0x1ff2212c4251045 0x185463f458b8d0a 0x1f722c5c58b0ffb) (w 0x14e4212858b1672 0x35434288e501aa 0x211418a882e884b 0x35429c84250fea)) (q (w 0xe6416283b681ab 0x109603a8cee862b 0x1e6c57a8bb10c35 0x162e5158b528a73) (w 0xac2472cb751385 0x78411e49058fea 0x3542a78c90924f 0x254616a827481ab))) (q (q (w 0x3624edcbe717a5 0x35206cc10f068a 0x367429840d58d86 0x28ae03c81508a63) (w 0xcda57bc3951601 0x139219bcd0717ce 0x12142b64b33895a 0x195445584e69677)) (q (w 0xe725b4c8bb07ea 0x179c0ce4b85868a 0x7bc32a84ab180e 0x25b20f7cc531176) (w 0x1abc1b98bd797ae 0x321e59b820298db 0x31b2388c34d0e21 0x153c34282e30016))))) (q (q (q (w 0x1b0c1718b0917ce 0x122c24281ee98db 0x24f464383f515be 0x31b4002800b0a9e) (w 0x1dd451441ef8d86 0x22ec5b484ab0e56 0x211c3fc8a728eeb 0xdcc1da8395034a)) (q (w 0x1a443ba86850d5e 0x7bc06a82130016 0x1b0c2b5851f0ada 0x1eec0c489568d5f) (w 0x217c644406380c6 0x6ac00b81a90fba 0x1b0c2a7886b00c6 0x35435780638332))) (w 0x694454418983de 0x3df 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,17614035657403322253988199937570127876),(5,16979255381),(6,8120885333),(7,98967322140813),(8,1805979735667294212),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,981897982155816976),(27,10847144917140509089798),(28,846777897163235461),(49,9335011860932905582625),(71,1491011),(79,119989023840511190087385094),(86,7674777876554807648392),(105,10404378035472652779547),(106,139102516478039),(108,117110270763170),(109,391858251249393671),(110,139103321890985),(112,120411020517526),(115,619038331847659695132846284983),(157,10847144930335655264275),(175,54431530385428),(176,139103724544162),(177,116562259910788),(186,104465886945415),(189,136904701681871),(196,1139527810223423575),(206,33551602609416438540681262),(207,1819512527802261548),(208,224307217989731),(209,6375989316),(210,16980435134),(223,10773132750418941878276),(224,10773348923201055662084),(225,10773348927599370608644),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682631049348),(242,91812912316438),(246,2150173131189928879590152545517590),(247,139100972474470),(249,10846928735012546469894),(250,10847144907794660253702),(251,837764099563765895),(257,9445872502903147380788),(259,1040455772629491847),(261,819750800968704134),(262,1035927981531660455),(263,1035923583082487942),(264,1035927981531652230),(270,123709823844559),(280,92915846799445),(281,486445391383273513),(282,32039855016569794759639046),(283,56631426015279),(285,959370087072440498),(286,1130507972356915350),(288,92914571714612),(290,68723637919792),(291,67627347927127),(292,7969961814929762992278),(293,139103321735318),(301,131406002446470),(303,8302030241950336450612),(304,127558852821190),(305,981897982156111924),(307,8412562077158187901096),(308,3726656680788855595061),(310,138551150149807),(311,119989097627488584571437060),(312,1153060607526371541),(313,56630687752199),(314,102266259734690),(317,454889953395015685),(319,88255274419400942389723140),(322,71335183677961894102442152),(324,8560329705974331129990),(329,990880988799352980),(337,2072759),(339,51132458647620),(341,8032106581893267862889342724923406),(343,860289795288826018),(344,139102986346658),(348,95119098388615),(349,10256777048639016419346),(359,981897982156128310),(363,837766848812695697),(367,1842030525804879918),(374,633901773933502296321089151138),(382,1297089471992569865),(383,1802387),(390,10939580516),(391,55531914371117),(394,30239724216352),(401,441397847418920998),(402,9298190405637694103591),(411,15089860038491833032708),(417,490925348289396781),(426,16980385982),(427,138548599619708),(428,129757876101284),(430,262474118076930293647676858374),(438,124258908332187),(439,32988100558865),(440,26391030841351),(449,1135026966690889852),(451,9335079424828760301736),(452,77380587539285038480040032),(454,16980025506),(462,828762948898046100),(464,77380587579817984815079508),(465,101167352111254),(477,80273342496835),(478,140752589652175),(479,125906229469331),(480,32039670540121858879045636),(481,16980418741),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(494,11953940565911115702276),(499,14026309640),(500,116561924366468),(501,125358017388676),(502,125358554259588),(510,981897982156013608),(511,12027736550504854511622),(516,126458200178887),(517,855780146803818641),(518,126457663250566),(519,123155302629472),(522,14610298722576773791788),(529,6457121613859492298888),(530,2751758353),(531,563000534983155748),(532,139104932790456),(533,15053020595190753755202),(535,923326993851793540),(537,125909249401001),(538,932334193106534532),(540,1139534412930908308),(541,986377388634980484),(542,441403896880578610),(543,119860593524899),(546,140754200232119),(551,2287666511357753499685),(559,130307229155533),(582,563003284902903825),(586,9150598490336890331256),(589,6510313489),(605,981902380739747986),(613,136904768684215),(631,972895731106496695),(647,52232909922324),(653,9150242665829321703544),(663,1008906931979452512),(664,307041169708493863709275947074),(668,14462711280078936195113),(677,65894242622850078675615876),(684,140754200305872),(686,1121520014622638228),(704,1153045214430691533),(707,1040449722765156487),(709,4058770141607484596265),(711,2028404387190916764624879892971526),(713,7305698876042572267655),(719,71939794175235349114642608),(721,139102516609205),(728,824253300681654417),(740,127558852591782),(743,9335079445719279796372),(747,101167217885353),(753,16778911919),(758,53330475032593),(759,17181941991),(760,71939609680763667063554182),(761,14698397846),(765,1639370194458083372),(766,1639378441399271468),(773,5192923331761019356561456697557076),(776,77380587498742194661343394),(777,1135037413527748780),(779,47834259185671),(780,201218077802542),(781,201218077605934),(784,1067456477390913684),(787,140754200207543),(790,56630687719446),(792,16980385980),(826,436900846203306001),(828,16711950505),(832,55528894382125),(833,16779108527),(836,3006759),(838,1949883),(843,1297089473267761168),(844,139103590228131),(848,4612235513113438953532),(851,140754468937941),(852,30528586976008776435769385),(854,3833831032339546779526326211854472),(873,1751936540138848260),(874,16779165879),(875,1769950938648330244),(876,15301697621),(877,1787965337157812228),(878,1532054),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,7748447747163028619411),(885,3318025),(886,3318029),(887,3350797),(890,68723637968928),(891,3252501),(893,3318037),(894,3350805),(895,3186967),(896,9297717514482680668199),(897,8080619758073133826195),(898,125907236135081),(899,8412525996127856271412),(900,3350807),(901,14315123785353289572356),(902,17181302934),(903,3318043),(904,9334867748498441519252),(907,17181376695),(908,95669055668379),(909,192420978090061),(911,3219749),(912,3252517),(913,123151745204276),(915,3350821),(916,9335043388883439091857),(918,140751381299362),(919,9150616485492067303544),(921,15101296856),(922,1769972931565568044),(923,846771848037433477),(924,1783483730447679532),(925,563003834994483255),(926,1819512527466643500),(927,1842030525603495980),(928,15973753022),(929,14352044320389790793794),(930,14499618272979467206722),(931,563003285440184340),(932,68725584339004),(933,140754266980514),(935,563005485268787285),(937,68727664844845),(939,3252549),(940,3318085),(943,3252551),(944,14942340130748496445506),(945,9445872497403442348194),(946,14610298737421724516418),(947,3911173669917072728105),(948,68726255427661),(949,2097327),(950,262472305868950137102397882384),(952,1819512527668027438),(953,391858252256043027),(955,8117382639633141235857),(956,136349576364152),(957,118759605330056),(958,1044962122311000230),(959,1117016417478754424),(960,1153057859149955192),(961,3318111),(962,1135034664748851407),(963,89162190343223924555874370),(964,1071983718196207782),(965,12819202210),(966,66498890031610684440100996),(967,80273342496875),(969,756685010740740136),(975,1026900988382969956),(976,954843394345042004),(979,1134987379439861884),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(983,1008886589873487968),(984,810728206269186100),(985,139100570427556),(986,54429382639636),(990,1139548160047980764),(991,104465752809644),(998,391858250309730311),(1001,60480052510807),(1003,1153060609606852813),(1005,1026939476591943827),(1007,116561924366471),(1008,67623992074276),(1010,567041827846159105529970335794),(1011,860244157368016937),(1013,68726255394893),(1015,972885833689497733),(1017,68725181653069),(1019,454893802491289620),(1021,855786745887121574),(1022,131398552559703),(1024,1153060608129400886),(1026,77380586962747861326274601),(1031,792729751416569992),(1038,1139510773430386742),(1043,454900949786730532),(1050,463918595878346759),(1053,120960709206197),(1054,454900949786730537),(1061,139103590326441),(1065,2150098844208105591415719610859524),(1067,1117012568181407864),(1069,887309742778802308),(1071,10134519862),(1072,423386197419933718),(1073,99517480665250),(1074,981901280825409620),(1075,100617462005910),(1076,9445804950009323200717),(1079,1116972980930379896),(1081,828761848245551251),(1087,1135000024628928636),(1094,68726724984891),(1100,1044962122512392367),(1105,824253300681654414),(1109,88859848212345678522023959),(1113,7969952807730374058131),(1115,32038969451241121964507145),(1117,56631157776466),(1118,56631425835015),(1119,1139548160517644476),(1120,101167217877125),(1121,855785096552554646),(1122,1026903737162039396),(1123,15571148963),(1124,95118830026900),(1125,123314344747336099095494722),(1126,108313439240333),(1127,56630687858696),(1128,463909248217432086),(1129,56631157776406),(1130,131401304367238),(1131,1071984270166614182),(1132,17181819091),(1133,6789226075725002719382),(1134,67624126308374),(1135,423386197889835030),(1136,1130524467246309524),(1137,34088551882774),(1138,17614360195764021198591595850531774470),(1139,8560320698774942154884),(1140,14497276114),(1141,103366240919692),(1142,116558367064148),(1143,8707854093673298853940),(1144,1067469668241670228),(1145,60480052568134),(1146,990910679573217461),(1147,51682885673030),(1148,855780697969049745),(1149,828761848916770978),(1150,32040039506532928642973762),(1151,977373484559269928),(1152,8707854109071898083473),(1153,101712879058984),(1154,1139536064815734884),(1155,121502813560914),(1156,50583239294981),(1157,139104932921560),(1158,101167352037526),(1159,55531511914532),(1160,101167352135830),(1161,140754468831420),(1162,463926291520200745),(1163,139103322210492),(1164,1139536614907101238),(1165,563005484933021741),(1166,101167217688712),(1167,270245118056177705),(1168,20771337609745775726571586984662646828),(1169,262470492037476332793191841836),(1170,7231862348606625349765),(1171,1130507972356784167),(1172,103366442524819),(1173,959370087072440467),(1174,1153045214430617799),(1175,1130524467044843668),(1176,53330877685777),(1177,828762947891413139),(1178,8560320698774942154901),(1179,88255274414892394825711620),(1180,959359089606967336),(1181,98966181019700),(1182,9999908916),(1183,1139529467276443796),(1184,828761848916811924),(1185,101708449873960),(1186,1040432681274646664),(1187,495452590436704303),(1188,262473513614020486333089488900),(1189,1153060607593390268),(1190,140754468577468),(1191,136904834859108),(1192,837766849014022289),(1193,959364587232329875),(1194,105015642783906),(1196,123709890871443),(1197,1639370194458026028),(1198,950360688727212182),(1199,1139534415481462938),(1200,120958896709765),(1201,46733808001044),(1202,8389484597),(1203,137453719216275),(1204,10134519894),(1205,101166009729078),(1206,32989040254996),(1207,70126147096801536703266948),(1208,15973638334),(1209,136901613240372),(1210,454896551270432809),(1211,9445872513898734010530),(1212,99517681909905),(1213,1017933926738911410),(1214,66498890031566697129222185),(1215,90712930852902),(1216,13221101638),(1217,972859992817410181),(1218,4575283464424686755886),(1219,563003285574426692),(1220,1139514621721690274),(1221,959382182505381981),(1222,310770916827136005),(1223,8523368657781697724548),(1224,32989040255012),(1225,67627213692964),(1226,828762948898160788),(1227,16980336855),(1228,140749032407190),(1229,495452588020785190),(1230,34088551882790),(1231,139100905914530),(1232,1040455773099253903),(1233,463926290647785513),(1234,810727104273874977),(1235,10000318548),(1236,71335183677961888196108370),(1237,454892702644117542),(1238,16912310364),(1239,1076416940488450089),(1240,68723033915412),(1241,77380034150470326601253037),(1242,1153052362061512877),(1243,125906363785349),(1244,138000387637410),(1245,68723033899040),(1246,55531511914516),(1247,55531511914578),(1248,1026919676791791668),(1249,17614360195764021198591594200123359236),(1250,1026920776303419446),(1251,563017029335531597),(1252,1031425482020004013),(1253,130300517498972),(1254,140754468700322),(1255,563009333827764284),(1256,103915996954786),(1257,68725651431484),(1258,563000536661000252),(1259,55531042111558),(1260,262473816140686350512724017158),(1261,28412966872745217745797124),(1262,16980336853),(1263,14765744338),(1264,828761849185280148),(1265,16980385999),(1266,68725986926624),(1267,1126004373065261234),(1268,837764099563708551),(1269,436895898602676292),(1270,563003286044188704),(1271,15973703870),(1272,108308070047826),(1273,140754468847806),(1274,117661570228358),(1275,30240126844950),(1276,45633423851542),(1277,8560320698775009263749),(1278,47833453846550),(1279,68727664902197),(1280,454892702174330888),(1281,120960574783635),(1282,117661570228391),(1283,936845491127328910),(1284,68725651243059),(1285,563000534983155732),(1286,936843839980814476),(1287,436901396898955332),(1288,12751847447),(1289,8117540287062857785477),(1290,14295687315),(1291,7231902889799566033029),(1292,936844941103079560),(1293,114358941237381),(1294,16712007864),(1295,990909028627521669),(1296,114360551874702),(1297,16980582638),(1298,96218475839630),(1299,15101255825),(1301,828744804741554311),(1302,113812205387921),(1303,1135011022027194523),(1304,76170444054393367708205196),(1305,113260906021007),(1306,10067533966),(1307,53332488618001),(1308,130300517253180),(1309,137997098647612),(1310,83017289097269),(1311,234199826416320516),(1312,140754200363221),(1313,140754200363223),(1314,1044961022799618212),(1315,16711999672),(1316,1013430876934627527),(1317,1035926876180766772),(1318,1153052362061488304),(1319,495452589698629654),(1320,13892968602),(1321,114360954527880),(1322,990895283725566097),(1323,69823804902881143901438114),(1324,120411020517574),(1325,55531041751060),(1326,563005485268770898),(1327,60480052568102),(1328,60150848751903525773131908),(1329,990895283725705364),(1330,56630419439654),(1331,8781695141208258961583),(1332,495452588557656105),(1333,972878686729945221),(1334,131398552305702),(1335,633901773896041289189075361833),(1336,17181278370),(1337,139100905988258),(1338,140752589619407),(1339,118209849516195),(1340,140752589643992),(1341,1071983720075149383),(1342,118759605059717),(1343,14027382852),(1344,463918595072901142),(1345,454892702778163205),(1346,105014636109975),(1347,1153060609606852796),(1348,1035945576267300947),(1349,56630687973398),(1350,104465349918855),(1351,972894630118359221),(1352,139103724904655),(1353,1022418282630906004),(1354,118211795779765),(1355,56628540219439),(1356,43985028849681),(1357,60480052453414),(1358,9335065932723455115348),(1359,8449437547608159715461),(1360,8560329705973257265287),(1361,9445872477612367298735),(1362,100617462079638),(1363,1017928977191755954),(1364,6789226077374270161046),(1365,1013406682913538184),(1366,990895283188695173),(1367,56631627399206),(1368,56631627538470),(1369,307039658735623721469522329636),(1370,9335065929974743187604),(1371,1071984270167023814),(1372,7969952822021810364549),(1373,118759605330068),(1374,140750240448674),(1375,1040455223410622626),(1376,1499317),(1377,140752991912098),(1378,1130533264211607716),(1379,6510329873),(1380,140749166706850),(1381,1135032458745126981),(1382,125358352932996),(1383,7859141737249454235781),(1384,55531511930965),(1385,7859263343234412232836),(1386,16980492513),(1387,9445872501804374859872),(1388,6752319061932744146996),(1389,3136216737647807332357),(1390,563005485268770869),(1391,66498779058364432614293574),(1392,860283745827127432),(1393,68916889132204192324452500),(1394,68726725304412),(1395,563009333827960868),(1396,1035923583082487951),(1397,382843355748802580),(1398,2150190453584585897409895756611588),(1399,17181941950),(1400,91812442480676),(1401,495452590436704297),(1402,495452590638030889),(1403,105009199374355),(1404,17181917295),(1405,15101296785),(1406,14429888659),(1407,463901001544704022),(1408,47832917008403),(1409,32989308690452),(1410,53332421550148),(1411,45633893752854),(1412,423386197420032007),(1413,104463672156295),(1414,463924642386993193),(1415,8117540287063797440645),(1416,936845489248206981),(1417,391843407506776071),(1418,8560329705973257527431),(1419,792728651904958600),(1420,1116971880478941276),(1421,959382182504931349),(1422,1153060607593136290),(1423,8412706206641659805877),(1424,8389484636),(1425,9335128984766096269408),(1426,68725651243067),(1427,1117010915222388856),(1428,120960977109132),(1429,37480722203628425615786028),(1430,110016861721360227189096492),(1431,90712461066248),(1432,9445872513898264248482),(1433,47833453608979),(1434,2072814),(1435,2072807),(1436,17181941943),(1437,53332622827552),(1438,2072766),(1439,463909248687333417),(1440,9298127387684947132540),(1441,30239858483222),(1442,140754468692149),(1443,68725651152941),(1444,1153058408301519029),(1445,8389361723),(1446,121510263562405),(1447,56631425687559),(1448,463926291117498400),(1449,59380540940324),(1450,262473817100029646078455365636),(1451,56631426277455),(1452,105007051849766),(1453,1153049063459520688),(1454,59380540940356),(1455,262470492037476332793527459884),(1456,1031444175731146949),(1457,68916889267328125742186644),(1458,8781713156155114905767),(1459,56631627014151),(1461,37782953708079925550268453),(1462,53331616120840),(1463,108312969494662),(1464,4612140933121606918180),(1465,4501446957881608257557),(1466,22542538678277),(1467,1026940575633997924),(1468,16779108542),(1469,1022438075987558469),(1470,990909030104334517),(1471,990910129817288885),(1472,15973466235),(1473,7181475908),(1474,100617461874836),(1475,127008761233574),(1476,140754468438189),(1477,66800715437450194964250757),(1478,113811265822860),(1479,127008023109777),(1480,16980345020),(1481,269902968788186869195566759980),(1482,1153049061915754605),(1483,68725651497020),(1484,127558852821158),(1485,1819512527466668073),(1486,16980025517),(1487,981902380337037398),(1488,1035927981732978822),(1489,3910993502292410744876),(1490,30239724142609),(1491,15973769406),(1492,139100503318690),(1493,68725584339012),(1494,55530034888709),(1495,56631627382820),(1496,463926292258414633),(1497,8412688192243149996164),(1498,66498742345049960996716628),(1499,113809185407112),(1500,1153060606586577058),(1501,77380587633839737786450082),(1502,51683154124822),(1503,1026940575633998021),(1504,68916815471344631917691028),(1505,1153052362061701286),(1506,2040039),(1507,1153052362061701318),(1508,2535563671855448907461402672087084),(1509,136903963369685),(1510,118209849516210),(1511,139104932954300),(1512,137452846637246),(1513,378313914779222020),(1514,32947139744644019507281964),(1515,25389656068923177734127622),(1516,1130504673687797908),(1517,118211593429015),(1518,9297978721614351212598),(1519,851249055224471620),(1520,6789217039383924539477),(1521,68722698330144),(1522,70126220951332925597876358),(1523,51682885427219),(1524,28412966872744667989983236),(1525,69823804943402543954854023),(1526,990904630581035153),(1527,2535563673064743729522496907083842),(1528,140754468643021),(1529,114360954527884),(1530,17181917359),(1531,7859141737249454276770),(1532,792713258406576263),(1533,16712007896),(1534,53331616104480),(1535,68726255534157),(1536,201218077605927),(1537,1062976519612473506),(1538,130307430326404),(1539,60480052543575),(1540,56631627604047),(1541,463924644199129120),(1542,2150175607070007445843803644641312),(1543,2990405),(1544,56628540227631),(1545,463901001544548359),(1546,56631426162767),(1547,1008923424519667808),(1548,215511728767022),(1549,32988368994321),(1550,88255311515560969450618884),(1551,131407076188294),(1552,131407277514886),(1553,140754200223927),(1554,26391030702085),(1555,16711950520),(1556,92369111253032),(1557,26391030841361),(1558,9335065929974743072916),(1559,70126220951332917074083862),(1560,55531042029576),(1561,15101255890),(1562,1044961021390258340),(1563,936828446482432135),(1564,118761685926071),(1565,972878686729674885),(1566,7969961814929762754695),(1567,136904768684216),(1568,118761685434515),(1569,6198763614035793461288),(1570,756687760258048040),(1571,118759605043335),(1572,9150598490336890814584),(1573,16980386005),(1574,68915560935102388437680260),(1575,936845491127328904),(1576,990912328840544404),(1577,56631157776422),(1578,1044961022799421613),(1579,140754200355000),(1580,454896551404675113),(1581,10219973647878851231810),(1582,83722024154955344087973954),(1583,139104932896952),(1584,16711983288),(1585,56631157776469),(1586,101165137272965),(1587,12349530278),(1588,55012323650655255618715782),(1589,57430765657770606170251351),(1591,37480722203628425615786021),(1592,55531914567716),(1593,56631627522084),(1594,1035925232349929606),(1595,6973648462321869226120),(1596,436899747497435168),(1597,563003285842878496),(1598,68725651120160),(1599,60480052568151),(1600,68725986992195),(1601,50583374045252),(1602,16980582607),(1604,100617260679318),(1605,55531914207237),(1606,56631157809239),(1607,1013430876733325493),(1608,16980418780),(1609,138003206561927),(1610,1031427680908943508),(1613,17181917415),(1614,1761493),(1615,788209658913456264),(1617,118761685418120),(1618,14026326084),(1619,118761551216776),(1620,114912858194070),(1622,17614238573116594006839822205619388460),(1623,17181565118),(1624,15101264080),(1625,9445746394416597680278),(1628,1040455772629680294),(1629,990904630581239956),(1630,140754200207544),(1631,54432000286740),(1632,140751515803838),(1633,2072751),(1634,1121499673456427156),(1635,828755250236260497),(1636,16980582590),(1637,972894631594926228),(1638,563003285440069692),(1640,68723637919776),(1641,131398552535110),(1643,8302007727800557535380),(1644,136904768757976),(1645,118761685926023),(1646,118761685901447),(1647,14430150839),(1648,136903627808903),(1650,70126147164364328817426564),(1651,279256165937225769),(1654,16980304085),(1656,563005483322351657),(1657,123709823844560),(1658,118761685573767),(1659,990910679572709523),(1660,9445804952206936891567),(1663,140754200232117),(1664,120411020517511),(1666,68726725247029),(1668,68723033915428),(1669,10335993919),(1671,936861434247258248),(1672,112711754195080),(1673,10846928735012546469897),(1675,81917643251765),(1676,1062977070777794597),(1677,1117020816129425449),(1678,139104060448981),(1680,959367887847833764),(1681,170161456337575601869779096912309474443270),(1682,118757189025927),(1683,563017029805056045),(1684,74961665921338911549997204),(1686,212945636320753039272520499204),(1687,123709488152759),(1688,8449626711987856973988),(1689,1153051262548844593),(1690,1837536825943253050),(1691,563000534983090213),(1692,563000534513369133),(1694,138550612820022),(1698,56630687997974),(1699,1121513419298078901),(1700,32040076422541273222185026),(1701,968375087236792486),(1702,120410953269398),(1703,950360688592978068),(1704,47832447107091),(1706,17181941823),(1710,14315123789751604518916),(1711,140754200223925),(1712,17181425775),(1713,16711614633),(1715,138003139313814),(1716,1071974922103275670),(1717,563003285574426644),(1718,972895729361526931),(1719,959366236499771539),(1722,8264965586775809491040),(1723,123155436830816),(1724,13429788187545255379012),(1726,1139548160517742780),(1727,17181712589),(1728,68727664771117),(1729,118761685328007),(1730,127008090284179),(1731,16980385975),(1732,1022438075987951764),(1733,53332622811168),(1734,129757876101316),(1735,119311306784854),(1738,136903760986196),(1739,136349442162808),(1740,252559716987521837668862312452),(1741,1135008822265348150),(1743,262463237744553761983627837444),(1744,17115798285296357108853676720672382980),(1745,16912310325),(1746,1652857348336697348),(1747,71939646596753318401589398),(1748,8412679160296561352741),(1749,1134986279256858705),(1750,1071984268623061157),(1752,262460819745340580137078677510),(1753,1008926177124515936),(1755,14905446626106859135008),(1756,53332153065540),(1757,454892702778335252),(1758,8389492795),(1759,1153060608667254963),(1760,130306893258900),(1761,118761685418119),(1762,65289927286972264288927876),(1763,2028404386586195586886435954900998),(1764,137452846563478),(1767,119687567288493311217205314),(1769,15504023718),(1771,1071983720074371111),(1772,1135008823070654518),(1773,1071983720075411495),(1774,16779165921),(1775,56631426146372),(1777,454892702644117512),(1779,118759605035144),(1781,463904850171043881),(1783,118209849229448),(1784,463901001410486280),(1786,972894629849530501),(1788,83020040822866),(1790,549493036447842323),(1791,101166412382341),(1792,121502545084448),(1793,29140078370836),(1794,13356220551),(1796,56631157776435),(1798,382836208453361669),(1802,463922444504588329),(1803,309517956776590750106926620691),(1806,12819243040),(1807,101167217918116),(1808,2150190453584401461496005454520324),(1809,2535563670948496279326199804018734),(1811,463926292661051433),(1813,3173137230899041058820),(1814,7305658333200229924999),(1815,68726725238869),(1816,463926292795285545),(1817,121502813577301),(1818,1153060609606910013),(1819,14497276102),(1822,495452589698506793),(1823,126457663250575),(1824,55531042127892),(1825,563003286044237904),(1826,6789217039383924580437),(1827,68723436593188),(1828,34088820334630),(1829,68726255476821),(1831,262463237744567271133242507268),(1832,55528357437448),(1833,454917444138770437),(1834,463926292795170823),(1835,53331481591816),(1836,454917444944371744),(1838,17613609726801645310645872814238875652),(1839,15504023750),(1840,68726725271643),(1841,68726724976693),(1842,436895898468458528),(1843,810739199237718068),(1844,927845988051370128),(1846,982950687764386498554651525143),(1848,972885833756606597),(1850,8117540287059636330629),(1851,118757189099655),(1852,463918594536169513),(1856,43985163067409),(1857,91266646589540),(1859,119688268305299409180672066),(1863,563000536124137532),(1865,234198726703366148),(1866,68726725247027),(1867,1152978134153748521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d8a137c11b04dd 0xe540758caf13ba 0x2e441b983b512da 0x22a2357c6c317e2) (w 0x1aba3bac5e718fe 0xe5c1ae46af8a9e 0xd76471832d0732 0x20ba388c10f0e21)) (q (w 0x18541018c7f120a 0xdcc1da83950d7a 0x1b0c3428c9b1722 0x1d141528c1890d7) (w 0x1dd463f8ab1120b 0x1fd4388882e8eeb 0x122c3b582030eea 0x326c435851f0ade))) (q (q (w 0x35400286850d86 0x1abc0c485550aae 0x15bc69983b88407 0x1abe543851f06e6) (w 0x17fc3428c910d86 0x80e10180d50bb6 0x107420c802d07b9 0x1dac3ee8b308e23)) (q (w 0x80c34286c31672 0x1c443ab8dce8407 0x21ae3fc8b308eaf 0x373c36d826f1665) (w 0x9cc20c83d707a2 0x13c4fc495787ea 0x12b43b949dd8c2e 0xfd41398bd30ee7)))) (q (q (q (w 0x1ba43b986d693f3 0x137c61746e980ee 0x1dac435477387de 0x21ae34286c31936) (w 0x106420e802d0dd1 0x1ba600283f504e6 0x354109819910d6 0x6260c482030aca)) (q (w 0x624101806301a9 0x62636189cc80c7 0x2122101c2e317ad 0x1abc648486b8546) (w 0x1692357c6850bfe 0x134222ac45508a2 0x12c44ef4a298212 0x2c1e5838a8a9663))) (q (q (w 0x2b5e361806315ad 0x1ce4370826f1825 0x2b5a5b1c397033e 0xbb43de4ad79896) (w 0x1b0c1c486990a82 0x18e06a8ad700c6 0x35652783270b71 0xbb62e18a050b89)) (q (w 0x2f4a01ac1b90069 0x29ec20d438981a2 0x1cd41ba83048d33 0x7d46cc872b037a) (w 0x2c04195811d0d02 0x154a502c2e3133a 0x114c2b88ad78a32 0x2da6066818702fe))))) (q (q (q (q (w 0x14a4419883b10f9 0x22d44d689ff0a3e 0x222c2f585e503de 0xf4c5bf887c83df) (w 0x272241dcb83079a 0x20ec4508e830662 0x27fc59088330a3e 0x2b5435e88b512aa)) (q (w 0x1ffc2f2861d0d96 0x7ba41dc8a90bd6 0x222c41d8897074e 0x13f426541ef9092) (w 0x20ee2e98bfa8997 0x16ea4e4c1b718e1 0x13a412485bb83c2 0x13a62f485e707de))) (q (q (w 0x22d25bfc5290d3d 0xd1441989ff10d6 0x2e0e42485eb0bca 0x13b25ebc4fd0851) (w 0x4cc27d8d2f09d2 0x9241f785ba89d3 0x4cc2f485e709e2 0x21f429489ac8493)) (q (w 0x13a444b824909ee 0x7bc5c1886b116a 0xdba0f7c88b1092 0xdbe1b982498332) (w 0x13a62f485e70b69 0x13ca2ddc61f156d 0x179c2d9486b881a 0x78c72e45e98bd2)))) (q (q (q (w 0x15e25c1c329156f 0xbc4a44c2f9952 0x11a432a84e09293 0x177c61f4c6d982a) (w 0x325e0a38192990f 0x17142e180690415 0x32861ea84c69933 0x21ea654c5350af5)) (q (w 0x1ef464d88791346 0x21e43fe887a9957 0x23fc3de8c9b0742 0x13ec43a855f1956) (w 0x14d43438ca909fe 0xe8415888288743 0x14d465484ff0fd2 0xe846c3883e8743))) (q (q (w 0x20aa1d0cca909fe 0x1e82343c8290016 0x1fb4655c0630016 0x32d60108017003a) (w 0x219265bc3d316b9 0x172a667cb9f0016 0x7c2064cd58cc6 0x14ec5984ce388ea)) (q (w 0x18a420085c29663 0x1ac634286b08c53 0x1a672f80691ba5 0x2fa248fc381123d) (w 0x148c21549db93b6 0x27545a58e2297d3 0xbdc09c80e899d3 0x2d0c1db4ceb896e)))))) (q (q (q (q (q (w 0xf1c1e484ea9687 0x33ee1ca835499df 0x20fa67ecc9d0f41 0x2d22681c8410016) (w 0xc5a5a4c5030da2 0x341e17d8373127a 0x34361a586c70e2d 0x111628186d10889)) (q (w 0x248a57ccaf9149d 0x18c43b4d1597fe 0x19547204d1f8016 0x6b42e349c99392) (w 0x18c3434d2b8352 0x14dc21f4d2f9056 0xc8e19187349a67 0x6cc5a9827d043d))) (q (q (w 0x6b40d485ca9a77 0x69c0d58e1e9a7f 0x1e4c4ba879e9a83 0x5c0108c8718c2) (w 0x1ec4171837d003a 0x10a46a087ab100e 0x7400b84fd14ee 0x308427844298042)) (q (w 0x25a4474865f0d6e 0x5c27e84d90cda 0x13f45fd466d803a 0x3502214c4290cda) (w 0x84655466d869e 0x1e4a6a0c01d002e 0x1fa41e98231107a 0x3504403837d197a)))) (q (q (q (w 0x5c00e87b10ffe 0x26426a0c6c70042 0x38c43d54d4386fa 0x35041a8834b0f26) (w 0x7433684290fda 0xa22336c021002e 0x6a433687f90ba6 0x744018429035a)) (q (w 0xfa42808bfa8853 0x16a42d3845b002e 0x1fd40d681a70bb2 0x1a6a214c8030852) (w 0x17fc1ac466d8a56 0x29de1a28a769a83 0x1fe2699c5471a65 0x7414448c7918e))) (q (q (w 0xc6a144c1ad0352 0xdcc1be87d9127a 0xc326a9c1a70356 0xca414d892317fe) (w 0xecc13e86d50f56 0x193c33e86bf072a 0x1a7c35186530cf6 0x201c3ff87e31696)) (q (w 0x5c00e80211956 0x12ac28484e09aaf 0xa9e22482a69ab3 0x1d845cd85d50fa9) (w 0x2b7a6adc7ff0fc6 0x158c2b38adf927a 0x1b2c3c987f10d52 0x17d418685d50c92))))) (q (q (q (q (w 0xed41618d5b111a 0x346a987a10766 0x35643f182a70a3e 0x6b43fc85cb07de) (w 0x7465588070352 0x3222354c0170042 0xe5c6b2c7ab0256 0x7400b81ab0042)) (q (w 0x158c6a44d718352 0x1f8c0cb811909ce 0x356c1dc84650ffe 0xa9c35483951ae2) (w 0x11d423e8d571ab2 0x6b40d485cb07de 0x32ac4038d530ff2 0x3400b8021003a))) (q (q (w 0x1fb42f888c708ca 0x743fc81ad0352 0x8400b8cfc8d53 0x12141e04cfd803a) (w 0x26fc20c807300de 0x1e4c1e987691862 0x1ffc29485d5061a 0x1fe469f8cfd07de)) (q (w 0x8400e80170d52 0x16ac3fa430d918e 0x15e4241816313ae 0x38421f845f1a66) (w 0x69c18687f109f6 0x25a425e83ef035a 0x34fc2008cfd09b2 0xc3600b86a90ff2)))) (q (q (q (w 0xc361868b35100d 0xc32354c96909e1 0x1ea2186c7f90c3a 0x7401080170d52) (w 0x135c28f86a28d53 0x6b40d385a68ff3 0x86412887d4918f 0x191c241841d00da)) (q (w 0x275e0d481a70586 0xe6c5ab832711a5 0x1cd43d2874d0c36 0x275c1d98d710e7e) (w 0xfd43ff85f50bf2 0x18542c2800d1aa6 0x201c63f8ab1054a 0x5c010801d1956))) (q (q (w 0x6cc13788aa8e9b 0x1d8449187650e62 0x19f454584e108e2 0x22342cc83d70ca2) (w 0xa943a68b5d0d3a 0x161463f8ab117fe 0x354c1fa87ff0fc6 0x746558807001a)) (q (w 0x16da3a6c0170042 0xa9c60a8c07120a 0x1a8c20c864f0cfa 0x16a42fa83cd0d3a) (w 0x69c3a687f5118e 0xfd43ff87e3035a 0x32ac403800d1aa6 0x1d3600b8021003a))))))) (q (q (q (q (q (q (w 0x138415284710339 0x19f41538c070b6e 0x1a74351864f0ca2 0x201c1fa87ff0fc6) (w 0x5c010801d1956 0x1e4c0f58d649157 0x1d340d481ab0bb6 0x5c214830d0fea)) (q (w 0x1db2463c021003a 0x138403a8d590ac2 0x193c32a87930d3e 0x31b446385b70bb6) (w 0xf3420c841b088e 0x1fd445585f50b56 0x1ffc3f181ad034e 0x201c0068d5307ea))) (q (q (w 0x10a4186874d1956 0x1db600e80170042 0x22ae34f8d590ee9 0x22ac2d7867d0ee9) (w 0xfd42d787e318da 0x16145ff800d1aa6 0x8400e8cab100e 0xd3469048ab802e)) (q (w 0x27e2463c1a70356 0x1ec44ec8419005a 0x107402785e1118e 0x16bc335858d1156) (w 0x1ffc3d083f50e9a 0xa943f1800d1aa6 0xc343b68c7f1562 0x5c0108cab100e)))) (q (q (q (w 0x1b5a482c429003a 0x368439584e5095a 0x1ec44ec89051a26 0x1064016804f118e) (w 0xa9410988ab083a 0x161463f8ab10bc2 0x354c3a6876d0b1a 0x201c1fa800d0f42)) (q (w 0x843ff87e31956 0x16bc335801d002e 0x1fe2395c429061a 0x1ea23a6c3cd0b2a) (w 0x7400b802119fa 0xcb45a78a3e8edb 0x1314329864f0062 0x14a44e9869f199a))) (q (q (w 0x1a7c28f87328ff3 0x16dc1f786a88e67 0x13ec0f587330c9e 0x7401080170f52) (w 0x1cce17489228d53 0x201c3fc86a90fe1 0xd343c981eb071e 0x6ac18d831906e6)) (q (w 0x1cac3b6830d034e 0x5c3d587d90852 0x1f62354c021003a 0x1f6453b86a9020e) (w 0x8400b872b0f52 0x1b0c54346a9803a 0x4cc64447f98d0a 0x1ea40d581a91157))))) (q (q (q (q (w 0x6ae010801d002e 0x15444d18c910fe9 0x6ac3d5837d100e 0xc34010801d002e) (w 0x1074235861a918f 0x1b402a87a514d2 0x6c40a889c30e7e 0xcb44c8839712d2)) (q (w 0x3ac0778deb1822 0x5c3ff87e312da 0xd4c46381eb05c6 0x1db4186866b0f26) (w 0x5c0d587ab05f6 0x2e42235c021003a 0x3bc69648c78aa2 0x201a482c2e301da))) (q (q (w 0x231e1b9837d118e 0x7c448289d792da 0x1db418687e30652 0x6ac1ca87ab05c6) (w 0x84214872b0d52 0x1eaa4ecc01d002e 0x8400e801713ae 0x7c45b3832c93af)) (q (w 0x1ce439086db0382 0x24124fcc7ff0fc6 0xe5c53bc99d03e2 0x84c3f1827913f2) (w 0x3bc463899108d6 0xb8c60889d701da 0x6ac3d5876d061a 0x5c214872b0d52)))) (q (q (q (w 0x942655c021003a 0x2d42ed82dd010a 0x25a434081970fea 0x32ac1d9839713f2) (w 0x3b407788c71322 0x84c4ec8c1113ae 0x6a40d3842d08d6 0xb8c3b6830d04d6)) (q (w 0x10a439581ab0f56 0x1aa4010801d002e 0x11f423f8d6884d7 0x10fc2068d4c88d7) (w 0x11ac0cb447f803a 0x11fe1ca847f08d7 0x1db43f18a7712d9 0x1eac135896908fe))) (q (q (w 0x1cac3d486a90356 0x84214830d0b5e 0x10fa463c01d002e 0x28f4278443f932e) (w 0x33ec2a4843f1492 0x7400b87ab09f6 0x3b404f49d78042 0xdf421f8806813f)) (q (w 0x1ea413586a9118e 0x7400b80210e56 0xc5aa827e887f 0x26740f882bb120a) (w 0x1c843b886e31bd6 0x1cfc3f188cb0e72 0x304421f84650ffe 0x1fc418687ab05c6)))))) (q (q (q (q (q (w 0x6ac1be880713ae 0x1aa4463837506f6 0x1cac3b687a904d6 0x7400b80210852) (w 0x6ac4b4847e8357 0x16bc39587a904d6 0x5c0108429061a 0x12a4262401d803a)) (q (w 0x197c311886a8357 0x1032135c6bb0d7a 0x69c522427f88ea 0x150c26b41ad835a) (w 0x10a6229857a861b 0x15ea21fc5430af5 0x1304351447f8a66 0x1cae49689f48d53))) (q (q (w 0x38da3b6c13f0b61 0xf1c27947e389f6 0x13644b4801d0792 0x21ae4b484f28fff) (w 0x2f5a463c6151445 0xf1c435492d86a2 0x5fa435c4d90792 0x155c49149d78126)) (q (w 0x2df24ecc52b0a46 0xe8c10749f98a3e 0x28f617786688747 0x37042d5828d14c5) (w 0x298e11e86d4948b 0x29de2558e6109c1 0xeda186c4ff0619 0x3bc0e04b55833e)))) (q (q (q (w 0xdd41728305060e 0x3ec08587a897af 0x49409787a89957 0x1fc03c87a899fb) (w 0x1f404187a89a27 0x34ce068832a9a5b 0x10fe36584ff087d 0x2d462c2823716a1)) (q (w 0x2762504ca0912e9 0x15bc2b6829d072e 0x2f9a4ecc3b9076a 0x55209dc13b0f0e) (w 0x14ac2b7478789f6 0x16ee20085ba9a7f 0x284a6a9c1eb13ed 0x6bc4c84a13808e))) (q (q (w 0xb2e165819e9aaf 0x13c26adc55709cd 0x2a845f24d6588f6 0x153429d80189543) (w 0x35c620084ea97cb 0xee26b9c53f0b01 0x186a141c28304fa 0xa845d14d7b9b4a)) (q (w 0x364e0b281809b23 0x28be0c08a2f030d 0x15da1eec44307b9 0x1342221c4930da2) (w 0xf9449245778a76 0xc36084830c924b 0x134a6cec8c903b1 0xf45694da19ce2))))) (q (q (q (q (w 0xc34623815b09a2 0x1b2c5ad4ad38a86 0x14a43f9856e96b7 0x335e1ef8cd68fe7) (w 0x97e24c849304bd 0x15fc2818da58af6 0x26fc4174daf8a06 0x17642818cd89b6b)) (q (w 0x372e082815299b3 0x36ba619c65f1865 0x49c3d84daf8d92 0x231c57a4dcd8262) (w 0x3274031882a918f 0x288a6eac8391ba3 0x267c29e82630c5e 0x19ac4778bcf0fae))) (q (q (w 0x20e436086850fb2 0x288c15e8ac891df 0x1b043ec860d1992 0x1a1a477c8ef1072) (w 0x24b66ea8839125a 0x231c41885bd1c6d 0x1a1c52188091046 0x3754477882f0d82)) (q (w 0xe9c27e88391446 0x20e44968dd50d0e 0x1a1e29e82628b7b 0x20e436085bd15dd) (w 0x231e24b82628b7b 0x23be04a849d17e5 0x33ba496c45104c5 0x4de4c7813d026e)))) (q (q (q (w 0x290e58e85510d0d 0x98a58ec4fd1055 0x1ec25e7c4930932 0x26a2677c1410272) (w 0x2ada4d4c4f30cc6 0x31843834dd585d2 0x37860b481948e0f 0x98a6f2c16904c5)) (q (w 0xfbc6a64de9893a 0x37ce17c80e89bdb 0x37de52c8d010819 0x20a26fdc13f09e5) (w 0x13ec27f882b001a 0x1ec449d8a349c0f 0x306060807f00f2 0x269249dc4771669))) (q (q (w 0x13dc27549a5892e 0x114c3434a35895e 0x19640f246879276 0x397c03489f483cb) (w 0x2f3c28b8c9a9277 0x4b407045758aea 0x399c3828c689c17 0x10641e683d31382)) (q (w 0x9d41f78407017e 0x1b543418d4d0322 0x16bc3ec812d0d1a 0x120c41480c10a32) (w 0x145c30e84370942 0x1a1c22985750aa6 0x30627b8e0a817f 0x1c1605f84751469)))))))) (q (q (q (q (q (q (q (w 0x2fc38280c104c5 0x269413140bf88a6 0x34414856f0a76 0x147c24180bf1056) (w 0x2fe2ba882d08a6 0x9fc03380a50321 0x98c28c812d1a9a 0x2fe05f8453092e)) (q (w 0x10dc23a8a350aa5 0x114c2af80bf0942 0x97c41640bf8d0e 0x13aa05fc0bf0183) (w 0x2cc4463425f91b2 0x120c2b781990f72 0x3441484530a3e 0x2f3a250c0bf1056))) (q (q (w 0x128441645758a66 0x20ac00688290aea 0x11d412f40bf817e 0x2f1413f425f88ee) (w 0x2fc41b8d0114b2 0x1284719882a8943 0x128429d88288943 0x15d62ec86708943)) (q (w 0x20ba31cc6390d6d 0x2fc41b85750942 0x12847198b1c8943 0x16b22bac0bf106e) (w 0x232431a84a513e2 0x13f40a68ac91056 0x14044148575105e 0xaf428c851f0fb2)))) (q (q (q (w 0x145c31c86bb0d6e 0x128625080bf106e 0x19ca120c2411011 0x2fc41b86390942) (w 0x13f470544a18a2e 0x114c25088c68a2f 0x147c2418a368943 0x12843dc40c18182)) (q (w 0x1e2c0ca40c18182 0x2fc36388368943 0x2d3c60940bf8182 0x199c19a84f28183) (w 0xd861748360866b 0x290a2bac0ab04c5 0x188c59a46358fb2 0x19c61e789ea8c73))) (q (q (w 0x30da2ddc5cd0b75 0x1f644bb468780f2 0x1b0c3428b350c4a 0x2cd431286348e0b) (w 0x107c02883fe8c6b 0x12142b448c78832 0x2060408b1092ef 0x2ae24d2cda50afd)) (q (w 0x43473a49c1821a 0x27c649e815293d7 0x642267c981099d 0x29415c85930e32) (w 0x14ec594413d827a 0x64c0558de48b27 0x1b0c5f84719832e 0x10422e83e89303))))) (q (q (q (q (w 0x290e1a88820946b 0x296635f86610671 0x1e8255cc46718d9 0xaba588c12f024a) (w 0xcba157c363050e 0x2c766f881eb075e 0x16544ad8c0f07b9 0x1dd22cac0330502)) (q (w 0x2f444fa47758b5e 0x2f3e0a780489653 0x2f461f0809108c5 0x17863358b790bc1) (w 0x2fc6441800d1121 0xbbc18b83330dcd 0x299c15e83408667 0x96c2e342bd840a))) (q (q (w 0x96e25b801b0b12 0xbbc1b18331062d 0x230c18888e68663 0x197c00a858901ce) (w 0x39607284b70966 0x394198825b0b89 0x27d2072c58901c6 0x17141a0847b0272)) (q (w 0x19a41b5801b0b8e 0x39e2c482ef01ca 0x37c46183131269 0xdac07383330206) (w 0x394334836d06ce 0x24d2072c2ef0b12 0x169c14a831b0206 0x1624102827503a6)))) (q (q (q (w 0x39e072802105de 0x38c1a086b50cd1 0x39c2e282ef01be 0xa5418d40df8b12) (w 0xaf2071c1d30b4e 0x37c0718275026a 0xbbc2c4802101ca 0x9d425d8aa681bf)) (q (w 0x24d430184370636 0x4c0eb85a713ea 0x39e006887681cb 0x6a410480e5078d) (w 0x16242e285c314ce 0x39630e80df05de 0x16240e9893501c5 0x27ec1e240e385de))) (q (q (w 0xf1c0eb81038b52 0x16242e285c30412 0x1874072828901be 0x40c5b78a9481cb) (w 0x742c480e501be 0x4d62038b148207 0xf141f1861f0031 0x16a40eb87fe8353)) (q (w 0x38c13a897b0352 0x171c2e18d2b040a 0x4d408180df05de 0x1df20d4c58901ca) (w 0x644bd8275040a 0xf1c0eb85a907c6 0x40c06f82ef01c6 0x6a42008589026a)))))) (q (q (q (q (q (w 0x6b467240df81ca 0x40c06f8017034e 0x37e2c480e5026a 0x16aa071c1110091) (w 0x34c2072c1d707c6 0x173406f410383a6 0x2044005881281bf 0x6a63cc895a826b)) (q (w 0x20da0d6cb610b49 0x34415425b9c0e 0x223a144c829106e 0xff215ec8810016) (w 0x248a198c5330a7e 0xed4351829d088e 0xcce63e8b4b0772 0x17fc6c68b4d1a81))) (q (q (w 0xdae0948a2a86cf 0x1a721b6c6590c2d 0x19442fc8655061e 0x2abc60088f2861f) (w 0x15ac490856c88f7 0xdc19644bb9b16 0x334c35f40378656 0x1ec22e3c67b0c9e)) (q (w 0x10043f14669896e 0xecc13e869c8d6b 0xf5c20c48e786fe 0x24d60b381949243) (w 0x33f24bdc5411539 0x1b0c5c449f58266 0x299e27f8ca69457 0x184212dcdaf04b5)))) (q (q (q (w 0x44c49246118aa2 0x2a7627d857a924b 0x356a4ccc01d1331 0xe645a14aa787e2) (w 0x11602287ee955f 0x24123f7c0ef1941 0x2c841994905800a 0x109c2fa8d188667)) (q (w 0xdf41e684c11a0a 0x28bc1468186962b 0x2334517400f801e 0x2d361d6869e9687) (w 0x191c2e282ad1931 0x1b2c3458c9a96df 0x2af64aa8abc9713 0x25523fdc9550ff5))) (q (q (w 0xab42e24c01803a 0x1eaa607c65d1372 0x13be1e383c909de 0x304e44989151129) (w 0x31b633e85090d3d 0x3286443800b10f1 0x122653c48b1cc9 0x11445178187051a)) (q (w 0x9e42cc4cd388a6 0x33f61f787e299cb 0x2dba67bc10119ed 0x16240eb81cd02c6) (w 0x58e2e68d8d06b2 0x194c19088e7156d 0x15fa190c2eb05d2 0x18c43d48e78852))))) (q (q (q (q (w 0x10cc13a4d018016 0x204268cc66505ea 0x16e2695c82100c6 0x106a698c2a10552) (w 0x1b526a0c41d07ba 0x249e30a85b7124e 0xe9c5458a4f0caa 0x3445c4d5b87ea)) (q (w 0x3427888909b17 0x4243d388831c0a 0x64c0b28153020a 0x9d416c824c9b4b) (w 0x1e9c0d780af00c2 0x3ac082814d0612 0x118a6f2c87f100e 0x182431e851f07da))) (q (q (w 0x1aec35f856f0866 0x197c3318dab0332 0x32743f184f3113a 0x155c29843ed8fa2) (w 0x15b42b7863d8aaa 0x299c44e8dab0332 0xfb444882311106 0x1f4413a8441013a)) (q (w 0x381405880af003e 0x21c445a8013014a 0x17cc0b38197100e 0x255c45740af8326) (w 0x36ac0cc856d1806 0x2efc05584790fa2 0xf941f08dc1114e 0x25c0e38049099a)))) (q (q (q (w 0x8c4441880710e2 0x28ba1f6c89d116a 0x2cc1c180990a9a 0x220c53383ed04ea) (w 0x65c40388b50462 0xd342f981671b4a 0x54405787a71b36 0x28da1f6c19302ca)) (q (w 0x28bc3e88dab0a3e 0x33223cc2650152 0x334c23c80b505ae 0x13ec1c1889d0132) (w 0x1e9c1f6889108d6 0x5940cb8807015e 0x17cc0c981671b4a 0x2fc2057c151069a))) (q (q (w 0x22e205ac4ff09f6 0x21fc0a88351015e 0x3692057c19302ca 0x59c0cb887f1bca) (w 0x1e9c0ba884f05c6 0x20e40c98165020a 0x22420bac0af020e 0x290c0ac84fd0462)) (q (w 0x84c45a81751172 0x2bc084888310fe 0xe0a057c19302ca 0x1aec2bd868b08a6) (w 0x140c1ca8cb30afe 0x37ac2e588ae82eb 0xe0c521847708ea 0xfb632e868b184e))))))) (q (q (q (q (q (q (w 0x1adc23b8a790705 0x15fc2bd845307da 0x5d44ce81e10a06 0xfb667f85bc82eb) (w 0x8c212fc25f0afd 0x4b40ac4231916a 0x11e6565841e88ef 0xcac1c183951981)) (q (w 0x15ec08c8a790a8e 0xfb4171857f02ea 0xce20bac6c90a06 0x5d442743ed95e2) (w 0xe0a0bacc270696 0x4b4448457b8932 0x23460f588d092af 0x14760b485370a39))) (q (q (w 0x314251bc35f1a69 0x127444e83831c02 0x3345c680b50906 0xb0c16687d102b6) (w 0x2efe5948a5695e3 0x8ec13386610cca 0x22bc1db8373072a 0x31a410f81eb0772)) (q (w 0x6bc18f8013100e 0x344418af103a2 0x11c01f81d71122 0x544096810b1042) (w 0x10943e842678216 0x20e40d7882104ce 0x218c0548c9e84cf 0x2d444e81990fa2)))) (q (q (q (w 0x74401f826702b6 0x2d641c810b100e 0x2bfc1ca8b79115d 0x348417086610656) (w 0x4b4448800d1106 0x208405a81510232 0x1f4205ac10b05f6 0x2d403f803906de)) (q (w 0x48c37340399042 0xe0c3d381670972 0x2a405580a504ea 0x2540498107100e) (w 0x99e157818e816b 0x12740c881690705 0x2e2a25cc0c7092e 0x5a413a838303a2))) (q (q (w 0x5fc0c387a702ce 0x2bc640389d111d6 0x64a5c5c18d015d 0x201c22980cd055e) (w 0x24125f8c17f0302 0x238c4ce8053001a 0x164c44180af072a 0xdcc4b68bf10706)) (q (w 0x20e41a98b8b02fe 0x2ac054815115e2 0x2be18f866b014a 0x20e44c88d0b089d) (w 0x5940bf837313a2 0x1fc04287a71042 0x2940548807015e 0x2bc60ba8d8a815f))))) (q (q (q (q (w 0x2e2e08580fb0f4d 0x9bc63186711b9d 0x208443888b515fe 0x1294578889d05c6) (w 0x2d8a578c821036a 0x2bc441c4b639822 0x22d41bd819e95e3 0x21c407786e11322)) (q (w 0x20d44108deb0612 0x2bc4252883905c6 0x2bc408d8afe95e3 0x2bc641c82e31042) (w 0x2bc44578bc51b15 0x2bc41a78a4695e3 0x2b8a523c8af1b16 0x24c13a4ae38a3e))) (q (q (w 0x318455888a697e3 0xd3c4108a4703d6 0x3512523caf11b16 0x41c1ce8af18232) (w 0x16f41a38c57115e 0x1b1c6c58a47109e 0x1a2c35d43479b16 0x213c1a58a1c9807)) (q (w 0x229a523cd8b148e 0x174c2ec88af1c4e 0x20846c58347148e 0x199c53542318462) (w 0x56c1ab83479382 0x395c31e45d382aa 0x66431ec56d0ade 0x21c445a87d11b56)))) (q (q (q (w 0x1e46b787a6948f 0x291e03684bd148e 0x1e9a4eec04d13b9 0x1e9a628c07f00f2) (w 0x323a62bc131024e 0x2272299c4b10a66 0x22cc43f4c9f887e 0x22ce087834d02b6)) (q (w 0x2e1a2e9c10f0ba5 0x22bc19583951652 0xb84330866518d2 0x229c18d87d11c62) (w 0xf9402380411262 0x4a41a2810f079a 0x4b44488357028a 0x327c41081191bb2))) (q (q (w 0x1e2c2f08aa0970f 0x7440eb83ef115e 0x198c18d84e51516 0x134c32f86670946) (w 0xd140878807170e 0x464096889106ae 0x174c1a788b91166 0x135c0be80488bc3)) (q (w 0xe0c1f78cb89543 0x128c33184b109ca 0x27440bc8a50970f 0x2e1c47a853b1782) (w 0x229c6348e31115e 0x2a841f083e50082 0xdcc18882490fa2 0xd5c09688910bc2)))))) (q (q (q (q (q (w 0x201c08c8129028a 0x20846ec8345021e 0x5162e98c9f1166 0x11b4284c5090a61) (w 0x15b420e856f1cae 0x31443e88dab0332 0x5140a9806d1ade 0x43c25e8871116a)) (q (w 0x2bc25c4145993e 0x2d43c58196815f 0x2be057808d0126 0x37c205ac5ed0fa2) (w 0x1b5c39a80730592 0x3544238861b0f36 0x7ac13980d518a6 0x12e61cb839907ea))) (q (q (w 0xe0c49880ab0fa1 0x87a2e9c44107a2 0x2f9c37083270372 0x12ac2aa861709c6) (w 0x12141f884728bc3 0x174c2f089230aae 0x187464c85cd114e 0x28441088710c32)) (q (w 0x22d439f87a5115e 0x1a2c32e83970732 0x2de44dc8277033e 0x22d44038395115e) (w 0x187410585f088e7 0xb343e880a50156 0x2de432e89a108e6 0xe540cb84b9115e)))) (q (q (q (w 0x20844488871116a 0xd140878807016a 0x13dc6ec814f0292 0x22e41a68821193e) (w 0x54205ac1450a02 0xe41ab8473948e 0x2d427b8891021e 0x51428088b9193e)) (q (w 0x43c6ff84728973 0x51427b8891193e 0x199c5be4145816a 0x512239cacf07c2) (w 0x153425c847306ae 0x178c1c14473816a 0xd5c56786611662 0x12e44a08473028a))) (q (q (w 0x2d669e80b5021e 0x4b41df887f02a1 0x2d444182311122 0x15b45828c0c821f) (w 0x43c0cc8acb194e 0x41c66387d11b56 0x224443888b5025a 0x43e05a88830462)) (q (w 0x36dc2b5837315c5 0x2c145fe876111fa 0x8c443888b51596 0x2d44418ca71042) (w 0x1d43808222828b 0x1e9c1b587d1059a 0x20840a2858d15fa 0x2b04427810f0072))))) (q (q (q (q (w 0x2d444182311122 0x43e57e8c508073 0xe40cc81510fa2 0x220c1188891025a) (w 0x255a01cc107016a 0x51605a88830462 0xd340ab887310fd 0x220c1188891025a)) (q (w 0xefc23c4157816a 0x1b4042887f1b56 0x22446f780b51106 0xd3405a88830462) (w 0x55c27d889d06af 0x2d444182311122 0xd5c3c3889c82af 0x22440ab81cb18ae))) (q (q (w 0x2d4441834d0462 0x13ec01c889c82af 0x315c0ac84fd1172 0x3ec43f834d0216) (w 0x220c118889102ae 0x12a411a4039816a 0x55e26484c5094e 0x2be3e88807015d)) (q (w 0x208469e81070bda 0x17b43e8810f0072 0xe441082311122 0x224409680b51106) (w 0x43e05a88830462 0xf3c1c18ded0831 0x8c444884410916 0x2a41058dd2846b)))) (q (q (q (w 0x1d445787d1014a 0x11a4565841d14d2 0x20840d1846d08e2 0x65c01c8d3d063e) (w 0x220c1188891025a 0x22740878395016a 0x1b403a80ae86af 0x224409680391042)) (q (w 0x2be05a88830462 0x1afc08182bf10c5 0xfbc279865f0cc6 0x201c057841d0207) (w 0x224409681971a7a 0xe5405a88830462 0x18dc4b842bf821e 0x103413589a909e6))) (q (q (w 0x2a41058dd30c02 0x2b2c15f8dab014a 0x2c141c18107079a 0x23f428384a70a42) (w 0x11ac0cb823506ae 0x224443888b5025a 0xe469e831f0462 0x43c1ca80b51106)) (q (w 0xebc6f84235913a 0x2bc4538dd3115e 0x2e2c410856b137e 0x36ac05480a50416) (w 0x43c1ca812d032e 0x2d444182311122 0x9ae69e831f0072 0xafe403851f0eed))))))))) (q (q (q (q (q (q (q (q (w 0x10346188dd3114d 0x2bc25184f307de 0x2e2c10582bf04d6 0xc7c6d580a50152) (w 0x65c23580391a7a 0x22440878395025a 0x9ae05a88830462 0x10741e681031595)) (q (w 0x17cc0578383083e 0x11ac0cb826b020e 0x8c44488807025a 0xe5405a88831a7a) (w 0x2be44e8235021e 0x13ec081c1271881 0x197c6b28ddc821f 0x2bc27d814509da))) (q (q (w 0x2d444182311122 0x30c407288a6846b 0x370c0368c51010e 0x198c087803902a6) (w 0x117c27883ef09da 0x51407082350706 0x220c118889109f6 0x16aa01cc0af016a)) (q (w 0x229c1e6891d0626 0x2e2c72084c700be 0x128c278803901d6 0xe0c22f84ed0cc6) (w 0x13ec0a280e1046a 0x2d444182311122 0x360c5c54039815e 0x13f41a7815502b2)))) (q (q (q (w 0x8c444880391172 0x224409680b51106 0xe605a88830462 0x1324720844d0781) (w 0x2d665b80af87a6 0x2a6201ac0890069 0x184a044c48f07a6 0x2e4a072c29708c2)) (q (w 0x43e3b087a308f6 0x51655c848b0339 0x12ac60382a515be 0x20cc45d8c530caa) (w 0x6761fa8829104a 0x1a6c411867b0da9 0x1064016844b04de 0x1d14295848b083a))) (q (q (w 0x2094419879b0f3a 0x2ba211ac5550aae 0x26e411e81970866 0x9ae08c83a70daa) (w 0x1e546e7895b0cd9 0xb4135882304de 0x20cc3ec841d0832 0x20bc41883f5104a)) (q (w 0x1584087869a84d7 0x160c087c26b0916 0x96415285b70c9e 0x8d423d861b0532) (w 0xfd441288330c2a 0x8d641885550aae 0x20cc697810f1071 0x15542ab84d9104a))))) (q (q (q (q (w 0x96414c83f50b5e 0x43e2c285830c9e 0x301a12cc2850c89 0x43c6978839046a) (w 0x43e54585af09b2 0x20bc1a08d191011 0x16e463f81e103ce 0x1f6414c810f0c2a)) (q (w 0x1b2c4d2410f87ea 0x14a464e882883cf 0x187463f883084d7 0x1fac20f42858c2a) (w 0xfc45b6429787a2 0x160c6ed8220857f 0xcaa1a0cc8b0372 0xf8426b435793fa))) (q (q (w 0xf4616d89508783 0x16f21f8c351190d 0x9ae6d7882d04d6 0x4b427684a3137d) (w 0x17644178c9d1052 0x9ac6da443384d6 0x128c13584c288c3 0x9ae64e882909da)) (q (w 0x25bc01d804302a5 0x118413583cd0b52 0xfc427684a30cc6 0x10e64e88290866) (w 0x9ae21684370aa5 0x2fea021c12d0085 0x38c441743f18bb2 0x20ec4188bfb0bb2)))) (q (q (q (w 0x19ac48180431056 0x1b1c65e443392e6 0x16f43a784331052 0x36bc41680431056) (w 0x10e2198c61105e 0x13f4415866f0e0d 0x10c28088290a52 0x10ce6d7882d0b7a)) (q (w 0x9620bdc17b1275 0x2b2435b86030cba 0x20c452589af0e1a 0x1f64339814902f6) (w 0x10c27e882b0426 0x14a42528db50866 0x13f441585011052 0x16f46d7882d0086))) (q (q (w 0x25cc383417b8d8e 0x20b42de852902f6 0x20ac28088291b5e 0x20a4120804309fa) (w 0x10c27e85011056 0x5ee39f81a88087 0x1e6421585fb1c5d 0x9060498a0c8353)) (q (w 0x243212cc4a901e1 0x20c56c44338402 0x10ce219894500b6 0xc7c21982131285) (w 0x11860398bac8867 0xd020f3c25b03cd 0x96e230807307de 0x28b4066892d0091)))))) (q (q (q (q (q (w 0x2cc43d8807f011a 0xd06095893d142a 0xd0406680bf001d 0x23403f893d0866) (w 0x122007ca150f62 0xb6c0ed8a2f099a 0x1fc04689f1001e 0x1ec449e812b0866)) (q (w 0xb34615400f942a 0x82400787b903b7 0x298c219880903c2 0x20ac006858d0256) (w 0x20dc144861d1a5e 0x36b42d3400f8086 0x2ca423a89b90c06 0x173472f893b040a))) (q (q (w 0x1f642c48dd300d2 0x3e30e800f105e 0x334c22c8dad0091 0x26e4131809b030e) (w 0x16fc200814f029a 0x13b4279833b040a 0x198432f87d9047a 0x14a434f83730d16)) (q (w 0x20a435e86cb105a 0x1afc33d800f193a 0x4fc0d288390c3a 0x594675409b801e) (w 0x8240a687b10683 0x1afc330823d0676 0x33bc3ec861d131e 0x3e1d3800f0136)))) (q (q (q (w 0x20e204dc349041d 0x53628f85290e0a 0x199c5e6809b1155 0x188c312840d1bf6) (w 0x1afc32f8dfa8137 0x29404d846b081a 0x5340cb849b0f72 0x26e00783a70256)) (q (w 0x53636584fb1349 0x26e0a6809b1059 0xa220a6c48f1d01 0x26e02184bd0136) (w 0x20c2104c1051305 0x3274415800f1ab6 0x10ce095809b1052 0x122c26e810f1245))) (q (q (w 0x15bc63c856b18fa 0x3c41888251066 0x12b408f410f9696 0x314c45d870900a6) (w 0x47e24585650856 0xf3438c854d09a9 0x323408f44618832 0x2094419810f0aca)) (q (w 0x20ac0078831063e 0x20a464e8d2f1072 0x43e242812b0136 0x20ac52583a708c1) (w 0x4ac49e849b0f72 0x3c04d8829193a 0x43e1d38433021e 0x13540ce83cd141d))))) (q (q (q (q (w 0x24f4525810f0a3e 0x3274415800f1062 0x10aa087c09b1052 0xccc2b7411f9572) (w 0x43e087882c833b 0xfd42bc8483099d 0x20a464e84ff1056 0x3c418810f0136)) (q (w 0x43c04d88290a86 0xa6c14f85b8821f 0x16ca199cd31076e 0x7845364433924e) (w 0x2a2c08c8c890daa 0x197c007883107ea 0x12bc41584a30cce 0x3e04d8829021e))) (q (q (w 0x16da04dc0430511 0x128c32a832d17b6 0x28fc58e410f8cb2 0xfe420884130ade) (w 0x1186294800f1046 0x304434d8d8102f5 0x11842db86570c9e 0x13144df84c316ea)) (q (w 0x2d2c41981eb021e 0x3c41188290a52 0x19ec4e58d8c82f7 0x162464c82b50d7e) (w 0x20bc73383cd0b9a 0x3c41489bf0986 0x1b7a230c8310c3a 0x1e4419484738732)))) (q (q (q (w 0xf541e9895b156e 0x397c53f8b6e88f3 0x12e630e85cd0b12 0xe641d68bfd1245) (w 0x1da412d8ab70652 0x17d423c84b9105e 0x12a44e9869b1b02 0x118432c8651094e)) (q (w 0x20cc0bd88310c3a 0x14a45a5809b104a 0x3c40488231052 0x1b0c31c86348137) (w 0x20b404d883902f7 0xb401982248137 0xfbc72f8a4a805b 0x138c187819e8067))) (q (q (w 0x148c5a5430f91be 0xa5c55b876508c3 0x5440368e51057e 0x1b6c370830f0232) (w 0xa5a187c1e917ce 0x9bc0a88dcf00da 0x2ccc55b44b98232 0x19ec2e5875307de)) (q (w 0xe541cb8b790cba 0xc8418784b90656 0x3452187c25b03c2 0xe6432986570ea6) (w 0x12e4197832d072e 0x2e6a190c5570aaa 0xa5c111842b08c2 0x544370806d057e))))))) (q (q (q (q (q (q (w 0x218408c811d066e 0x24f41878d510642 0x38c4142883104b6 0xd4c25e88251066) (w 0x20b404d8c9d1056 0x3c41180431012 0x11f45128c9884b7 0x17342c48e5f050b)) (q (w 0x20c4733861d1276 0x138408c8655161a 0x3c411880909ce 0xc3e415882f0066) (w 0x162472f82851ba5 0x29a2142c93b0b9a 0x3c4118831046a 0x8d430e8284846b))) (q (q (w 0xcc00788090232 0x79473342359056 0xc3c11a88d109ca 0x20ac12d882f0066) (w 0x208c416809b193a 0x374441c800f1012 0x180432340338136 0x79624b8de88137)) (q (w 0x1ee416e80851a1e 0x1214131856d0332 0xcc41688291662 0x119c2b4423588ca) (w 0x20e411a88f70a52 0x20b42ab84d91a5e 0x12b4545813a846b 0x2c1a09dc26f0dca)))) (q (q (q (w 0x3c41183f501aa 0x20bc3a9819e84b7 0xdc034832f0ca6 0x186c12d883103ea) (w 0xcc1098833155e 0x20e43d18731046a 0x3c41184d91a5e 0x137c4908710806f)) (q (w 0x4ec01387b1006e 0x1d543b2842b0ec2 0x20cc412852b0e86 0x84c2b082350a46) (w 0x34bc41c85290066 0x20b4007882309b2 0xfdc4ee841c806f 0x208c2b082ff006e))) (q (q (w 0x3e416851f001e 0x33406580950ae9 0x1ee401bc2dd010a 0xcc4168483091e) (w 0x20a4598800f0ada 0x34bc41c882d0a52 0x79401b400f89b2 0x1ee40f2cb31006f)) (q (w 0x14a4414800f0332 0x34bc41c8033105a 0x794019400f89b2 0x3c416849b0f72) (w 0x3e02184d90512 0x1ee40198997006d 0x3c415882d158e 0x33450c8bf08087))))) (q (q (q (q (w 0x20e429485690906 0x4b436e82d70086 0x1ee401980850fb2 0x20ac64e8829158e) (w 0x13ca021c82d001e 0x373423e80a70cd2 0x23f20f2c00f1056 0x2540f282630a0e)) (q (w 0xb745108081019a 0x11a424787b9010a 0x14a43f9856f0906 0x2094419817b1072) (w 0x20a40218033105a 0x10e007882b193a 0x277c3c580bf189d 0xdc09684b50be6))) (q (q (w 0x6643dc808505ba 0xcc007882b0086 0x3e0f387d9105a 0x4dc1a980831b95) (w 0x38fa019cabf025a 0xd1c3c6403788fa 0x196c0f581a08087 0x20606880d7065a)) (q (w 0x124c35e82af0c91 0x14d42a28b9f0c46 0x1fb43de85ff150e 0x69444440bf8d0a) (w 0x14d42a28b9e826f 0x16242e68c5482f7 0x7961b68b128343 0x79e1af873f146d)))) (q (q (q (w 0x7d6031800d10f1 0xf842c9821d16ed 0x42409488c50082 0x21e4186854309fe) (w 0x2746c94235801a 0x1f45a183eb0f3e 0x55401e8353010a 0xc342a1823502a6)) (q (w 0x3443c810909fe 0xbec348866b063e 0x20c0b28434846b 0xdc1a9840d0322) (w 0x4b40a981551b86 0x1f8c27d80331a2e 0xc7c3fa8235110e 0x11e211ac2fb0cd6))) (q (q (w 0xe6415d425b85c6 0x70438e86ff0dbe 0x217445084d904b6 0x1944261867f1a86) (w 0x34141718d3916fe 0x221a12dc8930a52 0x3b4077825b001a 0x19ec5bc889e84b7)) (q (w 0x1cfc6a8808103d6 0xe541cc839717a6 0x2284227891f1626 0x25b44c8802f05c6) (w 0x2c041cc84148103 0x1c9439086fb01e6 0x276a131c02f0382 0xee42b182859612)))))) (q (q (q (q (q (w 0x2041318d3904f2 0xbc17188a104b6 0x8d4449896d1322 0x21e2040c1f5114e) (w 0x8d44b6825b193a 0x4a4462423586fa 0xb5e3fa878a8513 0x18bc16080c30901)) (q (w 0xbe40be89e68187 0x9d43cf868f12ce 0x2ac05480a516ee 0x23404a80930fea) (w 0x19c03280c285f3 0x59413a8b770f3e 0x65449a819702d2 0x25404987f505f2))) (q (q (w 0x19604982d7011a 0x373c6318bc5113d 0x228425286170db6 0x13f46e2406790ba) (w 0x96c4528067110e 0x153443c8a0b01de 0x33c00d87f50882 0x6e4ac88930a3e)) (q (w 0x30e28b82351149 0x3bc252867100cd 0x221c04088a51416 0x2ddc59888790186) (w 0x224c1d388450036 0x147c4ac800f114e 0x6041b989d1133e 0x2ac05480f902fe)))) (q (q (q (w 0x59406780650fea 0x6e14481650322 0xa24032c1650325 0x14fc1e0401b8036) (w 0x2060a3834680cf 0x3482061c2eb1ba9 0x220a11ac2ef068a 0x203a12dc8910462)) (q (w 0x37f2144c20f18ea 0x3443242d785ce 0x3443d42f9973e 0x2eec007430f9112) (w 0xcde17b87028643 0x22121afcd011111 0x7d4443436d9a3e 0x169c14a862087d7))) (q (q (w 0xf8c00c43f79192 0x11e632989fe88c3 0x23a20bac1751139 0x1aca25cc4af0a02) (w 0x36845d944c58a92 0x13761bf873e899f 0x282223cc479060d 0x33c226fc97d0a3e)) (q (w 0x27440c344e187a6 0x137e1be84de89c7 0x391c72744e78a02 0x14f42a888648a0f) (w 0x15d617189b08a7f 0x16de0058d6b0461 0xf222decad702fd 0x8260a9820900f2))))) (q (q (q (q (w 0x174e51780ab18ed 0x14041a78d4f09a1 0x17c62aa8bbc8bc3 0xf021a7c34f001d) (w 0x32ea1e0c01917ca 0xe5c37a46138a9a 0x18be14d8a048c43 0x67c08e802f0dc1)) (q (w 0x354418283070d02 0xc7c047899d065a 0x14c482463585c6 0x19b604689688cd3) (w 0xb8c19586690651 0xcba339c9bd0cd3 0xc7c047832b0186 0x140c21485588187))) (q (q (w 0x8c3ff8cce8853 0x15142a08019003e 0x15661be8ce68a83 0x15da347c05d19a9) (w 0x331400745778962 0x1bfe08488108deb 0x27fa381c0eb0b6d 0xa6c1d947059326)) (q (w 0x1c661b98ccc8e0f 0x2042398c6631765 0x14242b6477787a6 0x1e1e36089cc8a13) (w 0x1e7605483a90329 0x1e7443189d113ad 0x218a3d1c0ff02ca 0x1ec63ce817f0126)))) (q (q (q (w 0x353a2a5c0190a95 0x1ee658781171426 0x390a3dec3d11719 0x7c2a547d98aaa) (w 0x1a8629586a08a97 0xd0e1c083430d39 0xe064e786a9060d 0x11ca354c54319ed)) (q (w 0x124c1fe4473872e 0x140c53c857f0852 0xe3400744298d92 0x1b26547800e871b) (w 0x1adc324867b1395 0x1fd64fc800e8fd7 0x9fa404c65f09a5 0x24c50380c500be))) (q (q (w 0x344094823806e 0x280c3c948259022 0x346954829943e 0xdf43f089fe9057) (w 0x20be08a800e905b 0x29d41fe85450b01 0x20ce5c683fc9063 0x20de3128cf90d71)) (q (w 0x56241ccd5f001d 0x13c45e2840d1b06 0x370c206483b825a 0x240c1be8a0b01d6) (w 0x19ac09684f11076 0x2044294842d178a 0x24e2206c82109fa 0x13d42578ccb19c2)))))))) (q (q (q (q (q (q (w 0x155c59d440d881a 0x33dc692879289eb 0x10b4084854d0782 0xf0603685010862) (w 0x153426b83cd119d 0x2f1440c83c10212 0xf0620688130a02 0x1e4c03f8cd30199)) (q (w 0x61c5178165050e 0x10c673b80950302 0x1fc02481af084d 0x373c45d483b812a) (w 0xd2c4058835013e 0x116441d8c2902aa 0x206440d880d0862 0x1edc2528441178a))) (q (q (w 0xdf450582fb0332 0x208420688130a52 0x202a218c3c11022 0x2c5441a866f121a) (w 0xc0414088171b8e 0x333421389bf0d46 0x282c07684a5101a 0x2f1440c852906fa)) (q (w 0x5fc136820f0cdf 0x1edc04a879302ca 0x20445e282fb0332 0x103440988210782) (w 0x314156820c84db 0xdac0528e2d0696 0x254614826d00f2 0x10c420481990f6e)))) (q (q (q (w 0x9b62068bc5085a 0x5245688c61102d 0x4c03f82890cde 0x204c5e2843104da) (w 0xf044088529081a 0x6643db80951042 0xa260eb804884db 0x2b44063881708a2)) (q (w 0x1fc46088630152 0x1e4a156c0950faa 0x14a43ea82ad0f46 0x3c48182ad86d6) (w 0x20840cc87b704da 0x204420688130cd6 0x20d404f426d8782 0x15ac40584099b9e))) (q (q (w 0x129440d880d0256 0x129420489ec885b 0xd2c1d1890c8813 0x10b404f880b0096) (w 0x20341be8a0b0812 0x14a45e288191036 0x1026294849a8747 0x240c20482ad0f6d)) (q (w 0x373c1d1800f0cd6 0x15ac220881b101a 0x204413688210a52 0x9b620688130782) (w 0x204a083c107001d 0x282a156c0eb0b6e 0xab4136442d86fa 0x9b620683c11022))))) (q (q (q (q (w 0x24e2156c7030dfd 0xf0640884af19b6 0x4c40708cdd07f9 0x3c08580fb0f26) (w 0x13f41e08529085a 0x9b441082ad1026 0x126c3db40fb81d6 0x310466e87931306)) (q (w 0x14a428b812d07fa 0x13f413680fb1042 0x10dc6fb410b9022 0x42e25c810a855b) (w 0x1b9a179c2f3001d 0x56a1e0c1651852 0x240c2808c470086 0x10e007866b0faa))) (q (q (w 0x199c33b85a11899 0x17843dc88f509ae 0x10c6291856a881b 0x188c35e839519a1) (w 0x2cc41fe84b98d8e 0x15da2d0c5291022 0x168402145b78a02 0x204428f80fb04da)) (q (w 0x248a2d0c8210a52 0x28c406245e19b7a 0x27ac02085d28cdf 0x15dc3c9882907fa) (w 0x140417f8e7709ae 0x66402187b705f6 0x147c29488110b42 0x168641080fb04da)))) (q (q (q (w 0x1e4c4f580410cdd 0xbfc26b882905f6 0x1edc2808e770086 0x312020c0fb0332) (w 0x5e41438191188a 0x1fc5db40438126 0x10c0bf81650f26 0x2ac0208e770126)) (q (w 0x6643db80fb0a02 0x9d451d85e28083 0xdf4020878b126a 0x208405585a10faa) (w 0x30a2020c1990f6e 0x3c48181551876 0x3ec33585010082 0x1a1a020c1990f6e))) (q (q (w 0x8340498e2d08ea 0x65c1a583a90f16 0x1e4c614836b00f2 0x1edc0558bc50faa) (w 0xa2440b40438332 0x28bc641874f079a 0x2344b080c5050e 0x9ac17f804300fe)) (q (w 0x157c05580411022 0x208407d810b1026 0x1060cc87b70b42 0x10e0ca82af0189) (w 0x9d41b186c71805 0xf344c341958faa 0x2a40ca828d0092 0x1fc046817f0086)))))) (q (q (q (q (q (w 0x204c0b487b70faa 0x1a8c2fb8dce8087 0xfa42d5881718c6 0x27c049817f052a) (w 0x20d41be842d0f16 0x202c0078d9d0cca 0x1e4c19b83c101d2 0x64414980a50a2a)) (q (w 0x12940218c290be6 0x1f5440d880d1022 0x6643db8bc51032 0x16dc40983fd02d2) (w 0x9b4410804107fa 0x1062d0810b01f6 0x3c3a5838b0f61 0x1edc6e783a30d8e))) (q (q (w 0x206c406849b194e 0x5a4345856b0faa 0xff440985b71022 0x3c4bc86488087) (w 0x126c1d184830f6e 0x27b44e38dcf0ade 0x1adc3c5867b1b82 0x203431186c7195e)) (q (w 0x9ac25287d51036 0x10c409855f097a 0x3ec08585a10082 0x30a20cac82104da) (w 0x240c0ad8155068e 0x204428084b9001e 0x9b402181950cd6 0x168441080fb0216)))) (q (q (q (w 0x45427140418082 0x2f4405287928087 0xe4c1438295140e 0x61c394816502ce) (w 0x3ee04a87d50302 0xf440b382670309 0x29461b80c900b6 0x3ec08981010f26)) (q (w 0x16e04a87d517e6 0x19e27f810d00cd 0x21f207dc3a71805 0x1f82080c8b500c6) (w 0xa0c1dc89ff04f2 0xe2c007410b86f6 0x44e0e8800e821b 0x3a08ac1c5001d))) (q (q (w 0x230400741858632 0x716461800e832b 0x3a0e8c317001d 0xc74007420d8636) (w 0x9b6475800e84cf 0x3a088c111001d 0x45c00740ff81fe 0xa0e189800e822f)) (q (w 0x3a143c34d001d 0xd1400741cb8396 0xbbe177800e8513 0x3a178c2f1001d) (w 0x7340074313870a 0x74e0e9800e839b 0xd4a0ebc1d7001d 0xbec0ec431785f6))))) (q (q (w 0x77e17d81de83b3 0x3a188c311001d 0xe740074319871e 0xc764e8800e8637) (w 0x3a19bcac1001d 0x27840074345952a 0xd364c4800e868f 0x3a1a9caa9001d)) (w 0x2a7c007436394d6 0xe2e549800e870b 0x1c7cafd001d 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(4,17614035657403322253988199937570127876),(5,16979255381),(6,8120885333),(7,1474612),(8,1805979735667294212),(12,119860593524869),(13,1026901538876981348),(14,163),(15,119860593524871),(17,119860593524883),(18,981897982155816976),(22,37936372719621),(25,614088083253639090083330424994),(26,44531186570352089894799742739761135621),(27,15436669071),(28,16912916604),(32,1135044006570106920),(33,8117526758670313209996),(34,118760477745285),(45,544758000260230671513274163240),(49,16980287575),(50,12751913107),(51,123709353992325),(52,15504023687),(64,7859141737247642034309),(68,454916894382956561),(71,1491011),(77,8781695140107338227888),(79,14647097636781151133702),(86,7674777876554807648392),(87,269902968825057839341090422788),(90,262474421894980846719814647812),(95,9445872502354197790806),(96,463924641380319239),(97,32038821863774984626946052),(105,10404378035472652779547),(106,4058747614811174461495),(108,117110270763170),(109,391858251249393671),(110,139103321890985),(111,127008962437301),(112,120411020517526),(113,7231938918596048126085),(114,138554371768461),(115,1008922872884494423),(125,17181663415),(127,10000425012),(128,68176902283348),(129,14497276051),(131,1220660),(133,68723033874464),(134,12684992564),(135,968330550303973414),(136,10000310324),(137,95118829854772),(138,95119098552372),(139,117107988668468),(143,1010191112391524742975638306882),(154,1139528367697362984),(155,1139528366220427350),(157,556767917372121757327912916880681334784004),(158,64987068476136914322260103),(162,2251609940427082846475225064292398),(166,53331011903505),(171,3911124121526621863942),(175,54431530385428),(176,139103724544162),(177,71939794170730649035915445),(186,138555176222816),(189,9335065932723589333078),(194,828760198978109492),(196,16980344994),(202,101166680678452),(206,309514329667076999896671682592),(207,1819512527802261548),(208,127008962420909),(209,6375989316),(210,16980435134),(212,8275532635339926829490472726577196),(213,50583239294995),(214,71335183677961896652873934),(223,10773132750418941878276),(224,10773348923201055662084),(225,10773348927599370608644),(226,855785096552300596),(229,92919806599220),(230,125905424130100),(232,846777896961998900),(233,125905692565556),(235,125905155432500),(236,774711505958502453),(237,2751774737),(238,1026915284316102788),(239,1026915284114505781),(242,47832447131655),(243,37481238784529428497416236),(246,2150173131189928879590152545517590),(247,7181353014),(249,10846928735012546469894),(250,1139536058171293783),(251,837764099563765895),(257,3099323250600973582342),(259,1040455772629491847),(260,65289779514854693804327057),(261,819750800968704134),(262,846774597487591476),(263,1035923583082487942),(264,1035927981531652230),(270,123709823844559),(280,138546787311701),(281,486445391383273513),(282,117110270763172),(283,56631426015279),(285,959370087072440498),(286,1130507972356915350),(288,114360820310158),(290,68723637919792),(291,67627347927127),(292,53330340814865),(293,139103321735318),(300,10182985580289221369860),(301,138552828133500),(303,1153045214162247887),(304,127558852821190),(305,2150183032292170018338127661539349),(307,846777896022474804),(308,3726656680788855595061),(309,1135030266232471759),(310,103363959160884),(311,14647106643980540108804),(312,1153060607526371541),(313,56630687752199),(314,102266259734690),(317,454889953395015685),(319,126457864577158),(321,101715899752500),(322,28412966872745219692077060),(323,12416524340),(324,12416639028),(329,990880988799352980),(331,68726255362056),(337,2072759),(339,6241755206),(341,8032106581893267862889342724923406),(342,126458535805143),(343,105016045478050),(344,139102986346658),(348,95119098388615),(349,10256777048639016419346),(350,1139547059529613432),(351,53332153065480),(357,14905446627756126642193),(359,981897982156128310),(363,549493036447866899),(367,1842030525804879918),(374,8781695141208057888974),(375,12282388532),(376,12550823988),(377,12013690932),(380,8043744303019680432249),(382,1297089471992569865),(383,1802387),(390,15101239492),(391,1035945576267456614),(392,103916265316404),(393,12685107252),(394,30239724216352),(395,1116994424628641845),(396,16980090932),(397,828762946817654836),(398,103915527094324),(400,77380587633839737316589620),(401,973052911028459847600014983206),(402,9298190405637694103591),(408,8302030245798761267240),(409,56629546836000),(410,968382783818195111),(411,1499188),(416,118209782120595),(417,563017027187785773),(418,118211795779636),(419,828760199582089268),(422,1139514621251829812),(423,16711622708),(425,6789226072425796649012),(426,16980385982),(427,391851654649405462),(428,129757876101284),(430,2150187974379776882291625731211270),(431,139103657705574),(432,4501284810151336271898),(433,972878686528249908),(435,1139537714687484116),(437,101165003055239),(438,139103255052384),(439,103910358720529),(440,26391030841351),(448,37782916814587378608283698),(449,1135026966690889852),(450,8449437545956878884916),(451,9335079424828760301736),(452,378315014492176388),(453,1022418281489924148),(454,16979869748),(455,14429610036),(464,1153060607929049172),(477,80273342496835),(478,140752589652175),(479,125906229469331),(481,16980418741),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(488,102266460979345),(494,11953940565911451246596),(499,14026309640),(501,1139536064412590180),(502,57430765657770602478772260),(504,16711983320),(507,8560320698772324827284),(510,981897982156013608),(511,12027736550504854511622),(516,68725986992145),(517,855780146803818641),(518,616560638454150989234746753172),(519,123155302629472),(522,14610298722576773791788),(529,6457121613859492298888),(530,2751758353),(531,563000534983155748),(532,136904298528808),(533,15053020595190753755202),(534,68725651185684),(535,923326993851793540),(536,563003286044237856),(537,7010586989211723513926),(538,932334193106534532),(540,1139534412930908308),(541,986377388634980484),(542,441403896880578610),(543,1843413),(545,1121520017039098063),(546,16711950519),(551,2287666511357753499685),(554,1044961022799651021),(559,130307229155533),(560,1031444175261311109),(565,118211393077398),(569,1751958533391704108),(571,118761685713032),(572,563009331076177940),(573,1648374095245066310),(575,1153045214363582677),(582,563003284902903825),(586,9150598490336890331256),(589,6510313489),(592,94568872886414),(605,2535563673064706714421764238442528),(610,1153060608667295932),(613,136904768676023),(615,8412688192243150291092),(622,15089999660526044921902),(623,7969952775289411379241),(624,563005484463202345),(627,9187437884154241785897),(628,7181492262),(631,65289927088805083517845558),(634,53332153065504),(643,20771337532981402851932600449441513476),(644,20605184110272661353157096541172285472),(647,52232909922324),(651,16711901399),(653,9150242665829321703544),(654,137454054760658),(663,1008906931979452512),(664,307041169708493863709275947074),(665,123709756711093),(668,14462711280078936195113),(671,1139532215988371540),(672,1139534415615705294),(677,981900731069595794),(684,562984041973194793),(686,1121520014622638228),(698,68723168157716),(699,120411020501140),(701,9298172442926567243900),(704,1153045214430691533),(707,1040449722765156487),(709,4058770141607484596265),(711,2028404387190916764624879892971526),(713,120410818642060),(714,490938544308133925),(719,71939794175235349114642608),(721,139102516609205),(728,824253300681654417),(733,127008962699471),(734,623989487800145833646370226316),(739,104461859872838),(740,127558852591782),(743,9335079445719279796372),(747,101167217885353),(752,2535568627544799430176282276905004),(753,16778911919),(756,7181492294),(758,53330475032593),(759,17181941991),(760,53332421566486),(761,14698397846),(765,1639370194458083372),(766,1639378441399271468),(773,5192923331761019356561456697557076),(776,9445872489157440684194),(777,959379433189646484),(779,47834259185671),(780,201218077802542),(781,201218077605934),(784,68723436609568),(787,140754200207543),(788,1044962122311327951),(790,56630687719446),(791,144296673280162957671068393711234342780967),(792,16980385980),(794,32040260853936719080628262),(796,2072783),(798,2515281263460796870657674316087304),(820,3173222820734921252885),(822,83022859837526),(824,53332018872397),(825,30528771533535250578071605),(826,436900846203306001),(828,16711950505),(832,55528894382125),(833,16779108527),(835,114358941220999),(836,3006759),(838,1949883),(839,8781690626611434561671),(843,1297089473267761168),(844,8781690634855623720968),(848,4612235513113774497852),(851,140754468937941),(852,123709555384467),(854,3833831032339546779526326211854472),(855,9445872504003732709408),(856,139104060407996),(858,127008694264015),(868,972894630118359092),(873,1751936540138848260),(874,16779165879),(875,1769950938648330244),(876,15301697621),(877,1787965337157812228),(878,1532054),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,7748447747163028619411),(884,3800421136335905292304),(885,3318025),(886,3318029),(887,3350797),(890,1121499673254854708),(891,3252501),(893,3318037),(894,3350805),(896,9297717514482680668199),(898,563009333827641380),(899,34088887377959),(900,3350807),(901,14315123785353289572356),(902,17181302934),(903,3318043),(904,11953940565911384195142),(907,17181376695),(908,851249055560015940),(909,192420978090061),(911,3219749),(912,3252517),(913,123151745204276),(915,3350821),(916,9335043388883439091857),(917,9445746396616090771590),(918,140751381299362),(919,9150616485492067303544),(920,8412737733488519839876),(921,2150158270771006118240178636439596),(922,1769972931565568044),(923,846771848037433477),(924,1783483730447679532),(925,563003834994483255),(926,1819512527466643500),(927,1842030525603495980),(928,15973753022),(929,14352044320389790793794),(930,14499618272979467206722),(931,563003285440184340),(932,68725584339004),(934,534854477731978009061391564837),(937,68727664844845),(939,17614299425299583302709274226899599426),(940,3318085),(943,3252551),(944,14942340130748496445506),(945,9445872497403442348194),(946,14610298737421724516418),(947,3911173669917072728105),(948,68726255427661),(949,2097327),(950,968374536742650001),(952,1819512527668027438),(953,574474002032855403502871437362),(954,31133566502751391032377410),(955,954855486757838888),(956,136349576364152),(957,118759605330056),(958,1044962122311000230),(959,1117016417478754424),(960,1153057859149955192),(961,3318111),(962,1135034664748851407),(963,139104932823202),(964,1071983718196207782),(965,12819202210),(966,66498890031610684440100996),(967,80273342496875),(969,756685010740740136),(974,11745312913),(975,1026900988382969956),(976,954843394345042004),(977,99516675154065),(979,1134987379439861884),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(983,1008886589873487968),(984,6936791012318123294865),(985,139100570427556),(986,54429382639636),(990,932347388319899788),(991,104465752809644),(998,391858250309730311),(1001,60480052510807),(1003,1153060609606852813),(1004,563003285842878544),(1005,1026939476591943827),(1007,116561924366471),(1009,15101255878),(1010,567041827846159105529970335794),(1011,860244157368016937),(1013,9445804936811626078300),(1015,46734747541509),(1017,563003285440143392),(1018,959382182504931380),(1019,454893802491289620),(1020,16980418748),(1021,6899911046515666501794),(1022,131398552559703),(1023,118207298977924),(1024,1153060608129400886),(1026,77380586962747861326274601),(1028,1130522268021588116),(1031,792729751416569992),(1038,1139510773430386742),(1041,1035937327514755217),(1042,963886879765110824),(1043,454900949786730532),(1045,756672915240050728),(1046,68726724927524),(1047,14295408692),(1048,77380587521267341636993064),(1049,65893984233305266644418600),(1051,1153058959399714991),(1052,140754200223796),(1054,454900949786730537),(1061,139103590326441),(1065,2150098844208105591415719610859524),(1067,1117012568181407864),(1069,887309742778802308),(1071,10134519862),(1072,423386197419933718),(1073,99517480665250),(1075,100617462005910),(1076,9445804950009323200717),(1077,968362990125498500),(1079,1116972980930379896),(1094,68726724984891),(1100,1044962122512392367),(1105,824253300681654414),(1109,118209782366374),(1115,32038969451241121964507145),(1117,56631157776466),(1118,56631425835015),(1119,1139548160517644476),(1123,12027736550504988786756),(1125,123314344747336099095494722),(1126,108313439240333),(1128,463909248217456662),(1129,56631157776406),(1130,131401304367238),(1131,1071984270166614182),(1132,17181819091),(1133,6789226075725002719382),(1134,67624126308374),(1136,1130524467246309524),(1137,34088551882774),(1138,17614360195764021198591595850531774470),(1139,140752589619405),(1142,116558367064148),(1143,13758750865),(1144,1067469668241670228),(1145,60480052568134),(1148,855780697969049745),(1149,828761848916770978),(1150,32040039506532928642973762),(1151,977373484559269928),(1152,8707854109071898083473),(1155,121502813560914),(1156,50583239294981),(1157,139104932921560),(1158,101167352037526),(1159,55531511914532),(1160,101167352135830),(1161,140754468831420),(1162,463926291520200745),(1163,139103322210492),(1164,1139536614907101238),(1165,563005484933021741),(1166,101167217688712),(1167,562979093835259945),(1169,262470492037476332793191841836),(1170,8449568142649289932933),(1172,103366442524819),(1173,959370087072440467),(1175,1130524467044843668),(1176,53330877685777),(1177,828762947891413139),(1179,88255274414892394825711620),(1181,127008962691278),(1182,9999908916),(1183,1139529467276443796),(1185,101708449873960),(1187,495452590436704303),(1188,262473513614020486333089488917),(1189,1153060607593390268),(1190,140754468577468),(1191,136904834859108),(1193,959364587232329875),(1194,105015642783906),(1197,1639370194458026028),(1198,950360688727212182),(1199,1139534415481462938),(1201,46733808001044),(1202,8389484597),(1204,10134519894),(1205,101166009729078),(1206,32989040254996),(1208,15973638334),(1210,454896551270432809),(1211,53332622934095),(1212,99517681909905),(1213,1139534415615606868),(1215,90712930852902),(1216,16980287693),(1218,4575283464424686755886),(1219,563003285574426692),(1221,959382182505381981),(1222,310770916827136005),(1224,32989040255012),(1226,828762948898160788),(1227,16980336855),(1228,17181278358),(1229,495452588020785190),(1230,34088551882790),(1231,139100905914530),(1232,1040455773099253903),(1233,463926290647785513),(1235,10000318548),(1237,454892702644117542),(1238,16912310364),(1239,1076416940488450089),(1241,77380034150470326601253037),(1242,1153052362061512877),(1243,125906363785349),(1244,138000387637410),(1245,68723033899040),(1246,55531511914516),(1247,55531511914578),(1248,972894631594369157),(1249,17614360195764021198591594200123359236),(1250,1026920776303419446),(1251,563017029335531597),(1252,454910295165706260),(1254,140754468700322),(1255,563009333827764284),(1257,68725651431484),(1258,563000536661000252),(1260,20771337609743962300903637598471553056),(1261,3468379745205874638852),(1262,47832446869511),(1263,14765744338),(1265,16980385999),(1266,68725986926624),(1268,837764099563708551),(1271,15973703870),(1273,140754468847806),(1274,100615448461398),(1275,30240126844950),(1277,8560320698775009263749),(1279,68727664902197),(1280,454892702174330888),(1282,17614340000019892293831591029203386408),(1283,936845491127328910),(1284,4612140932571314167849),(1285,563000534983155732),(1288,12751847447),(1290,14295687315),(1291,7231902889799566033029),(1292,936844941103079560),(1293,114358941237381),(1294,16712007864),(1297,16980582638),(1299,15101255825),(1300,120960776315090),(1301,16980082861),(1302,113812205387921),(1303,9298149904035225960588),(1305,113260906021007),(1306,14228693133),(1308,130300517253180),(1310,1126024165750923445),(1311,234199826416320516),(1312,140754200363221),(1313,1135044007711178792),(1314,8449626720234194182292),(1316,1013430876934627527),(1318,1153052362061488304),(1319,495452589698629654),(1320,13892968602),(1321,114360954527880),(1322,990895283725566097),(1323,69823804902881143901438114),(1324,1071961177268347046),(1325,55531041751060),(1326,563005485268770898),(1327,60480052568102),(1328,60150848751903525773131908),(1330,56630419439654),(1331,123709353541768),(1332,495452588557656105),(1335,633901773896041289189075361833),(1336,17181278370),(1337,139100905988258),(1338,140752589619407),(1339,563009333156831302),(1340,140752589643992),(1341,1071983720075149383),(1342,118759605059717),(1344,463918595072901142),(1345,454892702778163205),(1346,105014636109975),(1347,1153060609606852796),(1348,1035945576267300947),(1349,56630687973398),(1350,104465349918855),(1352,139103724904655),(1355,56628540219439),(1356,43985028849681),(1357,60480052453414),(1358,140752589652183),(1361,9445872477612367298735),(1362,100617462079638),(1363,53332153065494),(1365,1013406682913538184),(1366,990895283188695173),(1368,56631627538470),(1369,307039658735623721469522329636),(1370,9335065929974743187604),(1371,2150098843603716459575852614696964),(1372,56630687965263),(1373,118759605330068),(1374,140749770686626),(1377,140752991912098),(1378,1130533264211607716),(1379,6510329873),(1382,125358352932996),(1384,55531511930965),(1385,8302007727799147970708),(1386,16980492513),(1389,3136216737647807332357),(1390,563005485268770869),(1392,860283745827127432),(1394,68726725304412),(1395,563009333827960868),(1397,382843355748802580),(1398,2150190453584585897409895756611588),(1399,17181941950),(1400,83020040822869),(1401,495452590436704297),(1402,495452590638030889),(1403,105009199374355),(1404,9445858922276820926486),(1405,15101296785),(1407,463901001544704022),(1408,47832917008403),(1409,32989308690452),(1410,53332421550148),(1411,463918594536169494),(1413,104463672156295),(1414,463924642386993193),(1416,954863736451006548),(1417,391843407506776071),(1418,70126146709430938404036629),(1419,792728651904958600),(1420,1116971880478941276),(1421,959382182504931349),(1423,8412706206641659805877),(1424,8389484636),(1425,9335128984766096269408),(1426,68725651243067),(1427,1117010915222388856),(1428,1126017567943016582),(1429,37480722203628425615786028),(1430,110016861721360227189096492),(1431,90712461066248),(1432,1794261),(1434,2072814),(1435,2072807),(1436,17181941943),(1438,2072766),(1439,463909248687333417),(1440,9298127387684947132540),(1441,76170444090422164391624848),(1442,140754468692149),(1443,68725651152941),(1444,136904298651829),(1445,8389361723),(1446,563017029805137953),(1447,56631425687559),(1448,56631627210784),(1449,59380540940324),(1450,14905446623357610328096),(1451,56631426277455),(1452,105007051849766),(1453,1044962122244161712),(1454,59380540940356),(1455,262470492037476332793527459884),(1456,1031444175731146949),(1457,17614360247760827874246398087079804932),(1458,8781713156155114905767),(1459,56631627014151),(1460,5111704550177276009935982604419208),(1461,37782953708079925550268453),(1464,4612140933121606918180),(1465,4501446957881608257557),(1466,22542538678277),(1468,16779108542),(1469,1022438075987558469),(1470,990909030104334517),(1471,563017030140862524),(1472,15973466235),(1473,17613609736706072651362042559250710532),(1474,100617461874836),(1476,15503991003),(1478,113811265822860),(1479,127008023109777),(1480,16980345020),(1481,269902968788186869195566759980),(1482,1153049061915754605),(1483,68725651497020),(1484,127558852821158),(1485,1819512527466668073),(1486,16980025517),(1487,981902380337037398),(1488,1035927981732978822),(1489,3910993502292410744876),(1490,30239724142609),(1491,15973769406),(1492,139100503318690),(1493,68725584339012),(1495,56631627382820),(1496,463926292258414633),(1497,8412688192243149996164),(1498,66498742345049960996716628),(1499,113809185407112),(1500,1153060606586577058),(1503,41543060664510646863053681473520681094),(1505,1153052362061701286),(1506,2040039),(1507,1153052362061701318),(1508,2535563671855448907461402672087084),(1509,136903963369685),(1510,118209849516210),(1511,65591457671026627822321797),(1513,378313914779222020),(1514,32947139744644019507281964),(1515,88255274563521079140515880),(1516,1130504673687797908),(1518,9297978721614351212598),(1519,851249055224471620),(1520,6789217039383924539477),(1521,68722698330144),(1523,51682885427219),(1524,1010196854899879905402200621122),(1525,69823804943402543954854023),(1526,990904630581035153),(1527,2535563673064743729522496907083842),(1530,17181917359),(1531,7859141737249454276770),(1532,792713258406576263),(1533,16712007896),(1534,53331616104480),(1535,68726255534157),(1536,12819292332),(1537,17181663422),(1538,130307430326404),(1540,56631627604047),(1541,463924644199129120),(1543,75868876875959185482023074),(1544,56628540227631),(1545,69521647351997886754103337),(1546,56631426162767),(1547,1008923424519667808),(1548,215511728767022),(1549,32988368994321),(1550,88255311515560969450618884),(1551,131407076188294),(1552,131407277514886),(1553,140754200223927),(1554,26391030702085),(1555,16711950520),(1556,92369111253032),(1558,9335065929974743072916),(1559,8302025743848468627606),(1560,55531042029576),(1561,16846168279),(1562,1044961021390258340),(1564,118761685926071),(1566,7969961814929762754695),(1567,136904768684216),(1569,6198763614035793461288),(1571,118759605043335),(1572,9150598490336890814584),(1573,16980386005),(1575,936845491127328904),(1576,1134987380178100348),(1580,454896551404675113),(1581,10219973647878851231810),(1582,83722024154955344087973954),(1583,139104932896952),(1584,16711983288),(1585,56631157776469),(1586,101165137272965),(1587,12349530278),(1589,57430765657770606170251351),(1590,68725852823612),(1591,37480722203628425615786021),(1592,55531914567716),(1593,56631627522084),(1596,436899747497435168),(1597,563003285842878496),(1598,68725651120160),(1599,60480052568151),(1600,68725986992195),(1602,16980582607),(1604,100617260679318),(1605,55531914207237),(1606,56631157809239),(1607,1013430876733325493),(1608,16980418780),(1609,138003206561927),(1610,1031427680908943508),(1611,119309763559561),(1612,71939646596776408078729384),(1613,17181917415),(1614,1761493),(1616,1139536064413335652),(1617,118761685418120),(1618,14026326084),(1619,53332018831392),(1620,1153060607929049304),(1621,963869836059918422),(1622,17614238573116594006839822205619388460),(1623,17181565118),(1624,15101264080),(1626,16980295843),(1627,59380540940373),(1631,54432000286740),(1633,2072751),(1636,16980582590),(1638,563003285440069692),(1639,9335034403677772824780),(1640,68723637919776),(1643,8449622214436684669076),(1644,16711983329),(1647,14430150839),(1649,1035947775090065607),(1650,486444291670286381),(1651,279256165937225769),(1652,20771337597365468786936038550950920238),(1654,16980304085),(1657,123709823844560),(1658,118761685573767),(1661,16980385855),(1662,15101255751),(1663,140754200232117),(1665,1139528367697477686),(1666,68726725247029),(1667,828761849184550973),(1668,68723033915428),(1670,2039991),(1672,112711754195080),(1673,963850594338021462),(1677,1117020816129425449),(1678,139104060448981),(1680,959367887847833764),(1681,170161456337575601869779096912309474443270),(1683,563017029805056045),(1684,74961665921338911549997204),(1685,756672912958324776),(1686,963863238788849750),(1688,56629546967087),(1689,279253416822349843),(1691,563000534983090213),(1692,563000534513369133),(1693,463926289976598566),(1695,563003285104599072),(1696,11953940565910712549380),(1697,68723168157732),(1698,56630687997974),(1699,1121513419298078901),(1700,32040076422541273222185026),(1701,968375087236792486),(1702,120410953269398),(1703,950360688592978068),(1704,47832447107091),(1705,463901001746030614),(1706,17181941823),(1707,90713736273973),(1708,51133398310982),(1710,14315123789751604518916),(1712,17181425775),(1713,16711614633),(1715,138003139313814),(1716,1071974922103275670),(1718,972895729361526931),(1720,1040450275608510671),(1721,1153045214162231501),(1722,8264965586775809491040),(1723,123155436830816),(1724,13429788187545255379012),(1725,33550569483644323670048772),(1726,1139548160517742780),(1727,17181712589),(1728,68727664771117),(1730,127008090284179),(1731,16980385975),(1732,1022438075987951764),(1735,119311306784854),(1736,3910993502292410728487),(1737,120956212371596),(1738,136903760986196),(1739,136349442162808),(1740,252559716987521837668862312452),(1743,262463237744553761983627837444),(1745,16912310325),(1747,71939646596753318401589398),(1748,8412679160296561352741),(1749,1134986279256858705),(1752,262460819745340580137078677510),(1753,1008926177124515936),(1755,14905446626106859135008),(1756,53332153065540),(1757,454892702778335252),(1758,8389492795),(1759,1153060608667254963),(1760,130306893258900),(1761,118761685418119),(1763,2028404386586195586886435954900998),(1764,137452846563478),(1767,119687567288493311217205314),(1769,15504023718),(1771,1071983720074371111),(1775,56631426146372),(1776,14698397838),(1777,454892702644117512),(1779,118759605035144),(1781,463904850171043881),(1783,118209849229448),(1784,463901001410486280),(1785,7748474768760792842387),(1786,972894629849530501),(1787,1035948325315731662),(1788,83020040822866),(1789,118211594469559),(1793,29140078370836),(1796,56631157776435),(1798,382836208453361669),(1802,463922444504588329),(1803,309517956776590750106926620691),(1806,12819243040),(1808,2150190453584401461496005454520324),(1811,463926292661051433),(1813,3173137230899041058820),(1814,7305658333200229924999),(1815,68726725238869),(1816,463926292795285545),(1818,1153060609606910013),(1819,14497276102),(1822,495452589698506793),(1824,55531042127892),(1826,6789217039383924580437),(1827,68723436593188),(1828,34088820334630),(1829,68726255476821),(1831,262463237744567271133242507268),(1832,55528357437448),(1833,454917444138770437),(1834,463926292795170823),(1836,454917444944371744),(1839,15504023750),(1841,68726724976693),(1844,927845988051370128),(1846,982950687764386498554651525143),(1851,118757189099655),(1852,463918594536169513),(1859,119688268305299409180672066),(1863,563000536124137532),(1865,234198726703366148),(1866,68726725247027),(1867,1152978134153748521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a1c9c78d001d 0x2e74007439d9752 0xf0658f800e8747 0x3a1f4c7db001d) (w 0x325400744b997ee 0x1456647800e89c7 0x3a1e1c3c3001d 0x1b9c00745a19a42)) (q (w 0x174e4ca800e8b6f 0x3a1dfc3bf001d 0x2d14007466f92f2 0x1b9e6b6800e8cef) (w 0x3a37fcbe1001d 0x26dc0074703954a 0x1d3e722800e8e97 0x3a3c6c81d001d))) (q (q (w 0x219c00744398872 0x1efe3df800e8f73 0x3a158c2b1001d 0x24a400747db90c6) (w 0x37606e800e8fc3 0x3a40ec8fb001d 0x212c00747b38f66 0x168e2d1800e9053)) (q (w 0x3a2e7c5cf001d 0xe1c007472f8e5e 0x5860b0800e870f 0x3a3b1c763001d) (w 0x2d2400748359a0e 0x212e48e800e9077 0x28ba11dc23b001d 0x28f4007485d85f6)))) (q (q (q (w 0x21965be800e90c7 0x3a433cd47001d 0x36400748719256 0x38e071800e81b3) (w 0x3a439c2fb1685 0x14cc00740df81be 0x58e0b1800e8a67 0x3a01cc039001d)) (q (w 0x353c007487f97b2 0x8d611a800e9167 0xca460ccab001d 0x175c007403385f6) (w 0x230e5c2800e8baf 0x3a040c081001d 0x33fc00741a18342 0x1e8e3d1800e918b))) (q (q (w 0x3a3d8c7b1001d 0x10c007440d881a 0x10e17d805a801f 0x16e1ed89631505) (w 0xbee4408bc510f5 0xc2a1edc4fb0559 0x1072464c0ef15b6 0x1c1a467c2231bae)) (q (w 0x1f6a383c635033e 0x10ba46fc31d14aa 0xc4c10648e982ca 0xe2c2d448eb85e2) (w 0x23de27f8ad291eb 0xc7226ec37709b9 0x1b823cec7b10f3a 0x2bea3d8cab706e2))))) (q (q (q (q (w 0xa240e248fb8a6e 0x240e13e8ce4838b 0x8c235bc68b0d6d 0x2f1401942318016) (w 0x304715403389f6 0x241632c84a9065a 0x9ea48ecb71121d 0xf4c48e427b80e6)) (q (w 0x248609684f2923b 0x249e08280f9085d 0x24a61be854f1121 0x27fc495c44d0bf5) (w 0x92a496c37d0d3e 0x1314448424b8232 0x3164262c37306fa 0x2102119c2330bea))) (q (q (w 0x204c3688233088a 0x19e44438bc51112 0x17d465b4233911e 0x8cc1a78c26888b) (w 0x41c18d4233911e 0x223c66c8232926b 0x24e63a788868467 0x250644783511ac5)) (q (w 0x34124a2c4b31765 0x11cc38549518a52 0x3bc33489910e17 0x25660d78c7092af) (w 0x33224b0c74b13e9 0x19124b1c88f074e 0x267a157c9f3055e 0x17fc15786458c4a)))) (q (q (q (w 0x1a143f68a870bb2 0x29bc44349678d82 0x222434286c112ce 0x2504409888f178a) (w 0x21d2360c9631082 0x2f1444486271c4e 0x223c36389411026 0x258c62c884092c7)) (q (w 0x22441be8813110e 0x33324b1c9410d82 0x14a4216837d162a 0x17645fd8d9512cf) (w 0x8cc44286c11122 0xc82360c88f12c6 0x317c1c3868517ea 0x25043f688910d9a))) (q (q (w 0xc8644786c1069e 0x20404387bd173d 0x311c189854d02fa 0x15dc206815502b6) (w 0x1fb443a8d950d92 0x41c447834f1282 0xc4e36388c48103 0xb841778aff1081)) (q (w 0x318449c43879026 0x8cc442888f069e 0x20636083210102 0x2672119c1af0309) (w 0x254a190c2a50552 0x10943e1440d85e6 0x25a22bbc7a906d6 0xbcc2bb46c983ae)))))) (q (q (q (q (q (w 0x99c0e881af03ae 0x138a2bbc10706e6 0xdcc2bb8813020e 0xb0c2ed825689c7) (w 0x15de0e683bf1a5a 0x9342eb82b30d7d 0xecc196839503c2 0x34b427181191082)) (q (w 0xb842e9887f077e 0x15dc0e68107030a 0xefc696810702a2 0x4e00989688567) (w 0x1fb41ca810d177d 0x7841c3888905e2 0x46419582e1065a 0xb841c5887f04ce))) (q (q (w 0x210400988c1030a 0x4e4b086c90566 0x344c11082f30465 0xdaa119c15100da) (w 0x374c4444387820e 0x204c11981e103d6 0x2302119c0130566 0x1d02119c233070e)) (q (w 0x212c0cb805911aa 0x9241d98885072a 0x138c11987c3059a 0x16600982b31026) (w 0x16442081071185 0x6dc49540138026 0x16612e8e471cc6 0x8ce25984b10a95)))) (q (q (q (w 0x97660186330d7d 0x2b32159ca390b59 0x30bc2bc804516c2 0x2cc447f812b061a) (w 0x12f41d3855f0a86 0x1afc3fe8818870f 0x2dac723438b96f2 0xb1c1cd84db06b6)) (q (w 0x2f41da856d0832 0x28b43db8199091e 0x1d4437783fd0116 0x36e43b0842b07c2) (w 0xdf4406881b079a 0x12f469585231662 0x1843c9898b004e 0x1d4c34f869d0d42))) (q (q (w 0xe2c32f867b047a 0xdf418f81970142 0x1f5406c84bd1a56 0xe9c40b8109142a) (w 0xe1c40a88130256 0x1b2c657408b993a 0x2f62a1821c8143 0x135c228823309a1)) (q (w 0x36605e83310212 0x36405e83310af1 0x44c10640bd89fe 0x74c10640d9821a) (w 0x20bc1a388da8467 0x202c4a182ef0faa 0x20ca198c80b0256 0x19bc46f80930a9a))))) (q (q (q (q (w 0xd6e3ea87db1662 0xe1e05e8ac71029 0x46451688ef07f9 0x2a416081e110c2) (w 0x19bc1ad83a90c4a 0xe1c3db8b310faa 0x185a1c3c331105e 0xf8409d88650946)) (q (w 0x2a3209dc441004e 0xbfc09d87931852 0x11042a68dcf0856 0x15542ab880d1036) (w 0x19bc0468b8c8277 0xe6e26e8c1a8717 0x1234310842b0e7e 0x30a41c587b70332))) (q (q (w 0x4ec1fe80b3032e 0x1f5440d82990752 0x15542ab8b31101a 0xedc16384dc8277) (w 0x1d84215819f076a 0x9dc3db8199091a 0x155409d87db06b6 0x20bc19883870aae)) (q (w 0x20ac40687d51036 0x17c209dc0bd102a 0x122439c876104de 0x27641cb819f005e) (w 0xa742468d4312da 0xdf40cc83b51376 0x22c2c68b928663 0x2d2c446852309ea)))) (q (q (q (w 0xa74198880b1746 0x123408589bb076a 0x2054406881b0332 0x20ac09d837d017a) (w 0x153424e80428117 0x1e2c1e88a068087 0x286c6148a2d0dba 0x10c1fe80ab092e)) (q (w 0x4ec3ea808b0f6e 0x15345f640439662 0x4ee1e681a28117 0x10e0218c9d1025) (w 0x2054020854f0f0d 0x10c40f87d5017a 0x1a1c62180cc8087 0x24c0fb8792817b))) (q (q (w 0x1b741e880bd011a 0x20943ea812d05fe 0x15ac24181990f6e 0x324441085290ad2) (w 0x1020fbc0431022 0x1f540fb881f0f0e 0x248c5e48b9683ef 0x20543658a9c8663)) (q (w 0x207a1c3c1f706b7 0x10c408800d0852 0xe1c214c813077f 0x14720fbc1f7102a) (w 0x61a1c3c68b096a 0xff2228c08d0222 0x18745c486cb10d2 0x3440985bb0b9a))))))) (q (q (q (q (q (q (w 0x2f1440f80431022 0x128e23481a88913 0x2044410896701bd 0x2e0434d44db8086) (w 0x14762fa816289c7 0x326415a896709c6 0x162430e85c509b6 0x10c40888210a52)) (q (w 0x122440a44db9922 0xf34652448989b6 0x4c40a844db8af2 0x173424444e380f2) (w 0x15a627c8df68913 0x15de1e7848b0831 0x31b414086711725 0xdf468289d3084e))) (q (q (w 0x14a42c6880d1036 0x175e02188111042 0x3ac5ea829911bd 0x14442878e2f1b02) (w 0x20343ea881b11fa 0x204441085291696 0xa4749450f8086 0x107c26484a907f2)) (q (w 0xf3c338848b0aee 0x1edc2eb850f0a52 0x163441085290936 0x122440c84d903ee) (w 0xf3e64880431022 0xeb44a18a3f0655 0x1a7c075815106fa 0x32fc1ea806d009e)))) (q (q (q (w 0x107409686570c9e 0x15bc2dc85b30346 0x121464888210a52 0x20441e7847108da) (w 0x122440c81f70086 0x10c41281f786b6 0x104214881486b7 0x7dc09a835b103e)) (q (w 0x10dc2b441f78086 0x1b2c12f435b978a 0xff41df881309f6 0x97e0fb85470a6e) (w 0x4e625b813909e5 0x14e4ce805311c5 0x10b41718d3912ad 0x1e642fd43bf86fa))) (q (q (w 0x19c468281c10e4e 0x16345bf8651084e 0xf3e21680ef06fa 0xf3c21bc6531a71) (w 0x20441e7c37d16fe 0x20540fb851f0086 0x11642de448984be 0x19bc05e4459946a)) (q (w 0x5dc1fe8453071e 0x207c41287d50a32 0x1e7402186910082 0x126c3db81070faa) (w 0x12240fb826b0a3e 0x97c40a86910086 0x154431c83fc817b 0x2f441081f70a7a))))) (q (q (q (q (w 0x5de27e890a817b 0x16a03bcac700ed 0x267c515405b81de 0x29c20fbccc314e2) (w 0x1b0c3ea825f8722 0x25344cb83fc84d7 0x9ae361863904d6 0x1c743a181a312ed)) (q (w 0x243c1bf802f037e 0x2b7466687690992 0x2c1413588210a52 0x205c3bb880d1036) (w 0x68e0218811017a 0x1b3c27d8ca91061 0x152454e426b9042 0x1da413543fd8d9e))) (q (q (w 0x2f440b80431022 0x2caa244c1a3102a 0x2bac263837d094e 0x12fc4e98b2a8a1f) (w 0x14345954511894e 0x14442618b6b0cb6 0xa0428783030602 0xac67e8c308a1b)) (q (w 0x2eac2158727183a 0x143408384391042 0x2d745d78ddf035e 0x2044406881b0b0a) (w 0x2f440b80430eee 0x143e24481a3102a 0x401583ff1861 0x1d14393875d183a)))) (q (q (q (w 0x195463884a70856 0x107c2338c308a23 0xcb44a1815a88cf 0x13402784fb020e) (w 0xac0df871d0da6 0xa04288846700da 0x19542548c710b2e 0x2044406881b0cb2)) (q (w 0x205c021877709b2 0x12240d18815017a 0x385c07845118a1e 0x165c60e87250df6) (w 0x208401787770986 0x68c40a81af0872 0x2f440b8e4101d6 0x3c228cc0431022))) (q (q (w 0x1bec4a183991a66 0x1c7439282670dbe 0x273c6de81bf06e6 0x195c32785910ea6) (w 0xbc3bb881b0a32 0x20540d784391042 0x144472080eb0346 0x10c40880bd102e)) (q (w 0xffc00380f0837f 0x10e674386f70ebe 0x146636783190d65 0x2e605c80bb0771) (w 0x30c421c800107fd 0x1dbc46384910172 0x2eac74387450ebe 0x172c54284f28173)))))) (q (q (q (q (q (w 0x1b2c30e88d90d7a 0x2bec3db40bb87de 0x2e405d8419090e 0x17d428c8821123a) (w 0x6fc2cd859d0b06 0x144472084c30a3e 0x1364408880d1036 0x2f440b80430eee)) (q (w 0x206424481a3102a 0xc045b940bb8a1e 0x2bac4ea85910d26 0x20441be89cf104e) (w 0x2f440b80430eee 0x68c40a826b0176 0x207a05ec4290177 0x2f440a8041104a))) (q (q (w 0x10602180bb026a 0x252a021c5350a81 0x1ec439e40bb8a8a 0xaf205ec31f011e) (w 0x21d209acc4b0cf2 0x68e1e683d3061a 0x22fc27f865f127d 0x2bc1b988750212)) (q (w 0x6fe2fa888b060e 0x27c39c83970cd1 0x6f40df8d1d10ea 0x2d745d78ddf0bea) (w 0x161460880c10346 0xb8c340831f011e 0x4d444583eb01ba 0x13c02b8c30837f)))) (q (q (q (w 0x1fb412589f684d7 0x36641cc86688603 0x16c076830104d6 0x2e7a135c31f011e) (w 0xd7c68e845b1522 0x1c068835c8603 0x12c4180435d85c6 0x21d427f8c2d156a)) (q (w 0x9ae10980eb04d6 0x165c2fa86c50989 0x312c43a8e410caa 0xb8c0d1826b060e) (w 0x6fc09a83eb01ba 0xc9c2568a8a8347 0x6fe18f808f16c6 0x9cc0df8b0117a5))) (q (q (w 0x28143708706837f 0x6fc1ae8cfb00a6 0x25b44c88635037a 0xb8c340831f011e) (w 0x9ae00586910202 0x68c13583730c61 0x84c06e813507d6 0x2a444bd891681bb)) (q (w 0x173a0d1c373026b 0x238a06ec0dd020e 0x7467d80dd0496 0xe641cb80bc81bb) (w 0x92e10d8466817b 0xd7a0d1c1a30765 0x193430a85cd1c7a 0x1f04367849f0c92))))) (q (q (q (q (w 0x1a4416182cd11e2 0x2c03180dd0b1a 0xc061fa8e9684d7 0x39e41b9813506bd) (w 0x2c1358cfb0766 0x2c67d81a2826b 0x244c30689988347 0x2c1c1b981190d8a)) (q (w 0x68c1af83b304d7 0x1b1435e43ff81ba 0x10a61ca80d50c2a 0x68c1af83f507fe) (w 0x2a444bd860a8347 0x2c03186850742 0x23c171858e8017 0xd7c1398829063e))) (q (q (w 0x2c041d8858d0016 0x4d402081a3075e 0x2a09ac6c501ba 0x9ac1da400b8d8a) (w 0x2c1af83f50852 0xaf2005c0dd026a 0x29c209ac4d900c6 0x68e30386a51006)) (q (w 0x2c0a09ac135111d 0x9ae1bb8b4b0982 0x2d2c5058949084d 0x147c3f543a186fa) (w 0xa40288e92875f 0x20fa028c41f0832 0xe641d043ff97ba 0xe861718d39133a)))) (q (q (q (w 0x2f1445c852905f5 0x11640c344298b5e 0x20fc00688408873 0x642308c3488b3) (w 0x121e006888488b7 0xe161c281d7179d 0x108a244c66b0101 0x1b3c05f44238152)) (q (w 0x4c1448840817f 0xcf404189f48923 0x36a41a481f90d5a 0x36fc413899f035e) (w 0x221c3f684c50d66 0x181c55e44b18a92 0x210436787ed0962 0x312c43a83d301ba))) (q (q (w 0x1d8a258c0bf110e 0x12c417782891546 0x37442089e302f6 0x5ee05f86cf0fda) (w 0x74212bc2570081 0x73402044b18cca 0x3fc1798184839b 0x143e5708274898b)) (q (w 0x244a288c1330e05 0xe43618b910346 0x14666e180808347 0x65c06582db0f15) (w 0x126c24187cf014a 0x204098801d0ade 0x125c42b41318a52 0x1e7405280cb02d2)))))))) (q (q (q (q (q (q (q (w 0x6643e7866f1a22 0x226c00e814f0262 0x20427b888109f6 0x4c41b58b188263) (w 0x13dc44081a30a52 0x20428c84fb1136 0x68e4c382308263 0x294c3378c4f0fb5)) (q (w 0x74633081d08a33 0x10229acd0d1101 0x13f4081407d80fa 0x151662c879e8a83) (w 0x316444945498f56 0x42447b45699086 0x164630186488aef 0x2252129c2530081))) (q (q (w 0x165e1f783f51cbe 0x26722d9c1b71126 0x350410b821b017a 0x46c36985b98eaa) (w 0x6d40db85b309ca 0x2c4c44b831f011e 0x16e22dec2e3123e 0x16f425686d30b66)) (q (w 0x247c6a181b5036e 0xc7c047800d1626 0x2daa2d9c2e3112e 0x18bc4ce45b9897e) (w 0x1ae470e8a4c8b7b 0x175e0db87048b9f 0x272425f82691079 0xd4a134c80507a6)))) (q (q (q (w 0xe221a9c1330512 0x238c0298389805e 0x216c1868b10897f 0x1f3c00687c08bf7) (w 0x343d4460b8f86 0x59407f81828c1b 0x18c665a839c8c5f 0x340a05dc6cf0175)) (q (w 0x2f5a319c84100c6 0x149c46589230e4e 0xa2c35845218a42 0x59c57080c504ea) (w 0x6440cb816f02e2 0x1eac03c80a509c6 0x1f7417f831718ca 0x100c716428b825a))) (q (q (w 0x1e40cb82cf056a 0x61c3d580a9012a 0xc6408384510e52 0x1f7417f87870516) (w 0x143a145c12d132e 0x65c15c816702de 0x424681828b0322 0x29403c81290fba)) (q (w 0x286404a8ce282df 0xa2c2c3813d0846 0x5bc3948079132e 0x1ca209ec6330fba) (w 0x214082808d0846 0x18cc17f828b0f56 0xb3a09ec7dd027a 0x4f40b7c5510a7a))))) (q (q (q (q (w 0xa2e2a7853e827b 0x10c215cc01d0789 0x33b43d342cf98da 0xc6403187a88633) (w 0xc0c26343198f4e 0x67c2ce8d79076a 0x2ff43b08b2b0f2e 0x1a041e98b05194e)) (q (w 0x21ac667430385c6 0x10bc21d87a70632 0x40218cc01d086a 0x8c2a541018462) (w 0xef636583bc878b 0x6a0f3c5eb03cd 0x1b2c55e4015802a 0x100e2f28bd48037))) (q (q (w 0x20d212ec68b04b9 0x17945c9442386fa 0x8601087a288a3 0xe2a23cc37d08f1) (w 0x1b0c1574017802e 0x260da8008855f 0x2e4a057c5e5015d 0x1471541b584fa)) (q (w 0xc7c4b588da84fb 0xd461a880408717 0x102287c5df0081 0x71c02042d985b2) (w 0x45608a8040838f 0x10229fc5dd0081 0x1744020454b8bb6 0x16762ea80408b0f)))) (q (q (q (w 0x10216ec2dd0081 0xb4c0204227844e 0xb46168804085a7 0x102117c22f0081) (w 0x214020423f847e 0x20e0418040810b 0x10203dc07b0081 0xd2402041cb8396)) (q (w 0x8e611c80408693 0x1020fcc1f90081 0x7f402041fb83f6 0x806100804083fb) (w 0x1020e4c1c90081 0x8a402041cf839e 0x90e12180408453 0x102115c22b0081))) (q (q (w 0x7fc020422d845a 0xa1e143804083ff 0x102127c24f0081 0x954020424d849a) (w 0x106128804084ab 0x83a105c2130415 0x84c0ee420f8426 0x76610981d883bb)) (q (w 0xc5a043c213010d 0x7342d442138426 0x17d40d7882c84a3 0x16a414881d8862f) (w 0x217c0a842918b4a 0x17562a585a88ba3 0xc622edcddf0a19 0x27d427945dd9a86)))))) (q (q (q (q (q (w 0x1e84437800d0f52 0xc7408384b90dea 0xf1c1e481df05de 0x25622efc1f9034e) (w 0x1ea22f5c7a10b0a 0x17ac3cf46799562 0x61a2f5c2010f5a 0x17ac08484270a3e)) (q (w 0xa3408a828f06fa 0x1eac0d783190bbe 0x994108831f0452 0xd1433c45df8b5e) (w 0x1e7c15c85df03be 0xbc425c41df83c2 0x9d40d783191a86 0x350c3d545df834e))) (q (q (w 0x4540ef87ad0402 0x17ae0d783190392 0x17ac11481fd0bbd 0x17740e681de8bbf) (w 0x17760d785df0f5a 0x6b412885f51059 0x1eac10087ad03be 0x6bc1e583190bba)) (q (w 0x69c11684350876 0x120c28c41ad8572 0x2d8a0efc0850dd2 0x46c1108d8100e6) (w 0x23440f586570c9e 0x1eac0ef8b0d167e 0xfd424d8025066e 0x10bc0d7878f0776)))) (q (q (q (w 0xc640d384350876 0xc1434a82d6834f 0x1ea45588e2115da 0x391c3d585f919be) (w 0x6dc64589a316a6 0x161418c878f0776 0x9461be8318845b 0x1ea455881e118cd)) (q (w 0x8b61168cdf0692 0xb5e4c8838912d9 0x13dc491874d1bbd 0x196c39d87a90cfa) (w 0x2ffc3c783bb1516 0x2f4a2eec3190b0a 0xb5c2ee45df81ae 0x6f42ef80eb0376))) (q (q (w 0xb8c060896d1322 0x251a0dec4bd0b0a 0x1eac12881bd0642 0x77a0dec585045a) (w 0x9411a87ab1c62 0xd143d4849b034e 0xf2415c81bd0fea 0x1ebc21a843b085e)) (q (w 0x2c342fa8ae4837b 0x1fd40d385d50b56 0xc641e483cb0572 0x1e7c43587a907ea) (w 0x348a0d3c7af037a 0x193c6a8855706fa 0xfd458681eb1c2a 0x355a116c2e304e6))))) (q (q (q (q (w 0x69c11685d504a2 0xf2c15c878f0776 0x21ac3d487af0632 0xc2a0d3c1bd0f3e) (w 0x1692116c4271636 0xae42a585d5062e 0x1eb2128c3190796 0xf1c1e581bd04c2)) (q (w 0x157c0de87ac85af 0xb5a0dec2510f3e 0x9443cf81bd0b3a 0xc343d741bd8abe) (w 0x6f600e82b9037a 0x2f4a128c7ff0f51 0x196417380310f9a 0x6dc4ba883d0616))) (q (q (w 0x11e2190c4bd062f 0x16ac2fa8d051636 0xc843cf822d035e 0xae400e837d0792) (w 0x9440de83190796 0x8b615a820a837b 0x87a128c06f1c9d 0x7846a88221116e)) (q (w 0x38c43d6861d0b96 0xad61e5878f0776 0x8ee17782890475 0x82c28c863f17e9) (w 0x8342e5814f0cc2 0x6bc16b861d04ce 0xf2c71882b50f5a 0x126c0128b4b078e)))) (q (q (q (w 0x8ec3d588650a3e 0x1ea421d8435085e 0x13fc3d78319068a 0x20bc00e83c909a6) (w 0x1eb215ac2b9037a 0xad40d3879f1276 0x10d427f823b0f56 0x741e484d3068a)) (q (w 0xad60de82b9105e 0x3141d48147031d 0x5f40bc82d50152 0x126c01282b5063a) (w 0x21943d7851f086a 0x134c27f843b085e 0x6f4417801d0792 0x167413040c58572))) (q (q (w 0x218c3d581a70f5a 0xf1c1e5869f0cf6 0x314432851f09fe 0x7441783c909a6) (w 0x5f60de82b90632 0x4540d68a570f59 0x108c13382f1034e 0x2140be85d106e6)) (q (w 0x314143849b004a 0x219427f851f0f5e 0x10bc21d843509a6 0x20bc00e83c9078e) (w 0xf2c15c84bd037a 0x317402840c58632 0x26fc0dc80d701e2 0xf4c4878e4b137a))))))) (q (q (q (q (q (q (w 0x1832028c7690a52 0x3143d0801d10d6 0xd442878c3e818b 0x143c1a88a1c81e3) (w 0x63e062886f02fb 0x31842ec8291069d 0x1e842948ad10f3e 0x140c28087a90f5e)) (q (w 0xf2c15c831909fa 0x69e0c780c510de 0x1eac148837d0a89 0xae418c834b069e) (w 0x63c062886f0796 0x69c062886f187e 0x1e7c3ff8678835b 0x63c0f581ad0bb2))) (q (q (w 0x3144378bc50f5a 0x20ec29487ae837b 0x6f43d487ab15a2 0xc6443387a10ffe) (w 0x1e7c00e83c90572 0x31443781ad0bb2 0x3ac2ae87ae837b 0x351426385290232)) (q (w 0x1e841e984a515a2 0x1eb42a4834b0c4e 0x6f418c837d178a 0x6b42ec879f031e) (w 0x986062886f0d8e 0x9843608c5909dd 0x17643cf81bd06fa 0x740c781a7035a)))) (q (q (q (w 0x31618c80c510de 0x63e100859d1731 0x187400e83c70b85 0x6720d3c59d0796) (w 0x6762b7846918da 0x543e341ad8ad6 0xb640e48040802b 0x9861a48d4a837b)) (q (w 0x12d41e280a700d5 0x2d0409c84f30f4e 0xe9c2358e68814f 0x31209cc13f1912) (w 0x8f45bc429183fe 0x127432342b5874e 0xe0c09c82db0c12 0x37ec2e085bf0802))) (q (q (w 0x197c330868b1372 0xe9c15a820516f2 0x44406c4205900e 0x43439b40d98cc2) (w 0x62e088878b0316 0x65443f85e30fb5 0xb4c13a41958222 0x9444d542b585b2)) (q (w 0xc0e042519402 0x1b8c36f81210e3a 0xc243b8837506f6 0x19a419581f1060e) (w 0x24820f8c2e30652 0x24cc06242b9806e 0xd24041807d0472 0xb563618bb88473))))) (q (q (q (q (w 0x8c00f80190189 0x7e27c84428033 0x8e30083df0b59 0x118c147803f03b1) (w 0xb84106403f8b56 0x4be09780c483b3 0x2a0216bcde702b2 0x1f4062430987ea)) (q (w 0x702190c2d70633 0x391c18383bb805e 0x1c7c39a837905ca 0xf1e07c80c4878b) (w 0x5060ff8141067d 0x5640aa8c3d078d 0x3121e3ca7d0266 0x37ca1e5c1290246))) (q (q (w 0x33d4107416b82d6 0xcf419d853f074a 0x2f14099834b0996 0x108e1f8889a874b) (w 0x185432b8b590d7d 0x10d60f58a69161a 0xd1221dc12514c1 0x37d416b434587ca)) (q (w 0x4440e582668887 0xbcc0e6818488c7 0x103a1f4c28707d2 0x132e0aa815900fa) (w 0x134e12b8ba104a5 0xbd419f81f904e9 0x95a0fcc8db12aa 0xbdc14842f585b2)))) (q (q (q (w 0x312277c911121a 0x65c0b2816713d2 0x1b1c313453f8326 0x151471388768a8b) (w 0x22540be8e311086 0x46449a4549978a 0x22542a288771a8a 0x15162a4834f178a)) (q (w 0x22542a28e311085 0xfc22a2c17d178a 0x151444985498a02 0x15d448f89c28abb) (w 0x185c11882e303d6 0x225444b88590fde 0x31822d2c4a5178a 0x21dc2d285bf869e))) (q (q (w 0x1514449817d0aba 0x210c1a58c608abb 0x15162a288930aba 0x174a2aec62d15fd) (w 0x3444d45a5839a 0x2c46d945c18a8a 0x9d404b809d018a 0x61c0c1816902ce)) (q (w 0xca22e8c7f10c5e 0x99c14381e303b2 0xb140f1821e83b3 0x7643ed81af022a) (w 0x76614c87f10732 0x151444d823b01cd 0x39c0ec884281cf 0xa643f88107063a)))))) (q (q (q (q (q (w 0x30442de858e81cf 0x339c02983b31602 0x9520ecc39905c6 0x7e20f1c2010b3a) (w 0x7240e781ff1aea 0x224c2a5825704aa 0x2140f1889514be 0xa7c14d82c70f8a)) (q (w 0x73e1a487f10586 0x103c062808302a1 0xcfc48881ff05ee 0x73c1d983950256) (w 0x2d820e7c37d0692 0x8ee2d485a704ba 0x160c2c485b51129 0x1d43e28a2d0476))) (q (q (w 0x151444d800d10ee 0xe54111889312fe 0xdb444e837d0766 0x173444a425d89b2) (w 0x26ac449825d1536 0xecc15082a90256 0x76442181cf058a 0x225c42c80e706fa)) (q (w 0x39e26c836d113a 0x306212ec3791605 0x2ac445d83c508e2 0x227407388971536) (w 0x225214fc4d906da 0x1994177829f031e 0xa7c2d28892831f 0x7fc44a8c171562)))) (q (q (q (w 0x21dc0c7833d0402 0x9dc2a2889b001a 0x63e3f8834903f2 0x167430e82011b4d) (w 0xaa608c890c853f 0xaa40f08a65031d 0x46414f889507ea 0xc2444a418f8692)) (q (w 0x2d2a154c1e10402 0x9dc3a28735054e 0x296430d8c010f36 0x234c30a84ab08e2) (w 0xb1e1fa8a4f1516 0x172446b80830875 0x167430e81e3053e 0x63c15482c7112a))) (q (q (w 0x227444b87f110b2 0xd2407384d906da 0x12cc6e98bb2831f 0x1d341ee42a9818a) (w 0x1b9420e841b0eb6 0xaa444a827307ea 0x20c0a780c5019e 0x2164020806d00fa)) (q (w 0x3443b810906fa 0x350c2ba802f035e 0x22740c78843050e 0x151444d84d906da) (w 0x18d434081be8553 0x152c2ce8893112a 0x350c2ba802f0552 0x225c143837d05c6))))) (q (q (q (q (w 0xdb444e818f1086 0x151444d800d09b2 0x165453b87748553 0x1b420e841b1572) (w 0xb1e1fa81af049a 0x90c184c4c50189 0x542121c07d0106 0x93419ec1cb1aee)) (q (w 0xb1c6a181070486 0x224c44a858517fe 0x210c42c854b0b3a 0x13641b6889d031e) (w 0xaa42a2889b001a 0x2b3431286468487 0xd944328275180a 0x4540a380e902f2))) (q (q (w 0xfa41798871039a 0x305c0628d430966 0x93c03e8083035e 0x21dc154824304aa) (w 0xdb444e87f1001a 0x210c26c85451136 0x8ac1844243831e 0x2252115c07d0106)) (q (w 0x152c2ce88931562 0x350c083833c8553 0xdb444e8257035e 0xe5403242c789b2) (w 0x8ac0628d77133a 0x784163807d0106 0x11943008db280cb 0x21cc2f98e870b5a)))) (q (q (q (w 0x1c540cd8389016e 0x9bc13b810b0a3e 0x224c6e383a10dae 0xbc1ca8119023a) (w 0x26744fb863501d6 0xdf41718d430aea 0xaa403282870452 0x210c12181e11aa2)) (q (w 0x227444b8859031e 0x64a032c4d906da 0x59c3c589f70232 0x2de0f087f1103a) (w 0x2dc421812b03f1 0x2de3f8822f044e 0x63e31d86410d71 0x20c64b8d7702a9))) (q (q (w 0x22540dd81be844f 0x1674154800d1126 0xbc17188970a96 0x1fc43ed8d430aea) (w 0x227403282d305b2 0x151444d84d906da 0x1e2c1138252837f 0x15d40d780eb037e)) (q (w 0x210c3ed81671a86 0x13641b6889d0ff6 0x1fc415a82d3016e 0x7b20dfc06505b2) (w 0x2f9c2568c6d0e36 0x13641b6889d10b2 0x7b644b819f0f06 0x3cc37084a501b5))))))))) (q (q (q (q (q (q (q (q (w 0x67c19386fb03da 0x225c42c81bb0c6a 0x22746a1802f06fa 0x64a06dc4d906da) (w 0x98c1a186511bf2 0x224c6e988950b82 0xc1c1d9816701b6 0x210c1718d430f16)) (q (w 0x6fc143834906fa 0xb6415a82d3016e 0x225c3f880650586 0x19626c836d113a) (w 0x7846d9823d1b91 0xb34111812b1662 0x83c64440b780ea 0x24ec05480a50cca))) (q (q (w 0x4ac51681970476 0x19426c80b70f8a 0x4ec6a440238046 0x160c2fa844d0b56) (w 0x171c21989ff0d3e 0x2a2c45d811918da 0x8c2e6889507ea 0x22741be889710b2)) (q (w 0x2f4a011c4d906da 0x113420182c9184a 0x20b42138e4705ce 0x8c0d787cd1a12) (w 0xdf4073858d074e 0x21dc26c836d113a 0x2de2a280650426 0xb9c1eb85f91b3d)))) (q (q (q (w 0x20f42eb87cd1c8e 0x225c42c81b712ea 0xdb444e837d01ce 0x25541f640db89b2) (w 0x113420182770592 0x34242138e4705c2 0xe9c011413b86fa 0x1fc409d8023835e)) (q (w 0x224c2d9884301ce 0x226c1b6889d00ca 0x20b209dc4d90a8a 0x16cc421813b0046) (w 0x19406d8893016e 0x151444d836d113a 0x1c42011c87709b2 0x1d6444a8c1507f6))) (q (q (w 0x11343cb83590ec2 0x24b40d788930bea 0x247c4ba89ff0d3e 0x194432a84ab1a12) (w 0x225c42c80230cb2 0xdb444e837d00ca 0x151444d800d09b2 0x3dc00886f88047)) (q (w 0x35445ba81e50023 0x37c0f08843016f 0x3403288591ba6 0x36e2a2889b0046) (w 0xc6a05bc1eb016d 0x210c144874b0a5e 0x216406d8895016e 0x226c00680eb00ca))))) (q (q (q (q (w 0x35ea05bc0230a8a 0x2bd45d88d5116ea 0x216472a872303d6 0x224c011806501ce) (w 0x39440cf40db816e 0x1b4c08e89dd065e 0x354407b86f30df6 0xe545d38a7a81ef)) (q (w 0x12b408d8b0109ca 0x3dc0f081e90022 0x3de2c186988023 0xc401481e10b36) (w 0x1c8a014c1b916ea 0x225430e80290022 0x3405b889301b6 0x19444b88590046))) (q (q (w 0x2ada008c5451136 0x1d4c1cb80239916 0x1954256832d0656 0x225c42c86590ca2) (w 0x2de26c836d113a 0x195c0cf8c8b0dc1 0x7946a8832d065e 0x19ec2e5875303c2)) (q (w 0x19444b88590cba 0x187426c836d113a 0xba43a9802281b7 0xcac19788dd0cae) (w 0x36c5bc83951602 0x216405b84e507de 0xdb444e8065112e 0x3da011c72309b2)))) (q (q (q (w 0x187464583d700e6 0x7840398220816f 0xca205bc1b9016e 0x87c0d980bd0556) (w 0x2e6c0cf8e4881b7 0x1d405140f78592 0x225c07b822301b6 0x1b5c37886db0dc2)) (q (w 0xdfc55b40a390b2 0xb340cd40db86ee 0xc9c06d83b50766 0x1e9438986190146) (w 0x47405b86e50da6 0x216444a80230236 0x227403280e7112e 0x38c439184d906da))) (q (q (w 0x1a5a011c72300ca 0x87c03a81c306fe 0x1c4c38e80f7126e 0x225c42c86d30dc2) (w 0xdb444e8d5103ca 0x2cbc2d440a389b2 0x374c2c485cd03c2 0x7ac4c680a2816f)) (q (w 0x106c1e680b7112a 0x224c2cb872300ca 0x374c44a413b8046 0x28c0b3c1e103d6) (w 0x8c449813b00e6 0x100a011c0650e46 0x282c12e81b7089a 0xdf41858e0308f2)))))) (q (q (q (q (q (w 0x39c03280110046 0x4626c836d113a 0x1662011c07b17f1 0x20da032c5f90376) (w 0x2534355834d08a6 0xe3203dc6850c0a 0x210a051c89d0fe2 0xe5444a8deb1646)) (q (w 0x1a1435b8aef1936 0x1f5c1b9856881cf 0x39c6d9894d05aa 0x18e434287f10146) (w 0x2c8c57740a3913a 0x1fc416a8db30d6e 0x17f465b40e78c72 0xdcc4b6809f0f2a))) (q (q (w 0x11044c0894d10ee 0x30434089971b66 0x2164073884305c6 0x17bc44a85850c72) (w 0x39e449889d06da 0x1fe42a58645055d 0x28c3f880e70bfe 0x377c63740e7913a)) (q (w 0x4ee2c28cb7175e 0x17413a811504ad 0x7f43be419b83f6 0x7ac4cd41b38b3a) (w 0x1d41668df0837f 0x192468d82b48387 0x8742bd41e58c86 0x7a627d83db19e6)))) (q (q (q (w 0x152c30182d90c99 0x29d46bf838283db 0x21a20fdc25b09f6 0x26d4607421d8b9a) (w 0x2b12113c61d16b6 0x75630781d507c6 0x188c32585911a35 0x66c12742298926)) (q (w 0x72430183588337 0x8be04180c48457 0x308419a423b80fa 0x24345e686d50282) (w 0x3fc18d4243874e 0xd8c19040ff824a 0xa42127c2ef050e 0x3fc18d87b90222))) (q (q (w 0xd2438b4253850e 0x2b741e788868523 0x2212154c00d0a52 0xcdc22c42ab8022) (w 0x16c6ef80b4855f 0x30440f8858507a6 0x2ed205ac66905c6 0x19a2145c28b134e)) (q (w 0x14a41df42c7872a 0x14c05a430995ba 0x45440e4053872a 0x324c60f84ea8637) (w 0xc8635d86bd0cbe 0x95a19ec01d0719 0x152c0e682dd010a 0x4ea1a1c8450f76))))) (q (q (q (q (w 0x324442289c5160a 0xd8e348884702de 0x2cf41ca8e350769 0xd2409981f90c0e) (w 0xd963618685003a 0x18e41b28ca706c5 0x302c2864363800a 0x161465b83d318e2)) (q (w 0x329c53987f9110e 0x741b186331112 0x21121b1c00d000a 0xffc42783cf15ba) (w 0x2c1409d88a686db 0x12412b83cd0a96 0x3140828097038e 0xcec0a082f70476))) (q (q (w 0x4cc0fc82d9000a 0x22bc1d3801d0692 0x14a40d64049994e 0x12412d410586fa) (w 0x141b18105109e 0xd4c288831a8093 0xa1c00e8343035b 0x14a4143849b0e9e)) (q (w 0x116404282d686c7 0x126c1b187c30a0a 0x15ac0ce837308c6 0xa1c19e80390a52) (w 0x34002866b0092 0x6763a783428093 0x18e459c813d0f75 0x1dea09ec6c30332)))) (q (q (q (w 0x2f3216bc349010a 0x344463280a7066a 0xb643e88823010a 0x741a4813303f2) (w 0x7043908794814f 0x23242138ccd12b6 0xdf44a88add0a52 0x4cc0fc8277014e)) (q (w 0x96a053c349003a 0x29e1b680a70552 0xe414383370339 0x1240cc813d014e) (w 0x3fc0a1824e8093 0x29e1a485a504a6 0xc0c14d81f1113d 0xe5436c899d076e))) (q (q (w 0x126c28f8aef1922 0x1b0c348800d000a 0x67668880188287 0x265c127c2dd010a) (w 0x1b6418187c70537 0xaa631c8691000a 0xd0e361854b0d5d 0x50e1a181430551)) (q (w 0x221a12fc25f1299 0x3400281430606 0xcf41a186d90d22 0xee413c89568287) (w 0xaa6006899112da 0xf5426081c10f69 0x7062908bfd1816 0x4b42f9846b049d))))))) (q (q (q (q (q (q (w 0x15bc0f88dab072a 0xdd439c87210382 0xc0c60882a906f6 0x41445a825b115e) (w 0x416006800505c6 0x2a5c44f81cd1039 0x1cfc14c8399076e 0x1d3c14380050352)) (q (w 0x15ac5a58b2108d2 0x14a43f98c7d0ade 0x50c08282870072 0x7c2082c049003a) (w 0xb8c44f8c111aaa 0x6a66aa86688287 0x1b0c3fc837312da 0x265c16e819c8383))) (q (q (w 0x4ec20f87c900da 0x18e434885270ace 0x6a44de413b87a6 0x50c1e98b050276) (w 0x7043618199000a 0x340e086d9001a 0x14f465780188277 0x221c0f88c91072a)) (q (w 0x10520a1c88b0d86 0x377c05780b5013e 0x1a042c28cb70182 0x34440a183d300b6) (w 0x1f0c60882dd010a 0x1409d88891116 0xb8c0828199001a 0x6202dc33d0092)))) (q (q (q (w 0x14c057c46b0be6 0xb74042812d1a22 0x3418488af0fa2 0x1246d1830904b6) (w 0x16c0828199001a 0x99c1e687188093 0x14e2a581cd11ea 0x1f1c05ac0851bdd)) (q (w 0x1d3c083828700a6 0x1bfc4434053850e 0xe429480530026 0x66402d8049050e) (w 0x10e2024c00d020a 0x3334264837301d6 0x14e29483cd146a 0x16e09e8365107d))) (q (q (w 0xb8c298850b0879 0xdd44c28b5c8183 0x23cc1da83b70822 0x2cd45778615072a) (w 0x302c72c80c10ade 0x21f41a188790b0a 0x3044361869110a2 0xa6c3e0410585c6)) (q (w 0x18e402d81050332 0x16e024887b067a 0x8ec0e3824304ad 0x50433082f7018a) (w 0xdf41da83950676 0x1fa41a4813303f2 0x2f3419a890c820b 0x4140cc87c11046))))) (q (q (q (q (w 0xd2409981f905b2 0x302449141058fd2 0xb3c1cb870b0976 0xdf4668810b13ca) (w 0x350c01782e31822 0x3444057413b8aea 0x12fc16e8085072a 0x4b409d81990f82)) (q (w 0x41441f8d430aea 0x41643d885110fa 0x95a09dc13304a5 0x23ac169819b045e) (w 0x13142a58107103a 0x67a0a0c1cd050e 0x13741dc83b51206 0x3120a1c42b0ec2))) (q (q (w 0x1f04231836b0042 0x148c167849b06e6 0x16145a88c0b0286 0x2794083814110f2) (w 0xa1c428887d0fd2 0x1f0449e80b48287 0x4ec41f81430332 0x16c4418105050e)) (q (w 0x7ca02dc04910f6 0x2ac423d8b670d12 0xd0c27a833303ea 0x2143e040b587ea) (w 0x46405a819902b2 0xfd4319834915f2 0x2d6361868510ea 0x39643ba80c118f1)))) (q (q (q (w 0xd0c27a81f50b0a 0x29414541058d22 0x294c065899f0156 0x1ba416e80850906) (w 0x2d408281990f82 0x21d4428887d0fd2 0x255463581f4816b 0xe8c14380a705de)) (q (w 0x1dd46ac8c78814f 0x13d40fa85851cb2 0x1f02082c3f50686 0x41409dc19903be) (w 0x1fa405a80a7107e 0x1782053c87510a2 0xccc63d877508a2 0xfd408589e509ea))) (q (q (w 0xbc2b289da816b 0x350c2ba82730dd2 0x6643e082d7107e 0x2d6428887d016a) (w 0xcdc41f813b0285 0x21d40538883016a 0x1fa4335805b0a0a 0x39a024c04910f6)) (q (w 0xd0202dc89d0d86 0x214a053c23b0296 0x544075840f0096 0x7e413b84cb014e) (w 0x21641a481cf0266 0x3444287f1112e 0x102053c37d1192 0x9dc15a8275056e)))))) (q (q (q (q (q (w 0x1c2c36e81970476 0x19a409682ff072a 0x152c58a89d50a3e 0x22143f888970b1a) (w 0x15d46a181af06fa 0x16142ed8cb68083 0x10444983d30ed2 0x232405388431a86)) (q (w 0x3442c805b06fa 0xa1c3f881ac8083 0x29e3f8814080b7 0x1cfc00182e90575) (w 0x1c240cf8299183a 0x10ac3b0881d0e4e 0x31c46ef85f9035e 0x1da47258585196e))) (q (q (w 0x210c053889307a6 0xa1c19e803900b6 0x1fc444b88590082 0x21dc44a800d110a) (w 0x361c12d40038092 0xa1c009404188b2 0x27344f180428093 0x7436583db03f6)) (q (w 0x5ec12d405b8006 0xc006805b014f 0x181c02186b280b7 0x257a05ac6cb0c72) (w 0x189400c827506d2 0x2b5431c80bb016a 0x151c00c40b586aa 0x39e47380188177)))) (q (q (q (w 0x1b2c27d83db14ea 0x235209dc003020b 0x17cc6f088fb0252 0x1b2c6bf86bd05f2) (w 0x19a41ca81438142 0x52e006837d12da 0x52c22c86cb0521 0x16e001805b0276)) (q (w 0x52e00e838d109d 0x1b2c0508c030031 0x6a61c680388337 0xef20d6c0ab0031) (w 0x642498623075e 0x7063658d7f070e 0x307441b802b07cd 0x41c390881d10fe))) (q (q (w 0x377c2fa8e87035e 0x161465b86ff175e 0x5ec443825b07a6 0x1fb436582870092) (w 0x12600688551116 0xc3a06ec0bf01b9 0xc02d813b0092 0x1b2c148883e8093)) (q (w 0x50c57b8bd280b7 0x350c4b6802f10ea 0x9cc005888306fa 0xc6c3ed400b90ea) (w 0x358406a4143850e 0x2c0a140d5872a 0x1fa4365805b0ed6 0xc024887b0276))))) (q (q (q (q (w 0x2e0f0824c8007 0x12612e840308f1 0x16e2f98a2d0031 0x4ee08585631a71) (w 0xa120e7c5f71a09 0xbc17182630276 0xbd209dc5751a86 0xf3415941df822a)) (q (w 0x198c49041f193aa 0x319a0f9c6290802 0x8be10081f58692 0x273c121c5b913a9) (w 0x94e11d8158849f 0x23a212ec3671921 0x26e400c819303aa 0x4641ca8b790be6))) (q (q (w 0x98e42789f7133a 0x10ba145c9671085 0x17cc05782ff08b6 0x267428f8119072a) (w 0x350c0d781f113ee 0x74131837d0516 0x6cc2dd80690b3a 0x374c10081e10b12)) (q (w 0x62145c00304ba 0x18e436186b70b9e 0x210c427813d0d0a 0x4f6001859d0c3a) (w 0x98610088d704c1 0x277c1ca851f0ce5 0x344400c805b096a 0x4b40f9808505ba)))) (q (q (q (w 0x22d418181990fa2 0x4f459a88a7113a 0xc2ce861d04c2 0x275209ec00509b2) (w 0x1a4442189c507fe 0x224c1e9824e8523 0x350c2ba89650612 0xa42127c37d05c6)) (q (w 0x4f41be824f04c2 0xc2ce861d0516 0x2cd412d413d89b2 0x259a145c0030c3a) (w 0xad40f1429b8b3a 0xce4092839f0476 0x80446b83491b4e 0xa6c148861d0b3a))) (q (q (w 0xa2c1be8003003a 0x78c006824e83c7 0xc14584870536 0x126400c413d827a) (w 0x326c32e82270c52 0x2f0a0f1cb890d96 0x1b2c2ce861d0402 0x7c428f872a849f)) (q (w 0x7c636580691cbe 0x221c1e982430701 0x350c2ba81af03e2 0x3406e825b06fa) (w 0x2104171801d03c6 0x4f40f1800d049e 0x4f600e80030b3a 0x7c60ad81230475)))))))) (q (q (q (q (q (q (w 0x1b0c03d86b70031 0x90e01c807b8c72 0x93e0d9865d0d05 0xc09e801d0286) (w 0x7f418e84b0827b 0x167430e85c90b86 0xb4c0fe82548517 0xe9c19c42558b3a)) (q (w 0x11cc37942018402 0xa4601780f3097e 0x4ec0dd829b86ba 0x167430e82608377) (w 0x3442154c00304c3 0xad42e28a33010a 0x1a345d380af032e 0x4b425f839503e6))) (q (q (w 0x220c2ba8d43003a 0x20fc2ce861d166a 0x7ce001813d0552 0x15d2154c22f0005) (w 0x220c0ddcd430376 0x21f400185af166e 0x20fc0f9887510ee 0x26ca09ec13d0552)) (q (w 0x1a345618bc7056a 0x1b2c5c4859d0c3a 0x74001813d03e7 0x268411f82c0827b) (w 0x1a0c5d385c510fe 0x41c31581fd0752 0x9d20fec2870286 0x6cc25b812702d6)))) (q (q (q (w 0x99c25881a7022a 0x49e083828708c6 0x101c093824f0639 0x4f414381070516) (w 0x4f40fe801d0006 0x1aea093c01d0006 0xe5408c83ef1ace 0x4f66f58d531d2e)) (q (w 0x13c432f83ef0869 0x3b40d541a789da 0x27e04f88528357 0x7f61bc867f16fd) (w 0x83211fca3f0e8d 0x62145c111155a 0xaa632f868b1ae2 0x69a086c10d0465))) (q (q (w 0x309448441a7825a 0xace0b4879c8467 0x31215bc3271cd9 0x96a15dc8ed1616) (w 0x1841074137826e 0x199c35f88ab0c4a 0x814030c2b90cbe 0x2cf44278133032e)) (q (w 0x372407d8018840b 0x1a1436182d50256 0x74102884104b6 0x49c118839501f7) (w 0xa841b886d2840b 0x6c44ad8ba30f22 0x109c56e826b12a2 0x3b400289d30986))))) (q (q (q (q (w 0xdf42948a0b01de 0x26e22a809a81df 0x49c00681ef01dd 0x75406240ef840a) (w 0x1a42e688991372 0x7844d541d596f2 0x2de40ea823d1126 0x64c057816500c2)) (q (w 0x49c1ca801d032e 0x121c0778843027e 0x11841c240ef81de 0xf2400c81110122) (w 0x38dc6a68667096e 0x65c01b80a51242 0x4b424d87bb145a 0x2e8c1bf891a8123))) (q (q (w 0x2444228585046e 0x7bc1ca801d108e 0x1474422409189b2 0x2de433d80510d36) (w 0x7bc1ca80910c3a 0x49c5a58c8109b2 0x81407783370a52 0x3bc39180ef055e)) (q (w 0x3be09981c48123 0x104c2b6847114d1 0xeb426388cb082e 0x9f404f84a90356) (w 0x6c439c873f1386 0x7ac02684e9043e 0xc7c0478df11aa6 0xb8c7068399072e)))) (q (q (q (w 0x71659e88ae8223 0x1154131860116c9 0x1a46e985cd0032 0x27bc5d383250b76) (w 0x71430e81a5114e 0xe54093801d0222 0x69626c8091063e 0x2ada0eacb3d1169)) (q (w 0x1fdc4d5868101da 0xb8c706831f011e 0xe5c09381a5040b 0x6961ca809103aa) (w 0x6940eacb3d0071 0x112c20141a5872a 0x2544666891f046f 0x98e1be82e315ba))) (q (q (w 0x34da150c4731ab9 0x87c01582a106fe 0x333215ccdf103d6 0x15ba160c529165a) (w 0xb3e3f9856b0946 0x1cfc3c882c1075a 0xe5c18f808f08e6 0x1a4429489ad0732)) (q (w 0x19bc688805a85a7 0x2de416ac7c9025a 0x19ec140822500da 0xdfc6c082490d46) (w 0xe5400e82b905a6 0x98c3488529135a 0x2441cb8399034a 0x26b40284225824e)))))) (q (q (q (q (w 0xc7c04786910a52 0x69413182250573 0x49c04883970732 0x1cd429c82a0834b) (w 0x221a112c399072e 0x4441128d3b0786 0x37c40f5821f0056 0x8c409b825b1116)) (q (w 0x6940488127072a 0x98c15c82d28223 0x23e2112c3970732 0x19bc10f87db03c2) (w 0x92435187c30502 0x34112827706fe 0x14a40d28395003a 0xe5c1cc811104c6))) (q (q (w 0xcb2088c1270122 0x22720d2c2eb01a2 0x2bcc44a4225967a 0x193c35f8b790c2a) (w 0x14b420142b98cf6 0xa82169c69f0d3a 0x59c111821f0056 0x1e440938893125a)) (q (w 0x119a015c89708e6 0xee419883d305fa 0xe641cb831f011e 0x1da444b84730e26) (w 0x44411282b90056 0xb5e0488127072a 0x131c23382170349 0x2f41e9891d0952)))) (q (q (w 0x89415c802b112e 0x2440938111072a 0x34c28940bd85ae 0x156c5e48923094e) (w 0xe5c18f808f017a 0x67c3c1870f0732 0xae40158769112e 0x49c1ca8111044a)) (w 0x30940af40bd8122 0xac05e802d1ca6 0xe5411281270572 0xae00681110122))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,126458065264680),(2,67),(4,2150150837085366486082543937691666),(5,6789194542828612812839),(6,8120885333),(7,8117526754821217026100),(8,15033172055),(9,1031441974760751156),(10,125354191388688),(11,113809185349684),(12,14631420108),(13,123707340456098),(14,163),(15,1121520017039089871),(16,9866190900),(17,792713258406567976),(18,981897982155816976),(20,8781690566127757991941),(21,67707667862888775017693228),(22,37936372719621),(25,8523409190179686334517),(26,44531186570352089894799742739761135621),(27,15436669071),(28,16912449588),(31,4787215711312213236697871264686121),(32,8301998720046110548022),(33,139103322218702),(34,118760477745285),(36,37782621554074615445553172),(40,309517050082244055184768925737),(41,76170591731938091172896853),(44,13429792686745225437225),(45,112162937946257),(48,8486470652292165132329),(49,16980287575),(50,563005485335617581),(51,123709353992325),(52,15504023687),(59,79792683186276180993032196),(61,139104194150452),(62,9195020328),(64,14362280022),(65,9195003944),(66,9731907624),(67,648593671881523241),(68,454916894382956561),(69,959379433189441681),(71,1491011),(72,67707667862888775017742384),(77,8781695140108546187440),(79,65965089436714193438302656806399295492),(80,15101190334),(81,1153044658231443497),(83,1013427578130628694),(86,7674777876554807648392),(87,118211191750806),(90,1139534415212806306),(91,1040457421157638152),(92,766327098368004908243265081564603046798706303031939858453),(93,123709890969806),(95,1139536614907363414),(96,20605184112748541431718848791532986421),(97,32038821863774984626946052),(98,9798992004),(106,9445196884334363533367),(108,138000320208948),(109,2535563663694314077750581084176388),(110,1139534415144861751),(111,127008962437172),(112,120411020517526),(113,7231862344207974834228),(114,138554371768461),(115,1153045214296473806),(119,118210252169268),(120,16711876648),(123,14905446623357677412390),(125,7822275239357543006249),(127,101167351881780),(128,8322375767),(129,14497276051),(130,15436882135),(131,1220660),(133,68723033874464),(134,1031422182813761588),(135,968330550303973414),(136,67707667862895373563977776),(137,95118829854772),(138,95118829191208),(139,117107988668468),(143,1010191112391524742975638306882),(147,14228070440),(151,100615448576132),(152,74960337458485693562667060),(154,139104865665144),(155,7896161331130617610326),(156,118209782366352),(157,2535563673971511854187064806776872),(158,9445701296287715336233),(160,125904953442344),(161,95668383678504),(162,2251609940427082846475225064292398),(165,100063880069172),(166,53331011903505),(171,3911124121526621863942),(176,139103724388404),(177,71939794170730649035915316),(179,8449617644855755087911),(181,945858736152543379),(183,1139532215585521718),(186,138555176222816),(187,139104932921559),(189,139103322161238),(190,2039848),(194,828760198978109492),(196,16980344994),(197,860276599404142644),(199,137454591393969),(202,7637780799018016743476),(205,15101165758),(206,981897980276777096),(207,1819512527802261548),(208,127008962355252),(209,53332153114692),(210,30239120072723),(211,972895723924676649),(212,10872651828),(213,50583239565331),(214,119860458823823),(217,127008761045032),(218,269902968788186869195566759985),(221,2535563674575974763994379394129960),(222,8560320669634796781608),(223,495452588020785193),(224,123709487972477),(225,56628540153873),(226,126456588894310),(227,95118829854760),(228,125905692565544),(229,90718635196456),(230,125905154768936),(231,563005484933161013),(232,1130506872912248884),(233,125905692565556),(234,12751700020),(235,125905155432500),(236,32039744250527063038402607),(237,2751774737),(238,1026915284114505769),(239,8560118007649551155240),(241,1044962122244219042),(242,5192910948734107343373345679163554),(243,4575346525265165926444),(244,9298194964773733064828),(246,1153047412648288296),(247,7181353014),(248,972878684716433448),(249,127008693829672),(250,12282282024),(251,17181941922),(252,6789226072425796649000),(253,9445867996555077386364),(254,563003285439995957),(255,100616522227752),(256,1040432681274720296),(257,3099323250600973582342),(258,262473816841653619214413856809),(259,1040455772629491847),(260,65289779514854693804327057),(261,819750800901324841),(262,846774597487591476),(263,1035923583015108649),(264,1035927981531652230),(265,1116994424627699753),(270,9445804949459567386829),(274,123158054010976),(275,77380513765823391620268194),(276,633900262001446505391001542697),(277,127008962355240),(278,860287595594170409),(279,15503646760),(280,8322211925),(281,414377898183827461),(282,117110270623796),(283,4021840605968463151148),(284,1049439328558719016),(285,9799016488),(286,1130507972356915350),(287,309514329408786539771181711364),(288,114360820310158),(289,130852756357172),(290,68723637919792),(291,67627347927127),(292,53330340814865),(293,30528513247583674531389477),(294,6789194543930004275240),(295,15503581224),(296,2150185501824428796421192739340292),(297,972878684649308200),(298,1040432680737505320),(299,8560118009300698333224),(300,10182985580289221369860),(301,138552828133500),(302,139103724937428),(303,140754468577442),(304,127008022913064),(305,309514329408678455031405854761),(307,846777896022474804),(308,9445872431976057053225),(309,562996687296487477),(310,103363959160884),(311,14647106643980540108804),(312,1153060607526371541),(313,56630687752199),(314,102266259734690),(317,55528558764037),(318,387322213545590788),(319,126457864577158),(321,101715899752500),(322,28412966872745219692077060),(323,12415565864),(324,12416639028),(325,990895284060987444),(328,262468677800093088571323490322),(329,990880988799352980),(331,68726255362056),(333,2150187983144562874984780968271893),(335,1040432681274490920),(336,262473513798528463865146286084),(337,2072759),(339,6241755206),(340,1130530514560278732),(341,15034138720),(342,126458535805143),(343,963886876610445364),(344,139102986190900),(345,986377388769288244),(346,102266460979240),(347,982950687764422531200430972951),(348,8264997096577487527977),(349,7822275251456130973780),(350,1139547059529613432),(351,53332153065480),(352,110016861721362977041907756),(355,7047043592457938182165),(357,14905446627756126642193),(359,67793163348704681029970865687735140384),(360,97318524297256),(361,309521885748574968614087933996),(362,569517404844571618694637453328),(364,11879686184),(366,11879456808),(367,1842030525804879918),(374,8781695141208057888974),(375,12282388532),(376,12550823988),(377,12013690932),(380,8043744303019680432249),(381,116556286443604),(383,1802387),(384,1152978135294599209),(390,15101239492),(391,1035945576267456614),(392,103916265316404),(393,16711876660),(394,30239724216352),(395,3726634162240425992233),(396,80273543823400),(398,103915527094324),(400,1153047962941317310),(401,973052911028459847600014983206),(402,9298190405637694103591),(411,1499188),(418,1031442526463107124),(419,828760199582089268),(420,12416639016),(422,1139514621251829812),(423,16711622708),(424,16711622696),(425,968374536742649908),(427,391851654649405462),(428,129757876101284),(429,136904298946775),(430,262474117966281354402810994707),(431,139103657705574),(432,4501284810151336271898),(437,101165003055239),(439,103910358720529),(451,15101288663),(452,378322711207911430),(453,828762948696899734),(454,16979869748),(455,14429610036),(457,66498890031600237200572468),(461,123617277219021112790482961),(462,139100503162932),(465,16979959860),(466,9187509991783710253234),(477,10773348923201055662101),(478,15101296847),(480,8412706206641659805748),(481,16980418612),(483,972895729361543318),(485,1237124),(488,102266460979345),(501,1139536064412590180),(504,16711983320),(507,8560320698772324827284),(510,16980386007),(511,9298113876332685008950),(513,4021840609816753848364),(516,68725986992145),(517,855780146803818641),(518,959349193935314996),(529,1031447474466652256),(530,2751758353),(531,563000534983155748),(532,9298199461219823001693),(533,15053020595190753755202),(534,68725651185684),(536,563003286044237856),(539,563017579560869933),(543,1843413),(545,972894629849915528),(546,130299040931925),(551,2287666511357753499685),(552,32946918338680239438708780),(556,963886880704634934),(559,130307229155533),(561,846777893941313576),(563,454910296910757896),(569,1751958533391704108),(571,118761685713032),(575,1153045214363582677),(580,16711860310),(582,563003284902903825),(584,1031441968183820340),(586,9150598490336890331256),(589,6510313489),(592,94568872886414),(600,1022420481855356980),(604,7859141735599918301236),(605,2535563673064706714421764238442528),(607,3099332257800228478997),(613,8265114223706528022568),(615,8412688192243150291092),(617,574473698252265853157117050920),(621,1013430876934545478),(622,1842040974185308206),(623,7969952775289411379241),(624,563005484463202345),(625,968375084887711879),(627,9187437884154241785897),(628,7181492262),(631,828762946817523752),(634,53332153065504),(643,20771337532981402851932600449441513476),(644,20605184110272661353157096541172285472),(647,16712015912),(648,118209782341684),(650,1013430876733325364),(651,16711901399),(652,936837792666812468),(653,9150242665829321703544),(665,123709756710964),(666,116560514449492),(671,855778498073247876),(672,16711868563),(676,16711983317),(677,15638241320),(684,562984041973194793),(686,463918594066292758),(692,68917036679086797603905577),(698,68723168157716),(699,123709353820322),(704,1153045214430691533),(707,128108608659496),(709,4058770141607484596265),(713,120410818642060),(718,15638257704),(719,71939794175235349114642608),(720,959367887646392372),(721,139102516609076),(728,824253300681654417),(731,7748326147773932134452),(733,127008962699471),(735,16711983156),(744,554663635456688647182828175412),(753,16778911919),(756,7181492294),(758,53330475032593),(760,53332421566486),(765,8301859080971683397716),(773,1117010369560313872),(776,9445872489157440684194),(777,959379433189646484),(781,201218077605934),(784,68723436609568),(792,139102583709748),(793,139102583701558),(794,32040260853936719080628262),(796,2072783),(798,2515281263460796870657674316087304),(820,3173222820734921252885),(822,83022859837526),(823,97317651882036),(824,53332018872397),(826,436900846203306001),(827,140754468692020),(832,55528894382125),(835,114358941220999),(838,1949883),(839,8781690626611434561671),(851,140754468937941),(852,123709555384467),(858,127008694264015),(859,17181819099),(874,16779165879),(878,1532054),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(883,972895729361248308),(884,3800421136335905292304),(885,3318025),(886,3318029),(891,3252501),(894,3350805),(896,9297717514482680668199),(901,262473513798528459466831339524),(902,17181302934),(904,11953940565911384195142),(907,17181376695),(912,3252517),(913,123151745204276),(918,140751381299362),(919,9150616485489852481588),(920,8412737733488519839876),(921,2150158270771006118240178636439596),(924,1783483730447679532),(926,1819512527466643500),(927,1842030525603495980),(930,14499618272979467206722),(932,68725584339004),(933,125906363392052),(934,534854477731978009061391564837),(935,6788964824610383765556),(937,68727664844845),(939,17614299425299583302709274226899599426),(940,3318085),(944,14942340130748496445506),(946,14610298737421724516418),(947,3911173669917072728105),(948,68726255427661),(949,2097327),(950,968374536742650001),(953,574474002032855403502871437362),(954,31133566502751391032377410),(956,136349576364152),(959,1117016417478754424),(960,1153057859149955192),(962,1135034664748851407),(963,139104932823202),(964,1071983718196207782),(965,12819202210),(966,1139510767994191924),(974,729667811962658868),(980,963850593599782998),(985,139100570288180),(986,54429382639636),(991,104465618534452),(998,391858250309730311),(1001,60480052510807),(1004,563003285842878544),(1005,95669055668276),(1007,116561924366471),(1008,103366442246196),(1009,15101255878),(1010,567041827846159105529970335794),(1011,860244157368016937),(1019,454893802491289620),(1020,16980418748),(1024,1153060608129400886),(1028,1130522268021588116),(1031,792729751416569992),(1038,828757999954968628),(1046,68726724927524),(1047,14295408692),(1052,140754200223796),(1054,454900949786730537),(1061,101165137199156),(1067,1117012568181407864),(1070,9298149899635568771125),(1074,990909030104334388),(1079,1116972980930379896),(1081,76170444090417764734468149),(1087,1130504672546816052),(1105,824253300681654414),(1113,950360687451996212),(1117,56631157776466),(1118,56631425835015),(1124,46733271146501),(1126,108313439240333),(1127,71939609680689989180268552),(1129,56631157776406),(1130,131401304367238),(1135,8117351107837740326964),(1136,1130524467246309524),(1137,34088551882774),(1138,17614360195764021198591595850531774470),(1139,140752589619405),(1141,102815344263220),(1142,116558367064148),(1152,8707854109071898083473),(1154,2089330851418863430242561637531652),(1155,121502813560914),(1159,55531511914532),(1160,101167352135830),(1162,463926291520200745),(1164,1139536614907101238),(1166,563005484463267876),(1167,562979093835259945),(1168,14430126278),(1169,262470492037476332793191841836),(1170,8449568142649289932933),(1171,112710814703750),(1172,8154424768003639320629),(1174,13429792702690895503404),(1175,1130524467044843668),(1176,53330877685777),(1181,127008962691278),(1186,8412688192238989238404),(1190,140754468577468),(1191,136904834859108),(1192,563009333559468085),(1198,950360688727212182),(1202,8389484597),(1203,8560320643241886785589),(1204,10134519894),(1206,32989040254996),(1208,15973638334),(1210,454896551270432809),(1213,1139534415615606868),(1216,16980287693),(1224,32989040255012),(1227,16980336855),(1230,34088551882790),(1232,1040455773099253903),(1233,463926290647785513),(1238,16912310364),(1239,1076416940488450089),(1244,138000387637410),(1245,68723033899040),(1247,55531511914578),(1248,972894631594369157),(1251,563017029335531597),(1252,454910295165706260),(1255,563009333827764284),(1257,68725651431484),(1266,68725986926624),(1271,15973703870),(1274,100615448461398),(1275,30240126844950),(1277,8560320698775009263749),(1284,4612140932571314167849),(1285,563000534983155732),(1288,12751847447),(1290,14295687315),(1291,7231902889799566033029),(1297,16980582638),(1299,15101255825),(1300,120960776315090),(1302,113812205387921),(1312,140754200363221),(1313,1135044007711178792),(1314,8449626720234194182292),(1316,1013430876934627527),(1320,13892968602),(1322,990895283725566097),(1325,55531041751060),(1326,563005485268770898),(1331,123709353541768),(1336,17181278370),(1337,139100905988258),(1338,140752589619407),(1339,563009333156831302),(1340,140752589643992),(1348,1035945576267300947),(1349,56630687973398),(1355,56628540219439),(1356,43985028849681),(1357,60480052453414),(1363,53332153065494),(1365,1013406682913538184),(1368,56631627538470),(1369,307039658735623721469522329636),(1371,2150098843603716459575852614696964),(1372,56630687965263),(1373,118759605330068),(1379,6510329873),(1384,55531511930965),(1386,16980492513),(1390,563005485268770869),(1395,563009333827960868),(1400,83020040822869),(1402,495452590638030889),(1405,15101296785),(1407,463901001544704022),(1408,47832917008403),(1414,463924642386993193),(1417,391843407506776071),(1418,70126146709430938404036629),(1419,792728651904958600),(1420,1116971880478941276),(1426,68725651243067),(1427,1117010915222388856),(1428,1126017567943016582),(1432,1794261),(1434,2072814),(1435,2072807),(1438,2072766),(1439,463909248687333417),(1443,68725651152941),(1445,8389361723),(1446,563017029805137953),(1447,56631425687559),(1448,56631627210784),(1450,14905446623357610328096),(1451,56631426277455),(1453,1044962122244161712),(1455,262470492037476332793527459884),(1456,1031444175731146949),(1460,5111704550177276009935982604419208),(1466,22542538678277),(1468,16779108542),(1469,1022438075987558469),(1473,17613609736706072651362042559250710532),(1476,15503991003),(1478,113811265822860),(1479,127008023109777),(1480,16980345020),(1482,1153049061915754605),(1490,30239724142609),(1491,15973769406),(1496,463926292258414633),(1497,8412688192243149996164),(1499,113809185407112),(1506,2040039),(1508,2535563671855448907461402672087084),(1509,136903963369685),(1513,378313914779222020),(1519,851249055224471620),(1521,68722698330144),(1524,1010196854899879905402200621122),(1525,69823804943402543954854023),(1526,990904630581035153),(1527,2535563673064743729522496907083842),(1535,68726255534157),(1536,12819292332),(1541,463924644199129120),(1543,75868876875959185482023074),(1544,56628540227631),(1545,69521647351997886754103337),(1553,140754200223927),(1554,26391030702085),(1561,16846168279),(1564,118761685926071),(1572,9150598490336890814584),(1576,1134987380178100348),(1580,454896551404675113),(1581,10219973647878851231810),(1585,56631157776469),(1586,101165137272965),(1593,56631627522084),(1598,68725651120160),(1599,60480052568151),(1600,68725986992195),(1602,16980582607),(1604,100617260679318),(1606,56631157809239),(1608,16980418780),(1609,138003206561927),(1613,17181917415),(1614,1761493),(1616,1139536064413335652),(1617,118761685418120),(1620,1153060607929049304),(1622,17614238573116594006839822205619388460),(1624,15101264080),(1627,59380540940373),(1633,2072751),(1638,563003285440069692),(1640,68723637919776),(1643,8449622214436684669076),(1644,16711983329),(1647,14430150839),(1649,1035947775090065607),(1652,20771337597365468786936038550950920238),(1654,16980304085),(1662,15101255751),(1666,68726725247029),(1668,68723033915428),(1670,2039991),(1672,112711754195080),(1673,963850594338021462),(1677,1117020816129425449),(1683,563017029805056045),(1684,74961665921338911549997204),(1688,56629546967087),(1695,563003285104599072),(1696,11953940565910712549380),(1697,68723168157732),(1698,56630687997974),(1702,120410953269398),(1704,47832447107091),(1705,463901001746030614),(1708,51133398310982),(1716,1071974922103275670),(1721,1153045214162231501),(1726,1139548160517742780),(1727,17181712589),(1730,127008090284179),(1732,1022438075987951764),(1735,119311306784854),(1736,3910993502292410728487),(1737,120956212371596),(1738,136903760986196),(1739,136349442162808),(1740,252559716987521837668862312452),(1745,16912310325),(1749,1134986279256858705),(1752,262460819745340580137078677510),(1755,14905446626106859135008),(1756,53332153065540),(1757,454892702778335252),(1758,8389492795),(1760,130306893258900),(1761,118761685418119),(1763,2028404386586195586886435954900998),(1764,137452846563478),(1767,119687567288493311217205314),(1769,15504023718),(1771,1071983720074371111),(1777,454892702644117512),(1781,463904850171043881),(1784,463901001410486280),(1796,56631157776435),(1798,382836208453361669),(1802,463922444504588329),(1808,2150190453584401461496005454520324),(1811,463926292661051433),(1815,68726725238869),(1816,463926292795285545),(1827,68723436593188),(1829,68726255476821),(1832,55528357437448),(1833,454917444138770437),(1836,454917444944371744),(1839,15504023750),(1841,68726724976693),(1851,118757189099655),(1852,463918594536169513),(1863,563000536124137532),(1866,68726725247027),(1867,1152978134153748521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752600 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c1408167043d 0x49c15c87530d3a 0x444015822506fe 0x1aea015c3950122) (w 0x1322048c6cb1866 0x2f61e989bf04b2 0x1a2c069cd7f0031 0xac05086cb0d76)) (q (w 0x35fc0cd402b872a 0x22bc09e80388223 0x66e07d812682bf 0x294112c07f0189) (w 0x840cb805b1a22 0x17b43dd812d0cde 0x66c1be83371086 0xac093801d0766))) (q (q (w 0x36ec3804259801a 0xe4171899d0cd2 0x2cf4140c127001a 0x43c11f42d78056) (w 0x8cc6f881eb009a 0x1e4062410f8a52 0x1f2416a838f00fe 0xb5603f8d10847f)) (q (w 0x543e380c50cde 0x17d400c816300a2 0x13cc34d84070802 0x2de432f867b0d16) (w 0x464087823f0c3a 0x14a44d682330186 0xc7c047801d0bda 0xecc16b837d0d22)))) (q (q (q (w 0x5612c802b024e 0x18541f781191ad1 0x7ac0df8b3f065e 0x24740b38892847f) (w 0x41c1064167843e 0x2de43308167035e 0xdcc00a823f112a 0x49c1d982d706fa)) (q (w 0x2ada00ac2590056 0x23c4ce81fd0356 0x1a4429489ad063e 0x1fe4134880082cf) (w 0x49c1d983730d86 0xe9c42741ab8056 0x9640d583a284b3 0x6ae00a801d0f16))) (q (q (w 0x154c0c684530481 0x1e7413288df05af 0x1eec3c581070566 0xdf419b88430bda) (w 0x1a44093801d0766 0x6ae00a802b0356 0x6fc44f82690719 0x7459a8c9b0c2a)) (q (w 0x1fe43618685024e 0xb5e15982d685eb 0x24c083818702fe 0x5fe00e87c90f16) (w 0x8b66e980690459 0x41c3ce82d711bd 0x743c583a90f8e 0x43c0bf822d00a2))))) (q (q (q (q (w 0xdf42f6831f011e 0xbd41408529135a 0xac09383b306e6 0x14a44d682330186) (w 0xdcc00a82f50502 0x6ac01581270766 0x28c361889c821f 0xb840d7820c8147)) (q (w 0x5fe0f58329043e 0x101c240421f820e 0x2a6406280190906 0x1f1404e809702d2) (w 0x237c0c381830ba2 0x12a45c14183871e 0x60c28f84c30cb2 0x23c08383d304f6))) (q (q (w 0x1e2c1d48377112e 0x8b4449861d003a 0x28c1be821f112a 0xc7c01583b306e6) (w 0x43c09380150356 0xcdc1be819a802b 0x28e1d98841074e 0x62087c3750409)) (q (w 0x43c1d186770e5a 0x1b0c3fc894d110e 0xecc1b9888b003a 0x43e006802b024e) (w 0x344404a826d1a25 0x16c1d488de8307 0xacc08c81830aa6 0x8cc33781070186)))) (q (q (q (w 0x43c12d852906fa 0x17b41b987c30146 0x54442888b0766 0x340158127003a) (w 0x1b0c00e8a70802b 0xecc1bf837b0072 0x5600a82770056 0x962051c2e3123d)) (q (w 0x2441d98373016a 0x29c00a802b003a 0x29d2048c015001a 0x35fc1c3801909f6) (w 0x30e00a80a78d96 0xac0488245055e 0x13ec47382a88123 0x60e365810f9936))) (q (q (w 0x185430e81bf061d 0x392c62d419b824e 0x1da428f8233017a 0xbe44438465077a) (w 0x87c1878b89045a 0x23c3658d7f0d7a 0x96c122888b063e 0x341d9837302f6)) (q (w 0x24409380c30336 0x100a00ac02b002a 0x3242015ce95138e 0x3332048c63902de) (w 0xdf40fe8951046e 0x210c048884f017b 0x3407d40918b1a 0x1840cb40c3824e)))))) (q (q (q (q (q (w 0xfcc20d40618266 0x391c22684510436 0xb246de8b4b04d6 0x5be1be8749000a) (w 0xb4c04f864f1179 0xb24162816f0e72 0x5be1be88c9000a 0x2252024c52d0091)) (q (w 0xb142c680bd02de 0xe9c06140bd8592 0x7bc04880bd0337 0x5416482c5001a) (w 0x2f60ea8091824e 0xe9c2c6878d109d 0xb3a05ec091017a 0x1cfc3c882c10762))) (q (q (w 0x32042948b4b0dbe 0x24405e87230357 0x5409382c50592 0x2462c6800d03de) (w 0x211205ec3791649 0x2aca0eac8471c4e 0x20f432b82e507b2 0x752102c1b712ea)) (q (w 0x740d481270336 0x2b74028419b8122 0x7bc640821f8356 0x8ce16482c5001a) (w 0x6dc50484c10615 0x8de449837d1826 0x210c11b83a701dd 0x54093819b0466)))) (q (q (q (w 0x389c31840918122 0x96c53987f91942 0xb2410f8127003a 0x22244428855058a) (w 0x340f7809108b2 0x312048c015024e 0x64c632804b02ca 0x2cf439c87d1013e)) (q (w 0xe5c1d584e90232 0x37ac0f58d53072a 0xb2416282cd011e 0xc7c1098e0d002a) (w 0x7da025c66b024e 0x7402588af0d86 0x1ec312834c8097 0x7402580390ff2))) (q (q (w 0x71416387f68097 0x49c006813d113e 0x22842c588a880f7 0x229a04fc5e50bce) (w 0x1ec36188af0ece 0x6a40938015013e 0x34a2025c01d0096 0x354c4b6811901d6)) (q (w 0xdcc18f866b0426 0x1ee09387f90786 0x394c3cd89050645 0x2ec457a85850c36) (w 0x96c0f5807b110e 0xb2402588891116 0xc7c0478015058a 0x12e00681270122))))) (q (q (q (q (w 0x7f40b3829d04c5 0x1ee2948b471c1a 0x23c16280510355 0x2d1c34889ad063e) (w 0x54028c07b0a52 0xba4015407b824e 0xb4a015c6530cb2 0xe541cb83ab0572)) (q (w 0x2f24015409f8592 0x2cfc194846f05d2 0xc7c047809f037e 0xb2454b81eb112e) (w 0x2ec4725876081df 0x7ac07b80ef0ed2 0x12c03d8897112a 0x24418f808f002a))) (q (q (w 0x96407d404b824e 0x49c006804b04ba 0x127413487c680f7 0x1adc00c86050c92) (w 0xb0c09386c30c72 0x30a048c61d002a 0xb34025809104b2 0x90c03d8127002a)) (q (w 0x1ee025861d003a 0x16ec4f7809b0031 0x49c2e68589045a 0x12c30e80150586) (w 0x19a2048c07b063e 0x26e62c87f70756 0x24459b88a70072 0x1ec006804b002a)))) (q (q (q (w 0x26c0b04091824e 0x4dc12d822d1942 0x16bc00a801d0122 0x1ec18f800d0096) (w 0x8cc093407b824e 0x49c028807b002a 0x141a028c07b002a 0x2c5420d821b00de)) (q (w 0x124505409181da 0xfbc1be88c90122 0x16342e68e5f01be 0xb24162889710b2) (w 0x41c18e8a548093 0x7428f851106a6 0x224c27082cd0f8a 0x49c03d80150092))) (q (q (w 0x3402888850096 0x392c1258ce88123 0x1da416283d3121e 0x12444980910187) (w 0x225c42c807b002a 0x12609380510096 0xdf404d809f089d 0x54162807b1a86)) (q (w 0x1244218127001a 0x1a2c5bc409180a2 0x58c300809b8032 0x27e30e85bb045a) (w 0x86c07b84670ec1 0xcb206fc3d3042a 0x86403781a504fa 0x195c01480b908ce))))))) (q (q (q (q (q (q (w 0x37c48e859b14b6 0x216400685af07a6 0x18742928769112e 0x27c4498843002a) (w 0x3444280490122 0x144093804b00f6 0x24404f88930186 0x216444b88850092)) (q (w 0x49c006807b00a2 0x2112014c04b002a 0x7a2024c84f1232 0x14dc05d404b9922) (w 0xb0c33582290096 0x6c00a81270d96 0x229a00dc01d0052 0x124365801b1002))) (q (q (w 0x1734453401b8052 0x6c30e81e315aa 0x96a00dc029003a 0x3400d8887017e) (w 0x7540a5401b8052 0x389c45740498b1a 0xb141028373016a 0x32dc68d8b948097)) (q (w 0x1f4424f80518b1a 0x124025839d115e 0x1b2c161801d0cd6 0x6c00a8127059a) (w 0xa4365810f0052 0xa200dc0290082 0x6c365815f07fa 0x7ea020c1270052)))) (q (q (q (w 0x10430e8b8915aa 0x96a020c0290d96 0xa4006804101ba 0xb0c0e0401b8036) (w 0x10600d8029002a 0x221c0b782890025 0x222c161866b00a2 0x127c00d86cb001a)) (q (w 0x49c166866b0c16 0xa4020830f002a 0xac47281568027 0x3a5c28f83f907e6) (w 0xb0c02881eb0afa 0xb24162801b0d96 0x127c00688551116 0x54166866b0c16))) (q (q (w 0x4c22c830f024e 0x119a009c0410052 0x1da41e9892300da 0x221c7178dbd1556) (w 0x19242e685f501ca 0xb0c009861d16b6 0xb1400d86910d96 0x3442a888b0592)) (q (w 0x19ac020860b093e 0xa400a8127059a 0xe9c03081268027 0x2f8a00ac013107e) (w 0xb5415d401b8592 0x5940e187c107a2 0x4b436e8193015e 0x49c009801d072a))))) (q (q (q (q (w 0xc7407b817e8053 0xbac09083a90dc6 0xcbc194810700aa 0xa411f899d167e) (w 0x7ac26c887d003a 0x21ec00a8013024e 0x89406640158026 0x12741e880a502ca)) (q (w 0x65c2d88193013a 0xa6095805b0dba 0x741be82490f82 0x49c43b82a31106) (w 0x20fc19b83a70026 0x4ac02d402b8026 0x21ec36183008083 0x5443a81270056))) (q (q (w 0xa442ba40498026 0x37c2025cd430146 0xaec3e082cd00e2 0x9c476819302ca) (w 0x14607b8b54804f 0x1b8401383951cf1 0x214443e801b00a2 0x49c13981eb1aa2)) (q (w 0x1fc0ce40278026 0x1e458b4017802e 0xaec062878b031a 0x41c3ce82b3002e) (w 0x6643e0866f0042 0x124441804b004e 0x7ac6a8887d003a 0x49c43b802b10f6)))) (q (q (q (w 0x56009801510ea 0x2de43c8867b1259 0x6dc227839508e6 0x220c6a1837d0146) (w 0x54009887d166e 0x1f02013c1270056 0x3644dc80a9029a 0x24841f78407018a)) (q (w 0x49c5bc81970cbe 0xe3c009801d10ee 0x19bc0644049825a 0x24c00c818d08a6) (w 0xacc5c7879d11be 0xea43c585ed0f82 0x21d40838049072a 0x21dc00e8027002a))) (q (q (w 0x19d2024c013024e 0xadc2f887610aae 0xddc1cc819f0e72 0xb3412485ed091a) (w 0x24c5b4404b8036 0x1e2c73b8079063a 0x5c15d80c50752 0x74159866f0042)) (q (w 0x6640254021820e 0x740b080208097 0x584441804b0f82 0x21f400e80270092) (w 0x4c43b812710a2 0x44200ac02b002a 0x54013c6cb074e 0x3242015c013107e)))))) (q (q (q (q (q (w 0xe5443c80a112f6 0x21f40938deb0ece 0x1cb44bd40498026 0x7402483a30562) (w 0x12600988830d96 0x1a140248c9b10f5 0x5436580131106 0x33f474b40498056)) (q (w 0x49c01580150d96 0x1441fa887480a3 0x5436580131d2e 0x88a028c02b024e) (w 0x1d41d981b901b6 0x1f0202ac2cd084a 0x214443e80550042 0x1b2c35e83950d22))) (q (q (w 0x15640c188751602 0x1af41ca822d10f2 0x124028887b0c3a 0x49c009802b063e) (w 0x62009c0150d96 0x18743658b89043a 0x8625f8d42802b 0x15d2015cc9d0025)) (q (w 0x1d6438840218042 0x146284856e8093 0x1566a1829b0ae9 0x2de45d381b31371) (w 0x78a02dc01d0c3a 0x1d6a037c01d0b3a 0x13c20d40718dfa 0x34440d680ca809f)))) (q (q (q (w 0x24604282dd00f7 0x1ec04ec4970031 0x29616e809f9a22 0x2be00e83910ed9) (w 0x125c05582411145 0x249a05ac01d027e 0x25424e8bed0d0e 0x2ee0db890e8173)) (q (w 0x2d405780b90031 0x62057c01d132e 0x2d405780b98aa2 0x314403d40af932e) (w 0x1e1a03dc16902ca 0x1e2c29f40b5803a 0x24e00e808d0126 0x2fe2a0823b08ed))) (q (q (w 0x143c0bb40c386a2 0x265c12f88568193 0x7406486c30c72 0x32e2a588a48193) (w 0x120c24780910f9d 0x33628f80b48123 0x12bc26c8d8f1451 0x14a4440851f01b7)) (q (w 0x220206ec0c91172 0x13f405f40db81b6 0x365406140bf9486 0x2fc29480dd09b2) (w 0xffa05fc0c901ba 0xbec29a80c3834e 0x14a406d8d951796 0x2fc28f84d90d22))))) (q (q (q (q (w 0x220467688b88193 0x319406240db8192 0xbfc06240dd86d6 0x2bc109836b18ca) (w 0x147c49887cf025a 0x3ac06488b9017e 0x2292057c0db0982 0x2bc06d89c91922)) (q (w 0x32445c851f017e 0x13f41a583c6815f 0x32406688ae81b7 0x20fa06fc0af178a) (w 0x2f2c44140e59a1a 0x2bc064851f016a 0x1f446288ca281db 0x13f407585411262))) (q (q (w 0x4cc06d40ef8982 0x272406680ee81b7 0xe943338c3881df 0x229c27e80c309fa) (w 0x147c05a80ef097a 0x2bc06480bf01da 0x13f41f840af81be 0x1b441ad80e6817f)) (q (w 0x15a200fc4f9003e 0x13f41be80db0846 0xd4409684ca8187 0x3340ba84fd0186) (w 0x147c00f40c3815e 0x1b2c069401f8186 0x199c09c40c3877a 0x15d445c40c99872)))) (q (q (q (w 0x64407581711afa 0x9fc01b8dc31926 0x117c0648033109a 0x292407084950032) (w 0x13ec3f1812d0af2 0x226c28f8033803a 0x31a00fc0af003e 0x203a057c03704fe)) (q (w 0x14a443d40c785a2 0x127448040c9915e 0x14ec00c40cd8c02 0x2e3442b40d38a9a) (w 0x37e00e827481b7 0x12e2070c01d0639 0x7433740e7803a 0x3be00e829281db))) (q (q (w 0x207207bc01d0fb5 0x7430840fb803a 0x44600e8a72821f 0x303a090c01d0f15) (w 0x741e84127803a 0x4de00e82088267 0x3a09cc01d0941 0x741c9400f803a)) (q (w 0x4fe00e8576827b 0x14620a5c01d0311 0x742fd4157803a 0x50600e814082bf) (w 0xad20a1c01d0285 0x741134161803a 0x59e00e81e482c7 0x62a0b7c01d0329)))))))) (q (q (q (q (q (q (q (w 0x740fc4171803a 0x5fe00e81f282ef 0xa20c1c01d0565 0x3f411d401d803a) (w 0x13cc01b81908053 0xde09684b702ca 0x5640aa80f90475 0x13b425b813681f3)) (q (w 0x330c087885681fb 0x43e31c86c3132e 0x24c6a68023015d 0x2c6436e8161014a) (w 0x7c09680370476 0xdac632886e8047 0x84c1d38060815f 0x126c07587cf015e))) (q (q (w 0xdc08788b9085a 0x8c00f812d0dba 0x54c075842c8047 0x40c087823b1172) (w 0xde00f812d0dba 0x8e08280231135 0x16b2030ca5d1149 0x229414a828d00a6)) (q (w 0x24c56e808516d2 0x10b4075849b0f9e 0x2cd40b080df1172 0x7c30e86dd049e) (w 0x2204011889b0b3a 0x259c452405389ee 0x14c01b410395ba 0x9744524037825a)))) (q (q (q (w 0x2ea029cced0046 0x14c00fc037003e 0x226a01bcced1102 0x22e464e888112ce) (w 0x72029c0230b9a 0x14c452401d874e 0xdc64e8881003e 0x1f8c200877e803f)) (q (w 0x7e00f80230066 0x1f8c2bf88e719c5 0xce09680fc8047 0x8a01bc0eb0f92) (w 0x145c27e8bc50da2 0x22401b89c88047 0x32745e2887b113e 0xde27e80f107e2))) (q (q (w 0x1b1c5e287e70641 0xde01b84fd01e2 0x22407580330f75 0x3c41f888451392) (w 0x327401b80e509fa 0x18e405c80b48067 0xde5e284fd055a 0x13f41f881051125)) (q (w 0x4144214053978a 0x5d41be805318b2 0x3c46118033006e 0x7c27e8bc50d8e) (w 0xce0888b90803f 0x54201bc54f0295 0xd2414f40538476 0x4ac50a80528113))))) (q (q (q (q (w 0x146a05ac1090692 0x2edc06940b980fe 0xb6c68880da8177 0x2ec084859310ba) (w 0xb6431b82568177 0x19840bb87170daa 0x4ac1a483a70676 0x5dc04181c701b7)) (q (w 0x3c6095834909de 0x56c082c07f0ef1 0x14a421680eb1a52 0x334416583b8821f) (w 0x155c2aa876106fa 0x29604280a48223 0x2943e781110ad9 0x21b459880911a7e))) (q (q (w 0x24600f888f1162 0x32e0818add0195 0x36da048c0911102 0x27943b0410386fa) (w 0x21b42aa85570223 0x4d445c80910206 0x22c400f888f109a 0x2546c980ae8297)) (q (w 0x2a9c42b80d30232 0x1f3c088810908ca 0x40c0a58ac70862 0x84c458886d1662) (w 0x223c09a88b90122 0x552081c84d003e 0x3ac3e7815b020a 0x1414294842d0492)))) (q (q (q (w 0x24410981031102 0x157c09a88b906fa 0x8c2048c84d003e 0x29459888810196) (w 0x6643e7801f111e 0x2e3406940cb8122 0x2bc36e82ff0266 0x2ea057c1090126)) (q (w 0x6643e7807f011a 0x1de4057407f806e 0x2440cc87cf00fe 0x8c203fc0cb0426) (w 0x1fc4408505021e 0x6643e780cb0426 0x157c00f888f0122 0xce2a7803280ff))) (q (q (w 0x2ea046c0b500fd 0x1f3c02080b9012a 0xdf41d38a150492 0x23403f80331172) (w 0x246078807e811b 0x244124801d0f9d 0x234440823106fa 0x1fe03f801f111e)) (q (w 0x1de2046c9bf1149 0x8c2048c1550106 0x11fc62440958aea 0x13fc3658cb11ae6) (w 0x16b2057c07f1136 0x72430182110fbe 0x3ba05dc54b037a 0x3ac48380c302d2)))))) (q (q (q (q (q (w 0x37c05d88a5012a 0x1dac0bf84a50dba 0x1fc44d86cb1afe 0x223c0578881109a) (w 0x5fc4568af1003e 0x7c447807f1136 0x229204ac0af1102 0x23540f68167088a)) (q (w 0x1b740c8857101be 0x2140a3816505fe 0x1dac04a823b00fa 0x22040bf88ad0d96) (w 0x1e0403f889b015e 0x25603f889b0d96 0xd2455d80290885 0x1fc44d802989fe))) (q (q (w 0x31cc45240af812a 0xb6412681af0392 0x365c0ff833f1802 0x2bc440834902a2) (w 0x4ac04a8089115a 0x2ac445240af812a 0xcec0f08c0107ee 0x3a4331895d0472)) (q (w 0x1f41a481651b2e 0x49404488ad05ee 0x223c04a80af0476 0x2c40c84089803e) (w 0x4fc44d409582e6 0x2be044821300fe 0x187c32585cd0119 0x23600f888f094a)))) (q (q (q (w 0x1d41668df11159 0x2bec06187cf1712 0x25604a8d968177 0x30e1ca88e31099) (w 0x22941168deb1159 0xe5442680891bc6 0xb0c04682288197 0x2540a8806d0196)) (q (w 0x1dac10986dd01be 0x1b2c3c085710a3e 0x22405d877f0142 0x226c0578881109a) (w 0x464061408d80fe 0x2ec3bf80a1011a 0x1fc44d8089109a 0x1aa409b84d08113))) (q (q (w 0x13fc25e804502be 0x222022c109061a 0x9e03f889b004e 0x318a03fc1f101f1) (w 0x1d240d884510aae 0x1294213867112a2 0x1d5a044cad106fa 0x5f4013408d8ac2)) (q (w 0x21ec35388ae812b 0x28601386c7178a 0x2be19585f116bd 0x282061c9450189) (w 0x253c17181b71a12 0x21ec6868a41108e 0x25401386c7178a 0x9c464280188143))))) (q (q (q (q (w 0x80a065c6c71302 0x32c45380e986fa 0xb8c57f811b023a 0x343400f8081108a) (w 0x254050850107e2 0x155c3ba40ef804e 0x139c01340f18aaa 0x3e4065884e81f3)) (q (w 0x140468680ef1c62 0x254013801f0102 0x26bc51140cb8142 0x3a412d40ef804e) (w 0x47408d83f501de 0x284171809515fe 0x20401380cb01ca 0x259c44f40a1803e))) (q (q (w 0x26fc0138bc5129e 0x2041188529094a 0x222065c0a1003e 0x14a40658095000a) (w 0x7c04080a10462 0x35fc53c80188113 0x256368850314ea 0x7c04482ab004e)) (q (w 0x9e1af88ae803f 0x2102044c02b1111 0xac44840a18056 0x3a601588848197) (w 0x213a077c02b1115 0xa9c04640f98c66 0xfd44698a8b13a6 0x3822081c01f001a)))) (q (q (q (w 0x282c1838105811a 0x43e00f800d07ea 0xe246e38105084d 0x34400f800d07ea) (w 0x4460028103021e 0x122c2958e8f0831 0x1c4453b811e823b 0xfd400f800d0806)) (q (w 0x12208fc73f0eb6 0x16422887971572 0x2f473182a71ab2 0x1261fa801f001a) (w 0x1661628d310765 0x1e9434f861b048d 0x47c39f8421054e 0x3882024c3f50092))) (q (q (w 0x2454558897507ae 0xeec4b640498092 0xac44340bd9322 0x406080888a823f) (w 0x349a092c52b17d1 0x5ec4484135886e 0x58c64d414b8556 0x361411d815282b3)) (q (w 0x7a0afc4fb025a 0x8bc44441618056 0xbb4033873082c7 0x18743c284ff0032) (w 0x25b407580131712 0x7c1be81631082 0x52c34888890b3a 0x3ac0af40678556))))))) (q (q (q (q (q (q (w 0x10c2c0414b8aea 0x1b0c65486b50032 0x13ec050814b0196 0x10e033801f04c2) (w 0x10e0218089003d 0x10e02180e9003d 0x1b2c033c49302b1 0x10c44485871276)) (q (w 0x10e00f80e902c2 0x52e021817f0021 0x1d346cc8057009d 0x52027c35d005e) (w 0xc3a00ac6cb00ce 0x13640a580110052 0x211a02bc01f0086 0x1364008830f0052))) (q (q (w 0xa600f814b0086 0x18d40ec8681009d 0xb8c084899112da 0x22a4002889f0052) (w 0xdf4008830f09fe 0x10c26c814b004e 0x1aa411d4029803e 0x3ac1f283cb02a6)) (q (w 0x211c17185750fca 0x9c1be802900ae 0x7c0a5830f09fe 0xa6021801109b2) (w 0x10e00f822f0141 0x16c1768dc10b3d 0x147c1618395174e 0x66424d89bb076a)))) (q (q (q (w 0x18742ce80a50f76 0x3e4084837d1662 0x16bc014804309b2 0x48402d4043845e) (w 0x6ec014404f8456 0xc1414d830680af 0x1dca02dc2e30d02 0x14472c82a70b06)) (q (w 0x66424d8ac709ea 0x167405287d11b56 0x13c02b88a71662 0xa400280631b46) (w 0x10c17184bd0b5e 0x10c077805a8053 0x14600f85af097a 0x1441b9854f1721))) (q (q (w 0x47c34080550196 0x16bc01480ef009e 0x7c02182e3097a 0xc141c483068053) (w 0xc1401782848087 0x292027c2e3060e 0xa400940519662 0x4940e74029803e)) (q (w 0x155c2aa873f0ec2 0x840278397033e 0x304409d868106fa 0x368c02b82e3000a) (w 0x2f202ac4bd00c6 0xb7c4c883b904f2 0x3c46e7842b0e42 0x304400285650916))))) (q (q (q (q (w 0x15e2aa855705c6 0x112404685850181 0x15c37484190936 0x15e1fa80050aae) (w 0x2b1c25581450dd1 0x304402b88bb0fa6 0x146d18055004e 0x18c17184bd0052)) (q (w 0x15421f82aa80ab 0x2d5c03b841c80ab 0x19f449183f3090a 0x35c2c28bff0cb6) (w 0xa4438586eb000e 0xbc1718c110e7a 0x841cb85751a86 0x1443e14007800a))) (q (q (w 0x42c02bc1990043 0x22444584bd000e 0x1e00f802900aa 0x16e1b989291721) (w 0x196c0f38ac70041 0xa4438580d70b0a 0x304444584bd097e 0xb8c1838991005e)) (q (w 0x224003889100b6 0x1e02a801f0052 0x264413c80570771 0x1e02a800706f6) (w 0x154003843f1109 0xa405a8846800f 0x1407888d28043 0x10c1728db0805f)))) (q (q (q (w 0x2ffc152802f169e 0x16140328c7f1562 0x3ca017c37d097a 0x40268d4100e2) (w 0x41409a400181a2 0x43c00081110086 0x141fa8103023a 0x368c1be84bd005e)) (q (w 0x6003802100c6 0x13fc186854309b5 0x8400082ab07ea 0x7840fa4001800e) (w 0x8ec06d40219562 0x24440bb82f70392 0x8445383490256 0x401380f900c6))) (q (q (w 0x2102000c0070052 0xc0008007016a 0x7c015801f0052 0x22bc4d188a68003) (w 0x2dd45e940038002 0xe5c58680090f6a 0x37ac60883f51aa2 0x4040018027064a)) (q (w 0xb8c0b088911626 0x28444fb40038002 0x397c192822d08fa 0x58407c80011276) (w 0x4cc03d8138800f 0x125c055868d0482 0xdcc3e8808b0032 0x229c0db8c59084a)))))) (q (q (q (q (q (w 0x18740848b31000e 0x58425e80f90006 0xaaa001c0370002 0x24943d44007827e) (w 0xdac14880cf1a26 0x26443e18887035e 0xdf42ba824918b2 0x259425e81610212)) (q (w 0x107a004c0010146 0x85c68284470896 0x155c4fb8125015e 0xe5c02783890e7e) (w 0xdf42ba8d090732 0x2c4c05180050ab2 0x12f4004800105c6 0x433589650426))) (q (q (w 0x28b2004c01f0006 0x8b449d89fb0796 0x58400085cd0b12 0xfd402c80488043) (w 0x6bc0d88021108e 0x5844208001000a 0x6d2010c00306fa 0x2f4c0188c251b72)) (q (w 0xb9c29585230f9a 0xc14213830b0cb2 0x12f44228021105a 0xc1be82490f76) (w 0x40b08841000a 0xa618b80008043 0x24420837d0042 0xc0b08965097a)))) (q (q (q (w 0x5843358213000e 0x7c009801f0002 0x21d444880330007 0x12f4009400782c2) (w 0x2003c01f000e 0x26003837d0492 0x1040698b610199 0x4ac1d38a2d1662)) (q (w 0xc0b080090f86 0x9440f08c888013 0x391c1eb82e105ce 0x221c0db883d12ea) (w 0x4002812b0012 0xdf40b0888b0006 0xaac00f8013000e 0x137c000400982c2))) (q (q (w 0x299c02e8c888043 0x1aa44fa86670f52 0x8444383e509a2 0x424186854309fe) (w 0x5840018009000e 0x18f2003c01f0026 0x1f446d5819900ea 0x46d1800d000a)) (q (w 0x2402004c01f000e 0x153424e860107be 0xc7c00482590082 0xaac00380630006) (w 0x6dc212400982c2 0x96402040218002 0x1f4401483730116 0xc7c00488a70042))))) (q (q (q (q (w 0x1c031800d0006 0x9a004c01f0212 0x106c45383f506b2 0x109403a81af036e) (w 0x5843e888731b82 0x1c03181090002 0x11418683cd0a86 0x2600180090a86)) (q (w 0x180401f845710b9 0x2d840128d89148a 0x86084800101a6 0x2cc23e8e5f041d) (w 0x37240cb823d0162 0x2cc409580010042 0x3401487c7074e 0xaac004837d0492))) (q (q (w 0x1c031800302c2 0xa000c01f0002 0x4c21f8001003a 0x2c9c2764001803e) (w 0xe2001c4af068a 0xf0a003c0010786 0x40a040098002 0x4143813e803b)) (q (w 0x86000840c803f 0x178c5b080d310c9 0x21fc45981431662 0x4143882f039a) (w 0x55c688809c804b 0x25a40108d13004f 0x1f0c59880ed002e 0xa6000882f0056)))) (q (q (q (w 0x10941bf802d0541 0x17b41248931059a 0x1c077858d0052 0x10fc07440298002) (w 0x1e401340298052 0x5c1e58021018a 0x4598882f01da 0x1d1426e811c804f)) (q (w 0xe6430d879b0f4a 0x2a6c2ab8555167e 0x7ac70a83f509d2 0x1f22016c31f011e) (w 0x23c454804b004e 0xf3405b402f863e 0x492018c0751262 0x17d434e869b09ba))) (q (q (w 0x19ec09382990c8e 0x119423a8b290416 0x374c034822d0c3a 0x684047893b1cbe) (w 0x1f2a019c0010b9a 0xbc0188033004e 0xa426c831f005a 0x42018c025000e)) (q (w 0x940148031087e 0xd5c6eb832e8053 0x2046c780028063 0x9c3e740038002) (w 0x75c4fd403f8386 0x1de40cb40418002 0x24ec2e6847d0082 0x22b42c48e5f045a))))))))) (q (q (q (q (q (q (q (w 0xc26c831f007e 0x232001c0250052 0x9624d8ac713ca 0x282014c0010921) (w 0xa6001802919be 0x211c3dd83f50299 0xaac4248033004e 0x1c014801d09b2)) (q (w 0x81c42340078006 0x233420d800f07ea 0x20bc0a9813700da 0x4a40008663079a) (w 0x145409e8667021a 0xc342a186a907ca 0x13fc4178cd70032 0xc00380010a66))) (q (q (w 0x3fc09740078052 0x1d2c14481d30716 0x1c00082ef046a 0x2134417872e800f) (w 0xe00080070006 0xa003c38f0189 0x414340038a92 0x31404184d28053)) (q (w 0x2e45c6819c8067 0x4b41c781830126 0x4c08388eb0266 0x2b201fc0010006) (w 0x53c6888019092e 0x3f40b6813301be 0x425b85b702d6 0xc445938131018a)))) (q (q (q (w 0xfc0e981d70506 0xe4294849b0f9e 0xc00983c31102 0xc00940418002) (w 0x75c27180068087 0x126c3e78107007e 0x400188810a52 0x402080430072)) (q (w 0x4c44740078012 0x1e00180070013 0x43407b81210815 0x3143bc82f302ca) (w 0x3b40c18e77002e 0x8c200bc001020e 0xfe00188810812 0x141401f80170f9d))) (q (q (w 0x1c26c80030abe 0x2a40c840078086 0x3743f0816501c2 0x1a00bc001020e) (w 0x5a003c0010b7e 0x122200bc55d0232 0x4c440403f8462 0x11600081128083)) (q (w 0x832024c0010309 0x4133404b8002 0x13e000882e809b 0x3d202ac001022d) (w 0x417740578002 0x16e00082f080b3 0xcda02ec00101c1 0x41a340658002))))) (q (q (q (q (w 0x1a6000838e80cf 0x39a038c0010781 0x441c40778002 0x1ee00085a080f3) (w 0x1b9a044c00101d9 0x43a7408b8002 0x24e00087be811b 0x3ea04ec00101ed)) (q (w 0x43d940a38002 0x2a6000884a814b 0xe2055c00101c5 0x443f40398002) (w 0x2de00088b2815b 0x3a05ec0010b45 0x41a7400f8002 0x32e00081068183))) (q (q (w 0x742066c0010961 0x40e540cf8002 0x35e000813081a3 0xc4a06dc0010229) (w 0x423140dd8002 0x38e000814281c3 0x5ba073c00103bd 0x40b840eb8002)) (q (w 0x36600080d881db 0x60a079c0010515 0x2fc44d40018002 0x1c155801101d2) (w 0x289c0ed87ce817f 0x7ac00180230026 0x1b2c06a8e788047 0xc009808107ea)))) (q (q (q (w 0x7600e80bf0046 0x2f14011c0e91135 0x7400388950022 0x22b42e68014817f) (w 0x10c05f8cd9003a 0x4c66c884c802b 0x1c00180151086 0x1e02d80de8007)) (q (w 0x5612d803f0579 0xa008c0110045 0x4c00a400380ca 0x13c25784ce802b) (w 0x54200ec00309ee 0x1a406580d10632 0x10e014812d014a 0x15602a80d10091))) (q (q (w 0x1da02dc0290039 0x167412a80e7000e 0x1cc1eb8034800f 0x1bdc13786ed00ae) (w 0x46c00287390e7a 0x15e03381dc806b 0x229a033cac70f75 0x1de00188a507d6)) (q (w 0xa4096808b04a5 0x32c0aa408b89f6 0x13fc027807e814b 0x12c14781dc80ff) (w 0xc027818701e6 0x1ce039826e817f 0x2fe0388667017d 0x12600180570091)))))) (q (q (q (q (q (w 0x12a02bc09102b5 0x66401240918076 0x224c1fa80510f8e 0x4c25e88a1087e) (w 0x229408f802b00ee 0x2f2012c08f0006 0x5203bc0390052 0xe403b80410086)) (q (w 0x2b1c6058bee8087 0x31a03bc1990936 0x1f0c04281510cda 0x13c02d80e300ee) (w 0x23c0468bff0082 0x3bc01480430b0a 0x1fc0094077804a 0x1de014807701d2))) (q (q (w 0x10c02d808d0081 0x1dc4478029004a 0x16c045802280b7 0x2aa011c077111e) (w 0xe6c491405b8132 0x32b203bc523024a 0x123403b856b18fa 0x16143108b511816)) (q (w 0x3c4646407f8332 0x1fc37484850eea 0xfd42f4858517fe 0x1fc00f801080ff) (w 0x340208043011e 0x19a03fc0250046 0x2ffc04780f100a2 0x10c2c2813f0022)))) (q (q (q (w 0x94011800d0082 0x102006c07f0052 0xa400f80a515e2 0x32c0108052804b) (w 0xea413280928087 0x10c3bc805501c6 0x157c02b85050052 0x32c011802909b2)) (q (w 0x15cc17f400d801a 0x1f407180c50e1a 0x351408c80a90106 0x4400f80250082) (w 0x360148023001a 0x7e02788e10d7d 0xcb2006c0650019 0x2b4170818f0016))) (q (q (w 0x20c06880550066 0x4a409183a90232 0xa407180430796 0x51c021400b809e) (w 0x1c041807d0186 0x4c003c04f0052 0x4c00580238006 0x18845d280768017)) (q (w 0x2c0118846804b 0x5ac06f400b801a 0x31406d81b3096e 0x38402680cd164e) (w 0x32c014888f01ae 0xbec21483d317be 0x22e401488a5003a 0x1bc008861d166a))))) (q (q (q (q (w 0xc00688ad111e 0x1c456401d8016 0x1e001800b001a 0x129426c80610029) (w 0x74006800705f6 0x22b2003c0030016 0x1c44d800d02fe 0x2d400940078016)) (q (w 0x804456400b800e 0x1c02c83490016 0x34a003c17d001a 0x2e40484d70bc6) (w 0x1a006c089013d 0x32b425d4015862a 0x188400d89e5002a 0x9200ac00709ea))) (q (q (w 0x2b1c0cc848d08da 0x9c3e1814d0936 0x28444580370072 0x6e003802b000a) (w 0x24c428f8b7b119d 0x1d424d848f059a 0x147c5a6401d800e 0x2e9c00f867b0062)) (q (w 0x4641e580ed16f2 0x2ecc02f868e803f 0x242011c0030186 0xf4333800b00ba) (w 0x7c0a980231382 0xe5c1b0400b809e 0x17e40ae80350cfe 0x1744e781810532)))) (q (q (q (w 0x1c41e6845d06e6 0x13c031803909aa 0x6400180070882 0x2c40cb401f81a6) (w 0x17e439980ae8047 0x1744e78db90532 0x11042f883cd06e6 0x6400f84d500e2)) (q (w 0xe44b8802301a6 0x74598800500c6 0x13c1e58021018a 0x7845f540258006) (w 0xb8433280190652 0x48402e804b0c26 0x31401283950752 0x2cc402783cb0042))) (q (q (w 0x961f0805a8033 0x3640cb89a10139 0x3ac5bc8ba70292 0x133400740298136) (w 0xea40908097142e 0xac00c80250052 0x4400a800b009e 0x18c01c80050cd6)) (q (w 0xcbc03987648033 0x120c0f087d90442 0x17dc240806b072a 0x119420280b10046) (w 0x3c28f80d315ce 0x84132828f018a 0x6bc02783cb03ba 0x1afa007c003000e))))))) (q (q (q (q (w 0x484023804f125e 0x5240674021808a 0x178c528819702f2 0x48401080d30166) (w 0x640078045013a 0x4400a800b009e 0x18c01c80050cd6 0x178c00f80ae801f)) (q (w 0x2b405b80a305c2 0x2cc4027800500f6 0x78402f87888033 0xec11080870092) (w 0xa5c7288019035e 0x3c036814f057e 0x1f1c3e580150016 0xe4017861d003a))) (q (q (w 0x14031866b0022 0x9c0018007009e 0x6c0318039005a 0x16003866b0022) (w 0x394411183771b21 0x1d416682490bda 0x212442280270f76 0x6c0318039000a)) (q (w 0xc003866b0022 0x2e28080dc800b 0xdbc0038003017d 0x1f3c008849b0a3e) (w 0x1400380270016 0x38c46ca400580ca 0xbec43c804101ba 0x39400180070026)))) (q (q (q (w 0x102002c0050082 0x16002843f012a 0x24c4003400b897a 0x405c800c801f) (w 0x600580cb0026 0x1a4000800f0f9d 0x1400988a507a6 0x4c44780030016)) (q (w 0x2c009889b0016 0x226c45283d30346 0xc00580050026 0x2ea006c0a70003) (w 0x2425288a5120e 0x4009884d001a 0xc0058005000e 0x1b1c03c400180ca))) (q (q (w 0x5c3e340098002 0x19ac04081c30182 0xc00380010012 0x204155852915a2) (w 0x4004803f0cd6 0x3244df4007800a 0x1c44a889f1512 0x2401f8691178a)) (q (w 0xc00580050002 0xc6868844800f 0x204155852915a2 0x4004803f0cd6) (w 0x2001c005000e 0x3012a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h58 h59 h64 h76 h78 h79 h100 h111 h120 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4008,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,Z1808,(R u120 Z2791 120)⟩,⟨⟨Z179,Z4121,Z179,Z179⟩,(R u21 Z1083 21),(R Z2009 u111 111),(R u57 Z3124 57)⟩,⟨(R u78 Z492 78),Z1296,(R u76 Z2265 76),Z3424⟩,⟨(R (R u78 Z719 78) u80 80),Z1518,(R Z2487 u80 80),Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1873 37),(R u120 Z2839 120)⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,(R u21 Z1140 21),(R Z2059 u100 100),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R Z534 u12 12) u15 15),Z1352,Z2330,Z3491⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 (R u79 Z1595 79) 127),Z2583,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1029,Z1905,(R u120 Z2903 120)⟩,⟨Z386,Z1180,Z2135,(R u127 Z3291 127)⟩,⟨Z558,(R Z1393 u123 123),Z2367,Z3546⟩,⟨Z906,(R u37 (R u1 Z1677 1) 37),Z2639,Z3907⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1057 21),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨(R u65 Z437 65),Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1470 u157 157),Z2437,Z3661⟩,⟨Z936,Z1756,(R Z2697 u100 100),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4017,(R u1 Z10 1),(R u1 Z10 1)⟩,Z982,(R Z1812 u100 100),(R u120 Z2795 120)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4126,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u85 Z1105 85),Z2020,(R u121 Z3138 121)⟩,⟨(R u78 (R u76 Z498 76) 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3430⟩,⟨(R u79 Z761 79),(R u78 Z1536 78),(R u121 Z2516 121),Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1017,(R u37 Z1882 37),(R u127 Z2849 127)⟩,⟨⟨(R u79 Z334 79),Z4148,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1144 21),(R u57 Z2074 57),Z3204⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2341,Z3498⟩,⟨(R u85 (R u65 Z868 65) 85),(R u127 (R u79 Z1599 79) 127),(R Z2591 u122 122),Z3866⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,Z1034,(R u37 Z1910 37),(R u120 Z2909 120)⟩,⟨(R Z403 u80 80),(R u32 Z1193 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 Z3296 127)⟩,⟨(R u76 Z601 76),(R u76 Z1428 76),(R u78 Z2371 78),Z3602⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123),Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z455,(R u57 Z1248 57),Z2211,Z3352⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1487 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨Z944,(R Z1760 u100 100),(R u37 (R u21 Z2719 21) 37),Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z988,(R u36 Z1819 36),Z2799⟩,⟨⟨Z286,Z4131,Z286,Z286⟩,(R u85 Z1109 85),(R Z2035 u56 56),Z3158⟩,⟨(R u78 Z502 78),Z1325,(R u37 Z2290 37),Z3449⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u78 Z1546 78),Z2548,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4043,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,(R u101 Z1891 101),(R u120 Z2886 120)⟩,⟨⟨(R u79 Z344 79),Z4156,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1158 85),(R u121 Z2096 121),(R Z3209 u122 122)⟩,⟨(R u76 Z547 76),Z1372,(R Z2354 u14 14),Z3505⟩,⟨Z894,(R u32 Z1620 32),Z2610,Z3872⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4081,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨(R u1 Z408 1),Z1214,(R Z2166 u122 122),(R u120 Z3307 120)⟩,⟨(R (R u76 Z612 76) u80 80),(R u76 Z1440 76),(R u78 Z2375 78),Z3611⟩,⟨Z926,(R u36 Z1724 36),Z2677,Z3916⟩⟩,⟨⟨⟨Z153,Z4099,Z153,Z153⟩,(R u85 Z1069 85),(R u37 Z1972 37),(R (R Z3099 u122 122) u123 123)⟩,⟨(R (R Z480 u12 12) u14 14),(R u121 Z1268 121),(R (R Z2221 u111 111) u123 123),Z3384⟩,⟨(R u78 Z703 78),Z1496,Z2472,Z3694⟩,⟨Z956,(R u36 Z1770 36),(R u101 (R u85 Z2745 85) 101),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z2828 u56 56) u63 63)⟩,⟨⟨(R u78 Z291 78),Z4136,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1129,(R u120 Z2051 120),Z3178⟩,⟨Z512,(R Z1338 u122 122),(R u101 Z2311 101),Z3473⟩,⟨(R u32 Z797 32),(R u32 Z1558 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1025,(R u101 Z1896 101),(R u120 Z2891 120)⟩,⟨⟨Z371,Z4165,Z371,Z371⟩,(R u85 Z1168 85),(R u121 Z2109 121),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z554,(R Z1389 u123 123),Z2361,Z3521⟩,⟨Z899,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4085,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨(R u1 Z417 1),(R u120 Z1221 120),Z2170,Z3320⟩,⟨(R (R u76 Z616 76) u80 80),(R u21 Z1456 21),(R (R Z2406 u15 15) u63 63),Z3639⟩,⟨Z930,Z1729,(R u120 Z2684 120),Z3984⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4116,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1077 21),(R u101 Z1988 101),(R Z3104 u122 122)⟩,⟨(R u78 (R u76 Z486 76) 78),(R u121 Z1280 121),Z2255,Z3417⟩,⟨(R u78 Z707 78),Z1507,(R (R Z2483 u80 80) u111 111),Z3746⟩,⟨Z967,(R u36 Z1775 36),Z2771,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4012,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,Z1809,(R u120 Z2792 120)⟩,⟨⟨(R u76 Z181 76),Z4122,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1085 21),Z2011,(R Z3129 u63 63)⟩,⟨Z495,Z1305,(R u76 Z2268 76),Z3425⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1525 u14 14),Z2488,Z3755⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1875 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4143,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u21 Z1141 21),Z2064,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1353,Z2332,Z3493⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1596 79),Z2586,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1031,(R u37 Z1906 37),(R u120 Z2906 120)⟩,⟨Z395,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u127 (R u120 Z3292 120) 127)⟩,⟨(R u76 Z595 76),Z1422,(R u78 Z2368 78),Z3557⟩,⟨Z908,(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R u121 Z2942 121)⟩,⟨(R u65 Z441 65),(R u57 Z1239 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3326⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1475 85),Z2439,Z3663⟩,⟨Z941,Z1757,Z2700,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4018,(R u1 Z11 1),(R u1 Z11 1)⟩,Z983,(R Z1813 u100 100),Z2796⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4127,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1106 85),(R u36 Z2022 36),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u76 Z499 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3441⟩,⟨(R u79 Z762 79),(R u78 Z1543 78),Z2537,Z3769⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R u37 (R Z1888 u5 5) 37),(R u127 Z2850 127)⟩,⟨⟨(R u79 Z335 79),Z4149,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1154 u151 151),(R u57 Z2076 57),(R Z3205 u122 122)⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2343,Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),(R u32 Z1608 32),(R Z2592 u122 122),Z3868⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,Z1035,(R u37 Z1911 37),(R u120 Z2910 120)⟩,⟨(R Z404 u80 80),(R u32 Z1196 32),Z2144,(R u127 (R u120 Z3298 120) 127)⟩,⟨(R u76 Z606 76),(R u76 Z1430 76),Z2372,Z3604⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3912⟩⟩,⟨⟨⟨Z139,Z4094,Z139,Z139⟩,(R u85 Z1065 85),(R u37 Z1961 37),Z3052⟩,⟨Z459,(R u57 Z1251 57),(R (R Z2217 u111 111) u123 123),Z3357⟩,⟨(R u78 Z650 78),(R u85 Z1488 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨Z945,(R Z1761 u100 100),(R u37 (R u21 Z2720 21) 37),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,(R u36 Z1822 36),Z2804⟩,⟨⟨(R u78 Z287 78),Z4133,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1110 85),(R u120 Z2045 120),Z3166⟩,⟨(R u78 Z503 78),Z1328,(R Z2299 u173 173),Z3469⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R Z1548 u96 96),Z2551,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,(R u101 Z1892 101),(R u120 Z2887 120)⟩,⟨⟨(R u79 Z346 79),Z4157,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1159 85),(R u121 Z2100 121),(R Z3210 u122 122)⟩,⟨(R u76 Z548 76),Z1375,Z2356,Z3506⟩,⟨Z896,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4082,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨(R u1 Z411 1),(R u120 Z1215 120),(R Z2167 u122 122),Z3317⟩,⟨(R (R u76 Z613 76) u80 80),(R Z1442 u96 96),Z2376,Z3613⟩,⟨Z927,(R u36 Z1726 36),(R u120 Z2678 120),Z3981⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4100,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1073 85),(R Z1983 u167 167),(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R Z481 u12 12) u14 14),(R u121 Z1271 121),(R (R Z2222 u111 111) u123 123),Z3412⟩,⟨(R u78 Z704 78),Z1500,Z2473,Z3742⟩,⟨Z957,(R u36 Z1771 36),(R u101 (R u85 Z2746 85) 101),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z292,Z4138,Z292,Z292⟩,(R u21 Z1130 21),Z2052,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z528,(R Z1339 u122 122),(R u101 Z2320 101),Z3475⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R Z1579 u15 15) u63 63),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4051,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1026,(R u101 Z1898 101),(R u120 Z2892 120)⟩,⟨Z372,(R u85 Z1169 85),Z2112,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨(R u79 Z555 79),(R Z1390 u123 123),(R u78 Z2362 78),Z3522⟩,⟨Z901,Z1659,(R (R Z2620 u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4086,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1045 21),(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z420 1),(R u120 Z1224 120),Z2181,Z3321⟩,⟨(R (R u76 Z617 76) u80 80),(R u21 Z1458 21),(R (R Z2407 u15 15) u63 63),Z3641⟩,⟨Z931,Z1732,(R u120 Z2686 120),Z3985⟩⟩,⟨⟨⟨Z173,Z4117,Z173,Z173⟩,(R u21 Z1078 21),(R u101 Z1996 101),Z3105⟩,⟨(R u76 Z488 76),Z1288,(R u76 Z2256 76),Z3418⟩,⟨(R u78 Z716 78),(R u32 Z1511 32),(R (R Z2484 u80 80) u111 111),Z3749⟩,⟨Z968,Z1782,(R Z2776 u56 56),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4013,(R u1 Z7 1),(R u1 Z7 1)⟩,Z980,Z1810,(R u120 Z2793 120)⟩,⟨⟨(R u76 Z184 76),Z4124,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1103 85),(R u36 Z2016 36),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u78 (R u76 Z496 76) 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2270 u100 100),Z3427⟩,⟨(R (R u78 Z721 78) u80 80),(R u78 Z1532 78),(R u57 Z2490 57),Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4036,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1878 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u79 Z331 79),Z4145,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1142 21),(R u57 Z2067 57),Z3198⟩,⟨(R u76 Z541 76),Z1355,Z2335,Z3495⟩,⟨(R u21 (R u1 Z849 1) 21),(R u127 Z1597 127),(R Z2588 u122 122),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1032,(R u37 Z1907 37),(R u120 Z2907 120)⟩,⟨(R Z400 u80 80),(R u32 Z1187 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u127 Z3293 127)⟩,⟨(R u76 Z599 76),(R u76 Z1423 76),Z2369,Z3559⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),Z1958,(R u121 Z2943 121)⟩,⟨(R u65 Z447 65),(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1481 85),Z2444,Z3665⟩,⟨Z942,Z1758,(R u37 (R u21 Z2710 21) 37),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4020,(R u1 Z15 1),(R u1 Z15 1)⟩,Z984,(R Z1814 u100 100),Z2797⟩,⟨⟨(R u78 Z284 78),Z4128,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1107 85),Z2026,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u76 Z500 76),Z1316,(R u37 Z2284 37),Z3443⟩,⟨(R u79 Z764 79),Z1544,Z2541,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1019,(R u101 Z1889 101),Z2851⟩,⟨⟨Z336,Z4151,Z336,Z336⟩,(R u85 Z1156 85),(R u57 Z2080 57),(R Z3206 u122 122)⟩,⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2346,Z3501⟩,⟨(R u85 (R u65 Z875 65) 85),(R u32 Z1609 32),(R Z2593 u122 122),Z3870⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4062,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1036,(R u37 Z1913 37),(R u120 Z2911 120)⟩,⟨(R Z405 u80 80),(R u32 Z1199 32),Z2154,(R u120 Z3301 120)⟩,⟨(R u76 Z607 76),(R u76 Z1434 76),(R u78 Z2373 78),Z3608⟩,⟨Z924,Z1712,(R u120 Z2674 120),Z3913⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,(R u85 Z1066 85),(R u37 Z1969 37),Z3096⟩,⟨Z469,Z1256,(R (R Z2219 u111 111) u123 123),Z3378⟩,⟨(R u78 Z651 78),(R u85 Z1490 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z946,(R Z1762 u100 100),(R u101 (R u85 Z2736 85) 101),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,(R u36 Z1825 36),Z2806⟩,⟨⟨(R u78 Z288 78),Z4134,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1111 85),Z2046,Z3167⟩,⟨(R u78 Z504 78),(R Z1336 u122 122),(R u101 Z2307 101),Z3470⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z1553,Z2560,Z3813⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4045,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1023,(R u101 Z1894 101),(R u120 Z2888 120)⟩,⟨⟨(R Z349 u69 69),Z4158,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R u127 Z3252 127)⟩,⟨(R u79 Z550 79),Z1381,Z2358,Z3517⟩,⟨Z897,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4083,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1040,(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨(R u1 Z414 1),(R u120 Z1218 120),(R Z2168 u122 122),Z3318⟩,⟨(R (R u76 Z614 76) u80 80),(R u21 Z1449 21),Z2383,Z3632⟩,⟨Z928,(R u36 Z1727 36),(R u120 Z2680 120),Z3982⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4114,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R (R Z3101 u122 122) u123 123)⟩,⟨(R (R Z482 u12 12) u14 14),(R u121 Z1274 121),Z2252,Z3413⟩,⟨(R u78 Z705 78),(R u32 Z1501 32),Z2475,Z3743⟩,⟨Z959,(R u36 Z1773 36),Z2753,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1010 u28 28) u148 148),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u78 Z293 78),Z4139,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1131 21),(R u120 Z2053 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z532,(R Z1340 u122 122),(R Z2325 u111 111),Z3488⟩,⟨Z830,(R u79 Z1591 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,(R u101 Z1901 101),(R u120 Z2893 120)⟩,⟨(R Z377 u136 136),(R u85 Z1170 85),Z2117,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨(R u79 Z556 79),(R Z1391 u123 123),(R u78 Z2365 78),Z3524⟩,⟨Z903,(R u37 (R u1 Z1666 1) 37),Z2626,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4087,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨(R Z429 u137 137),(R u120 Z1227 120),Z2183,Z3322⟩,⟨Z618,(R u21 Z1461 21),(R (R Z2408 u15 15) u63 63),Z3644⟩,⟨Z932,Z1737,Z2688,Z3986⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4118,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1080 21),(R u101 Z1997 101),(R u57 Z3111 57)⟩,⟨(R u76 Z489 76),Z1293,(R u76 Z2259 76),Z3420⟩,⟨(R u78 Z717 78),(R u32 Z1513 32),(R (R Z2485 u80 80) u111 111),Z3752⟩,⟨Z969,Z1785,(R Z2777 u56 56),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4014,(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,Z1811,(R u120 Z2794 120)⟩,⟨⟨(R Z190 u100 100),Z4125,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1104 85),(R u36 Z2018 36),(R u121 Z3137 121)⟩,⟨(R u78 (R u76 Z497 76) 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,Z3428⟩,⟨(R (R u78 Z723 78) u80 80),Z1533,Z2511,Z3757⟩⟩,⟨⟨⟨Z35,Z4037,Z35,Z35⟩,Z1016,(R u37 Z1879 37),(R u120 Z2842 120)⟩,⟨⟨Z333,Z4146,Z333,Z333⟩,(R u21 Z1143 21),(R u57 Z2070 57),Z3199⟩,⟨(R u76 Z542 76),Z1358,Z2340,Z3496⟩,⟨(R u85 (R u65 Z862 65) 85),(R u127 (R u79 Z1598 79) 127),(R Z2589 u122 122),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1033,(R u37 Z1908 37),(R u120 Z2908 120)⟩,⟨(R Z401 u80 80),(R u32 Z1190 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 (R u120 Z3295 120) 127)⟩,⟨(R u76 Z600 76),Z1424,(R u78 Z2370 78),Z3560⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123),Z3910⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨(R u65 Z450 65),(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1482 85),Z2450,Z3666⟩,⟨Z943,(R Z1759 u100 100),(R u37 (R u21 Z2716 21) 37),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4021,(R u1 Z16 1),(R u1 Z16 1)⟩,Z985,(R Z1815 u100 100),Z2798⟩,⟨⟨Z285,Z4130,Z285,Z285⟩,(R u85 Z1108 85),(R u36 Z2029 36),(R u121 Z3150 121)⟩,⟨(R u76 Z501 76),Z1322,(R u37 Z2287 37),Z3447⟩,⟨(R (R u79 Z771 79) u80 80),(R u78 Z1545 78),Z2547,Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R u101 Z1890 101),(R u127 Z2852 127)⟩,⟨⟨(R u79 Z343 79),Z4152,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1157 85),(R u121 Z2093 121),(R Z3207 u122 122)⟩,⟨(R u76 Z546 76),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3503⟩,⟨Z883,(R u32 Z1614 32),Z2594,Z3871⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4063,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1037,(R u37 Z1915 37),(R u57 Z2923 57)⟩,⟨Z406,(R Z1205 u56 56),(R Z2164 u122 122),(R u120 Z3304 120)⟩,⟨(R u76 Z611 76),(R u76 Z1436 76),(R u78 Z2374 78),Z3610⟩,⟨Z925,(R u36 Z1723 36),Z2675,Z3915⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4098,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1068 85),(R u37 Z1970 37),Z3098⟩,⟨Z479,(R u121 Z1265 121),(R Z2220 u123 123),Z3380⟩,⟨(R u78 Z702 78),(R u85 Z1493 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨Z954,Z1765,(R u101 (R u85 Z2742 85) 101),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,(R u36 Z1831 36),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨(R u78 Z290 78),Z4135,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1112 85),(R u120 Z2047 120),Z3168⟩,⟨Z505,(R Z1337 u122 122),(R u101 Z2310 101),Z3471⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u32 Z1554 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4047,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1024,(R u101 Z1895 101),(R u120 Z2890 120)⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨(R u79 Z551 79),Z1384,(R u78 Z2359 78),Z3519⟩,⟨Z898,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4084,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1041,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨(R u1 Z415 1),Z1220,(R Z2169 u122 122),Z3319⟩,⟨(R u76 Z615 76),(R u21 Z1452 21),Z2387,Z3635⟩,⟨Z929,(R u36 Z1728 36),Z2682,Z3983⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4115,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1076,(R u101 Z1987 101),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z483 u12 12),(R u121 Z1277 121),(R u76 Z2253 76),Z3415⟩,⟨(R u78 Z706 78),(R u32 Z1504 32),(R Z2482 u111 111),Z3745⟩,⟨Z962,(R u36 Z1774 36),Z2770,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u120 Z2838 120)⟩,⟨⟨(R Z296 u69 69),Z4141,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u120 Z2057 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z533 u12 12) u15 15),Z1341,Z2329,Z3489⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 Z1592 127),Z2580,Z3822⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1028,(R u101 (R Z1904 u69 69) 101),(R u120 Z2902 120)⟩,⟨Z383,(R u85 Z1171 85),Z2124,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨(R u79 Z557 79),(R Z1392 u123 123),Z2366,Z3525⟩,⟨Z904,(R u37 (R u1 Z1672 1) 37),Z2630,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨(R u65 Z434 65),(R Z1229 u96 96),Z2188,Z3323⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u21 Z1462 21),Z2435,Z3645⟩,⟨Z934,Z1755,(R u120 Z2691 120),Z3989⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4119,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R u57 Z3112 57)⟩,⟨(R u78 Z491 78),Z1294,(R u76 Z2262 76),Z3422⟩,⟨(R (R u78 Z718 78) u80 80),(R u32 Z1515 32),(R (R Z2486 u80 80) u111 111),Z3753⟩,⟨Z970,Z1791,(R u120 Z2790 120),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
