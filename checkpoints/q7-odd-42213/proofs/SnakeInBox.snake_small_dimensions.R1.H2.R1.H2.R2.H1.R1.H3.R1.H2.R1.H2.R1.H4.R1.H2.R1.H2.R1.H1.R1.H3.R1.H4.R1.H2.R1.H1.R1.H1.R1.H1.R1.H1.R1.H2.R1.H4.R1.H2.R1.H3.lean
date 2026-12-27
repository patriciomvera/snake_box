import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (lf 57349) (lf 1369121227842879528) (lf 14698586323) (lf 3490073)) (node (lf 94567664820356) (lf 106115288703145) (lf 8389369933) (lf 3473751)) (node (lf 499739) (lf 42336097181701) (lf 132506789159081) (lf 1597603)) (node (lf 1333091880732508196) (lf 1695939) (lf 2023635) (lf 1333091880732508196))) (node (node (lf 4630814725) (lf 3959873587) (lf 121510330785941) (lf 3178801)) (node (lf 10403094675) (lf 16845856923) (lf 1827037) (lf 3539301)) (node (lf 1859747) (lf 125908377182341) (lf 62129722662957) (lf 1572931)) (node (lf 10994736881380318609442) (lf 14832738501) (lf 1024123) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 101716973625493) (lf 135804653068439) (lf 3277119)) (node (lf 5704687637) (lf 1564735) (lf 128108474179749) (lf 3424627)) (node (lf 125905424130181) (lf 113812943986823) (lf 62129856897071) (lf 2031811)) (node (lf 12685025453) (lf 100949364644900102929432590) (lf 139105067180221) (lf 12685025453))) (node (node (lf 40134925950981) (lf 101717107957911) (lf 16711885001) (lf 3195211)) (node (lf 100615985488019) (lf 12953575601) (lf 9076843046387410583718) (lf 3441023)) (node (lf 88859811120685952352403462) (lf 1477224663142137864) (lf 1657386792661942320) (lf 138553766936676)) (node (lf 4228243471) (lf 14027448465) (lf 3227907) (lf 4228243471)))) (node (node (node (lf 1204357) (lf 132503030849681) (lf 14698569875) (lf 3227943)) (node (lf 96217938927759) (lf 864792845495992488) (lf 1135028616763703500) (lf 3440987)) (node (lf 761869) (lf 97926090784102505085681668) (lf 9150666052578913616040) (lf 2031651)) (node (lf 101716168335525) (lf 1679437) (lf 1859763) (lf 101716168335525))) (node (node (lf 11074084997) (lf 12148170899) (lf 972894631594852500) (lf 3424565)) (node (lf 14161207443) (lf 8389107771) (lf 122060556402896) (lf 3457383)) (node (lf 29139809902597) (lf 1630279) (lf 68726792429645) (lf 14362869846)) (node (lf 1925295) (lf 14832738445) (lf 1007675) (lf 1925295))) (node (node (lf 13355786375) (lf 828761849185206420) (lf 9076770979996205891734) (lf 3227973)) (node (lf 98966046916740) (lf 106115691405495) (lf 1062975421309026468) (lf 3187075)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 132507192058063) (lf 138551887888456)) (node (lf 11611185293) (lf 14966972615) (lf 210014909087806) (lf 11611185293))) (node (node (lf 110512261111943) (lf 7010591510958326464662) (lf 6376087635) (lf 3342667)) (node (lf 118208171532423) (lf 869299194305118384) (lf 136904835916005) (lf 1573008)) (node (lf 100616656707719) (lf 119310502125705) (lf 16175194321) (lf 16107044971)) (node (lf 12819243183) (lf 114912724066449) (lf 3350935) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 106114751733905) (lf 46734814781461) (lf 3457321)) (node (lf 927837191354310790) (lf 4228341787) (lf 1576312102422495310) (lf 3228003)) (node (lf 999903581552459918) (lf 125907840344261) (lf 1007723) (lf 12886376500)) (node (lf 101716168319113) (lf 6241755205) (lf 16712130775) (lf 101716168319113))) (node (node (lf 13221601413) (lf 33538661834789) (lf 52232641470535) (lf 3359031)) (node (lf 172051) (lf 8389107757) (lf 15504023779) (lf 3375473)) (node (lf 55528894275589) (lf 47833655336967) (lf 132507057823917) (lf 1925312)) (node (lf 3288703013) (lf 5436465223) (lf 1135045110511911098) (lf 3288703013))) (node (node (lf 13355901063) (lf 34638307680295) (lf 119311441764553) (lf 3342663)) (node (lf 1237015) (lf 106115691307167) (lf 1612349146651181094) (lf 3416479)) (node (lf 30239724216359) (lf 8486430125394151096454) (lf 1080995317913600174) (lf 131955623329876)) (node (lf 15906218125) (lf 16040714383) (lf 2072769) (lf 15906218125))) (node (node (lf 110512261177481) (lf 9076653869361651826838) (lf 14698569883) (lf 3391829)) (node (lf 963857191810515078) (lf 811075) (lf 136904835915977) (lf 1573022)) (node (lf 127005338427527) (lf 7969930299079227113608) (lf 1007699) (lf 138554572243056)) (node (lf 11745419407) (lf 16174948497) (lf 3514795) (lf 11745419407)))) (node (node (node (lf 873787397950718084) (lf 1466419) (lf 1531270608053633044) (lf 3244331)) (node (lf 936845489248256136) (lf 16845873339) (lf 14967038111) (lf 3391845)) (node (lf 811043) (lf 125907571875973) (lf 2056427) (lf 126456051843126)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 16577650871) (lf 8560118009301034123428))) (node (node (lf 7231862348606289805445) (lf 1387141674136010772) (lf 1540278906820018198) (lf 3506487)) (node (lf 434197) (lf 139101174472885) (lf 1603340847750594596) (lf 3482023)) (node (lf 95119098552453) (lf 98530627489893313900199942) (lf 9298240007368015970476) (lf 14228676692)) (node (lf 4094009381) (lf 7449731143) (lf 1711436586065559612) (lf 4094009381))) (node (node (lf 4899020807) (lf 1396149973036711958) (lf 136903762043081) (lf 3457353)) (node (lf 5838659591) (lf 864796144299262110) (lf 131407143297191) (lf 3539325)) (node (lf 56627600613383) (lf 40136939708425) (lf 62129856716849) (lf 16644751446)) (node (lf 4228259887) (lf 62127843418185) (lf 138555110064320) (lf 4228259887))) (node (node (lf 95117487743109) (lf 136901614297269) (lf 68725718605909) (lf 3539285)) (node (lf 120407194820755) (lf 1859779) (lf 132506789388457) (lf 2031774)) (node (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 679987) (lf 8486322024707295297670)) (node (lf 8781505959783715618958) (lf 5704933395) (lf 3358995) (lf 8781505959783715618958))))) (node (node (node (node (lf 155655) (lf 106114751783081) (lf 14295916691) (lf 3522841)) (node (lf 112161729912964) (lf 136902151184565) (lf 14832853205) (lf 3490135)) (node (lf 172045) (lf 55531042054213) (lf 136904835670185) (lf 14228414548)) (node (lf 1333088032240467976) (lf 1794255) (lf 2023603) (lf 1333088032240467976))) (node (node (lf 78582687194285503361908741) (lf 3691405331) (lf 121510330671253) (lf 3211569)) (node (lf 12013707411) (lf 9224227824150620029082) (lf 1827033) (lf 3359079)) (node (lf 1351717) (lf 7822338331541218279556) (lf 68727060930637) (lf 1597632)) (node (lf 1433773) (lf 15906480325) (lf 8389615707) (lf 1433773))) (node (node (lf 9597689991) (lf 103915996881045) (lf 9076798002144061571270) (lf 3309887)) (node (lf 5704687637) (lf 4228341815) (lf 1062977070778040516) (lf 3506547)) (node (lf 99517413499013) (lf 127008023060679) (lf 7584211023) (lf 125357748158536)) (node (lf 11879686285) (lf 14027448519) (lf 1139548160517701820) (lf 11879686285))) (node (node (lf 4899282953) (lf 105015777091751) (lf 1117012018962530504) (lf 3244363)) (node (lf 118208171532435) (lf 106115557171377) (lf 9076870068535266164902) (lf 3473791)) (node (lf 100617059377319) (lf 119310502125765) (lf 1657386792527724592) (lf 131956831289446)) (node (lf 7449600047) (lf 132505178595473) (lf 3252619) (lf 7449600047)))) (node (node (node (lf 1335429) (lf 106114751766697) (lf 8043744303020015894674) (lf 3309863)) (node (lf 113810124972175) (lf 1116998273120780456) (lf 1826911) (lf 3211615)) (node (lf 761917) (lf 97926681079912863791333380) (lf 893035) (lf 2031779)) (node (lf 101716705222823) (lf 5436448837) (lf 1728691) (lf 101716705222823))) (node (node (lf 13221568645) (lf 12550856883) (lf 990909030104334484) (lf 3473717)) (node (lf 14161240211) (lf 4094074925) (lf 1859683) (lf 3506535)) (node (lf 55528894308389) (lf 47834058006599) (lf 68726792429613) (lf 15302393956)) (node (lf 1532067) (lf 15906480269) (lf 16980599003) (lf 1532067))) (node (node (lf 11208351879) (lf 846776247694688404) (lf 9076798002144061472918) (lf 3342661)) (node (lf 116558232961156) (lf 106115691405471) (lf 1062977070777794724) (lf 3219847)) (node (lf 8412490009117514285188) (lf 127007486173319) (lf 132507192058031) (lf 117661971955796)) (node (lf 15906218149) (lf 16040714439) (lf 210014908956734) (lf 15906218149))) (node (node (lf 92918464454789) (lf 9076653869361651925158) (lf 104576584825608357357961242) (lf 3490125)) (node (lf 118209782210711) (lf 565315) (lf 128108608659657) (lf 1597584)) (node (lf 127005875314855) (lf 128107132035269) (lf 16175194289) (lf 2031723)) (node (lf 11879702671) (lf 14027432081) (lf 3416479) (lf 11879702671)))) (node (node (node (lf 1597575) (lf 132504104607913) (lf 51132995510293) (lf 3522857)) (node (lf 936828446616682632) (lf 94905178124558541550665754) (lf 14967070935) (lf 3309923)) (node (lf 999903581552427150) (lf 112713432342661) (lf 1941739) (lf 16644472884)) (node (lf 128105521160357) (lf 7315497029) (lf 16712130743) (lf 128105521160357))) (node (node (lf 11074183301) (lf 1387141674136125476) (lf 52232641372183) (lf 3408183)) (node (lf 3556941843) (lf 106115557187765) (lf 8634112179769926238370) (lf 3408241)) (node (lf 88253503491431971867082756) (lf 56629748359175) (lf 139104127590605) (lf 16107700336)) (node (lf 4094042157) (lf 6376005711) (lf 2072701) (lf 4094042157))) (node (node (lf 13356032135) (lf 34638307680279) (lf 136903762043093) (lf 3375433)) (node (lf 3691175955) (lf 105015911309471) (lf 1612345298024710182) (lf 3441021)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 1974385) (lf 16644735060)) (node (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 2040049) (lf 8707709976289488437388))) (node (node (lf 756683911430455428) (lf 9076653868811560468630) (lf 16846119067) (lf 3424597)) (node (lf 963870385950048390) (lf 1614019) (lf 136904835915945) (lf 15302115428)) (node (lf 127005875298439) (lf 8560262138234951729288) (lf 1007667) (lf 16913465468)) (node (lf 16040452263) (lf 1728595) (lf 3522821) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 3691421747) (lf 12544200348022960848916) (lf 3309867)) (node (lf 936845489248239752) (lf 12819325083) (lf 14966972575) (lf 3424613)) (node (lf 1351843) (lf 125908377247941) (lf 1941613) (lf 131953610063926)) (node (lf 8560118005452542083208) (lf 14832771277) (lf 16712016057) (lf 8560118005452542083208))) (node (node (lf 1105927) (lf 101716973740197) (lf 1540282755446259734) (lf 3522871)) (node (lf 696341) (lf 139100905971885) (lf 1603336999258325028) (lf 3506545)) (node (lf 125905692598437) (lf 98531217821735768159698950) (lf 1957999) (lf 15436636262)) (node (lf 7315234853) (lf 5302181903) (lf 14020088513050138345532) (lf 7315234853))) (node (node (lf 40134925950983) (lf 1396146124410372118) (lf 14564368585) (lf 3490121)) (node (lf 5838921751) (lf 106115691421873) (lf 9076870068535266394310) (lf 3359103)) (node (lf 56628540203047) (lf 1477224663142154308) (lf 62129722499121) (lf 126459138850916)) (node (lf 7449485359) (lf 14027448521) (lf 3162371) (lf 7449485359))) (node (node (lf 112709673787525) (lf 106115288719529) (lf 8389369947) (lf 3359063)) (node (lf 102265185853586) (lf 1613893) (lf 136904835899593) (lf 16912728188)) (node (lf 1384489) (lf 1695949) (lf 1666398938913718322) (lf 1384489)) (node (lf 1450033) (lf 6107619411) (lf 3375385) (lf 1450033))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030849705) (lf 14698602707) (lf 3178789)) (node (lf 87420906365063) (lf 136901614280873) (lf 14832804045) (lf 3539287)) (node (lf 499733) (lf 46734143692805) (lf 8855486620552901755048) (lf 15436374118)) (node (lf 1333091880732508168) (lf 1794243) (lf 2056403) (lf 1333091880732508168))) (node (node (lf 9463472261) (lf 12282405043) (lf 990910679573217476) (lf 3375413)) (node (lf 14161191059) (lf 1548349) (lf 1827025) (lf 3408231)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 68727060930605) (lf 13423345736)) (node (lf 1532077) (lf 13758931085) (lf 8389615675) (lf 1532077))) (node (node (lf 10134560903) (lf 846777897163571364) (lf 8191327264458147414166) (lf 3547567)) (node (lf 117110136283283) (lf 4228309039) (lf 1062977070778040484) (lf 3252619)) (node (lf 125906229502117) (lf 118210990497927) (lf 7584210991) (lf 131954818023496)) (node (lf 15906250925) (lf 14966989007) (lf 7449862207) (lf 15906250925))) (node (node (lf 92918464454791) (lf 101717107859607) (lf 6376104027) (lf 3260747)) (node (lf 118209782145171) (lf 12953559217) (lf 9076870067985174806694) (lf 3539327)) (node (lf 96218610196615) (lf 128106595147973) (lf 16175194349) (lf 16644882534)) (node (lf 91277957943850287122137102) (lf 14027432137) (lf 3293443) (lf 91277957943850287122137102)))) (node (node (node (lf 1597573) (lf 132503030833321) (lf 1744981) (lf 3375401)) (node (lf 113811198713999) (lf 1531963) (lf 6376087639) (lf 3318163)) (node (lf 999886538786652302) (lf 97926681115943859833552900) (lf 909419) (lf 12886278184)) (node (lf 101716168335497) (lf 6241787981) (lf 1126035161941164210) (lf 101716168335497))) (node (node (lf 10000375941) (lf 12282388627) (lf 990910679573102740) (lf 3506485)) (node (lf 7748434236364146507923) (lf 68723570810925) (lf 6913040483) (lf 3309933)) (node (lf 29140078338053) (lf 56630151028807) (lf 110016382146554406048989228) (lf 15436611686)) (node (lf 1053944579064430754) (lf 8707854109071898083468) (lf 16980598971) (lf 1053944579064430754))) (node (node (lf 13355835527) (lf 846777897163456660) (lf 9076798001593970114710) (lf 3211591)) (node (lf 116560313360530) (lf 106115691372719) (lf 1892455) (lf 3375485)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 131407143362735) (lf 125358553464916)) (node (lf 12684992653) (lf 13893165199) (lf 210014103650366) (lf 12684992653))) (node (node (lf 110510650499205) (lf 9076653869361651925142) (lf 16846135515) (lf 3359055)) (node (lf 118209782145159) (lf 581699) (lf 128108608659625) (lf 14228258900)) (node (lf 127004935774343) (lf 119310502109321) (lf 16175177905) (lf 2031851)) (node (lf 16040468655) (lf 16174948553) (lf 3449251) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 1531274456545771588) (lf 3162411)) (node (lf 7674638247921714299016) (lf 12819341499) (lf 14967070879) (lf 3342691)) (node (lf 303139) (lf 125908377215173) (lf 1958123) (lf 12886392886)) (node (lf 128104447385737) (lf 7315628109) (lf 16577781975) (lf 128104447385737))) (node (node (lf 13221666949) (lf 1387141674136125460) (lf 1540282755446358086) (lf 3424567)) (node (lf 5704425491) (lf 139100906021045) (lf 1876069) (lf 3441009)) (node (lf 88255274414894044026257412) (lf 56630687948871) (lf 130307497500845) (lf 2031808)) (node (lf 3288702989) (lf 7449747535) (lf 1711436586065690716) (lf 3288702989))) (node (node (lf 1122313) (lf 34638307581975) (lf 14564384969) (lf 3408201)) (node (lf 5838659603) (lf 105015642808479) (lf 1612349146650951718) (lf 3473789)) (node (lf 30239321546759) (lf 1646665) (lf 62129856946257) (lf 125358687682646)) (node (lf 1433647) (lf 1712209) (lf 2040001) (lf 1433647))) (node (node (lf 900799099506311300) (lf 106115288719541) (lf 9224371956933029675162) (lf 3473749)) (node (lf 172041) (lf 1630403) (lf 128108608430249) (lf 15436333158)) (node (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 811091) (lf 6715398561535624495238)) (node (lf 16040583343) (lf 5839167571) (lf 3547567) (lf 16040583343)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 1531274456545656852) (lf 3326251)) (node (lf 82814444134824463330082835) (lf 16845889723) (lf 122610245099679) (lf 3457381)) (node (lf 1368227) (lf 117111747289221) (lf 68727060930661) (lf 16644489270)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 16711884985) (lf 8560118009301034123400))) (node (node (lf 4764803079) (lf 103916265447589) (lf 119311441649815) (lf 3391803)) (node (lf 3556941829) (lf 1135012671898730668) (lf 1603340847750348836) (lf 3359091)) (node (lf 99517145063557) (lf 118211393167559) (lf 7584211047) (lf 16107044931)) (node (lf 7315365933) (lf 7449862223) (lf 14020088513050138345532) (lf 7315365933))) (node (node (lf 2751537157) (lf 1396149973036613654) (lf 16711885013) (lf 3539273)) (node (lf 47832446984211) (lf 12953575613) (lf 9076870068535266394278) (lf 3383707)) (node (lf 56628540137479) (lf 1477220814650114056) (lf 1657386792662171728) (lf 131956697071716)) (node (lf 4228243495) (lf 132505178595529) (lf 3187075) (lf 4228243495))) (node (node (lf 112711552868493) (lf 136902151184567) (lf 68725718556749) (lf 3408215)) (node (lf 119859250970779) (lf 46734412161093) (lf 136904835899561) (lf 1572899)) (node (lf 26940786663461) (lf 1679555) (lf 2056439) (lf 26940786663461)) (node (lf 62125695688745) (lf 5839151123) (lf 3408153) (lf 62125695688745))))) (node (node (node (node (lf 1106053) (lf 106114751783057) (lf 14430134419) (lf 3227941)) (node (lf 96216999387271) (lf 136902151184553) (lf 16980353237) (lf 3359067)) (node (lf 761877) (lf 55530236715013) (lf 9150666052579047833768) (lf 1925283)) (node (lf 1333091880732491784) (lf 1053962173398220994) (lf 1859795) (lf 1333091880732491784))) (node (node (lf 10000343173) (lf 12550840499) (lf 990910679573217428) (lf 3391797)) (node (lf 10403111059) (lf 68723570860085) (lf 1810641) (lf 3424615)) (node (lf 24741763391493) (lf 8412670172895966150788) (lf 62129722466349) (lf 14228652116)) (node (lf 1532079) (lf 15906611405) (lf 1007707) (lf 1532079))) (node (node (lf 11208302727) (lf 846777897163571348) (lf 9076798002144061571222) (lf 3178821)) (node (lf 117110136283269) (lf 1432179320012849198) (lf 1044961022799544484) (lf 3449251)) (node (lf 125906229436549) (lf 127007083520135) (lf 7449927727) (lf 16644636744)) (node (lf 12684992677) (lf 16040730831) (lf 210014909087838) (lf 12684992677))) (node (node (lf 110510650499207) (lf 105015642742935) (lf 6241869907) (lf 3293515)) (node (lf 100615985488007) (lf 12953526449) (lf 132506789404901) (lf 1335440)) (node (lf 127005338443943) (lf 110514274869385) (lf 132507192107217) (lf 138553901154406)) (node (lf 11879702695) (lf 132505178579145) (lf 3326211) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 106114751766673) (lf 51132995624981) (lf 3408169)) (node (lf 113810124955783) (lf 4228358203) (lf 6376054863) (lf 3514795)) (node (lf 999903581552459926) (lf 117111747322053) (lf 876643) (lf 16644374568)) (node (lf 128104984289445) (lf 7315529805) (lf 16712130791) (lf 128104984289445))) (node (node (lf 11074117765) (lf 1482805) (lf 1761367) (lf 3522869)) (node (lf 1220629) (lf 8389107765) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 55528894341157) (lf 56630687899719) (lf 132507057823949) (lf 1572971)) (node (lf 1417261) (lf 1695823) (lf 16846119099) (lf 1417261))) (node (node (lf 11208417415) (lf 1499191) (lf 14564384981) (lf 3227975)) (node (lf 116560313360516) (lf 106115691372703) (lf 1612349146651181126) (lf 3391869)) (node (lf 1368103) (lf 7896134315035445444742) (lf 1080995317913796814) (lf 126458065109076)) (node (lf 15906349229) (lf 16040845519) (lf 2072825) (lf 15906349229))) (node (node (lf 110512261111941) (lf 9076626847213796245654) (lf 16846151899) (lf 3375445)) (node (lf 819742003734659206) (lf 680003) (lf 132506789404873) (lf 2031760)) (node (lf 127005875364007) (lf 8560262142083443769540) (lf 1007715) (lf 16644964464)) (node (lf 12819226791) (lf 14027399313) (lf 3482023) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 8855301943827497320616) (lf 1531274456545771540) (lf 3195179)) (node (lf 936845489248256140) (lf 12685107355) (lf 14967038159) (lf 3375461)) (node (lf 319523) (lf 117111478853765) (lf 1925347) (lf 125356540198966)) (node (lf 6789194545579406164104) (lf 100344827939109294114897932) (lf 16577781943) (lf 6789194545579406164104))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 1540282755446358038) (lf 3473719)) (node (lf 172037) (lf 106115557138605) (lf 1603340847750594628) (lf 3457393)) (node (lf 99517413531813) (lf 56630687883271) (lf 8855504637150434525356) (lf 16913006716)) (node (lf 7315267629) (lf 6375989319) (lf 1711436586065690684) (lf 7315267629))) (node (node (lf 2751537159) (lf 1396149973036711974) (lf 16711885015) (lf 3424585)) (node (lf 3691175943) (lf 864796144299327662) (lf 128108608413863) (lf 3506557)) (node (lf 56628540153895) (lf 44535120453701) (lf 62129856946225) (lf 131955757547606)) (node (lf 3288719399) (lf 62127843434569) (lf 1974465) (lf 3288719399))) (node (node (lf 900812293645844612) (lf 101717107974313) (lf 1810525) (lf 3490133)) (node (lf 153933104447496) (lf 1728707) (lf 132506789388489) (lf 16107421808)) (node (lf 8486285992611741450374) (lf 8560262142083443753096) (lf 811059) (lf 8486285992611741450374)) (node (lf 16040452239) (lf 6107603027) (lf 3383707) (lf 16040452239)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 121510330785989) (lf 3457327)) (node (lf 10134659219) (lf 12550824091) (lf 122609976598687) (lf 3506533)) (node (lf 1466531) (lf 125907840311429) (lf 62129722662989) (lf 138550679928886)) (node (lf 8560118009301034107016) (lf 14027432077) (lf 1121531562716496056) (lf 8560118009301034107016))) (node (node (lf 4764917767) (lf 103916265447573) (lf 118211661586583) (lf 3211583)) (node (lf 5704425477) (lf 1135011022429913260) (lf 130307766132901) (lf 3391859)) (node (lf 125906229469349) (lf 127007486189767) (lf 62129856897103) (lf 2031683)) (node (lf 11879686309) (lf 7449731087) (lf 1711436585126035516) (lf 11879686309))) (node (node (lf 4899020805) (lf 101717107957927) (lf 136903762026697) (lf 3162443)) (node (lf 47832446984199) (lf 12953575609) (lf 8781695141208057757862) (lf 3408255)) (node (lf 88859811084653856798556166) (lf 1477224663142154248) (lf 1657386792662171696) (lf 16644866148)) (node (lf 3154436111) (lf 114912858284177) (lf 3195139) (lf 3154436111))) (node (node (lf 112711552835717) (lf 136901614297257) (lf 8389369941) (lf 3424599)) (node (lf 221205) (lf 55530505183301) (lf 128108474212521) (lf 1573027)) (node (lf 10920688686960707141640) (lf 1794253) (lf 2023651) (lf 10920688686960707141640)) (node (lf 62125695672361) (lf 14430150867) (lf 3473689) (lf 62125695672361))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9c23bac32f0869 0x9b2134c2690b06 0x16842e54271844a 0x1de61fa84368eef) (w 0x1dee2da85710829 0x17b42f786d30cea 0xc0c25e869b0d3a 0x15c42e545ef8a3a)) (q (w 0x1a6636886988efb 0x30411a477f8d66 0x1b7433d47818436 0x18c23c2c6530f07) (w 0x1b4436747878dba 0x160c2c484dc8f13 0x1e3629e85c88f17 0x10da3c7c7830bf5))) (q (q (w 0xfd420b47918af2 0x1e5636e86da8f27 0x160422547978d9a 0x125c19e8445888a) (w 0x1e6618b84288897 0x1e24359479b818e 0x1e7e2ae85b50f3b 0x1cda3d0c0b90469)) (q (w 0x6b23d1c5cf0baa 0x133a165c2cb05a2 0x117c39347a5895a 0x19ba3d3c7350e4a) (w 0x198233dc67b0dba 0x1af42bd46618d96 0x1b1c31446bd8bee 0x1aa435c86808f53)))) (q (q (q (w 0x1eb63c386248f57 0x1caa3d7c6d10ce1 0x1ec6386873509fa 0x11223d9c34309c1) (w 0x16842e347b58686 0x1ee636386728f6f 0x171a3ddc499088d 0x1efe21a87bd8ae2)) (q (w 0x17223e0c30f0849 0xd1422247c38b42 0x1f1e36e86cc8f8b 0x95a3e4c20b0359) (w 0x10b20efc1e103be 0x1b7435841e1861e 0x1aca3e6c6a30f97 0x1a3433347cf8da2))) (q (q (w 0x1f460d083790c36 0x1f4e0628229048d 0xeee1dd83bf0f7d 0xefe0d085e90c39) (w 0xdd230ec53d0b99 0x6b23dfc3730732 0x1b4431347d5837e 0x1c2c3a080188faf)) (q (w 0x19dc347862c8e83 0x1a7435c86748fb3 0x5ac2cb84e28fb7 0x1f7e0b182688fbb) (w 0x168428e853d0f3d 0x1f8e34786768fc3 0x9ba3f2c6dd0d45 0x10623f3c5810b16))))) (q (q (q (q (w 0x186c0d047e98af2 0x1f2e3e586da8c37 0x17de2fb86a3099d 0x1b4a3f5c59904dd) (w 0x1b1c36947a98f52 0x1fbe3d485b88fdb 0x16842dc47f18472 0x1fd62d085b68fe7)) (q (w 0x6a40d3846f0b61 0x189c368860e8353 0x1fe61d185388fef 0x16323fdc315098d) (w 0x15e411a47fd8b5e 0x19fe363867e8fff 0x195a400c4350dc2 0x1b1c31a48038d8e))) (q (q (w 0x201612b86358dc2 0x1864403c6c50bc1 0x72c29c4809800a 0x67a405c4c3098e) (w 0x203629c81c50396 0xaee15a82bb0359 0xde400288070cc5 0x203e190880a900f)) (q (w 0x198a408c6cf0b6d 0x89412448138d8a 0x19c43688654902b 0x206629984c2902f) (w 0x95a40dc57704ad 0xa6c16b481d8436 0x179a14dc113021a 0x8a405642d78bd2)))) (q (q (q (w 0x7142b687f88bcf 0x4fc262819f098e 0x15d425b45e9850a 0xb4c0e381ac8ff3) (w 0x8941388249048e 0x2086115858c903f 0x18e4341c68f0d05 0x209603683769047)) (q (w 0x16d2413c22b0359 0x16ac2c648298b42 0x20b606184169057 0x1c92417c12b0979) (w 0x1c6a418c72b0606 0x5d2419c7170a3a 0x96a0c5c1e70316 0x17ac40848239046))) (q (q (w 0x1e242fe48118a36 0x196e347865a906b 0xd7a301c5f50c05 0xc0c20a483780c6) (w 0x20ee3dc86d29073 0x19dc2dc8571082d 0x18b42f685f10da6 0x178400246298c52)) (q (w 0xabc2dc45e18bc6 0x17b433984168bc7 0x16e411a86d30af2 0x53c0c145ed8c52) (w 0x1d0c28e87448ce7 0x1ff620287fc907b 0x16d241fc06306b9 0x209c13643938726)))))) (q (q (q (q (q (w 0x1072413c11d02de 0x89412248418176 0x211614e858c9087 0x614309c5f50c25) (w 0x18ee2fa863a908f 0x155c17482c10b91 0x17d4317484983f6 0x202640481a08beb)) (q (w 0x8d2425c2791029 0x18640d046298c52 0x16d441d84168c33 0x213e2b784b6909b) (w 0x6b2331c66306f1 0x1ae435b48518566 0x189c36885fc8d6f 0x19c43f4823690a7))) (q (q (w 0x91a338c5eb0c4e 0xa403b47e98066 0x19c6338865490ab 0x196242bc1c7048d) (w 0x21662ff86598d72 0x9c242dc2791085 0x1ebc2fe485d84f2 0x17742ed800490bf)) (q (w 0x17763c186248bb7 0x17fc308c6b90c21 0x208e411843890c3 0x167a0c5c11d0315) (w 0xc84263486388be 0x17c62f886d690cb 0x1b3c11a85730b71 0x16322f5c5eb0c4e)))) (q (q (q (w 0x16ea313c403045a 0x1b7430645bb8b42 0x30c31446318c62 0x2840864629855e) (w 0x21a628e85b490cf 0x1632435c3ff088d 0x16da14fc2a1053e 0x1a2a150c525055a)) (q (w 0x21a2330c3790cc2 0xadc428468b8dae 0x71e0e382bc90a3 0xaf60d181a70579) (w 0x21b62e387cb0abd 0x12a23d6c7ad0469 0xe8c262486f8932 0xf0c2544871898e))) (q (q (w 0x21d61ff842890e7 0x1a5a314c47f0c51 0x11fc2f648778dba 0x15dc25c45ed855e) (w 0x1a6c43dc23710f3 0x1b4c32286c70c5e 0x20ec2dc462f8db2 0x30c23f879310fb)) (q (w 0x18c0c2487f855e 0x10e42ba84ce9103 0x2ec23f87929107 0x11fc43e8416910b) (w 0x22404c487d8b42 0x222629e85c6910f 0x1b6a445c47f082d 0x1b1c37046db90ee))))) (q (q (q (q (w 0x13a425884e090ef 0x1fb434d488d8b1e 0x223e24b84428fdb 0x1fa611287e910b5) (w 0x224620284930885 0x166407284070891 0x225607287409127 0x12dc44bc56f0b69)) (q (w 0x226e05d887c9133 0x1a8a44ec2fb0991 0x13442db87c78f8e 0x167a44fc4ad0a3a) (w 0x10e2450c46109f6 0x9ba451c4d50f56 0x932452c05100a6 0xf2c2a848a78246))) (q (q (w 0xaa423f87f29153 0x157c3e684ce9157 0x22b625884dc8f9b 0x22be23084f10b3d) (w 0x157c35ac6c70d69 0x12343e848b18d4e 0xe3c29282c3058a 0x157c2e485c70766)) (q (w 0x1b1c35886e10ac2 0x135435186a70dba 0xe3e29e85a102ae 0x1a8e28e88b109a1) (w 0x227e2d0853d113d 0xcbc3c9867b0871 0x14f4351467b87ea 0x1dfc2af46a3895a)))) (q (q (q (w 0x22ce29e84ce9163 0x1a6a45ac53d0abd 0x1a3c34f469b8d8e 0x1f6e3ed84b6916f) (w 0x1aa243bc8770d4d 0x14742db46a98d72 0x1a7635c869c9173 0x22ee2c784e90b3d)) (q (w 0x9241238295038d 0x195e35a8656838f 0x1ad60a7832909c1 0x21aa45ec16f04d5) (w 0x2bc453486b889e 0x22fe0398374914f 0x1d163ab832f0e89 0x13823eac1e90fa9))) (q (q (w 0x1e742b148c18092 0xb9444348c38b6a 0x23162c48244910f 0x12463c5890491) (w 0x124c22242d785ae 0x230e2d088c29193 0x1352465c17304dd 0x21404c48cd865e)) (q (w 0xb6614a82d8919f 0x922468c47f0b71 0x7cc13548d3828e 0x9c40f7826e91ab) (w 0x12b426848d7844a 0x22f62cb88bc91b3 0xb6246dc59704e1 0xdd2138c27111ae))))))) (q (q (q (q (q (q (w 0x215c12442d9868e 0x53c160826890af 0x1b3c3e7855e91bb 0x1f3e14c858c8d9f) (w 0xb5413481f10225 0x23860df821691bf 0x91c46b881f04e1 0xcbc4514271844a)) (q (w 0x22dc30048a38a7a 0x2ec1fa887c916f 0x239600380ca91c7 0x13c13548e7801e) (w 0x1a9e36386a691d3 0x23ae29783110985 0x136a476c0c31115 0x168443f48ef8962))) (q (q (w 0x19dc2f885be91e3 0xde440986488b7f 0x52a33bc30b0be3 0x204e08d802f0392) (w 0x153a28cc5190b61 0xbd41a9454f8a2a 0xd4617a835086a7 0xd3a259c2f90965)) (q (w 0xbdc205434f85ea 0xc9e17983268817 0xc92191c2f30645 0x1154225432585e6) (w 0x5d608e81748897 0x5da0bcc11d02f1 0x14542a84177823a 0x14de28985368aa3)))) (q (q (q (w 0x52a29cc5130a71 0x46c0a4414b8236 0x53608d814c8293 0x1f522d8c59310b9) (w 0x145445447d58236 0x14b6285852c8a2b 0x57a0b0c11702c1 0xbac1864117822e)) (q (w 0xc2e175830a82bf 0xcea186c2ed0671 0x454099433985da 0xc2617583088267) (w 0x4d219dc50f095d 0x9e43f44115822a 0x12be2c788ae826b 0x2032287c597104d))) (q (q (w 0x30c2f645138a26 0xeee24783ba8bdb 0x123f4c8d7103d 0x177c00245e58bca) (w 0x8e2f98022800b 0x68204ec5f90139 0x185c0d045df8c2a 0x79630f81e48343)) (q (w 0xde2149c63d0525 0x19941bc45f38cbe 0x185633383788bf3 0xe5a1bcc66906f1) (w 0x19b41e043978cd6 0x185e343846a8783 0xcea235c68908d5 0x1a5419d461f8d22))))) (q (q (q (q (w 0xcee349833a8c7b 0x15ea32fc6bf0af5 0x1b0c2bd46658d82 0x27636e809c8af7) (w 0x185a1e0c6dd0781 0x1b4414946178dba 0x197e368865e8527 0x19920f2c6b903c9)) (q (w 0x1a3c30046658d8e 0xe5e34783968c03 0x177a011c6450045 0x1b242f945df8d92) (w 0x1636580048be7 0x181a0d0c6cb0341 0x1b1430446078d8a 0x191636286488c13))) (q (q (w 0x187a324c6c50c9d 0x1abc2fc461f8d8a 0x179634685e48bf3 0x6230ac68d0c29) (w 0xbdc00c43818702 0xbce179801885ef 0x6217ac2f50031 0xdf400c42f985f2)) (q (w 0xe161c2801886fb 0x62327c7390031 0x1cec00c46678e46 0x6637580188cd3) (w 0xe1a00bc017070d 0x341c3466b8e02 0x4e0098386801b 0x12ca1c3c7070cd5)))) (q (q (q (w 0x48417c44b38242 0x18f608c863c85f3 0x187a19dc1190675 0x1c0c32741198232) (w 0x193e37f86668c3f 0x62333c7050cd1 0x143c13440198dce 0x17a627e85e88a1f)) (q (w 0x2022334c12b10f5 0x8d4094821f043a 0xc541bb466b8472 0x52a336c3ed09ee) (w 0x1a1e12488570052 0x3400980170e81 0x21e411946898eda 0x1b6436985f50d36))) (q (q (w 0x1a36095851d0b6e 0x5ac347c59709c1 0xff419885e08d23 0x12e2349c4370876) (w 0x18ae2b7862b0d3a 0x1474095868d0466 0x9122b9c68d0ae6 0x191c184468d8066)) (q (w 0x1e2444b84b88613 0xfdc40346958d32 0x56440446af87f2 0x81c0d646b982a6) (w 0x34c2f046bf841e 0x14f40ab84d08d83 0x161422446c3895a 0x1b1e01a80ca8d8b)))))) (q (q (q (q (q (w 0x1c2c3b686bf0ddd 0x1b2e11182588d93 0xb3c13646d181a6 0x1664112827501d6) (w 0x210a36ec71d0df2 0x15e412c46e784ea 0x1c0604281128dd7 0x1a22381c0c7084d)) (q (w 0x22ca383c49f093a 0x5c3274723895a 0xd8239cc00d0026 0x96a39dc0630606) (w 0x19c467480782aa 0x203613a82e89013 0x2032380c0e90e01 0x35c360480d859e))) (q (q (w 0x207e07586f08d83 0x12da3e2c0e90f89 0x168445c48278a3a 0x21e62d285b890bb) (w 0x1494414487b8552 0x20a628e8828912f 0x22a607180e90e81 0x172244ac0ed1129)) (q (w 0x91a457c1d903b6 0x2262467c22504ea 0x233a44cc5290716 0x12b425b48f38572) (w 0x9d415c884291eb 0x198c05885e091ef 0x144428685c691f3 0x14461a184da8a1b)))) (q (q (q (w 0x16da47dc3ff0855 0x16da47ec52b0366 0xdc17948ff909e 0x218643081869203) (w 0x1ce2480c11b1201 0x16a42e447398e62 0x22c1f180969207 0x241e00b82f4920b)) (q (w 0x14b630a86ad0a59 0x1ab62a5816f09b9 0x1122484c2a50fe5 0x242e2cc834501da) (w 0x60a486c3f70829 0x1fb425b490f82ae 0x14a41c585b51223 0x244e19484448a53))) (q (q (w 0xe84192491581a2 0x31448bc4270852 0x3419249198012 0x109c21483a11237) (w 0x19d432c883e923b 0xffc2298426923f 0x127424f87389243 0x47c08d8244893b)) (q (w 0xcf41a28906893f 0x248e06282f4920f 0xdca492c3ff0f35 0x5d21b9c7bf064e) (w 0x249e27084db03e6 0xdba259c5170965 0xdba28bc3750056 0x3142144327864e))))) (q (q (q (q (w 0x1a3634682469253 0x1b418983e906e1 0xfa623685188627 0x12e446c817d0abd) (w 0x3b4222492b8d6e 0x101c17b492d868a 0x24c61e38550925f 0xc32499c0bb1115)) (q (w 0x57412d49358082 0x186c30c85e50d82 0xed41d884ce8d83 0x2640128096876b) (w 0x24e60b1826a926f 0x120c04f800d05e9 0x1442128429090a 0x24f614e85189277))) (q (q (w 0x20a49fc0a90815 0x9604b8099004a 0x1e7a4a0c0d104d1 0x21b24a1c53d0b42) (w 0x20a436c53d0b42 0x2640e1802d0752 0xf241a949458126 0x232e2cb88ca928f)) (q (w 0x5da460c0471181 0x252602981f309b2 0x252e22383c906a1 0x253629f832d099d) (w 0x52a4a7c32909b5 0x10aa4a8c24910ae 0x51426249538802 0x12c426149558a62)))) (q (q (q (w 0x7d446a495789d2 0x25661ff844891ab 0x16c24adc1731119 0x23a6112859311d2) (w 0x171a420c3031081 0x36416b495d8a86 0x198c1bc869301aa 0xcac1dd83c092bf)) (q (w 0xeee3ca87830a86 0x209a1e0c7ab099d 0x1eac2694827895a 0x11641a1836e8f57) (w 0x1f2e3e5855c92c3 0x10924b1c53d1112 0x11642cf496587fe 0xc54212496789f6))) (q (q (w 0x1f94441496988b6 0xb243ea48838f06 0x194c1af47d59086 0x25b643b85c892d7) (w 0x9ba451c3f51145 0x12e24b7c14f01ce 0xf6c2544971895a 0x11a420b4973892e)) (q (w 0x36c21c446988ca 0x25de258858c92eb 0x109a4bcc21b0469 0x134a4bdc425006a) (w 0x1c8231bc6370d52 0x1f6411a497d8baa 0x25fe19f84da8fb3 0x1442439c49710e5)))))))) (q (q (q (q (q (q (q (w 0x165422449818b2a 0x26160e581489307 0x10a23dac5950f69 0x1e0c4ba4987862a) (w 0xc9e28b83269313 0x262e22383c90891 0x26362c88453088d 0x1eea4c7c283048d)) (q (w 0x10a23ddc59108ae 0x133a1d0c4270742 0x1ebc442499190ee 0x1cfa4c9c9750cfa) (w 0x1214216497d92fa 0x110c0288446932b 0x14de1d18536932f 0x16441ff8453132d))) (q (q (w 0x5c41e785509333 0x4a4cdc4e109b6 0x112422283c5080a 0x164422c83750f7e) (w 0x11323dfc047009e 0x174c4cd499d81d2 0x13840278457088a 0x131a4cfc591069a)) (q (w 0x1dfc2ae49a18646 0x1e144ba477f896e 0xbb4459478586ba 0x3c06448b385e2) (w 0x12643e249a3800e 0x269631282328f8b 0x14e24d3c3150859 0x100c4c341d183a2)))) (q (q (q (w 0x26ae25884c69353 0x167a4d6c1cf0a71 0x16842f649af89e6 0x249c3df84e08bdb) (w 0x1efe27883430b22 0xc544b249b18962 0x26ce202844692cb 0x161c26389850985)) (q (w 0x26d62cc8272930b 0x9ba4dbc58b04d9 0x7240a449b982d6 0x26f613b82469377) (w 0x96a4dfc06d06e1 0xd3449747918f22 0x24be2ca8445088e 0x9120f6c1ed0aa1))) (q (q (w 0x1f224e0c13f044e 0x165c13547c98406 0x20862cb88209387 0x271616182c50fa1) (w 0x1a424e3c0370291 0x3142f349c98962 0x27c43349cb8806 0xf6c1f2801290cf)) (q (w 0xcc0138196939b 0x274629a84c8939f 0x1f024e4c4ed1391 0x7044e747c1890a) (w 0x274e1668938939f 0x12e237ec5d50df9 0x1bf438449d58a3a 0x1c2622889248dfb))))) (q (q (q (q (w 0x10da25dc3030975 0x5bc45649258916 0x1ef63de8436915b 0x261a4ebc58b0491) (w 0x14424ecc3ff08a2 0x18d42e445118962 0x27761d1832293b7 0x122c44449df8056)) (q (w 0x197c33e897493c3 0xa0415989c093c7 0x27961e5834e9383 0xe7426149e789ba) (w 0x27ae115826a93d3 0x168435e86cd1171 0x164c13f859e93db 0x27c62c2842a93df))) (q (q (w 0x2222456c5971159 0xbc419d487790ee 0x46617881188677 0x742178c2f10c79) (w 0x9e447441d18756 0x23a61ff898c8c7b 0x25923e2c4550f89 0x116c336445188a2)) (q (w 0x259622a89728cdb 0x14a24b9c58f12ed 0x123c1dd4529871a 0x33400480ce8777) (w 0x137c2bf84e2819b 0x137e2018918819f 0xeea271c38d1131 0x1c437743bb87ae)))) (q (q (q (w 0x207c38a48998e1e 0x1e1c3c18790903f 0xff406a84388f23 0x36c33d4919865e) (w 0x206e40d84d092ef 0xc920ecc1db03b2 0x133a0edc0370982 0x36c07b498d865e)) (q (w 0x27d606a843693e7 0x12da4fbc32f0871 0x27e62ba82ff0a3e 0x96a491c0c71245) (w 0x4524fdc0dd0446 0x15c44ae49fd8362 0x26f611289bc92bb 0x27fe02780530889))) (q (q (w 0x280602280490889 0x2424c80e3125d 0xd0c4484a03802a 0xc5c4df4a058b2a) (w 0x169c24685c6937f 0x123424787d0940f 0x161c2154a098dfa 0xe3e37e838e9417)) (q (w 0x1ae2335c6fd0cd5 0x1bf42ed46b98dfa 0x1637e80048bb7 0xb5a357c6fd0d5d) (w 0x1bf42f042d78dfa 0x179637e85e48bc3 0xefa30dc6fd0c35 0x1bf430c43bf8dfa)))))) (q (q (q (q (q (w 0x177e37e85de8c33 0x1a4a0d0c6fd0341 0x1bf43e846938dfa 0x23e637e88f88fa3) (w 0x257a360c6fd0d81 0x1bf44e2495f8dfa 0x271627e89ee8dfb 0x28363e882ff096d)) (q (w 0x182e2f2860b022d 0x134a288c4eb0a21 0x1e2c1374a0f8666 0x5ac27684dc9423) (w 0xb5c1bc4a138962 0x96c2bb84d0942b 0x286631d8a178fca 0x151c16289db1039))) (q (q (w 0xa40cc481d82b6 0xd4422249db833a 0xecc2ae4a1b925e 0x210e13b8842943b) (w 0x287e1d3839d0951 0x26e2510c2fd1429 0x9c1b849b98b2e 0x962511c317085a)) (q (w 0x284a512c21b01b6 0x1241a74a278b2e 0x137402984da9453 0x26761a6899c9457) (w 0x1e543c6c5a10f19 0x28be06080f6945b 0x13524b3c59112cd 0x14943e849139226)))) (q (q (q (w 0x28ce2bb898c9463 0x1e4251ac32f06b5 0x14742af4a3781b6 0x13144e384c29473) (w 0x28ee0278174938f 0x28f601a80a105e9 0xd3a375c6eb12e9 0x111a51fc45708c2)) (q (w 0x6f425c47e78fce 0x181c30c41bd8372 0x16d2521c1331483 0x912522c5a308f2) (w 0x18c0c34a478b06 0x250616089409493 0x1342398c5d50e61 0x1a64353897102fa))) (q (q (w 0x1f9434d892a9497 0x12b436686d30daa 0x293619787229257 0x25c4516ca2d0d2d) (w 0x294644185fa949f 0x20e2529c92b0b69 0x20044444a559076 0x15d4353898c9003)) (q (w 0x14f444488010dc2 0x1341a84a57865e 0x12b409589d494b3 0x296e181841893ab) (w 0x20da52ec21d0465 0x11e44864a5f8652 0x298605a80f6921b 0x22e2437c45510dd))))) (q (q (q (q (w 0x12a2085c5b50216 0x2ec2344a6388aa 0x299e23d87d094cb 0x1782534c06306c1) (w 0x16d2535c61902aa 0xb5a536c5a308ca 0x16da537c0d501b2 0x1f442d2c5a5054e)) (q (w 0x29ce2a2861894e3 0x23e253ac5a11111 0xcc42f048f9817e 0x1cc6398876c94ef) (w 0xece1d983b706b5 0x1db611c81250cd5 0x14f4444856f09a1 0x29ee2c5844c94f3))) (q (q (w 0x29f602b80d901ed 0x123c21a83b90f6d 0x61c0eb816094ff 0xcc06541618306) (w 0x60a47bc8f311ee 0x36402b84390082 0x60c4fe81849503 0x7c1ac8676830b)) (q (w 0x11a421c80f7076e 0x105c20c83910ef2 0xfb41b7435987ea 0x27f6110861a8cef) (w 0x187653c88dd0c39 0x6b246ec17309c1 0x9bc16482cd023a 0x1572541c73104da)))) (q (q (q (w 0x172a1d8c3b10772 0x1862147c5a9051e 0x198a1dcc1ff03fa 0x2972542c47d08f2) (w 0xbc4dd4a5d854e 0x49415582389377 0xcc402d835c8557 0x2a1e27384c280b7)) (q (w 0x2a1a06ec0dd0d95 0x1cc40d646cb8962 0xb2e39882ca835b 0x143a407c731101d) (w 0x1cc43f4450f8e62 0x17a639885e88fd3 0x2142405c7311015 0x1cc415d48518e62))) (q (q (w 0x9c639882708577 0x1afa006c7310019 0x1cc400946bf8e62 0x5e39880168027) (w 0x246a48ec7311239 0x1cc449d491b8e62 0x241e39889069277 0x1efa3eac7310fa9)) (q (w 0x1cc43e447bf8e62 0x26c639889b08f93 0xee2398c7311399 0x6ec08a49cd8c0e) (w 0x2a1e07382688377 0x199a0c0c1530301 0x2a2600680170026 0x1312545c16310a1))))))) (q (q (q (q (q (q (w 0x2a3627c813b0a62 0x2a3e08f811b0491 0x26aa178c3bf05e1 0xcc421c4a9189da) (w 0x12f254ac0df1527 0x4fc5484a978a3a 0x81410681ac9533 0x2a6e09f8842840b)) (q (w 0xb4e16a82d30359 0x26e2164c2c90359 0x16243484a9d844a 0x45a54fc4f51372) (w 0x3764fd80dd03ba 0x67208bc30506b9 0x1f240cf4205840a 0x270609f89c109fe))) (q (q (w 0x2882164c2cd0591 0x2fc16b49fb860a 0xc0c1ac4a21816a 0x15142e44aa18832) (w 0x26ae09f89aa9547 0x165c4e485151425 0xda411582049427 0x14040b58a9f1372)) (q (w 0x14062a2855e840b 0x47e08f89b90e09 0x6860d0863f058d 0x1d0254fc38d06b5) (w 0x1382552c0e701c2 0x167a4f3c4f313ce 0x1372553c50308c2 0x2a2c3274aa98a2a)))) (q (q (q (w 0x39c16980e104d6 0x2a0c1384a8b844a 0x2142555c22510ae 0x273c16949d393a6) (w 0x32c547426784ce 0x23924e7c0150016 0xaec0e348e5813e 0x24244de41c7848e)) (q (w 0x11fc44587e30dae 0x1d7a479c8f30ee6 0x175c54d876f10d2 0x222c3f186d71212) (w 0x23dc3b985a108fe 0x1cd4479840d013e 0xb243ef48f787ea 0x1d02484c2b710a2))) (q (q (w 0x6b40b482a30142 0xb242be87df04d2 0x1a3442181371506 0x1cd447988f71212) (w 0x1f7e11283f50e16 0x215c09e8a8b0de1 0x164c112884b048e 0x19ec55387249087)) (q (w 0xaec396873708fe 0x99c135816302d6 0x239407880cb026a 0x10bc2068843013e) (w 0x3443ef8593044a 0x2144164893884cf 0x164c112898f10ae 0x210e11289d28cf7))))) (q (q (q (q (w 0x27c42181350195 0x164c20682670cf6 0x32e20689cf0fbe 0xa9415d887d0e6d) (w 0x21140d6426787ea 0x193c09b84b3014a 0x99c09a885b1536 0x235c2d88a9d038e)) (q (w 0x164c1378169023a 0x216a0e3c2250fbe 0x71c4218a83026e 0x164c065826f023a) (w 0x32e05d82250fbe 0x8341028a290339 0x7d428a83cb035a 0x13cc3c586910b3e))) (q (q (w 0x9bc115858904d2 0x175438941c78b26 0x32e06582058e22 0x83613f82770e25) (w 0x1e7445c40cb8196 0x11fc52a87f284cf 0xaee05d884c84ef 0x1e2e28e867b88fe)) (q (w 0xaea2a5c54b09b9 0x11fc2eb876f0a3a 0xaee1fa85a10e6a 0x1f7e1f083eb0d11) (w 0x1a223d5c7ab12e9 0x174439a47f38936 0xaec422c7731087 0x239602387408577)))) (q (q (q (w 0x1ebc300868306b1 0x25aa1acc6330c72 0x1b1a31cc3bb0656 0x231412284c90452) (w 0x16e428d82a5049a 0x1b5c2d0840d109a 0x2ec23f888b0fc6 0xaec3af813f07ea)) (q (w 0x213c43442bb908a 0x213e4ee84c48d8f 0x23ce46c82510f19 0x1dc63b885a113c5) (w 0x1c8c355868312e9 0x1d22355c4ad0ee2 0x1aac197874513da 0xa9410c872d095a))) (q (q (w 0x1aae217824d0492 0xcbc20c89890cdd 0x1c943a2c3f50606 0x1c5435580af0e5a) (w 0x1aae1fa85d30baa 0x1aaa3b8c47f1099 0x264a355c2bb0196 0x1c5c3b0875b065e)) (q (w 0x32c1fa86ab0e86 0x23de2ea87148d57 0x1c943d183f504ed 0xd7213bc24d054a) (w 0x172400e853b129e 0x6e425586fd0266 0x12dc23e84790c0e 0x2a5c4348a851172)))))) (q (q (q (q (q (w 0x1e8c18185a10a3a 0x1a7436b87330776 0x19d43f187950cb2 0xfd418184190cde) (w 0xaec279897d02f6 0x23dc13b80af0e4a 0x1aac2ea85d30196 0xaec2ea872b0576)) (q (w 0x11fc2df888a84ef 0x1d143b145bf854a 0x1a7447f88330a3a 0x10643f186d70cea) (w 0x1d9a355c3f50606 0x1aae355871f0e8a 0x1aac3a4883d0b7d 0x163c06583f50ba6))) (q (q (w 0x9240578a47054a 0x16fe15d82770b06 0x1d843ad847f12ed 0x16fc05787430e2e) (w 0x9dc2c1858f0492 0x2a4a13bc2bb0196 0xde420c8a2101b2 0x1a7c3c183bb0fc6)) (q (w 0x12f423e84790d2e 0x1c7c419871b0bde 0x12f6181897d07ea 0x23e2280c8af0a01) (w 0x11e43c183bb152a 0x2a5c2f7869708fa 0x16fe18183f50e66 0x19d434e8a970e65)))) (q (q (q (w 0xfd42ea85bf0832 0x1e8c18182bb12fa 0x48c15d80cb097a 0x1754392427784ee) (w 0x9de15d8277097b 0x9dc2dfc5d50e55 0xaea13bc2bb0ba6 0x163c4d745ef8b9e)) (q (w 0x9de2f782768d3f 0x13122f7c1b10abd 0x12c44d585e913be 0x14e2355c13f09fa) (w 0x13140e783a30ba6 0x13f4463824d098e 0xd44ee4743827e 0x1d9a3a2c4c7098a))) (q (q (w 0x1d2605783f510fa 0x2bc1fa887d0e3d 0x66c02a80f68e3f 0x180c35484d3029e) (w 0x36c4ba86850d02 0xfd43a4832f0e3e 0x175439280af027e 0x1d1425588c5054a)) (q (w 0x1aac09f84fd0e86 0x1d1412446ab881a 0x1aaa38fc57f0b06 0xaec06582770b9e) (w 0x168428e87708197 0xfd405d87330e6e 0x1cac2e785d50ba6 0x6b213bc2bb0baa))))) (q (q (q (q (w 0x91c1268227026e 0x131418889ac8d57 0x15fc52384c70e6f 0x4fc2818aa70ba6) (w 0xdb61b685e88e87 0x17a62a0815b09a1 0x32a3a4c5231461 0x173c13b82bb0e86)) (q (w 0x1052065c2050576 0x15bc34542778fb6 0x147420a82770fc6 0x105606787648577) (w 0x32c14082850e69 0x1d0e191880a8d17 0x1a2c38982870e21 0xc0c13b40cb8196))) (q (q (w 0x1aa4519825884ef 0x27dc34286810c76 0x32e47880ca8d17 0x2892388c53b019d) (w 0x18a21acc0db06b2 0x5ac4f346298436 0x1d862bf84c68e27 0xbd23b3c96d11b1)) (q (w 0x79c0bc4771914a 0x1f6e0a7825a83cf 0x20f623e84790fa1 0x1dca434c4fd0b3d) (w 0x32e065887d8f46 0xf0215dc3030575 0x295c19787750ade 0x1f2417089ea8783)))) (q (q (q (w 0x1c4e2c9871285c3 0x1dd608d811d0331 0x6723e4c58f13cd 0xda60b5869106d2) (w 0x262388c3290e21 0x195c2ae48d98116 0x173c42180ca8caf 0x14f41e040cb8196)) (q (w 0xf3c1e8829a8783 0x34430e48f18a9a 0x1e0c3f28795086e 0x24264f2892691f3) (w 0x27ea430c86101ed 0x214c07b493985d6 0xc640a384c690a7 0x25ae02784e0929f))) (q (q (w 0x25b618c81411521 0x25de3f2879514f1 0x1bba4c4caa909c1 0xc4440c498f8112) (w 0x26ae2e788429033 0x25fa4d7c5971421 0x6fc262497f8a92 0x53c38849bd938e)) (q (w 0x22c645889708e23 0x273e307867d1501 0x102a4e9c0071211 0x208415180ab08e2) (w 0x115450240ab8456 0x11c62ca85108547 0x25fa288c5970d59 0xbbc35744ef89de))))))))) (q (q (q (q (q (q (q (q (w 0xb6e16d87d48d5b 0x2702357c5990fcd 0x127c35547d58502 0x1aae54787e8893f) (w 0xda2170c2e705c1 0x142c3a4436989ea 0x9c654782708e93 0x3720ecc15b03b1)) (q (w 0xf5c31c40038006 0xb6e13a82da81bb 0x136a31cc06313e5 0x12543f947e78786) (w 0xf941ed800c8fd3 0x1eac2bb88228fe7 0x162413647ab81b6 0x7d450948218afe))) (q (q (w 0x27061f084a892ff 0x21944eec0330859 0x5bc0d649df8642 0x126c045811293c7) (w 0x12c427587fa93cb 0x9fc08f81c693cf 0x1a4208fc16b099a 0x71e279871300a2)) (q (w 0x1a420f4c1e90359 0x289a389c2f905ea 0xf641cb497f92fe 0x11aa4f5c51f05fe) (w 0x11ae24683fb0b4e 0x1a4c1fd89f90cc5 0xe6419245a7886e 0x27ce10e823493db)))) (q (q (q (w 0x2232388c7110f79 0x116c4d347bd9552 0x4c00b82f2934f 0x27e6190831b070e) (w 0xbb617682ef0869 0xbd2177c64702bd 0xc3c2018401070e 0x109c19f8347062e)) (q (w 0x13c422f837506ee 0x230408e82f6862f 0xd9c2c3840309c2 0xc5c213842d0056) (w 0xc5e2c784f108be 0x10d6018802b0125 0xfec21b49fb864a 0x149c5394a05891a))) (q (q (w 0xee41ec85630ac2 0x21404945278cc6 0x37e06f88069423 0x2272403c46b0a4d) (w 0x1004212489d8a36 0x28c617d88f49427 0x208c12d85750c6d 0x1f6e3ed84e08c6f)) (q (w 0x18de3d585790c6d 0x1eae05c8a7d0ed9 0xcbc31bc0db0c6d 0xd2c272482382ae) (w 0x322519c54d02e2 0x1eb45124a55813e 0x29ce37e82588f5b 0x27da53cc38705ed))))) (q (q (q (q (w 0x8240124a818af2 0x22c01242098346 0x25c0e680249517 0x20fe197883e839b) (w 0x23e210bc1c1042d 0xf02444c8890ae2 0x270a1e0ca570ae2 0x22410448f982e6)) (q (w 0x295e2c384c88413 0x169a503c53d140d 0x7c0af45a78656 0x1f6a00fc35f06b6) (w 0x2362219c3290866 0x8c44b843df87be 0x15d421884ce8fb7 0x22263ca88888863))) (q (q (w 0xe661ce83990985 0xf0246cc00d05ed 0x1241b74a918916 0x39c1394a9386ee) (w 0xff61fe89f4953b 0xcde06c83371105 0x1f94441825509a9 0x1374029834e93eb)) (q (w 0x169c21d4aa789b6 0x2a760b98a9c8b4f 0x1322554c0e70de1 0x1882556c1470642) (w 0x31c46946218bbe 0xffc2278442955f 0x26de4db84469563 0x1abc160848b0b99)))) (q (q (q (w 0x34407b45cd84d2 0x23be2a488ee8d5f 0x1dac559c5d50e5d 0x2ade1f9844c956b) (w 0x136a3ffc7ff082d 0x5445354ab989e2 0x2aee18a895694d7 0x2af624a84830951)) (q (w 0xd3a4e0c49b1381 0x9bc2a4843d114a 0x1d9a55fc4dd09c2 0x5d23b3c2c502b6) (w 0x2b0626e84db00a6 0x11fc11a87a90b79 0x2a82561c2af0186 0xfd430087e30d06))) (q (q (w 0x30c3ec88ec8d07 0x6ae0d580fa8187 0x6aa3ecc26509b9 0xcf422141ab802a) (w 0x2a8634c88f491db 0x2b164ed80750339 0x271a47ac30311e9 0x23b2563c4c50392)) (q (w 0x1be2476c49708aa 0x4744f14ac98932 0x1b124f1c4b109ca 0x13a426d46c58afa) (w 0x1b82565c58f0962 0x14f443686df1496 0x21b628e84ad14ea 0x292e4fc84850849)))))) (q (q (q (q (q (w 0x2b360a388c710c9 0x2b3e17a82f70885 0x26ba568c4e9098d 0x68c0b7850f03ea) (w 0x2b5604f80f095a7 0x144a56bc5d50e4d 0x86c3d645138056 0x47409084e08f5b)) (q (w 0x2b6e324861895b3 0x2a7a3dec4e90f79 0x19842484a9f8722 0x198629984c88923) (w 0x5760ae833309a9 0x220a56ec7490ab9 0x1e5429e878d1282 0x48408d88709283))) (q (q (w 0x188631082008243 0x1dea438c2c31205 0x133a3bdc2fd0a46 0x25d2481c4d1126a) (w 0x163c3de45dd8bba 0x24d63ce8a388f7b 0x14f42d082670abd 0x175432742678a3a)) (q (w 0x28e6008800b002a 0x42e28e85a10215 0x540058a390e81 0xfbc43740118022) (w 0x164422b84429473 0x2b8623c85b895bf 0x1dea1abc357096d 0x2fc2f2447d88fa)))) (q (q (q (w 0x2ec07b477b816a 0x136c0f9855095c7 0x114c2144ae589c2 0x1926324890295cf) (w 0x1a24574c5d50e71 0xdf41c2838115d7 0x18c517437d8022 0x28be2278424870b)) (q (w 0x322576c4f1124d 0x163c57640c9845e 0x18e442f8a5a95db 0x14f44c64aef87ea) (w 0x2bc624b8996931b 0x5a579c493132d 0x12c41a4858d08e6 0x272c201829e95eb))) (q (q (w 0x27a64f4880a95ef 0x150c3db4af986de 0x15c42b7827695f7 0x2cc00242778b6a) (w 0xfd42ee87808adf 0x13c419f83268bbb 0xe840ed842895fb 0xabc06141db849a)) (q (w 0xe8601b89dc8187 0x130a4eec3151309 0x27744c34aff8a5e 0xdc0198ae693bb) (w 0xf3c222403387fe 0x18c4874ae78796 0x25ae4b58926921f 0x223e2ca8349111d))))) (q (q (q (q (w 0xe8424284830019 0x2e415782389603 0x24a620189289607 0x57a4a9c48312a5) (w 0x124c4d94b058716 0x2b462588ad0960f 0x2c2620180c5084d 0x8e215cc2b91359)) (q (w 0x320d8c1b30362 0x2bf2483c907067a 0x2ae4572837b078e 0x28dc35a843a9573) (w 0x265235ac0db0f06 0x48c45849958636 0x19263248618946f 0x10f45698515135d))) (q (q (w 0x3a40718ace95a7 0x1a9c40d492f925e 0x3ac435481b8c76 0xd5c3d24acf8b32) (w 0x1b3436987e50d36 0xe8c2894357895a 0x144e0a084c5098e 0x10aa3d2c05f06c1)) (q (w 0x28643664afd813e 0x8845354a198db2 0x1b9440d86e09617 0x3ac4db481b8b92) (w 0x7fc2b149b7859e 0x1374029818a961b 0x11cc28c4b0f89b6 0x18e2588c29f0b1a)))) (q (q (q (w 0x217e05d888510be 0x28c223846f0b19 0x14bc365446f813e 0x1642f046cb93f2) (w 0xffc2214b1380be 0x73258ac59108a6 0x6020e6c2070112 0xca426741818246)) (q (w 0x81e1f985750886 0x12c427581f309c1 0x153c2a885950686 0x260e1a689828a9f) (w 0x166411680e504dd 0x2a8655086b2962f 0x2664474809f05e9 0xa3c1634999962a))) (q (q (w 0x16842e587b703c6 0x11d2147c6150c86 0x23ea2e5c425147a 0x266449046438642) (w 0x23ee1ff845312f6 0xea61cf83a90951 0x23fe34c878911fd 0x157a51ec1f50aa1)) (q (w 0xc8a550c53d1542 0x296a58ac031074a 0x1ebc181851d0ff2 0xd9c56847f98d32) (w 0x13ec0c6819109c2 0x15ba0c8c58f0962 0x11430f456f817a 0x7a230fc09f004e))))))) (q (q (q (q (q (q (w 0xeb20e0c2950382 0x237203dc31d00f6 0x13720f4c597068e 0x2ac1238263147a) (w 0x179a58cc2250b2e 0x179e112824704ca 0x5bc45681f504e5 0x23ac58c4b1b8b2e)) (q (w 0xf2c14a8017069e 0x12c42cb868f04e6 0x100c2c2800f044a 0x102405480a5080e) (w 0xa5413182469633 0x13bc00b4263844a 0xe8c1918b1d8a72 0xad411e84c7098a))) (q (q (w 0x12c42cb80ab11b6 0x100c2c281a50012 0x2ae20480a9080e 0x2ac1318b1909b9) (w 0x2ae2588597014a 0x39400b88eb069d 0x137413983cb0a2a 0xa742d7800f0d1e)) (q (w 0x12c411280ab0b1a 0x2c7211ec1a70b2e 0x1d1426384c50746 0x31404f88db0482) (w 0x16bc14e823d0bce 0x163414f85ad0532 0x12c42cb81a50156 0x216c39a40ab844a)))) (q (q (q (w 0x51426281cf0dce 0x54258816f035a 0x14c451e423d8156 0x9bc0d68241098a) (w 0x89404f8b1b04e6 0x1a3c1e580ab002a 0x165c258823d09ba 0x13140e7824a84c7)) (q (w 0x16ac00b41cf828a 0xd3c2c685d91032 0x9d413c80e50152 0x6b42a588d51636) (w 0x13741e58263039e 0x54055823d0d1e 0x8942588597001e 0x6b420587ce8153))) (q (q (w 0x1d1429883830496 0x51c4a784c5069e 0xad40d640ab800e 0xc7c0e7824b0a72) (w 0x2ac26384c50e8a 0x5cc17a8147129e 0x137426d88ad023a 0x2a411284b10b2e)) (q (w 0x1d140f482f28157 0x5140e784c7006a 0x47605482250962 0xc8c0e7c5650985) (w 0xa742c6840b06fe 0x1a3c028851504e6 0x12c42cb81e902e6 0x8f605580a9044a))))) (q (q (q (q (w 0xe0417981cf15c9 0x12c42cb823d05ea 0x4740d680ab0152 0xc7c2b28538847b) (w 0x8f40a384c7098a 0x4744d580ab0962 0xbd44a7834e847b 0x153458d868f00a2)) (q (w 0x894258823d02de 0x2ae00880ab0152 0x10044fc8aff0025 0x144139829d0b1a) (w 0x6b411284d9069e 0x44258851112aa 0x8f62a485970156 0x98e263886505e5))) (q (q (w 0x5cc1318901039d 0x2a4258823d09c2 0x73e2cb80ab0022 0x5cc17a814704c5) (w 0x2a425884dd09b6 0x8f62cb80ab0022 0x98c14cc14706f9 0x14458d851484c7)) (q (w 0x12c413181730d1e 0x2ac00880a9044a 0x116c1b7429f847a 0xc5417a84c30ace) (w 0xa7c0e781e9129e 0x12c40558011047a 0x2a413140ab8152 0x23720e7c0110962)))) (q (q (q (w 0x14e211ec597069a 0x131400682b50a92 0xd4480831f0496 0x131a14fc4b105e6) (w 0x6b43fe829f0532 0x136c56c816f023a 0x2a4112859709c2 0x12c4055823d039e)) (q (w 0x152c2e085388533 0x10140d6858d02de 0xc7c125800d0ffa 0x51c26384c50e8a) (w 0x8942cb811d05ea 0x12c411e81cf0152 0x2ac14c83490686 0x46c09089a08153))) (q (q (w 0xa641a180a90016 0x12c4055823d039e 0xa7429985188017 0x101441540a986fe) (w 0x3418f86608157 0x9d439a411b828e 0x46c1be8b17023b 0x89425885970156)) (q (w 0xd3400584d709d2 0x474135411b8692 0x135c27482250b2e 0xb4c378411d8016) (w 0x48608e80110a6a 0x5be0a3831f0991 0xdf4203893d0b19 0x12c42cb812102de)))))) (q (q (q (q (q (w 0x46c1bf834d044a 0x1fc0e94121823a 0x1dc442881450a6a 0xb3416482db162e) (w 0x474090822504ea 0x2c26b80110b2e 0xd44d684c880ff 0x1dc40a388d30d1a)) (q (w 0x8942588597162e 0x2c26b84e70022 0x139c13a85d8806b 0x1fc01a800b09d2) (w 0xb3c07840358236 0x9d44e188a504de 0x146203fc2250b2e 0x24fc2c6829d1356))) (q (q (w 0x2294137834f0706 0x13ac11284b11386 0xd42cb800b09ae 0x2c2748734806b) (w 0xd601a82750237 0x9cc02880e105e9 0x8940a3814505a6 0x270c1668850823b)) (q (w 0x89413a807f0fa6 0x4426b84e90e6a 0x3203fc0350016 0x190c556846d074e) (w 0x132408e80fc8243 0x2bd4239831b0152 0x3944e58af7136a 0x248c2c6812105ea)))) (q (q (q (w 0x1fc1a6834907fe 0x12c42cb84d7006a 0x2e0058011044a 0x214401ac8d513c5) (w 0x9d446788570566 0x2c00882250b2e 0x14641c1855080ff 0x3f62cb8a9c8153)) (q (w 0x1b9a08ec14513a1 0x4861648851028a 0x89413a88f911aa 0x165c0b984e50022) (w 0x4820e7c00b0962 0x442cb88db11ae 0xadc01a41d384ea 0xdf434682b310a2))) (q (q (w 0x1fc0e781d3013e 0x44112859704ea 0x180c571400b8016 0x2e005811a806b) (w 0x1ba404583e10129 0x46e4fc84c280ff 0x14620e7c3f50185 0x2a520e9c515034e)) (q (w 0x2fc2f042998af2 0x1eda14eca85016a 0x1a2214fc77703c6 0x5d215ac483090a) (w 0xf4c2cb804b03e2 0x2b3a169c4db019e 0x31c56642db8932 0x11b622d87c0869b))))) (q (q (q (q (w 0x2bca26bc4e711dd 0xb340904405880a 0x13662ca892e8243 0x1ef2273ca8f1555) (w 0xbb434945318962 0x152e2cb8abe8a93 0x169a2b2c58f1571 0x143414742ed85da)) (q (w 0x24c0f58090851f 0x25b41be40918136 0x4fc42741eb845a 0x9aa2b3c4b11532) (w 0x1e822c2c2750592 0x13ac3d945a7855e 0x135a2d5c5950962 0xbdc009880b0696))) (q (q (w 0x10a449483a70802 0x1a7a26bc4b1085a 0x282c26345ad850a 0x8ac54681ac8b5f) (w 0x78c26a45c18b12 0x2c141ae41e383ba 0x126447d45e786be 0x19861fa8a5a8c87)) (q (w 0x44c053c0a70221 0x1a3e29e881a8223 0x18c412e469382ae 0x1e3c1c246319102) (w 0x10d21c2c3f513ee 0xd3c572469f8116 0x100424189688ee3 0x5ac1b4854a8f1f)))) (q (q (q (w 0xdec003874286d3 0x152e2588ae5124e 0x24e23d0c12905ad 0x107420b83f707f2) (w 0x1ece11287ea87ef 0x1ca23dbc34106e9 0xa0c39447bd8baa 0x1f3e2ea87588f83)) (q (w 0x2582184c5f30611 0x54c26847eb89e2 0x1e0c37545418a82 0xc7421646eb8f0e) (w 0xffc4cc8916863b 0xca448f88388ffb 0x2066223844507e6 0x161c4c280290ff5))) (q (q (w 0x13240a085068ff7 0x1494586482b8986 0x215e1948ab6909f 0x157a0bcc04702f1) (w 0x18820d9c5b70366 0x6de2ae8561036e 0x2962310ca650921 0xe1c48348a5879a)) (q (w 0x221e4438850915b 0xe4a428c8510409 0x2bc400943938722 0xb0c14948cf880a) (w 0x37a149c5a90442 0x2a8c29640df8532 0x1ddc2e483bd0fa2 0x1df44ae86fc8533)))))))) (q (q (q (q (q (q (q (w 0x5ac4bf89c2877b 0xc76242831c8a5b 0x16d22d4c2231615 0x7640f2477d8c5e) (w 0xb140ef854702b6 0x77e24281e083b3 0x1dba0f0c34106dd 0x9d410241e58baa)) (q (w 0x14c023837084eb 0x3b4072837c8683 0x236e2fa8b0291ab 0x9a246ec5d703c9) (w 0x22fa475c047008a 0x241a45fc1731292 0x11540728893160e 0x116c0ef48938b32))) (q (q (w 0x23be013838083bf 0x2b44262831b0a71 0xa2247cc4e90962 0x135c4ab491f8baa) (w 0x279c18a894f0482 0x22ec27484b10b1e 0x68c2a88ac089af 0x51c4e349278a72)) (q (w 0x202c29c8323098a 0x68c0b8834f06f6 0x12c456084dd09b6 0x24f60288112925f) (w 0x12c454c836d0acd 0x205c20e436d89d2 0x1dd42e083688acf 0x13a4288827f0ad6)))) (q (q (q (w 0xe9c4ab43698962 0x12c44ef880f0642 0x189c1be83a789d2 0x47a288c4b10b1e) (w 0x14e44e3411f838e 0x2724569811e838f 0x12c413f816b138a 0x101c4b9456b89d2)) (q (w 0x12c411e8901045a 0xda44e245c189d2 0xdec003877086d3 0x2b4440581cb0292) (w 0x13a4258858f12ae 0x1dd62f687268ee3 0x52401987a3040a 0x2c4ab8ad10396))) (q (q (w 0x68c0e3480f8baa 0xd2400680ab0a2a 0x22ec1308265111a 0x2c27484b10b1e) (w 0x115c45d87d911aa 0x12c42c788d5063e 0x32055c80f09d2 0x173c28c4261863e)) (q (w 0xe8c2c689c7034a 0x9841be8323080e 0x22ec12f8b0713f2 0x2ac407800b047a) (w 0x136c1a484dd1302 0x115c25884e90b1e 0x68c28a86c4847b 0x12c426289c70b82))))) (q (q (q (q (w 0x145218fc00b09d2 0x173c0e38ae50346 0x115c573831f0746 0x163c40780ab047a) (w 0x23dc00584e90962 0x1d0c04b88be8157 0x16342058009047b 0x97c1c183d10a22)) (q (w 0x154449880a912b6 0x6940e285150a62 0x173c0e881c70346 0x13a445d84b10b1e) (w 0x8f218fc3a30016 0x256c1bd83d10a22 0x14c42a889310152 0xdc0d181a50a2a))) (q (q (w 0x26f426289c7158e 0x13a425885cf063e 0xddc3b840a98016 0x13a4258880b073a) (w 0x255c0e581490052 0x2b211ecad10016 0x10244b98473019a 0xc6419f82f5002e)) (q (w 0x2b600883150622 0x144420580090e85 0x71c0d285190b1a 0x2b41a7837b0706) (w 0x136c0b9826504be 0x173c11e80a909ba 0x13a4258858f1176 0x17b437640098016)))) (q (q (q (w 0xac26281c5012a 0x2c540e38037806e 0xdec1e183cd0646 0x11742308a3f0ee2) (w 0x5cc26d800b040a 0x12c42c784e909ba 0xf2c51f40a98012 0x71c01b8742815b)) (q (w 0x2b941bd83c707a2 0x81427484b10b1e 0x11740058771162a 0xe8c0e3403788c2) (w 0xdc28a81a3138e 0x13a425884610ee2 0x1e8c00480a90016 0x174c4d588f70156))) (q (q (w 0x14b40f481ea8013 0x9fc51383690ad6 0x12c427488f70012 0xde13f84ae8013) (w 0x1624348843d023d 0x9fc2c7826b04d2 0x2a627989ef02d6 0x161c51e83cf15bd)) (q (w 0x2a40fa85150d22 0x1ca2055c4f3006e 0x1c9c065c72f0196 0x442c782e108ba) (w 0x33627989ef02d6 0x72404b40ab8156 0x53414a849e823f 0x1c4c04f811f035a)))))) (q (q (q (q (q (w 0x6640ce804500ea 0x5ac00880ab13b6 0x26e451e83d11262 0x7d428a86910b12) (w 0x13cc00480370152 0x10f4066407584fe 0x92054c4f313de 0x2a40cc8ac5023e)) (q (w 0xf0c1bd816b04fe 0x27bc21e834f079a 0x26bc028803709e6 0x9fc0b580750fba) (w 0x20ec13b403789e6 0xde01b88f680eb 0x25aa054c8db0d41 0x125c44784450b0e))) (q (q (w 0x3a44c140ab8692 0x11fc03a8840819b 0x1c9439380758a3a 0x12bc00485d50e56) (w 0x1fa08fc8f704f2 0xcc58080f111c2 0x139c40982bd000e 0x212c12389510d0e)) (q (w 0x9e426f82250b66 0x232a019c45d0baa 0xcc063837d1552 0x47c22e84df0baa) (w 0x89401b80090b1e 0xce47b8279095e 0x217203fc5d50e19 0x15cc39540f18db2)))) (q (q (q (w 0x2403f85d5055e 0x260198205006e 0x1d32019c62b0b79 0x243d140378bda) (w 0x47e2ea87328013 0xb3445e40098012 0x71e1fa884c82e7 0xabc581847f0065)) (q (w 0x7a62c387b48067 0x24c2004c5d30011 0x11c0f5c3750ad2 0x93c4468aed03e6) (w 0x92a0f9c4b10012 0x247211ec229018a 0x1b1a12fc483111e 0x99628e86990f12))) (q (q (w 0x9de1ff84530849 0x13cc258851306d9 0xb361508a70852b 0x20a2078c5f501e1) (w 0x16a412e42e18fda 0x23fa18fc97d04b2 0x2832191c51d0606 0x73c39441bd837a)) (q (w 0x4ac28e877c839f 0xda622f84d68693 0x1efa16cc8c105b1 0x24127845903d2) (w 0xdb602380ce83d3 0x7ce27881f31595 0x163c27887c10b3d 0x10f63f985168813))))) (q (q (q (q (w 0xfd400483291325 0x7cc3c5872a88e7 0x1c9c39983f508e6 0x21f42d084090b5a) (w 0x163c278859f0506 0xc9a204c2050b9e 0x10220f9c4f103e6 0x7dc04b43278ba6)) (q (w 0x25a204c1ed0aa2 0x33c51d818b03e2 0xe9402280730812 0x10f43f5837503e6) (w 0x174c15180ab094a 0xd0c0f485870886 0x2412783270f7e 0x163c278859f0b5a))) (q (q (w 0x2af4378418b840a 0x1294584837d0026 0x7a63cd846d0942 0x13c0b8804b0535) (w 0x1cac28e877e82e3 0x14ec25483d50e66 0xbec3788171019e 0x2b942418a130956)) (q (w 0xda412783470026 0x1e8c0f4846d0022 0xa0c0c585d30b9e 0x814278858f0b3e) (w 0x120c00b41718012 0x11b40b8837d1612 0x5c6102818b0f36 0x33c1e9808d02e9)))) (q (q (q (w 0x1474488882883d3 0x12ac23b87330e56 0x93c1be8aed1612 0x167c14185ad0012) (w 0x173c1b487a30b1e 0xdbc17d85d30022 0x7ce19f84f107b6 0x93c193c8f10de1)) (q (w 0x11402380cf06d3 0xf6c19f837503e6 0x167c141879b02e2 0x62c00484f10b1e) (w 0x31c17b4171840a 0x13c42c782d9062e 0x23620f9c4030b0e 0xc5e1f283db0e62))) (q (q (w 0x2bb4242833f0019 0xc5c16c81f305ee 0x5c42c384010806 0x24127858f0022) (w 0x62c27882050b5a 0x62e0068a7882e3 0x7ce48b858b12a1 0xcfe216824115a1)) (q (w 0x68c213824111f1 0x14c4fc85310802 0x2c2425882630696 0x22ec19f85d30022) (w 0x12a2029c4e90b9e 0x2b94565899b078e 0x12c4274826300a6 0x174c0088b090b1e))))))) (q (q (q (q (q (q (w 0x1024514836c80a7 0x1ba4321849b1422 0x166c25480110de2 0x8140b882830ba6) (w 0x9dc1d288ce867f 0xe94212436d87fe 0x266c24d80130b0e 0x1bc42548abd0b36)) (q (w 0x18c39487850652 0x174c004870d0e4a 0x163c1b685ad0506 0xcfe1028171067e) (w 0x11ec3fe848b0779 0x217441487290562 0x180c3ca86d50c72 0x12dc35086970d3a))) (q (q (w 0x1cac39287330a3a 0x2bc1c4870d0e5e 0x15d42128427064a 0x244be833f07e6) (w 0x1e8c02985d30022 0x5c400385ad0506 0x1bf418f433f840a 0xbb442e848d0562)) (q (w 0x1a643c487870f06 0x18e42fe85fb01ba 0x18c18382ff01b6 0x1cac39287330e52) (w 0xbb64be870d0e5e 0xbec13b842d015e 0x14c2e98009067e 0x5c42d682830f46)))) (q (q (q (w 0x21645344307840a 0x1c9439482ed0c72 0x9dc21680af0e1a 0x1c18383d513da) (w 0x1e8c02985d30012 0x8140b885ad0506 0x139415e8174860f 0x163c1e183c702eb)) (q (w 0x81414185ad049e 0x1a7c374433f8012 0x92c0c5833f0de2 0x161c200842d063a) (w 0x1c0c06383a10b16 0x173c584830706fa 0x275a0c5c2050506 0xa0e38180c70742))) (q (q (w 0x1ccc42e88350c71 0x1c34394872b0e4a 0x18e445b8a96860f 0x1cac392873305da) (w 0x48c38682ed8e52 0xffc18382a5048a 0x17f431c43078b16 0x1c94399851d11fe)) (q (w 0x29ca18ec7290e56 0x17ec132878708f6 0x18c31c80dd0bfa 0x1cbc39587250e66) (w 0x91410c80db12fa 0xc7415287290372 0x6e617d82ed0246 0xc1c0dc80cd0de1))))) (q (q (q (q (w 0x1e8c2ea81f3015e 0xe2400485ad0ba6 0xc1c212870d064a 0xa0c1be81f3015e) (w 0x14c0c587a30baa 0x16b40048b090ba6 0x1ba2029c171040a 0x25437440cd93f6)) (q (w 0x166c4098855161e 0x162c2c3868d0496 0x163c1e680cd0852 0xdf400685ad049e) (w 0xb4a04ac00909be 0x162c2c3868d0b36 0x62e1ff825e819b 0x166c560896b06d1))) (q (q (w 0x161c21089511466 0x24127858f0b16 0x1214009834b000e 0x251437441b98906) (w 0x129c1e88369008a 0x7ce24184850026 0x7cc1e9808f0de1 0x4c1a581b9122e)) (q (w 0x129c2428483000e 0x23e00485ad0942 0x2342cd821703b5 0x2412783cd03d2) (w 0x1ba404d84350b5a 0x31c214802b0062 0x332015c4df06fa 0x24127858f02ea)))) (q (q (q (w 0xa6c37840318b0e 0xc41e68095057a 0x62c07983690056 0x23c1be80c7001a) (w 0x16b4004824f09be 0x129c24284830ba6 0xfa2006c4870942 0x8a45608973034e)) (q (w 0x93c2c7837d1212 0xae27484b10012 0x28ac1a5896b064d 0x107c4fc888f0056) (w 0x12c427483a71016 0x24127858f001a 0x121424185d30b5a 0x70c041400d890e))) (q (q (w 0x32015c0990126 0x8140b880530baa 0x1cbc54282ba801b 0x1e1419583310bc2) (w 0x2bbc18180bf016a 0x1cac1fa806312fa 0x26ac004887d0063 0x34393873309d2)) (q (w 0x1aba029c1710e4a 0x11fc3fc88190bfa 0x2ec37884990f46 0x1cac39980630b1e) (w 0x1c94418872909d2 0x340b880530e4e 0xec41ad405389d2 0x20e359865507ae)))))) (q (q (q (q (q (w 0x8142d680530e19 0x24bc4e9874280a7 0x34393408d8962 0xc60188732811f) (w 0x102c568823b12e5 0x1e1400781d305f6 0x234194890906fe 0xc4258854b125e)) (q (w 0x167c004824f07ea 0x18c2e7887d0b1e 0x5c400680530e1a 0x1ca404782050b5a) (w 0x2b42018c1710e4a 0x2b02046c14704c2 0x101c4b981a903a6 0x2341be8a1b0452))) (q (q (w 0x93c0558011160e 0x267c2c785ad0012 0x69c560408f8962 0xdfc4b981d30a32) (w 0x12c41be87430452 0x163c004824f0a96 0x13141bf8926812b 0x10fc04a8147011a)) (q (w 0x152c055899f011e 0x24127858f0962 0x1d4395408d8b5a 0x1c943d187270e66) (w 0x14c0068171011a 0x17542e78031040a 0xc62ce800d8ba6 0x13451e81130de1)))) (q (q (q (w 0x24bc05680510796 0x173c25182950a96 0x93c2c785d30062 0x13a400682050012) (w 0x3422b800d08c2 0x14e22b800c8063 0xfd4330829d1071 0x1de2046c3310656)) (q (w 0xde2047c0db091a 0x1cec510808f09c6 0x19d43f1869d0dae 0x25d454a832b011a) (w 0xfd44be86550cfa 0x1ebc046408f95de 0x1c34031808f0f0a 0x1cbc39288310196))) (q (q (w 0x1184004897d07ea 0xa94453408d801a 0x1a6419187f9152e 0x234394408f8606) (w 0x14c018872b0f46 0x115c39440318e4e 0x3422e803080a7 0x59c0f5400d8baa)) (q (w 0x26c423885ab0322 0x13c4004824f0686 0x63448f40319176 0xf3c1e280cf06ea) (w 0x24006822f049e 0xd0c22184f10b3e 0xe6c3f5408d8b1e 0x1c9a04ac30f04ee))))) (q (q (q (q (w 0x24006821b039e 0x10cc35a40ab8f46 0x17743c086250f0e 0x146c55d40ad8436) (w 0x1b6445c85b70e56 0x1ccc2d382af0bea 0x3400485d30436 0x2ae05587a30b42)) (q (w 0x2541ff808d15d1 0x280c378408d8546 0xa242b2806905f2 0x93c2c7859f0ba6) (w 0xdcc006822f0012 0xa8c21e8031011a 0xc627880ab0686 0x2baa019c62f0065))) (q (q (w 0x1754018408d87ca 0x20bc1c585628063 0xc62308030812b 0x146c4ab85d51061) (w 0x10742b882fb1586 0x2e4018847f0186 0x86c2d3862d0fc6 0x1e8c56b8009001a)) (q (w 0x12144fc891a8157 0x21ac47d893b0906 0x44018858f1562 0x1bca065c3ff111e) (w 0x109437b831b10ba 0x12642498aeb090a 0x174c1ff888f0196 0x169c2fa86d90f7a)))) (q (q (q (w 0x3415780090436 0x2ac22e87a30156 0x16dc3d489788157 0x3362f982ee8197) (w 0x33e05c88530b4d 0x2410d80db00c6 0x32a079c00d0156 0xb1417841718172)) (q (w 0xd642bd82ad054e 0x3041fa8683015a 0x36c10d897d099a 0xabc00640ad8b42) (w 0x1314408863282eb 0x6260a7818904b6 0x122c09186b51349 0x68c0fa811311f2))) (q (q (w 0x13743e48051009a 0x5d40c4888d1312 0x2b4393845d1176 0x163c38685a10de2) (w 0x10bc01885cf0436 0x2ac006800901b6 0x16fc2ea84e90962 0x1362a980f31566)) (q (w 0x1684026851d02e1 0x341578009001a 0x2e415780ca8013 0x2401884bc801b) (w 0x174c08f40098f46 0xa1410240098012 0x1363cb885c8063 0x120c50940ab94ea)))))))))) (q (q (q (q (q (w 0x101c0718446815b 0xddc20183168197 0x3ce18a878f12d2 0x5c657587310f6d) (w 0x3a607180e90c9d 0xf5434c8a3106ed 0x168453a89630dbe 0x164444841758a3a)) (q (w 0x62e4fc84248313 0x6362c883ff11d9 0x7e28e8523003d 0x6460a282b70489) (w 0x3da0d3c68d0409 0xa3a02fc05f017a 0x12e20d4c7770dfa 0x8120dcc5210bde))) (q (q (w 0x8a410241c38b62 0x4d609a8204839f 0x74e1c983d906c1 0x8120a1c1430409) (w 0x9141024137826e 0x7a6124820483b7 0x8120f5c2470409 0xacc10241f384f2)) (q (w 0x85e15b820483eb 0x812114c24b0409 0x314102423b849a 0x8fe11f8204818b) (w 0x812063c0c70409 0xa0410242418482 0x4f609e8204848b 0xafa112c2250409)))) (q (q (q (w 0x89c1024247845e 0x4fe09f8204844f 0x8120a2c1450409 0x8bc1444147828e) (w 0x52611781488493 0x8120a6c22f0299 0x216c10242438486 0x93635582048497)) (q (w 0x81212fc2710409 0x234c102426191ae 0x9e6462820484e3 0x812140c8c70409) (w 0x1b9c10242858dba 0xa3e26f82048513 0x81214ac79b0409 0x18f4102429d901a))) (q (q (w 0xade38482048567 0x81215dc8150409 0x291c10242bf9246 0xbb6273820485a7) (w 0x812177c7d50409 0x1c7c10242f19536 0xc1e4a7820485f3 0x295218ec34d0409)) (q (w 0x2c241024323845e 0xae615c8204864b 0x812193c9290409 0x8bc4dd432b8fa6) (w 0x4860908204867f 0x8120b7c16f0409 0x474102426384c6 0xd2e11789a2823b))))) (q (q (q (q (w 0x8121a6caaf0409 0x1614102400b8016 0xda63d9820486b3 0x8121b6c22f0ff5) (w 0x221c102437393ae 0x8f611e820486eb 0x812117c22f13b9 0x23c10242838506)) (q (w 0x6460c88204811f 0x816256853d1205 0x12421cdc5d70ead 0x26fc3a043a188d2) (w 0xf6c04643a580ce 0x11fc2288752811b 0x21742dc875f08ee 0xffc0c543a78b42))) (q (q (w 0xd1c131418b889e 0xc9c25884eb06de 0x98c2c38986868f 0xdbc1bb8049057e) (w 0x74452b4049864e 0x31c01c84290763 0xe61938741028e 0x6ea0e6c1cd10a1)) (q (w 0x6ee28e85251482 0xdbc1a5802705e9 0x3cc4d38403062e 0x3ce3c78969062a) (w 0x1bc218bc3ed14c5 0xffc23643bd85b6 0x288c448808c8787 0x17543b943c588aa)))) (q (q (w 0x1f1c39143cb8ba2 0xd0c3b28329074e 0xabc228875f11ba 0x242c3a083cb056e) (w 0xf142ea845507fe 0xffc48585990e82 0x224a1d3c5d508aa 0xef41d380150786)) (q (w 0x1c1447d8764874f 0x1bd21dec2a30926 0x109c04f86670f8a 0xf6c447833d1446) (w 0xf161ff84550896 0x11b41e283bd15d5 0x3bd87fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,1769950938648330244),(4,2040039),(5,127008962437172),(6,563017030878814261),(8,163),(9,119860593524871),(11,119860593524883),(12,80274013601924),(15,6653432572926306143529197363601478),(17,130868728892618215167950853),(18,7674764365755724210318),(21,7674764348711280640132),(24,136901614182452),(25,37782916814587378138382356),(26,238049971847176),(27,1026937271662444597),(28,41875712499086993440843345113404981300),(36,4706086069875033751546278366691380),(38,1724947384343765052),(41,136903761854550),(45,12101455965657785245703),(47,1261048031395102725),(58,563012082606973001),(61,71334740884036637108084869),(63,16711483432),(65,15348200035463169908804),(70,14631444681),(71,1032497607963904402924228911156),(72,62871743390167550533894278),(74,7464808181607925262507409217552425),(78,124824616366432827151122451),(83,8191210140077550362766),(84,196271214600228),(85,4612194981816908365884),(86,120411020501188),(97,562996688168853554),(98,117107988783156),(99,117107988668468),(100,81923415244853),(101,9076798002144061153427),(102,2150183033198864486649485104529412),(103,562979093835071496),(110,508954591950872584),(111,103374594950229797806350343),(116,968379483672469636),(120,1391681011918348348),(121,574473397349129672136638873653),(126,8523251546600273862791),(133,208915598811237),(136,999903581552402574),(138,10773348927599370608644),(139,12101446958458664452101),(140,218259904036963),(141,71335183677961896652873934),(142,8449626711987856973876),(143,16712073328),(144,8449478085502699847732),(153,10773132750418941878276),(154,1121499673590276148),(155,95119098552372),(158,92919806599220),(159,125905424130100),(161,95118829854772),(162,125905692565556),(163,125905155432500),(164,774711505958502453),(165,1026915284316102788),(166,1026915284114505781),(174,13208364209364797939719),(175,11953940565911115702276),(176,732949363068065805943653335046),(183,8707894651364148551732),(184,70125741290954312685518983),(185,8523265057949247488175),(186,4706053878897699335669766488367198),(187,1035923583082487942),(188,1035927981531652233),(192,10921215642202641129513),(194,732948758531360015135107252228),(196,1121516718235771078),(197,8449599697538193727694),(198,1121514519011123401),(200,8449478081654073696308),(208,3910993502292410744876),(211,846777896961876020),(212,63473172362401890795986598423542865964),(213,10940039323),(214,102266259734690),(216,1387137825576951828),(217,940945655644529074519124312109),(219,911158025127205117360901308456),(220,111234309995293603084910637),(221,2535581007852476854415173825634308),(222,3969679664935280474793129573946818689151483950),(224,105016045478050),(225,1121500773102043188),(227,37783433354950489970221076),(230,515044718680813022298518986804),(231,12013690932),(232,138554573168781),(233,940933566386332928225162371080),(236,128461577598983638876569647),(237,846777896962129972),(239,117111747322004),(240,70125667467950870096281735),(241,1612345296145604655),(242,16107708528),(243,1035927981732978822),(244,828760198978109492),(245,846777896961998900),(246,131957436039345),(249,136901614297140),(250,106115557187636),(258,886463599752058956056598528072),(259,886439425257565840973453123667),(260,8892267504412428329105),(262,101717107875892),(267,106115557072948),(274,12282388532),(275,12550823988),(276,846774597487591476),(279,4706086069875033720002935811768373),(285,846777896022474804),(286,959370085729984564),(287,103916265185332),(288,101715899752500),(289,103914923008052),(290,106115288604724),(291,1135011022429847605),(292,864792845495894069),(293,1121499673590530100),(294,74355727132364972410175540),(303,74356022284786945529905204),(304,9076626847213594787892),(305,574473397570477062181033656372),(306,15385147569556373078084),(307,4612194981816908087344),(308,855785096552431766),(312,8449437545956878884916),(314,106115288719412),(315,1121517267924459716),(316,1022420481855488052),(320,1022418281489924148),(321,8117540287062052216884),(322,1117010918040322100),(324,869298094457782324),(327,8412688192242478899252),(329,1878034033922203674),(330,7969952822025367101492),(332,4259612494375747470105333765986047986839797804),(333,67102467358087024028598414),(334,7121289989798958981172),(335,210015110283311),(336,14020088513050473570349),(337,127008291610825),(341,1387137825308483604),(345,1121500773101920308),(346,136354274648270),(347,968391031362986036),(348,8855504620655411175476),(349,828762947757178932),(350,138551351550127),(351,7859209280796557885492),(356,869299743725289634),(357,869299742987010207),(358,4237311749177297981555786200275051154778791982),(361,1112492474402897972),(363,1842008532686258180),(364,609136625549358438073316745351),(365,118211795673247),(368,1607853794032132188),(374,9076626847211917049908),(375,69218419633342799179481140),(376,1031427681043161140),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,611612505554079163135789662260),(387,8560320698774203703348),(388,2150158272584468679683760567369732),(389,11953940561512800755716),(390,12027664488512367419398),(393,7969916788280344584325),(395,1085489570752684233),(398,8560320691626237272116),(399,767554863178799545422083964932),(401,83023128199221),(402,990910679572701236),(403,972894630654926900),(405,959370087072161844),(411,1860047126156468231),(412,12027736550504854511622),(413,222108194734179),(415,92370050850869),(416,7969930299079092658311),(419,4685803660271382081122331115405364),(420,309521886228262389716424663060),(421,10000326709),(422,8449568153646620778548),(423,963883583378350214),(424,1035941177416278150),(425,1035945575865442438),(427,115154243088435036375621705),(428,609124836751513567388557918260),(436,7932928714642998607924),(438,4706086068968265568331063597539381),(441,950360687451996212),(442,515041393987113530638466089012),(444,15053020595190753755202),(446,9798992004),(448,932334193106534532),(450,31133049971391630768676886),(451,119860593524899),(455,20771479608898944531284343423091736617),(457,1711436586065436741),(459,129661279064764051601522700),(460,1044961022799651021),(461,117660697100374),(464,6896281737245057883437319374520340),(466,5030572436185560194763728018874505),(467,990910129817329847),(468,122060287877261),(472,76171182104317344890519693),(473,1477232909882040388),(474,1612345298024800335),(476,14610330271413866733609),(477,1860048774350102601),(478,990910129817329766),(479,1842030525603495980),(480,508963389050642505),(481,118211795853513),(495,7637857366808550580360),(507,841831266642862133021270769670),(510,188022797295635),(514,1108005919353659527),(522,9150657044827889516646),(536,13208364209366274596947),(542,8560271153680745021573),(546,999917878962077846),(549,118211393167510),(552,1031445275377049801),(565,1891562427138105370),(566,117112082899145),(567,609134811717862121814629720211),(568,1071983720276877513),(574,114860497212371975625351241),(590,1004420928095387807),(601,15436906723),(605,13134536697925339783204),(606,16711745608),(620,69823657410009289765150852),(631,9076883578784056991945),(640,14094969864054763257903),(646,25636462686),(647,8523251547150365327510),(651,8560262142083443769477),(659,65804249997893968256935446047940362281),(660,4612235513113841639501),(667,1080994217999245484),(668,1135039063399170220),(672,13208377720165357707305),(676,119998505593084561550655492),(679,8855513641600037798089),(680,131957436039342),(691,1481734860644581396),(695,1769950940997263366),(697,4612194980714644938793),(722,1711436585125765173),(723,169333179719730),(727,70126147137343280272146580),(733,1711436585126035516),(735,16711975012),(741,340319257460493890709275695937201821098118),(742,945851479941218434641363648622),(749,1751936540138848260),(751,1751958533056086060),(752,1787965337157812228),(753,1711436586065559605),(754,1823994134176776196),(755,812186592452325402544458235908),(756,13208377720165357772847),(757,15385147558008749203476),(758,8389304373),(760,11990861078954968186946),(762,3547445),(763,1860047126156558406),(764,14794766178158820032578),(768,3514649),(769,3547417),(771,3252517),(772,3252519),(773,252559716987521837668862312452),(776,3481897),(777,3547433),(778,14942340130748496445506),(779,124826092304153396034289690),(780,1783483730447679532),(781,1819512527466643500),(782,945894395664112099661947134046),(783,954846144130785364),(784,841831266753547104911782150210),(787,9224480046622218576019),(788,68725181440053),(792,22065183851956492959006742),(794,3137847),(795,463918595073040422),(796,10330568534580795875348),(797,3547447),(802,3252549),(804,487302628465916385529830490323858858819628),(811,1481746407194722384),(812,3481929),(813,3514697),(815,1878068121400131634),(817,14610298737421724516418),(818,1896082519909613618),(820,107605761626495690282967060),(821,51177427936563469212387987541813526534),(822,1085493418573504648),(824,12138340443856163864596),(825,1333157301674344456),(827,8892375597402300137668),(829,563017030879060050),(831,3449175),(836,136354073264332),(837,272377941692741541310297989142),(839,4501514517372033490982),(841,4501514517372033490985),(842,15385147566807594008612),(844,3416421),(845,3449189),(846,3481957),(849,4612194981816907989030),(851,3449191),(852,3481959),(854,32039670540121858879045636),(859,3481969),(860,2150190453584585897409895756611588),(862,1860053722890649650),(863,869296994543485073),(864,421967749342159459622661963987299036446724),(865,13208377720165559099433),(868,136352395378865),(869,72846304058987637320040653),(871,1715933587817988144),(872,170428463505427),(877,3137893),(885,15237402456538739040278),(894,262470492037476332793527459884),(896,8191322747111201710215),(899,1117015317564457119),(904,7748727289708029658852625431715862),(913,1612350795918647366),(923,5111761501465225093724939937620132),(924,119860593524928),(928,136349240836228),(930,70126147164364328548991125),(932,309519165997544756919495245870),(944,1112516666678870180),(947,4501501006575768625199),(950,6247244621162532862840330308976646),(954,116561118470197),(955,210015110283326),(957,1824004582758588422),(959,34156213174253781957345348),(961,3383639),(962,26297162171447533185196040),(963,3383607),(964,3416445),(966,1720443784716410942),(967,125908779966665),(968,15237433991081509568534),(969,1531274456680013844),(970,3383679),(972,7969952822025367224453),(974,3121521),(975,37783433377478385121067088),(976,123615100264526885496700934),(977,2039932),(978,1477224663142137861),(979,119309897203784),(981,6247675436386458554056759809785897),(982,3210012724991399206932),(983,3416405),(984,128105990357032),(988,3449173),(989,1121514518809403542),(990,16711860310),(993,210015110414398),(994,118210990170247),(997,1724940787072729168),(998,34156213174254881468891184),(999,14362878038),(1000,262470492037476332793191841836),(1003,3416373),(1005,107598382906348208862437427),(1007,136354073288849),(1008,4612194981816908349520),(1009,3514709),(1010,3383655),(1011,74357719601440902302277839),(1012,136354408792223),(1015,1391681012522254396),(1016,37783433282875301464145940),(1018,208915598770236),(1019,2531625),(1023,102770058275970783923052564),(1024,36876406926329292692013126),(1025,3449161),(1026,1724912745834758182),(1027,38368834028399932269453856337132774457569570005018),(1028,7674750854955969683591),(1029,76171182117838041390874820),(1037,4501501006573151379494),(1038,549495783079452719),(1039,118210386124854),(1040,1022421581367271574),(1041,463918595274367017),(1042,70125667467947571225436293),(1043,13134644792563942072388),(1044,1711436585461653596),(1045,5030631864259581138656470505128069),(1046,1531274456545771573),(1047,13134568224770857803817),(1049,8855464076159572877366),(1051,1477224663142154281),(1054,2535563671855448907461402672087084),(1055,12101528030948740333609),(1057,2072824),(1058,2031740),(1059,1950085029682266120),(1060,945844527621631437004631547953),(1062,37783433354950489835978772),(1063,13577366650331427348521),(1064,869298643609600052),(1065,169876023050248),(1067,9076798001589942640711),(1070,1711436585461653564),(1071,4612077878329112715305),(1072,1771072098453525004296),(1073,9187586561773334503608),(1074,8560320698775009263749),(1075,999886538451083406),(1076,9187586560124268249257),(1077,1108007568553975958),(1078,4612194981816908365865),(1079,990910129481785503),(1080,210014103363639),(1081,990910679707410631),(1082,972895731307806868),(1083,1616859344019447902),(1084,1711436584052031547),(1085,208915598639163),(1086,2064508),(1087,563017029469773877),(1088,1333105625097642022),(1089,15237506057473788264470),(1090,186925366042709),(1092,124828380101250448532160599),(1093,1531292598487629844),(1095,1040450275608510671),(1096,1108005919353659590),(1098,1117010917370028164),(1099,1711436585461579821),(1100,136352931848232),(1101,68725181661244),(1102,1031448570488528965),(1103,4612194981816908087334),(1104,1121531562515046584),(1105,34155954825252360077754390),(1106,126457260597391),(1108,1117010915759415428),(1109,208915598581819),(1110,8043748803320638677191),(1111,210014908588079),(1112,34156213174254881670037540),(1113,196820165517379),(1114,1657386792527913008),(1116,14020088513050473963580),(1120,9076843046387410083975),(1121,4612194984565083340848),(1124,986407080079966358),(1126,13208364209365737611302),(1127,9076770979996205940871),(1128,1711436586065502268),(1130,118209782145156),(1135,8191183131675536384150),(1137,68725315903548),(1138,1116984526607818884),(1139,14228299911),(1140,1121518367436087446),(1141,855785096552194183),(1142,1108003719927685321),(1143,7637681711578803675270),(1145,7748766871446167756795088470466611),(1146,13134568225872584286281),(1147,16711598134),(1149,9187478468785342161058),(1150,14020088513049668231213),(1154,8892262985418564313228),(1155,8043748802220925706402),(1158,1531292598890307652),(1159,10920936402533539455012),(1161,886432171481282684980134993958),(1162,999917878961037335),(1164,1540287703248609299),(1166,564566552341255224669725327508),(1168,1121517267924459668),(1170,1540353673946349590),(1173,115154353777909426801123369),(1174,8191327264457543311495),(1177,186925366026322),(1178,14056981996249889415216),(1179,936845489248256133),(1180,262470492295739760873408970758),(1182,8191250689517163757703),(1184,8377090783557078034445216713990214),(1185,4612194984565821636688),(1186,8154397711225463095432),(1187,1035950524204638342),(1189,4990042280206309504225034221305990),(1190,13208377720165357969481),(1193,120410819035284),(1196,9076770979996407218326),(1199,56826646987983072070380302455825514500),(1202,120960709157065),(1203,1121522215726686392),(1207,74355727132375418374512679),(1208,1603340847884836900),(1210,1540278906820018231),(1211,1860048775423967270),(1212,1387141674270367764),(1213,990910679573217413),(1214,67),(1219,8449581680390569533588),(1220,74357793388417197140197542),(1221,9076770979996205965462),(1222,13208377720165358035017),(1223,136351187198095),(1224,1724939137335443526),(1226,1031443076219510932),(1227,9076798002144061571207),(1230,74357461301979076927676551),(1236,8449581680389965119635),(1237,253),(1238,1135039063399170237),(1241,9076798003793396162710),(1243,609133602681357527047197876383),(1248,990910679170146449),(1249,8523251547150365376678),(1254,10810300992229699100713),(1255,15348082927576656674823),(1258,107599010140683813456879657),(1260,1031442526463664276),(1263,70126147164368727669645445),(1264,1720497661390233703),(1266,932349587141869713),(1267,1040457422299799716),(1268,76171182117838041390915780),(1269,129661463572743782413180940),(1272,1130524467044843668),(1273,1387141674538803220),(1274,124825649622825273462874167),(1278,14905446623357811671084),(1279,999917878961823879),(1280,999917878961578119),(1282,188022595969046),(1283,1720437186975457367),(1284,262472003526792244406432153644),(1285,1022438075987951764),(1287,13208332681418627137543),(1288,7674561686727914750087),(1290,262470492037476332790507159556),(1291,124833028351988749761298454),(1292,14056914436754229215254),(1293,4503229787095005882048728666259588),(1294,13577312605488510918735),(1295,130307027828941),(1296,1842018981268070406),(1297,66498890031625530464845957),(1298,1396163717401862197),(1300,963883583378350217),(1302,1607853794032148542),(1303,990910129817403588),(1306,12101528030949210136644),(1307,49872359518719451366989872),(1308,990910129011679377),(1310,131957436039359),(1313,262460819671553603842240454660),(1314,1711436585126027349),(1316,1333105625097642020),(1317,69219046926248289211367629),(1318,13208377720165559361609),(1319,37783101313563211451580452),(1320,10367565622014466637846),(1321,2535603291982257610035363467460649),(1326,1387177408666705956),(1327,1477290084553793577),(1328,1261054626384470024),(1331,2535563671855190644037171483623468),(1332,1477224663142137897),(1333,2150098843603716459575852614696964),(1334,1711436585126060123),(1335,1842020080779714564),(1338,1720443784716410974),(1339,119989097659022580941733892),(1341,9076798001593164652694),(1342,1261055727171174407),(1343,14094852772111974023247),(1344,12618036865012607639574),(1345,74356059178275094828253334),(1346,119688268305299409180672066),(1347,7010591510957521100935),(1348,1035947774888738918),(1349,62871780490838325389942929),(1352,1004364846223515721),(1353,8560262142083443753095),(1359,1477231810236194886),(1360,4169450606049742061616),(1361,1720442135448633391),(1362,1116993323573371012),(1363,609138438975003871660595593416),(1368,1108007568553976006),(1370,107),(1374,986407079945830559),(1380,16644825303),(1386,963857191810539654),(1387,16711843924),(1389,1472735356159115308),(1390,61147023387114284271687726732105170990),(1392,14020088513048997437500),(1394,74357793388417197140459718),(1397,14631420108),(1404,5111761501465225093733186543337668),(1405,1720443784716337231),(1406,8117526774614708117651),(1409,169333179719716),(1411,1108005919353659542),(1416,9298267022916855414939),(1417,1787969188669833225),(1419,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111400a85cb002d 0x25ec19180c90896 0xf0c1ff84550afa 0xf164bd8322802b) (w 0xffc22a801510d6 0x621e5c7c50916 0x28e41e582b7064a 0x209a1e5c4550f8a)) (q (w 0x23ec37c43cf945a 0xf2e1e5848b0022 0x3bc58388ad0891 0xf4622a88ed119e) (w 0x6ac1c3849308e9 0x15f407782f30896 0x232400940ef87a2 0x6ae1a284550896))) (q (q (w 0x79437981750df5 0x170c2ec84a906d6 0x3ec0d282970a6e 0x11d44b28aea81f7) (w 0x1104022831701f6 0x25ec21280ef0356 0x11541e8857d0b22 0xef41d3845107fe)) (q (w 0x26ca077c3cb0786 0x112c00b8493002a 0x11540078325013e 0xadc00c40158786) (w 0x32200cca390f8a 0x54077801912f6 0x115421383ff08aa 0x175c378401587fe)))) (q (q (q (w 0x5c22580e30033 0x3be00a84850906 0x1dbc3b982e1104d 0xbec07787650ebe) (w 0x223c04f89d90852 0x115400b818d0896 0x120c243847707fe 0x2b6a077c015090a)) (q (w 0x1adc10288710372 0x1b543f287950d36 0x20a43b386cd0da6 0x3ee2d0853d095a) (w 0x280401383a500e5 0x261c57c837109fe 0x1dcc07d875f062a 0x10bc3b5871d0ede))) (q (q (w 0x1ce1d783ff06aa 0x108c1b88a0111dd 0x5d60f2873281f7 0x15fc2cc80730ec9) (w 0x63424b888f11da 0x44575808d120e 0x121c23b83ff08aa 0x3bc00a84850906)) (q (w 0x1bfa00cc01900e7 0x1e641c0418d8bae 0x63419e83ff01f6 0xfb424b80190f8a) (w 0x1cc22a801501de 0x642eb87388033 0x54241848500e6 0x1e44388843a802b))))) (q (q (q (q (w 0x290a00cc7950f06 0x1a54132887b0042 0x21f2039c51d0f12 0x2439a40ef9356) (w 0x6362a7847081f7 0x23420d2c58303d1 0x1ebc3ff41ab855e 0x1343c641e58fae)) (q (w 0x19ac2bb8540809b 0x19da102c2ab046a 0x1bc2132c4f7062a 0xf342eb810d821a) (w 0xc8c05080170792 0x1d844c380290192 0x1e3c27b83150b02 0xbd215bc66d090a))) (q (q (w 0x279c2778029002e 0x43200bc0110962 0xbd44d480a1013e 0xf342eb89470022) (w 0x121415b801706a6 0x5e132866d0f1e 0x1bc013836d130d 0x13dc3368017062a)) (q (w 0x1a43364017802a 0x5c003834b045e 0x277c064401789ee 0x109421685870806) (w 0x5e27b8315002e 0x4e00983dd03c1 0x13dc00882f50ced 0x43618a8017064e)))) (q (q (q (w 0x4e00983e71525 0x78618385870529 0x78418a80130219 0x116c3c784f7002e) (w 0x5e03482ee8027 0x4360a781570829 0x1c740fd8329071d 0x1c3c1ac809906e2)) (q (w 0xd0404280670eca 0x1d041a38017023a 0x1dbc18a80110192 0x1e3c046876b0e7e) (w 0x4c22d80150eb2 0x288c2758352802f 0x1fa400b800713be 0x16042c585870806))) (q (q (w 0x109421684a91382 0x23400a845b062a 0x1cd442187730f1e 0xec200bc6ef0df2) (w 0x24c1088987067e 0x1b449b8039128a 0x1cd44218315000e 0x4c3c7808d08b6)) (q (w 0x1bbc00b82b50116 0x219c4d440078df2 0x1c015806706fa 0x121415a87e90116) (w 0x23437c86ef002e 0x9a2003c45b0f1e 0xb5a009c12104ea 0x54c3b6401787fa)))))) (q (q (q (q (q (w 0x13542fa81590073 0x17ac2dc86a50db2 0x24e157853d0b42 0x2a9441041538172) (w 0x7861eb855c82b3 0x115c0c4840506a1 0x8be00483830b22 0x14f42b889e1040d)) (q (w 0x1fe03f870e840f 0x1352132c7df0ddd 0x245444295922a 0xf1c3f342b78d12) (w 0xbbe43b872285c3 0x1fc03580650e81 0x9f42c988a085e7 0xbc6178807e85eb))) (q (q (w 0x283a183c5a315c1 0x87c09482050d72 0x8d411c8577043a 0x8763e585c8840b) (w 0x70c1be80e115a9 0x67c03f41c38566 0x4fe09f807e833f 0x16ea159c86900fd)) (q (w 0x16840d543178dae 0xade52582b68357 0x33a0cdc19b00fd 0x115c0c4432581b6) (w 0x2b622e80ac8313 0x1b2a19ec88501dd 0x21fc077433f86f6 0xd1647180ee8683)))) (q (q (q (w 0x1d9a1a3c22506b1 0x29423743518a8e 0x98e0088262814b 0x6ea175c2eb0611) (w 0x217c07741bb8a16 0x25628f80948613 0x1fa079c45b01e5 0x4e403f420b8416)) (q (w 0x4de09b807e8273 0x1fa101c20300fd 0x84c03f42118422 0xd4e27e807e8427) (w 0x1fa1acc50300fd 0x13b403f436b89f2 0xdc627f807e86db 0x1fa1c0c4f500fd))) (q (q (w 0xa1c03f427f84fe 0x9ee13d807e850f 0x1fa122c24500fd 0x63c03f4215842a) (w 0x1c6038807e831f 0x1fa035c06b00fd 0x1a403f406580ca 0x4f609e807e80d3)) (q (w 0x1fa106c20d00fd 0x58c03f41938326 0x5960b2807e82c7 0x1fa0b3c16700fd) (w 0x5ac03f416d82da 0x4ee09d807e82d7 0x1fa0a0c14100fd 0x65403f406f80de))))) (q (q (q (q (w 0x5a60b4807e832b 0x1fa018c03100fd 0x65c03f41998332 0x1fe0ce807e832f) (w 0x52a0bbc17b02ed 0x5ec0a4414b82f6 0x6760bd828a8293 0x141a145c17b0a11)) (q (w 0x5ec282438382f6 0x1de0bd8076870f 0x6a20bdc17b0491 0x142c14c41a98a1a) (w 0xa6609f84c68493 0x130c26381cb0291 0x165c0b584e08397 0x17841498806871f))) (q (q (w 0x2dc08280ff0162 0x17c305429392fa 0x8da020c041065e 0x7605e80f7003a) (w 0x66c4e181390591 0xd8c223405f84f6 0xc442bf8707089a 0xc6445484cb098a)) (q (w 0xc6c26541398996 0xffc51743638a5e 0x1bbc108809a874b 0x18b430080f700aa) (w 0x15610d80db046e 0x9ec1a780510a1d 0x562028c38f0592 0x1f0c37e871d04f6)))) (q (q (q (w 0x1e2437182cb0542 0x123435286a90df2 0xf044c6853d091e 0x1dac2e887730b42) (w 0x12ac3b2873f0e16 0x132c0a0813b02b3 0xdfc1c4837b0236 0x121418d83a50eb2)) (q (w 0x175c3b7845b0e8e 0x2bf21c7c45d0756 0xa5c1be810f0806 0x121404c8247010a) (w 0xba4040839f0636 0x63c0ca813b0596 0x1c2c264882b0326 0x1be425185d1071e))) (q (q (w 0xc6c22d83ab0bae 0x1f4377413b88ba 0x4ec505802d02b2 0xc6c1d287590712) (w 0x1dbc22d8747090a 0x43a016c45d0bae 0x4ee38582cb1522 0x10ac050809f0df2)) (q (w 0x14d41be876f0806 0xeb403580650a5e 0x1d6410883eb0136 0x1d1c242831b074a) (w 0x262035c45d08b6 0x2041be808700ca 0xd3442880c50406 0x162413c82810322))))))) (q (q (q (q (q (q (w 0xb409f82450992 0x1c2c18d8485075a 0x11741bf826508ba 0x74403586ee805b) (w 0x1d942eb802d0a66 0x2140bb402d88ba 0x2a9446f81130026 0x9d41a684a30df2)) (q (w 0x208c38e870b044a 0x11743b2845b0e8e 0x27c09d809080cb 0x1d1c1be80770142) (w 0x1d640e58a0b0696 0x9c2d7406b874a 0x1e742db40278052 0x14f42d082af0abe))) (q (q (w 0x1ac013809b03f6 0xb242e8877300ca 0x1d1c411871d0e16 0xe943ac876508b6) (w 0x1dbc1c186ef08ba 0x14bc1ce81d10a6a 0xb42e8837b0a36 0x1174242831b08b6)) (q (w 0x1ae22e86ee804f 0x116c26585d70705 0x524032408788ba 0xeb403e82c9010e) (w 0x9c03583eb00f6 0x1c2c01688230e3a 0x121418d83a50eb2 0x11743b2845b0e8e)))) (q (q (q (w 0x1cd2013c45d0e6a 0x14fc0f0402d88ba 0x7dc0f884e480cb 0x26c04b85811452) (w 0x8fc42882e30856 0x26c021809680d7 0xca40af87848087 0x5b416b84e10c96)) (q (w 0xfcc20182f70076 0x2f4059842b0b02 0x1ee20680af01ea 0x1c2c03d80550e69) (w 0x1563a3873f0eb2 0x15438e80510e69 0x74429a81230282 0xe6414c84c70a66))) (q (q (w 0xe241bd836d0236 0xcfc385831b096a 0x211a02ac4b106fe 0x26c36c814f03f6) (w 0x28c03b85b704e6 0x1684064834b055e 0x1be43a38063154a 0x1be203bc45d08b6)) (q (w 0x189c2c582f701fa 0x165c38589f10856 0x1ec03b86ee80f7 0xeb428d85350592) (w 0x116c02a84b10e16 0xc6c1d289ab0ee6 0x9c2cb845d090a 0x7240a4402d805a))))) (q (q (q (q (w 0x12c401683ab0992 0x116c22e802700aa 0xb6242831b074a 0xbe1d5802f0991) (w 0x29f415585010cd5 0x180c2fa87950d6e 0x16dc36c86cd0daa 0x1dac05c82af0b42)) (q (w 0xbc1d6851b0e7e 0xcfc3b784b1005a 0x1dcc22d805506fe 0xc6c1d287591356) (w 0x994013845d090a 0xc92016c45d06fe 0x1dcc016871d0436 0x15403187591356))) (q (q (w 0x121418d83a5004e 0xb622e845b0e8e 0xde42458127002d 0x281408981510fa2) (w 0x2204524828d01ba 0xb2c0fd86c9008a 0x1be402180851422 0x1cd43c186110dde)) (q (w 0xdf42fd85ff0076 0x1dac05780c50c72 0x36c031873f0e16 0x67403586ee802f) (w 0x10ac2c583730452 0x31c00b402f8e16 0x1bbc50886f8802f 0x51c25f837d1182)))) (q (q (q (w 0x10ac01785810806 0xdec29981d1002e 0x1dbc3a387590712 0x116c02a837f067e) (w 0x2c38e84b1023a 0xe9422e8027005a 0x26200bc4850636 0x13c02284e503da)) (q (w 0x10dc194848b0226 0xbe04280db12ea 0x18e4035c1070525 0x1a0433f86030d6e) (w 0xec01786850cfa 0x16041f9840305ee 0x7ec3088a48805f 0x90c31c82e90bfe))) (q (q (w 0xbc21580af0482 0x1cd437c82cb01ba 0x1c2c3b5837b0102 0xdfc19f876f0eb2) (w 0x116c3a3805500c6 0x1174005871d023a 0xeb4016816f074a 0x5c2648123090a)) (q (w 0x99418d80270962 0x1d2200bc45d06fe 0xb63fa85b908f6 0xdf2017c0fb0e59) (w 0x153c1e382d90a2e 0x165423884eb0962 0x87c11b403b8686 0xfc07b40558166)))))) (q (q (q (q (q (w 0x252c4ac403d807a 0x12c40a08864807f 0xc42cf407786da 0xedc186407b86b2) (w 0xc8443a407d81ae 0x21e19480928103 0x1f943ca82070d79 0x122c0a789128123)) (q (w 0x1f943ca861d0b9a 0x229408940938a7a 0x8ac02f4099888a 0x82c101814d035a) (w 0xe040b5807f0336 0x9fc1ac859e80bf 0xfe1ff803e813f 0x2c5c13681ef02ed))) (q (q (w 0x66a050c22d01ca 0xaea051c19f03ce 0xa9c4f940b3827e 0x10e41db843681eb) (w 0x29743d0837881f7 0x218a07ec7490a46 0x117c04f411b86b2 0x214c11c409f8b26)) (q (w 0x14ac09784b8823b 0x21440b18346824f 0x4dc0cf412f842e 0x6640b28047035a) (w 0x5a40768368808f 0x53c46640ed841a 0x844038819e8277 0xe8c15c823a80e3)))) (q (q (q (w 0x4fc26284c70e8a 0x50612284b106da 0x29120a4c3a31359 0x1e243d7890d113a) (w 0x56613c8744829b 0x5be11183f90d79 0x21e20c7c3d7109d 0x2c4c1ae4193854e)) (q (w 0x2bac25980a4832b 0x6761b684c4814b 0x1644004800f0141 0xf841f58aea801f) (w 0x114418780a48143 0xc8c064803f1316 0x114c490897b0696 0x164400483ff04ee))) (q (q (w 0x2961e28426807f 0x1b3a064c53d0439 0x6b629282a10362 0x26720d8c02102bd) (w 0x21cc50d41c98b2a 0x109c052834b088a 0x541ff847712f6 0x1dcc23f8753089e)) (q (w 0x29600887350ba2 0x78638e82db0df1 0x62e24984970315 0x1e92052cac90149) (w 0x15cc3af41e7860a 0x11fc3a941ed855e 0x7c62ea80a483df 0xfc393847f0f45))))) (q (q (q (q (w 0xfe05281f108ee 0x131c28d84ab0f99 0xddc19480290996 0x17da014c3190a2e) (w 0x62425586b10652 0xf5404689e90ac2 0x115c27d83190052 0x2962f486488053)) (q (w 0x7840c4c7ef12f1 0xabc05c803f0b42 0xfda0f0c5d10ee6 0x1ee4267894d0666) (w 0x17b43b941f18fca 0x7860f087530ba2 0x81e182856703cd 0x26da0f0c1e10e69))) (q (q (w 0x2baa10bc5990932 0x87622a844b160e 0x2142111c0110595 0x4435f422b8022) (w 0x8de00882be845b 0x48211cc01109b1 0x440e041218022 0x8fe00888fa8383)) (q (w 0x3ca120c01106e9 0x4402440f38022 0x4e00880128093 0x1420e6c0110399) (w 0x4402f40518022 0x11e008804680bf 0x1cd2008c011025d 0x115c0f0412f8bae)))) (q (q (q (w 0x1b4c2ba81f08487 0xabc0d5889b0d9a 0x6220d5c53d0182 0x3a404082af015e) (w 0xffc2d086f10f76 0xa1c13f871503e3 0x250a123c5910566 0x14f428e882906ae)) (q (w 0x9b6395872d04cb 0x1e8c00482470baa 0x90c0f0803f023e 0x1c9c39781aa848f) (w 0x1e8c2ea80090e5a 0x6ae12381e1007e 0x9ce15982870e65 0x5bc0ec80f50d81))) (q (q (w 0x1f9406085a10436 0xa1c10b86f682df 0x4c40b7871b0e66 0x17d434e84bb024e) (w 0x19e433786750c76 0x1d742568303083a 0x1da43a880c104e6 0xfc0d587630e7a)) (q (w 0x1e8c12185910012 0x78425e824703c2 0x62c2428aea824f 0x17540f04131892e) (w 0x5be0f0803f03e2 0x25f438d81530e31 0x22cc2fa820482a7 0x1fc435286d9024a)))))))) (q (q (q (q (q (q (q (w 0x4962d085eb0b72 0x2bc39982af0e5a 0x54c2ea88d50102 0x2ac4194816f156a) (w 0x1e8c117813111d2 0x241218591007e 0x1cca093c12703c2 0x49c2ea87a304da)) (q (w 0x49e0f08009007e 0x1dd20a9c5d50e59 0x49c0f087a30baa 0x1c9a093c1e1097a) (w 0x17543d180150c52 0x1b3440f809282df 0x9fc450872b1052 0x1754396816f0e2a))) (q (q (w 0x11642c880090f46 0x5d409381e1007e 0x62e00481528127 0x5ee4b385d502f5) (w 0x5be093816f03c1 0x1d6c0d5c0c10691 0x1c6400a82f50e9e 0x1c5a0ecc0090e5a)) (q (w 0x5ee0bd883314a6 0xc6437483ef1049 0x29d20f8c4fb08b2 0x111c194848b1322) (w 0x12ac2c3853d0892 0x235410e83110396 0x259c27d827d03e2 0x72e0ba84590b22)))) (q (q (q (w 0x175439381ab0e55 0x14f40bd81cb002a 0x1e8c2d0817503b2 0x49c0f0803f02de) (w 0xfe0f085d30126 0x24e0cc8179033d 0x189429283bb0df9 0x12042d3800d0f5a)) (q (w 0x86c2d080b908f6 0x7dc49e834e824f 0x2a9c5728a3d0aa2 0xabc093416f85c2) (w 0x1d1c2e88773024f 0x1dac01f87590ede 0x25020bcc7350e7e 0xcbc29e87e50276))) (q (q (w 0x87c0d881948277 0x198c32285a71606 0x4ec31286530902 0xcbc1e08465091e) (w 0x1d643b5873f0eca 0x9a20bdc03f0e8e 0x5ec03b816b154a 0x17443b986f9059e)) (q (w 0x5ee20684b504f6 0x13740d1854d00a1 0xdb42cb816b1312 0xcf43a940518962) (w 0x1d9409d866f02f6 0xfc3a3875900a2 0x9ec3b785d10ee6 0x169428081bc82f7))))) (q (q (q (q (w 0x1a5c35886e31172 0x119424786a90d9a 0xf0452684ad0276 0x169a0cac51d0b42) (w 0x9ac10c82af01e2 0x17443b9876f059e 0x165c3af86f904f6 0x6543b280f182d6)) (q (w 0x1c7413d817b0ebe 0x1cfc2e8877302f2 0x1cd43ac876f0ed6 0x1d020bcc03f0e8e) (w 0x6c042868901f2 0x29bc08989e5021e 0x3da07cc73f01a2 0x1bbc1bc80f914a2))) (q (q (w 0x1dac39f80b90902 0xfc3ac8765065e 0x195c54f40f98e8e 0xeb20bdc395071a) (w 0xc6c1f583a9143e 0x11dc37780f9004e 0x4a433881e6804f 0x35453783d51272)) (q (w 0x3041c284a901b2 0xde4013875308c6 0x119437c82cf02f6 0xcbc1e0871d0916) (w 0x1cfc3b288230a7a 0x1dcc06e84770ed6 0xfc3ac87350ba2 0x16a013c74700c6)))) (q (q (q (w 0x4a40d885e10cb2 0x3dc08e821f0bfe 0xabc05c8063019e 0x1fdc0b0405b8c8a) (w 0x36453781291606 0x198c1bc860900b6 0x1034031847b0902 0x1334093806301ba)) (q (w 0x1dac01f8759096a 0x1d4a067c76f0e7e 0x168401380cf0682 0x1d6439a85d10ee6) (w 0x1d1c0bc803f0ede 0x5e42e8877303da 0x1f42013c7350ede 0x1b642fa80f5035a))) (q (q (w 0x1c0f740cf859a 0xcd4247880081f3 0x227c0eb8266823b 0x168405c82af019e) (w 0x1dfa067c51d0a7a 0x33a0b0c391071a 0x12b40b0876b0e7e 0xbba067c53d0a3a)) (q (w 0x5862d08335091e 0x1b7c34c87db0cbd 0x12342338a070156 0x14742568161019e) (w 0xfc3ac80f90ebe 0x226402f40cf8b42 0x1684006871d04f6 0x1f0a02fc75f0a3a)))))) (q (q (q (q (q (w 0x17a0bcca250c6a 0x1cd4067876501f2 0x33e3b78027108a 0x211406780f903d9) (w 0x1a22013c76f004e 0x142067c2b7002e 0x1714512871d0f56 0x1dbc3b5873f0a8a)) (q (w 0x3e601f87590e6a 0x2c0c02d812914dd 0x2c4c02085e680b7 0xb1412d8003003a) (w 0x14438e821b01b6 0x1cfc07c87c300b6 0x1d1c3b287350eb2 0x17d4301863b007e))) (q (q (w 0x200c36687950db2 0x1d7c32286090da6 0x25e407a82c68007 0xa7c3bb895f017a) (w 0x17d400185f90c82 0xde43ca87830db2 0xeec3b5873f0cc6 0x1d643b787470d9a)) (q (w 0x1c72001c40d007e 0x1cd42b980f1001a 0x1dbc28e84b50b42 0x16e43b28003108a) (w 0xe01388450b42 0x213c19880b90cd5 0x1c74028800d906e 0x14042ae85c5144a)))) (q (q (q (w 0x1cd42d0876b0e7e 0x1d1c3b783d90a46 0x6200ec03f0eb2 0xdb4028871d01b6) (w 0x140400e800d0eb2 0x18ec39a876b0e7e 0x1b343ca86d90bea 0x1b5435b86d31006)) (q (w 0xfc3ac85a10b72 0x1d1c3b783d90a46 0x15bc0c4400d8ebe 0x80407886230e3a) (w 0x20bc1b081b500b2 0xbfc4f585011186 0x148c1ec800d096a 0x1d9439a873f0006))) (q (q (w 0x1a6c40186cd0f2a 0x1b5c36a86b70da6 0x9c42285a10b72 0x1e4a001c7470ede) (w 0xc006c7530182 0x1d642dc86d30f72 0x21142d08027007e 0xb140a886308007)) (q (w 0x5e200ec1fd01b6 0x123c50486fd0a8a 0x2112020c2ad054e 0x17a001c003055e) (w 0x1c3af8573000e 0x10457d81a880a3 0xabc0284041855a 0x5fc02e82d680a3))))) (q (q (q (q (w 0x8c44c4816b14fa 0x1c7435e8597043e 0x754457811903ba 0x198c1bc82490082) (w 0x29fc0c985b90fa2 0x1e5436b84b109d6 0x1d7c30186130f06 0x149433c866f0fc6)) (q (w 0xfd442684170a3a 0x1cfc02887530182 0x9c01f87590ed6 0x1d9442285a10ede) (w 0x1c02f876e8083 0x1dbc2b98051908a 0x16642280070ebe 0x2f42ba89cf0bc1))) (q (q (w 0x19a425c80550772 0xa9c028812b012a 0x1cfc003875f00b2 0x1d9401f87590ed6) (w 0x1a6c36c85f50f12 0x16d436a86b70da6 0x1cd400180410a46 0x9c42285a10ede)) (q (w 0x1d4c06081c680a3 0xc020852300a2 0x1dbc013803f0eb2 0xe39a88450b42) (w 0x18fc002812d1605 0x36c06c82c70342 0xff43bb829f0522 0x1e0c3ca8617140a)))) (q (q (q (w 0x1cfc36c86cd0bea 0xfec24685a10ed6 0x1d4a020c03f0eb2 0x1042f14051905a) (w 0xc42285a1004e 0x8cc0be88b48007 0x1c74134827b01fa 0x15dc0a782c103c6)) (q (w 0x23343c680d101b6 0x220c35b8919131a 0x1e0c3f28795066e 0x1b6436686d50bea) (w 0x16843b5873f0b72 0x123c246832f0a7a 0xfc3ac87470782 0xbaa020c735055e))) (q (q (w 0x209c4b885290042 0x1d7c28e84ad0fc2 0x16843b5840d000e 0x29d4247800d06aa) (w 0x1b4c3ca87b90d36 0x178c01f87590d9a 0x211400180410b42 0x142006c76f004e)) (q (w 0x1e24414875f000e 0xfec50386df0f5e 0x1d640018041001a 0x1dbc4228027007e) (w 0x3600b89948007 0xa013c4b10339 0x134a001c7350bae 0x15dc35285f50072))))))) (q (q (q (q (q (q (w 0xcf406181e50cf2 0xfd406082af08fe 0x2a0411a403981de 0x17f42fd87d70f06) (w 0xf8c545404181ee 0x1314105853880a3 0x49c0c44055833e 0x1662d082af0172)) (q (w 0x1ef202dc5d50005 0xa02fc003007e 0x1cbc02c40958f46 0x25f447b85d50e4a) (w 0x17c0018095023e 0x1ec40ca826c80b3 0x164c22e859f0566 0x1cb4397872104fe))) (q (q (w 0x1c9a05ec0030012 0x1c9405e80c1868a 0x17c3d182af00b6 0xbec011405b8006) (w 0x2b409481090cba 0xf5405085e1106e 0x11dc24084a90cc6 0x374092848b091a)) (q (w 0x36406a832f0782 0xabc05c80630082 0x1ba401c872708ba 0x18c197804101b2) (w 0x1c84392872d0e5e 0xabc004805b0baa 0xc05c805f0f46 0x8e0018059023e)))) (q (q (q (w 0x14f43ca89f50f19 0x16dc24787488073 0x1b6453a8a0710e2 0x8d431285f50f2a) (w 0x168429e821b103a 0x1cb44be82af0172 0x175439487150012 0x1060ba8003007e)) (q (w 0x16609580a913a9 0x27c2ea80c10e51 0x16e1578003007e 0x23423b808706dd) (w 0x13ec3c780f3062a 0x24396872108c2 0x1caa02fc0b90e5e 0x24396805f00b2))) (q (q (w 0x17e02d80030baa 0x1d5428e812b0065 0x2e4394874b05ea 0x17c02d8003007e) (w 0xdc17a80c08067 0xcc157818b00b2 0x5d4020805b00be 0x8e04a80030046)) (q (w 0x157400f83930be1 0xcbc29e85a1146a 0x1b341e0848f091a 0xdf200fc6b10ca6) (w 0xdf2019c06f00d2 0x174c001403781ce 0x29dc1ae40038046 0x1ca2011c0cd0cc6))))) (q (q (q (q (w 0x10f411c403f8736 0x11541c082a30686 0x101c47640418932 0x11542ca818d0076) (w 0xcac460837c8077 0xa641d189ad00aa 0x12c41b6802700ee 0xc122813f0b2a)) (q (w 0xc01882b280b3 0x17e063808080b7 0xdb40138149098d 0xc09f80ef0b66) (w 0x65c101822a80ef 0x265c50089ff05a6 0x51c43240818006 0x5444fe40878006))) (q (q (w 0x7a204ac25d04b2 0xa6a050c1cf018a 0x22c028807901d2 0x82455e8aeb120a) (w 0x1274227821507e2 0xdac1b186f10dd2 0x4fc127803f0e66 0x8dc0d2403f8006)) (q (w 0xc227886b088a 0x17e001805e80a3 0x20402880e306fa 0x175c22786f70932) (w 0xfc122839b07fe 0x14201fc003027e 0x34437c84990102 0xc122844f07fe)))) (q (q (q (w 0x1264454809880a3 0xb203cc2c10df2 0x8840ed894d054a 0x1a9c12c82190aee) (w 0x1b840ad863b0f12 0x1e3440d86e50dbe 0x168429e805100f2 0x1cd412280590eca)) (q (w 0x113c02f803f0aa6 0x25f407785b30eb2 0xc0038747027e 0xfe00180a0805b) (w 0xc740cf88e50331 0x91401f836b0426 0x152028c003027e 0x98c1d182d31182))) (q (q (w 0xdb401380770532 0xfc07785b30962 0x9e001813f048a 0x53c10882f3032d) (w 0x1d9419786370dde 0x914028803f004e 0x1c3a3802d0e6a 0x4c2013c003027e)) (q (w 0xb6227886b160e 0x1e42eb868f0edd 0x133422785a10e6a 0x1c01380ef02ae) (w 0x1463ac844f00be 0x109c20282371121 0x165444782b5019e 0xffc22780510eca)))))) (q (q (q (q (q (w 0x252028c0030eb2 0x1564be86150dfa 0x148c1ec8397062d 0x37c5028a1480b3) (w 0x1de4be87870f06 0x16ec524855b14d1 0x1dc366860d0ca6 0x40c083810500b2)) (q (w 0x37406d80b1016e 0xf6402a405980c6 0x1e0c32c8a0514d2 0x17ec2ff81ff0f0e) (w 0x36c02c863910c2 0x10a02cc06301ba 0x7142c1874102de 0x26b429c8229047a))) (q (q (w 0x16409184c503a2 0x21c40582fb0dde 0x12c4217876b0b66 0x343f488230eca) (w 0x4bc3b780ef0df2 0x9c003874700a2 0x6bc01240438006 0x96411680850dfa)) (q (w 0x8f410c82270e82 0x25f419084c10452 0x1e1c02180dd0ed6 0xf642fd8783140a) (w 0x18c37c83d5039a 0x3437780db0e6a 0x1d1c028812f0ede 0x10e0018027000e)))) (q (q (q (w 0x3da012c1fb0049 0x1e0c35d80df00d6 0x196c401863b0c06 0x36c32e86550ca6) (w 0x157202cc06301ba 0x57c29185bb0f3a 0x41c08285db0c8e 0x2b72035c0b1016e)) (q (w 0x1e5435b8a0510e2 0x18e42fd85ff0f06 0x22c1e9853b00d6 0xcc44a987df15d6) (w 0x29a441b82fb0652 0x7406d897d081a 0x1bbc3f4806301ba 0x281433f846a80d7))) (q (q (w 0x2dc07f81070046 0x940c340238162 0x960018123028a 0x74429c81c5012d) (w 0x2bac04580250992 0x17fc021861112a6 0xf541ec80230c72 0x34377805900d6)) (q (w 0x25f42d9840d096a 0x208c3b284b10ed6 0x1dbc03186f901ba 0x36c01380ef025e) (w 0x3600380510e8e 0x281418f830100a9 0x12a41f989248047 0x5c24283eb019e))))) (q (q (q (q (w 0x152200bc37b06fe 0x149c180855d0b8a 0x8c16186fd0e92 0x744be8a69109e) (w 0x36c502806301ba 0x88c0d780948047 0x185402281130582 0x8c1ea83d90056)) (q (w 0x1bbc04280170fd2 0x1e0c32c86b7140a 0x1d042fd85ff0f0e 0x2bc06280c70c72) (w 0x25f406e86f9001a 0x1cd441180630ed6 0x9c077812f0ede 0x1c028874701b6))) (q (q (w 0x704475400d8006 0x5a410681990336 0x80c0cb40178006 0x4fc090822b11d6) (w 0x1cd4001816905e2 0x83401f834d0e82 0x3438e8225027e 0xd3444a40238006)) (q (w 0x1cd413a81911506 0x1c7411287590b32 0x4a012c003001a 0xe2c06680210ce6) (w 0x1be441f8837154a 0x4ec246860d0ca6 0x175c3b783c101ba 0x1dac077840d096a)))) (q (q (q (w 0xcbc01180630e7e 0x1d940038747004a 0x1cd413a834d0016 0xc006871d044a) (w 0x26b42b68092800f 0x1d84262831b057a 0xd4c02d82d30afe 0x3bc2d9813f0062)) (q (w 0x3600180070012 0xb4c17281f5008d 0x8e00180310b3e 0x175401680e90de1) (w 0x1c229805f0b22 0x1ca42ea8006804b 0x1e3c0464025804a 0x1c18a84fb0092))) (q (q (w 0x1e1c50b40278006 0x60c010835c8057 0xb6329860d00c2 0xfc1be80230019) (w 0xd4c018831d027e 0x1c22e8003000e 0x8e2e98006801b 0x103439287a7004d)) (q (w 0x1c41185d5004f 0x240a9800d004a 0x3600388f7000e 0xbc401f801706f9) (w 0x7cc112834d027e 0x1c1a98003000e 0xdf44b7802c802f 0xbec1c58327019a))))))))) (q (q (q (q (q (q (q (q (w 0x194c378883f106e 0xf0406e813b091a 0x1cbc197806308ba 0x103425a80270e42) (w 0x940c5859301de 0xd3400b8023023e 0x1c00681f3044a 0x1e00385d50006)) (q (w 0x8ea006ca2107ed 0xd4c001800702b2 0x5e001813f0062 0x8e033806d06f9) (w 0x50a012c0cb06f9 0xc0ed40278006 0xfe00181e8805b 0x9d2021c00303d5))) (q (q (w 0xc11440458006 0x126001823a808f 0x31a028c0030189 0xc0e740558006) (w 0x17e001813280b3 0x89a030c0030449 0xc08a40678006 0x1b6001814680d7)) (q (w 0x93203bc0030495 0xc09a40818006 0x21e001822a810b 0x9c2049c00304c1) (w 0xc13c40958006 0x2660018284812f 0xa3a050c0030511 0xc14e40a98006)))) (q (q (q (w 0x2c600181a6815b 0x61205bc00305a5 0xc17640b98006 0x30e00182f8817b) (w 0xcaa062c0030571 0xc12f40c78006 0x2e001800a819b 0x902067c00306d1)) (q (w 0xc0f940d58006 0x37e001828281b3 0x1ca047c003011d 0xc00940738006) (w 0x38e00181ba8027 0x4fa018c0030061 0xc12240e98006 0x3ce00181c281e3))) (q (q (w 0x83207ac0030279 0xc09b40f98006 0x3fe00182f081fb 0x1ea059c0030165) (w 0xc076407b8006 0x46001801081db 0x1d82001c0030281 0x45a081c0b70e6e)) (q (w 0x186419685e51626 0x4ba082c83d0c36 0x1d1402341078ba6 0x426003857f0b06) (w 0x44e2c8845700b5 0x1b02083c10702e9 0x225c2bc83f9060a 0x1ebc3c48933083a))))) (q (q (q (q (w 0x19bc19e411588fe 0x55c29e802b022f 0xa9404b84c4823f 0x4862da85b90a36) (w 0x32c22283670ec1 0x28c03780331152 0x29d424586f90f8a 0x211439a80f108aa)) (q (w 0x41c3b280e906e2 0x1e2409040338226 0x3c423f80330dbe 0x1d4c42285a10e6a) (w 0x44c074800706e2 0x53415280968067 0x2112037c789060e 0x12ac44e40978226))) (q (q (w 0xcb44a6806506b6 0x1b84353880307ae 0x1bba032c6e30d6e 0x48617480a38422) (w 0x1f8c36b85b9054a 0x49616080f10b42 0x25343f286b1036d 0x15d417e83a107ae)) (q (w 0x11fc092888b083a 0x172453a82c50176 0x1dac217897d10e2 0x25c39a85a10a7a) (w 0x1d1c0038753020e 0x49608987650066 0x49e41e87490365 0x5741bc847f0019)))) (q (q (q (w 0x1e2403786a708fa 0x1b7c37080650f5e 0x25c39a80f1024a 0x1dac3b287470a7a) (w 0x25f400380330ea6 0x3608980e9020e 0x3401d80030e69 0x41c2a980070226)) (q (w 0x7fc0fe861a801b 0x1960698a608067 0xee004803b0e8d 0x1d4a037c2950055) (w 0x1d9204bc7270baa 0x1352092c72d0baa 0x1f944bb802b00fa 0xd94222407d8a7a))) (q (q (w 0x6c09c84c91152 0x12d40c180b90246 0x106a094c5810afe 0x17418585e507f2) (w 0x6c012405780ae 0x19bc02b80b90252 0x1944302807d0c1a 0x177c28d85230c96)) (q (w 0x225c2da83bf0c36 0xb0c217897d096a 0x16840ab881b058a 0x1f1424c84550ed6) (w 0x14f437c847f0176 0x3bc0838747001a 0xa52012c007012e 0x943668a190fca)))))) (q (q (q (q (q (w 0x1d1c37c84550932 0x34083853d02ae 0xfbc011809a804b 0x132c0fd86e903a2) (w 0xdf403683190052 0x13ec24c87c50196 0x115c2ea87250de2 0x154c29e80250b22)) (q (w 0x9608380ef0b66 0x154c012803b0249 0x2ec08a4025820e 0x25f4091890f0c1e) (w 0x29ea014c76b020e 0xe8c06280470212 0xa426384c50e8a 0x135406884ab0652))) (q (q (w 0x1e1c3f2802b09a2 0x41c1aa8553000e 0x41420e402982ae 0x1ac0008305017e) (w 0x22040ff83b90c0e 0x194c3378065121e 0x18c01485fb0c1a 0x1cd437c83830932)) (q (w 0x154c4be84b50ed6 0x55c1aa8007012e 0x1a4c16282c30a7a 0x3bc2d08025024a) (w 0x1ba000c107001a 0x6c03540298fca 0xee4380860706fa 0x243c44086e903fe)))) (q (q (q (w 0x126406580290c1a 0x115c2ea872f0de2 0xb0416180010b22 0x4940ab853d0d26) (w 0x9407785a1096a 0x19ea000c00d020e 0x81c53540298e92 0x11fc2da88970aaa)) (q (w 0x1dac083897d0176 0xbf4310402b8012 0x1b4c3dc880306ba 0xee031876b12fa) (w 0xec023c8ab0055 0x14ec2a184e50652 0x10bc36887c30eee 0x1c04b81070b42))) (q (q (w 0x1654258802501de 0x1e543c380010012 0x226a02bc00d029e 0x2ec1fc809d0202) (w 0x3bc2d0800d0056 0xb0c0038097004a 0x402b825104aa 0x104419d86648057)) (q (w 0x200c07b835d0ef6 0xac36c86d30c06 0x12d429d84e50652 0x133407785a112fa) (w 0x1c04b85950962 0x53c012800100c6 0x94412a800d02aa 0xedc41b402b80ae))))) (q (q (q (q (w 0x196423e83a107ae 0x3dc2fe85ff0f5e 0x103c2da405d80c6 0x29ac19d85250d7a) (w 0x17405f80b50ef6 0xd436c406b82aa 0x94401585c700d6 0x12d402b82c304aa)) (q (w 0x3bc2d0842f12fa 0x25c3b584cd020e 0x40048063000e 0xae3ca8025001a) (w 0x1964440855903cd 0x106433c86750c26 0x14942da4035860a 0x17942f0861b150a))) (q (q (w 0xd605f803480af 0x15c32683390075 0x15e41108035000a 0x97412b854301ae) (w 0x1b443e187771546 0x1684006842f12fa 0x1dac26680ef020e 0x25c01280010012)) (q (w 0xac3ca8787000e 0x2c4402c837c800b 0xfcc087803b933a 0x2400d80351152) (w 0x35c02b40358b2a 0x7fc41e405981a6 0x1ebc30884171102 0x18c07b85fd0bfe)))) (q (q (q (w 0x16412d85790176 0x1663b5810712fa 0x2204035c9cd0171 0xd402c86d90c26) (w 0x16842d984b50a86 0x1dac258810701de 0x340318007012e 0x2437c8499004a)) (q (w 0xb0401587870002 0xd600282c50586 0x46433c83b9108d 0xea036c6bd0832) (w 0x43c129806d07e6 0xc1405f88a900ba 0x10bc4be84b50036 0x165425884cd0b66))) (q (q (w 0x18c00380970ed6 0x1be424c8025001a 0xb0401580010012 0xd42e380050586) (w 0x41c07785a10f2a 0x60c071855c8037 0x197432d86130d76 0x1641eb83b706be)) (q (w 0x18c00380970036 0x40048025001a 0xb14161802b0f0e 0x1e5401a85c7000a) (w 0x6e08380ef0b42 0x79c1d983d90741 0x181c05c8305017e 0x1ee440188810772))))))) (q (q (q (q (q (q (w 0x6c36c86d30c26 0x1416180350b8e 0x25f425a87950056 0x41c07785a1085e) (w 0x18c00380970ed6 0x9400680010012 0x24341eb8126800b 0xc1405f81e7083a)) (q (w 0x29ac0c780568037 0xae0a881550036 0x2fc1ae88570831 0xf5c52f4035860a) (w 0x197c1f986ad089a 0x34401a85e50676 0x1b9436f863b04b2 0xb0c03185a10f86))) (q (q (w 0x554023802b0442 0x1654266897d096a 0x19bc37c84990ed6 0x74c2fd80650d62) (w 0x168400286cd0ca6 0x18c0778007012e 0x41c01280010012 0x104c01e402b801a)) (q (w 0x16d453488371272 0x150c2ab8559148a 0x6c03540358b42 0x6e44081fd00c6) (w 0x884161880510e1 0xac44080350036 0x194c33786b100ca 0x1436685fb0c1a)))) (q (q (q (w 0x4004876b00c6 0x3bc2d08097004a 0x25f400384b5001a 0x15fc0814001820e) (w 0xdc4074803100b6 0x3c403886ee800b 0x1d1c39a837101d2 0x12f42308004801b)) (q (w 0x154c07785b3001a 0x1c04b4005820e 0x6e06d811e801b 0x14ec08640258eb2) (w 0x1bac12e87c30652 0x45c015c7870f2a 0x34077875901b6 0xa201ac001000a))) (q (q (w 0x25f43c180fb140a 0x1d6406d83f50b42 0x4083800d01de 0x45c01a82c50586) (w 0x1d64012876509d6 0x41c0008005001a 0x1ca400d802e804b 0x1400680250baa)) (q (w 0x1d1a002c1070002 0x16d2002c005097a 0x1b343588749024e 0x123401c815b0586) (w 0xf0419788a30d16 0xc3b2853d023a 0x21f41fa85a10e6a 0x26ac3a9876b01b6))))) (q (q (q (q (w 0x154c4be80070eb2 0x141aa8001020e 0x175406080528007 0x5c06182a500b6) (w 0x3a400183530062 0xe0028355000e 0x1d4a006c0010eb1 0xc003800d0612)) (q (w 0xc243a7400d800a 0x3400487bd1046 0x1400080070006 0x1c542ea871c8003) (w 0x1cd2000c0010007 0x3fc2cc80110226 0x187c00940058002 0x21c1018163032e))) (q (q (w 0x3fc07480070e4e 0x3600080f90166 0x3fc15283450eb1 0x4e00680050002) (w 0x164c00883450e51 0xa94002800d0026 0x5da002c00101fe 0x33c006c09311ce)) (q (w 0x2c00380eb0102 0x406c8599000a 0x9bc00680808023 0x140058061000e) (w 0x3600080d90b26 0x3dc1be80af0129 0x1cd404c87588027 0x60200bc001049e)))) (q (q (q (w 0x22240508a091092 0xac429186130f2a 0x19e433782a50552 0x1dbc19e889b0cf6) (w 0x11400285a1025e 0x2c3b2873f0e6a 0xfd4077876b0002 0x1e00b80070ea6)) (q (w 0x1ca400380110de1 0x5e2e980068023 0x39c07085fb0025 0x3409d806301a2) (w 0x5c39988a10e4a 0x164c00280610de2 0x44077800701b2 0x6000800b0e5a))) (q (q (w 0x600085d5000d 0x16028805506f9 0x1e02a80f5007d 0xdf402880e50199) (w 0x18407c80ed000e 0x3f40cb400b8b32 0x122006c0f10416 0x31c1be805501ea)) (q (w 0xac415483be8023 0x9bc0b480048027 0x164422c807a802f 0x960df814a8037) (w 0x9a2014c2c1149d 0xd607c816305aa 0xe607c8169150d 0x5e03080170179)))))) (q (q (q (q (q (w 0x1c5201dc5bf0ebd 0x42005c7270016 0x120c48e403d810e 0x8e4447800512f6) (w 0x113c1ff84990392 0x52c016403f8002 0x175437840478162 0x15636d882680a3)) (q (w 0x15e2ef860500bd 0xea02cc47f012d 0x15453a403b8002 0x8fc1d2848b05f6) (w 0x23cc0484055820e 0x23d434b87e50f2a 0x99423b8055012e 0x494392853d095a))) (q (q (w 0x2402985910036 0x14742d087350e2a 0xf3a02ac1070076 0xe9406f82fb00f2) (w 0x113c3a3826508ee 0x41c01d84cd002a 0x6e443880a480b7 0x3c402d805880bb)) (q (w 0xed402e40598baa 0x1f943ca869b0d6e 0x1f8436686d30daa 0x1dac1aa80591052) (w 0xec256853d0baa 0x21c40934059820e 0x20c35986df0daa 0xc0c04784790d3a)))) (q (q (q (w 0x1643a3826511ea 0x14f41a8805b012e 0x41c01d851d0b42 0x1662ea876b01e2) (w 0x1062ea80410df1 0x25a01fc03f0df1 0xfe3a3803f00ea 0x1c7402c81250082)) (q (w 0xec4be80550baa 0x1bf2020c0ef020e 0x23f43588481143a 0x1a8c53687e51052) (w 0x55c43686c31256 0x49402ac53d0d26 0x1cbc39a87150012 0xec28e897d0b42))) (q (q (w 0x168402a4059820e 0x1bba02ac1070a3a 0x8e443784890626 0x11542d986f90932) (w 0xa8c0468343002a 0x1dac38e8055024a 0x25f401d80590baa 0x1c7402a8125007e)) (q (w 0x10402c85d50ed6 0x41c077897d0076 0x6c03a8724802b 0x93c08387350016) (w 0x175404c400b8076 0xdf2005c24f0016 0x217449682a5010a 0x21b41c3892b0916))))) (q (q (q (q (w 0x3c0c5859f0a7a 0x1cd4004805301b2 0xec28e85990aa6 0x2e000800b020e) (w 0x2c2ea824f0131 0x1ca2005c0ef002a 0x15a005c00b0f9e 0x94056400f8042)) (q (w 0x11403080b1005a 0x3c45840158002 0x3e083853d1542 0x1b7c2948a6700e5) (w 0xba4160878d0192 0xaa4158800f03f6 0x3c43b5897d054a 0x2c0b0851d0e6a))) (q (q (w 0x41c3af8351095a 0x438e80ef0b42 0x1f942188664801f 0x227c36686d304a2) (w 0x6e42e804d0156 0x41c29e84ad001e 0x1d7c38e85a10016 0x1bba007c00101de)) (q (w 0x360b6800d05e6 0x3c400682230241 0xa9400880c70df2 0x1cd4078800f0eca) (w 0xba400682228043 0x360788011018e 0x9629d898f03f1 0x354044811105e5)))) (q (q (q (w 0x157424583d50dde 0x59c16880250b8e 0x14742d0800d010e 0x28c00081070ebe) (w 0x1b543ca86b70df2 0x1d94010885d0d9a 0x1d7c0778107001e 0x19ea006c0010e6a)) (q (w 0x863a9800f87ea 0x2c3af851d001a 0x408380ef0b42 0x5c424a829a801b) (w 0x11b4027804b02ca 0x46c034858100fe 0x3422e803106b2 0x12a41ea801e804b))) (q (q (w 0xf0423b87e50916 0x25f4005826d149a 0x11742068009020e 0x3bc395872f001a) (w 0x7ec51b401f8002 0x14f40088025016e 0x3bc083872b0a3a 0x400680310236)) (q (w 0x168400d800a8023 0x6e25681070a7a 0xa9400f80110e49 0x3bc39586f10036) (w 0x54c00685d50002 0x3447b800d0012 0x1c9c28e800e8023 0x41c2d0800b0e56)))))))) (q (q (q (q (w 0x4407785d50002 0xfbc404400d801a 0x22c0538022801f 0x1fa457583df13ca) (w 0x2af4007800503be 0x1bbc008c45b07de 0x6e37c82df05ce 0x7e08386cd0215)) (q (w 0x8e24083d90f3d 0x4c019893510b9 0x171401183790c2a 0xac00c8a050586) (w 0x18c06e801f0f06 0x154c3a3828b003a 0x41c28e80db0b42 0x2c3b580550eca))) (q (q (w 0x3bc4be875f001a 0x9c1be40138002 0xb741118049018e 0x160078011000a) (w 0x1b241728067008d 0x6c3778005041e 0x3439a86f90026 0x168401040058002)) (q (w 0x41c077875f0a3a 0x40058005001f 0x1cbc02a872c800b 0x3bc006897d0e56) (w 0x175400080050012 0xf2001c003000a 0xb3c5528039006a 0x18400387350df2)))) (q (q (q (w 0x2c007800301f2 0x5439a40058002 0x24ac42e86f9054a 0x211428e80030a7a) (w 0x408380050ebe 0x5cc0438014801b 0xc0308735008a 0x1be40068765000a)) (q (w 0xda006c051000b 0x1c04f80170152 0x164c06c806108ba 0x40068003000a) (w 0x164c230807a800f 0x12006c003000a 0x2934017400f8baa 0x1cac392808f0d4a))) (q (q (w 0x1c0068ad7001e 0xc00280d90016 0x1e000810701de 0x10c091802901e5) (w 0x21741528077010a 0x2c217853d1256 0xc00280d900c2 0x3c395851d000e)) (q (w 0x1cb400080ef020e 0x28009001e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h28 h44 h52 h58 h59 h63 h64 h112 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u14 (R u12 Z778 12) 14) 16)
  have u8 := (R u16 (R u14 (R u12 Z788 12) 14) 16)
  have u32 := (R u16 (R u14 (R u12 Z789 12) 14) 16)
  have u48 := (R u16 (R u14 (R u12 Z790 12) 14) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1203 u8 8) u32 32),(R u121 Z2096 121),Z3437⟩,⟨(R (R Z294 u69 69) u78 78),Z1431,(R u14 Z2349 14),Z3721⟩,⟨(R u16 (R u14 Z674 14) 16),Z1725,Z2692,Z3992⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1894 101),(R u121 Z2937 121),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1248 57),Z2150,Z3545⟩,⟨(R u65 Z437 65),(R u85 Z1493 85),(R u128 (R u112 Z2464 112) 128),Z3783⟩,⟨(R u85 (R u65 Z875 65) 85),Z1758,Z2766,(R Z4065 u32 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u63 (R u57 Z3106 57) 63),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1328,Z2215,Z3610⟩,⟨(R u12 Z475 12),Z1553,Z2583,Z3837⟩,⟨Z925,Z1798,Z2813,(R Z4098 u60 60)⟩,⟨(R u85 Z1104 85),Z1983,Z3193,(R u85 Z1104 85)⟩⟩,⟨⟨Z157,Z1370,(R u112 Z2266 112),Z3663⟩,⟨Z550,(R u128 Z1641 128),Z2644,Z3883⟩,⟨Z962,(R (R Z1844 u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z4146⟩,⟨(R u21 Z1143 21),(R u112 Z2046 112),Z3321,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1218,(R u121 Z2109 121),Z3501⟩,⟨Z334,(R Z1441 u76 76),(R Z2380 u78 78),Z3737⟩,⟨(R u16 (R u14 Z686 14) 16),Z1734,Z2699,(R Z4011 u60 60)⟩,⟨Z1017,Z1905,(R u121 Z2943 121),Z1017⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1271 121),(R Z2167 u122 122),Z3566⟩,⟨(R u65 Z447 65),(R u14 Z1510 14),(R u112 (R Z2483 u80 80) 112),Z3789⟩,⟨Z897,Z1765,Z2770,(R Z4069 u32 32)⟩,⟨(R u85 Z1068 85),(R u101 Z1940 101),(R u63 (R u57 Z3118 57) 63),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1338 u122 122),Z2220,Z3635⟩,⟨(R (R Z506 u76 76) u78 78),Z1580,(R Z2592 u122 122),Z3866⟩,⟨Z930,Z1808,Z2838,Z4112⟩,⟨(R u85 Z1108 85),(R u101 Z1995 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u85 Z1108 85)⟩⟩,⟨⟨Z177,Z1388,(R u37 Z2287 37),Z3670⟩,⟨Z556,(R Z1653 u80 80),Z2675,(R (R Z3903 u8 8) u32 32)⟩,⟨Z970,Z1853,(R u128 Z2893 128),Z4154⟩,⟨(R u85 Z1157 85),Z2050,Z3328,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1225,Z2126,Z3512⟩,⟨(R Z352 u69 69),(R u21 Z1461 21),(R (R Z2404 u15 15) u48 48),Z3769⟩,⟨(R Z774 u80 80),Z1750,(R u37 (R u21 Z2720 21) 37),(R Z4035 u32 32)⟩,⟨Z1029,(R u37 Z1910 37),(R u121 Z3028 121),Z1029⟩⟩,⟨⟨(R u65 Z68 65),Z1293,Z2181,Z3572⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1520 14),(R u121 Z2516 121),Z3826⟩,⟨Z903,Z1774,Z2792,(R Z4074 u32 32)⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),(R Z3155 u127 127),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1352,Z2251,Z3651⟩,⟨Z512,Z1587,(R (R Z2616 u52 52) u59 59),Z3875⟩,⟨Z941,Z1814,(R Z2856 u127 127),Z4120⟩,⟨(R u85 Z1112 85),(R u101 Z2000 101),(R u128 (R u112 Z3306 112) 128),(R u85 Z1112 85)⟩⟩,⟨⟨Z186,Z1392,(R u101 Z2320 101),Z3708⟩,⟨(R Z560 u76 76),(R u37 (R u1 Z1678 1) 37),Z2681,(R (R Z3966 u15 15) u32 32)⟩,⟨Z981,Z1866,(R u57 Z2924 57),Z4163⟩,⟨(R u85 Z1167 85),(R u112 Z2057 112),Z3337,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1235,(R (R Z2141 u44 44) u58 58),Z3521⟩,⟨(R Z404 u80 80),(R u85 Z1482 85),(R u112 Z2415 112),Z3776⟩,⟨(R u21 (R u1 Z849 1) 21),Z1754,(R u101 (R u85 Z2746 85) 101),Z4058⟩,⟨Z1037,(R u101 Z1932 101),(R u121 Z3041 121),Z1037⟩⟩,⟨⟨Z87,(R (R Z1314 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3578⟩,⟨(R u14 (R u12 Z471 12) 14),Z1539,(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨Z921,Z1787,Z2803,Z4082⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R (R Z3181 u58 58) u64 64),(R u21 Z1081 21)⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z1364 u28 28) u59 59),Z2257,Z3656⟩,⟨(R u12 Z521 12),(R Z1603 u127 127),Z2639,Z3879⟩,⟨Z946,Z1822,Z2869,(R Z4130 u60 60)⟩,⟨(R u21 Z1131 21),Z2023,(R u128 (R Z3312 u127 127) 128),(R u21 Z1131 21)⟩⟩,⟨⟨Z285,Z1424,Z2335,Z3715⟩,⟨Z657,(R u101 (R u65 Z1704 65) 101),Z2686,(R (R Z3978 u15 15) u60 60)⟩,⟨Z988,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z988⟩,⟨Z1180,(R u57 Z2074 57),Z3401,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1213,(R u121 Z2100 121),Z3439⟩,⟨(R (R Z298 u69 69) u78 78),Z1433,(R u112 Z2356 112),Z3722⟩,⟨(R u16 (R u14 Z682 14) 16),Z1726,Z2693,Z3996⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1895 101),(R u121 Z2938 121),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z61,(R u57 Z1251 57),Z2161,Z3546⟩,⟨(R u65 Z440 65),Z1496,(R u128 (R u112 Z2467 112) 128),Z3784⟩,⟨Z883,Z1760,Z2767,(R Z4066 u32 32)⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),(R u57 Z3111 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1331,Z2217,Z3611⟩,⟨(R u14 Z478 14),(R u63 Z1566 63),(R Z2588 u122 122),Z3840⟩,⟨Z926,Z1799,(R u63 Z2814 63),Z4106⟩,⟨(R u85 Z1105 85),(R u101 Z1985 101),(R Z3209 u122 122),(R u85 Z1105 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1372,(R Z2273 u76 76),Z3665⟩,⟨Z551,Z1643,Z2645,Z3884⟩,⟨Z967,Z1846,(R (R Z2885 u52 52) u64 64),Z4150⟩,⟨(R u21 Z1144 21),Z2047,Z3322,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1219,Z2112,Z3505⟩,⟨Z335,(R Z1445 u76 76),Z2382,Z3752⟩,⟨(R u16 (R u14 Z687 14) 16),Z1735,(R u37 (R u21 Z2710 21) 37),(R Z4012 u60 60)⟩,⟨Z1020,(R u37 Z1906 37),(R u121 Z2944 121),Z1020⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1274 121),(R Z2168 u122 122),Z3568⟩,⟨(R u65 Z450 65),(R u14 Z1517 14),Z2488,Z3791⟩,⟨Z898,Z1770,Z2771,(R Z4071 u32 32)⟩,⟨(R u85 Z1069 85),(R u101 Z1941 101),(R u121 Z3137 121),(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1339 u122 122),Z2221,Z3641⟩,⟨(R (R Z507 u76 76) u78 78),Z1582,(R Z2593 u122 122),Z3868⟩,⟨Z932,Z1810,Z2839,Z4114⟩,⟨(R u85 Z1109 85),(R u101 Z1996 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u85 Z1109 85)⟩⟩,⟨⟨Z179,Z1389,Z2299,Z3677⟩,⟨Z557,(R u37 (R u1 Z1666 1) 37),Z2676,(R Z3905 u8 8)⟩,⟨Z971,Z1856,(R u128 Z2894 128),(R Z4156 u60 60)⟩,⟨(R u85 Z1158 85),(R u112 Z2052 112),Z3331,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1226,Z2135,Z3515⟩,⟨(R Z401 u80 80),Z1470,(R u112 Z2409 112),Z3773⟩,⟨(R Z775 u80 80),Z1751,(R u101 (R u85 Z2736 85) 101),(R Z4047 u60 60)⟩,⟨Z1030,(R u37 Z1911 37),(R u121 Z3029 121),Z1030⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1310 u28 28) u58 58),Z2188,Z3574⟩,⟨(R u12 Z462 12),Z1527,Z2537,Z3827⟩,⟨Z904,Z1775,Z2796,(R Z4075 u32 32)⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),Z3158,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1353,Z2252,Z3652⟩,⟨(R u12 Z515 12),Z1591,(R (R Z2618 u52 52) u59 59),Z3876⟩,⟨Z943,Z1817,Z2859,(R Z4121 u60 60)⟩,⟨Z1128,Z2009,(R u128 (R u112 Z3307 112) 128),Z1128⟩⟩,⟨⟨(R Z188 u76 76),Z1393,(R u101 Z2322 101),Z3710⟩,⟨(R Z562 u76 76),(R u101 (R u65 Z1692 65) 101),Z2682,(R Z3973 u15 15)⟩,⟨Z982,Z1868,(R u57 Z2925 57),(R Z4165 u60 60)⟩,⟨(R u85 Z1168 85),Z2064,Z3338,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1239 57),(R Z2142 u58 58),Z3524⟩,⟨(R Z405 u80 80),(R u85 Z1487 85),(R u112 Z2417 112),Z3778⟩,⟨(R u85 (R u65 Z862 65) 85),Z1755,Z2753,Z4061⟩,⟨Z1039,(R u101 Z1933 101),(R u128 Z3096 128),Z1039⟩⟩,⟨⟨Z88,Z1316,(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨(R u14 (R u12 Z472 12) 14),Z1544,(R (R Z2565 u52 52) u58 58),Z3831⟩,⟨Z922,Z1791,Z2806,Z4090⟩,⟨(R u21 Z1083 21),(R u37 Z1971 37),(R Z3182 u64 64),(R u21 Z1083 21)⟩⟩,⟨⟨Z151,(R (R Z1365 u28 28) u59 59),(R u112 Z2260 112),Z3658⟩,⟨(R u12 Z522 12),Z1634,Z2641,Z3880⟩,⟨Z954,(R (R Z1839 u44 44) u52 52),Z2875,Z4141⟩,⟨(R u21 Z1133 21),(R u112 Z2042 112),Z3317,(R u21 Z1133 21)⟩⟩,⟨⟨Z286,Z1425,(R u14 Z2339 14),Z3716⟩,⟨(R (R Z665 u69 69) u78 78),Z1712,Z2687,(R Z3979 u15 15)⟩,⟨Z989,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z989⟩,⟨Z1182,(R u57 Z2076 57),Z3432,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1215,(R u121 Z2102 121),Z3488⟩,⟨Z331,Z1435,(R u112 Z2366 112),Z3724⟩,⟨(R u16 (R u14 Z683 14) 16),Z1727,Z2696,Z4004⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1898 101),(R u121 Z2940 121),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1265 121),(R Z2164 u122 122),Z3563⟩,⟨(R u65 Z441 65),Z1500,(R u128 (R u112 Z2469 112) 128),Z3786⟩,⟨Z894,Z1761,Z2768,(R Z4067 u32 32)⟩,⟨(R u85 Z1062 85),(R u101 Z1938 101),(R u57 Z3112 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1336 u122 122),Z2218,Z3620⟩,⟨Z495,(R u63 Z1571 63),(R Z2589 u122 122),Z3854⟩,⟨Z927,Z1800,(R u63 Z2815 63),Z4110⟩,⟨(R u85 Z1106 85),(R u101 Z1986 101),(R u63 Z3231 63),(R u85 Z1106 85)⟩⟩,⟨⟨Z173,Z1375,(R u37 Z2278 37),Z3666⟩,⟨Z554,(R u128 Z1647 128),Z2646,Z3886⟩,⟨Z968,Z1847,(R u128 Z2887 128),(R Z4151 u60 60)⟩,⟨Z1154,(R u112 Z2048 112),Z3325,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1221,Z2117,Z3508⟩,⟨Z336,Z1447,(R u63 Z2394 63),Z3756⟩,⟨(R Z772 u80 80),Z1737,(R u37 (R u21 Z2716 21) 37),(R Z4019 u32 32)⟩,⟨Z1023,(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122),Z1023⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1277 121),(R Z2169 u122 122),Z3569⟩,⟨Z455,Z1518,(R u57 Z2490 57),Z3816⟩,⟨Z900,Z1771,Z2776,(R Z4072 u32 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1957,(R u121 Z3138 121),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1340 u122 122),Z2222,Z3644⟩,⟨(R (R Z508 u76 76) u78 78),Z1584,Z2594,Z3873⟩,⟨Z934,Z1811,Z2851,Z4116⟩,⟨(R u85 Z1110 85),(R u101 Z1997 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u85 Z1110 85)⟩⟩,⟨⟨Z180,Z1390,(R u101 Z2310 101),Z3680⟩,⟨Z558,(R u37 (R u1 Z1672 1) 37),Z2677,(R Z3907 u8 8)⟩,⟨Z972,Z1859,(R u128 Z2900 128),(R Z4157 u60 60)⟩,⟨(R u85 Z1159 85),(R u112 Z2054 112),Z3333,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,(R (R Z2138 u44 44) u58 58),Z3517⟩,⟨Z402,(R u85 Z1475 85),(R u112 Z2412 112),Z3774⟩,⟨(R u21 (R u1 Z836 1) 21),Z1752,(R u101 (R u85 Z2742 85) 101),(R Z4050 u32 32)⟩,⟨Z1031,(R u37 Z1913 37),(R u121 Z3039 121),Z1031⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1311 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3575⟩,⟨(R u12 Z463 12),Z1533,Z2541,Z3828⟩,⟨Z908,Z1782,Z2798,(R (R Z4076 u32 32) u60 60)⟩,⟨(R u21 Z1079 21),(R u37 Z1961 37),(R (R Z3179 u58 58) u64 64),(R u21 Z1079 21)⟩⟩,⟨⟨Z141,Z1358,(R u112 Z2254 112),Z3653⟩,⟨(R u12 Z516 12),Z1596,(R (R Z2619 u52 52) u59 59),Z3877⟩,⟨Z944,Z1818,Z2862,Z4125⟩,⟨Z1129,Z2011,(R u128 (R u112 Z3309 112) 128),Z1129⟩⟩,⟨⟨(R Z189 u76 76),Z1421,Z2325,Z3712⟩,⟨(R u16 (R u12 Z576 12) 16),(R u101 (R u65 Z1698 65) 101),Z2683,(R Z3974 u15 15)⟩,⟨Z983,Z1869,(R u57 Z2926 57),Z983⟩,⟨(R u85 Z1170 85),(R u57 Z2067 57),Z3339,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),(R (R Z2143 u44 44) u58 58),Z3525⟩,⟨Z429,(R u85 Z1488 85),Z2421,Z3780⟩,⟨(R u85 (R u65 Z868 65) 85),Z1756,Z2764,(R Z4062 u60 60)⟩,⟨Z1040,(R u101 Z1934 101),(R u128 Z3097 128),Z1040⟩⟩,⟨⟨(R u1 Z92 1),Z1325,Z2205,Z3591⟩,⟨(R u12 Z473 12),(R Z1550 u78 78),(R (R Z2567 u52 52) u58 58),Z3833⟩,⟨Z923,Z1796,(R u63 Z2811 63),Z4095⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),(R Z3183 u58 58),(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1366 u28 28) u59 59),(R u112 Z2261 112),Z3660⟩,⟨Z528,(R u128 Z1636 128),Z2642,Z3881⟩,⟨Z956,(R (R Z1842 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z4144⟩,⟨(R u21 Z1140 21),Z2043,Z3318,(R u21 Z1140 21)⟩⟩,⟨⟨Z289,Z1427,Z2346,Z3718⟩,⟨(R (R Z668 u69 69) u78 78),Z1723,Z2688,(R Z3987 u32 32)⟩,⟨Z990,(R u101 Z1890 101),(R u121 Z2935 121),Z990⟩,⟨Z1189,(R u57 Z2080 57),Z3433,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1216,(R u121 Z2106 121),Z3491⟩,⟨Z332,Z1438,(R u112 Z2367 112),Z3733⟩,⟨(R u16 (R u14 Z684 14) 16),Z1728,Z2698,Z4008⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1268 121),(R Z2166 u122 122),Z3564⟩,⟨(R u65 Z443 65),Z1507,(R u128 (R u112 Z2475 112) 128),Z3787⟩,⟨Z895,Z1763,Z2769,(R Z4068 u32 32)⟩,⟨(R u85 Z1066 85),(R u101 Z1939 101),(R u63 (R u57 Z3117 57) 63),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1337 u122 122),Z2219,Z3632⟩,⟨Z505,(R (R Z1574 u15 15) u32 32),(R Z2591 u122 122),Z3861⟩,⟨Z929,Z1801,(R u63 Z2824 63),(R Z4111 u60 60)⟩,⟨(R u85 Z1107 85),(R u101 Z1987 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u85 Z1107 85)⟩⟩,⟨⟨Z174,Z1384,(R u37 Z2281 37),Z3668⟩,⟨Z555,(R u128 Z1650 128),Z2674,(R Z3899 u8 8)⟩,⟨Z969,Z1848,Z2888,Z4152⟩,⟨(R u85 Z1156 85),Z2049,Z3327,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1222,Z2124,Z3509⟩,⟨Z344,(R u21 Z1449 21),(R u63 Z2399 63),Z3763⟩,⟨(R Z773 u80 80),Z1749,(R u37 (R u21 Z2719 21) 37),(R Z4031 u60 60)⟩,⟨Z1028,(R u37 Z1908 37),(R u121 Z3027 121),Z1028⟩⟩,⟨⟨(R u65 Z67 65),Z1288,Z2170,Z3570⟩,⟨Z459,(R u14 Z1519 14),Z2511,Z3823⟩,⟨Z901,Z1773,Z2791,(R Z4073 u32 32)⟩,⟨Z1076,Z1958,(R u121 Z3150 121),Z1076⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R u112 Z2250 112),Z3645⟩,⟨(R (R Z511 u76 76) u78 78),Z1585,(R (R Z2615 u52 52) u59 59),Z3874⟩,⟨Z936,Z1813,(R Z2853 u127 127),Z4117⟩,⟨(R u85 Z1111 85),(R u101 Z1998 101),(R u128 (R u112 Z3302 112) 128),(R u85 Z1111 85)⟩⟩,⟨⟨Z183,Z1391,(R u101 Z2316 101),Z3707⟩,⟨(R Z559 u76 76),(R u37 (R u1 Z1677 1) 37),Z2679,(R (R Z3915 u8 8) u60 60)⟩,⟨Z980,Z1865,(R u57 Z2923 57),(R Z4162 u60 60)⟩,⟨(R u85 Z1166 85),(R u112 Z2055 112),Z3335,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1230,(R (R Z2140 u44 44) u58 58),Z3519⟩,⟨(R Z403 u80 80),(R u85 Z1481 85),(R u112 Z2413 112),Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),Z1753,(R u101 (R u85 Z2745 85) 101),Z4057⟩,⟨Z1036,Z1931,(R u121 Z3040 121),Z1036⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1312 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3577⟩,⟨(R u14 (R u12 Z470 12) 14),Z1537,(R (R Z2562 u52 52) u58 58),Z3829⟩,⟨Z920,Z1785,Z2802,(R Z4077 u32 32)⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),(R (R Z3180 u58 58) u64 64),(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1363 u28 28) u59 59),(R u112 Z2255 112),Z3654⟩,⟨(R u12 Z520 12),(R Z1601 u127 127),Z2630,Z3878⟩,⟨Z945,Z1819,Z2863,Z4129⟩,⟨(R u21 Z1130 21),Z2017,(R u128 (R u112 Z3310 112) 128),(R u21 Z1130 21)⟩⟩,⟨⟨(R Z191 u76 76),Z1422,Z2329,Z3713⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2685,(R Z3977 u15 15)⟩,⟨Z985,Z1870,(R u57 Z2927 57),Z985⟩,⟨(R u85 Z1171 85),(R u57 Z2070 57),Z3341,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),Z2148,Z3540⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),Z2426,Z3782⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,Z2765,Z4063⟩,⟨Z1041,(R u101 Z1935 101),(R Z3102 u122 122),Z1041⟩⟩,⟨⟨(R u1 Z103 1),Z1326,Z2211,Z3608⟩,⟨(R u12 Z474 12),(R Z1551 u78 78),Z2580,Z3835⟩,⟨Z924,Z1797,Z2812,(R Z4097 u60 60)⟩,⟨(R u85 Z1103 85),(R u37 Z1974 37),(R (R Z3184 u58 58) u64 64),(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z156 12),Z1369,Z2263,Z3661⟩,⟨Z532,(R u128 Z1639 128),Z2643,Z3882⟩,⟨Z959,(R (R Z1843 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),(R Z4145 u60 60)⟩,⟨(R u21 Z1141 21),Z2044,Z3319,(R u21 Z1141 21)⟩⟩,⟨⟨Z292,Z1429,(R u14 Z2348 14),Z3719⟩,⟨(R u16 (R u14 Z672 14) 16),Z1724,Z2689,(R Z3988 u32 32)⟩,⟨(R Z1010 u28 28),(R u101 Z1891 101),(R u121 Z2936 121),(R Z1010 u28 28)⟩,⟨Z1195,(R u121 Z2093 121),Z3436,Z1195⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
