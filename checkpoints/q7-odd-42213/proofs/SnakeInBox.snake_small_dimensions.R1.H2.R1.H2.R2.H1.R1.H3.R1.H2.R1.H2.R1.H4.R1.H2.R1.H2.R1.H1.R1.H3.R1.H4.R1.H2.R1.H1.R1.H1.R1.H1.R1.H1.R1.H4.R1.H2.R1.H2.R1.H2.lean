import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2625242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 122608365592719) (lf 138552693194836) (lf 122608365592719) (lf 122608365592719)) (lf 4362592303) (lf 6376054863)) (node (node (lf 10268778631) (lf 3440993) (lf 10268778631) (lf 10268778631)) (lf 125905692598437) (lf 15503777927) (lf 843817)) (node (node (lf 29138736029715) (lf 10201096216) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 13893165199) (lf 1859795)) (node (node (lf 18143619751945) (lf 1925283) (lf 18143619751945) (lf 18143619751945)) (lf 1581225) (lf 14832853203) (lf 141304157438144))) (node (node (node (lf 872488965) (lf 3211583) (lf 872488965) (lf 872488965)) (node (lf 53330676293663) (lf 15772450916) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779502624) (lf 1585320401457348688)) (node (node (lf 86321394720901) (lf 3391859) (lf 86321394720901) (lf 86321394720901)) (lf 127004935774343) (lf 745551) (lf 8389501005)) (node (node (lf 117108257235091) (lf 105563585773596) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715618958) (lf 1008921229322190992) (lf 2040055)) (node (node (lf 102814874558611) (lf 136350717116456) (lf 102814874558611) (lf 102814874558611)) (lf 4228358203) (lf 53332555767885) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (lf 88521357598865) (lf 581699) (lf 1859683)) (node (node (lf 113811198828687) (lf 3539325) (lf 113811198828687) (lf 113811198828687)) (lf 876591) (lf 5436448781) (lf 7449927727)) (node (node (lf 7822230220957885309060) (lf 13087522846) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751733905) (lf 1531274456545771588) (lf 16846119099)) (node (node (lf 103914654638235) (lf 116561118134336) (lf 103914654638235) (lf 103914654638235)) (lf 68723570860085) (lf 123709890977949) (lf 3277079))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (lf 319523) (lf 14295801989) (lf 1099004218327990436)) (node (node (lf 1204243) (lf 13087408144) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 118208171548823) (lf 1597475) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136125476) (lf 1540278906820018198) (lf 9445872513900345000124)) (node (node (lf 8117414157133615939724) (lf 15302418532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021045) (lf 9298167940976811278492) (lf 3522845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8191210140627843104910) (lf 14362173526) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 11732417495893935505438) (lf 123710025195735)) (node (node (lf 9731907717) (lf 3539297) (lf 9731907717) (lf 9731907717)) (lf 125906229436549) (lf 8486466157489704943750) (lf 8120999977)) (node (node (lf 15944596496389) (lf 123155503644696) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 1712209) (lf 16980582645)) (node (node (lf 1261025489527685128) (lf 16912769148) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 2039977) (lf 16846151899) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 35736342732817) (lf 15772467302) (lf 35736342732817) (lf 35736342732817)) (lf 1441187619047604256) (lf 1585320401323032608)) (node (node (lf 112710479093893) (lf 3424633) (lf 112710479093893) (lf 112710479093893)) (lf 8486285992611741450374) (lf 1695949) (lf 110016824868412175078228012)) (node (node (lf 86321931657349) (lf 123155772080156) (lf 86321931657349) (lf 86321931657349)) (lf 4362477615) (lf 5704933395) (lf 2039929)) (node (node (lf 120409073901723) (lf 13087703092) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665754) (lf 53332555702301) (lf 3178761))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (lf 123708011454623) (lf 1630403) (lf 1876069)) (node (node (lf 44533509398537) (lf 3441023) (lf 44533509398537) (lf 44533509398537)) (lf 1433773) (lf 7315628109) (lf 131407344681134)) (node (node (lf 17044108140551) (lf 125354929586206) (lf 17044108140551) (lf 17044108140551)) (lf 3557187603) (lf 1531274456545656852) (lf 1711436586065690716)) (node (node (lf 103914386186381) (lf 126456722931776) (lf 103914386186381) (lf 103914386186381)) (lf 35738221912093) (lf 123709890928845) (lf 3408153))) (node (node (node (lf 13355901063) (lf 3539287) (lf 13355901063) (lf 13355901063)) (lf 1368227) (lf 125907840311429) (lf 13208364209366475784230)) (node (node (lf 3422773267) (lf 125353990062096) (lf 3422773267) (lf 3422773267)) (lf 11879686309) (lf 7449747535) (lf 2023669)) (node (node (lf 10671546515) (lf 14228414548) (lf 10671546515) (lf 10671546515)) (lf 12685058213) (lf 1108007568553951382) (lf 8255168575)) (node (node (lf 52231030448159) (lf 1597547) (lf 52231030448159) (lf 52231030448159)) (lf 106115557073053) (lf 53332690034775) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 18144022470681) (lf 125359358771296) (lf 18144022470681) (lf 18144022470681)) (lf 12953575583) (lf 123710025097375)) (node (node (lf 10268844169) (lf 3539303) (lf 10268844169) (lf 10268844169)) (lf 8412526040113556504708) (lf 14027366537) (lf 876643)) (node (node (lf 46730922074117) (lf 15771828248) (lf 46730922074117) (lf 46730922074117)) (lf 11879702671) (lf 6510223377) (lf 16980549861)) (node (node (lf 720660063086346376) (lf 13087604776) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148088985) (lf 9224371956933029675162) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 53328528744465) (lf 16644923512) (lf 53328528744465) (lf 53328528744465)) (lf 12953559217) (lf 141302345474257)) (node (node (lf 87420906365063) (lf 3539321) (lf 87420906365063) (lf 87420906365063)) (lf 10920688686960707141640) (lf 1695939) (lf 139104127393965)) (node (node (lf 117110136316053) (lf 136349911810076) (lf 117110136316053) (lf 117110136316053)) (lf 35737416572945) (lf 14698586323) (lf 2056315)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 16845889723) (lf 68725718556701) (lf 3293453))) (node (node (node (lf 4764852231) (lf 3342667) (lf 4764852231) (lf 4764852231)) (lf 123705863938193) (lf 55531042086981) (lf 6778560549)) (node (node (lf 97316510998665) (lf 83572547584016) (lf 97316510998665) (lf 97316510998665)) (lf 1433763) (lf 14832771277) (lf 909393)) (node (node (lf 10256524826167014998022) (lf 138549069316126) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1532083) (lf 1098999269653364884) (lf 14020088513050138345532)) (node (node (lf 121506840682645) (lf 138551351017536) (lf 121506840682645) (lf 121506840682645)) (lf 68723570810925) (lf 123709890863261) (lf 3522841))) (node (node (node (lf 13745036271623) (lf 3277149) (lf 13745036271623) (lf 13745036271623)) (lf 29140078370853) (lf 56630687948871) (lf 1108016365720846502)) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 7449862223) (lf 2007219)) (node (node (lf 118208171532423) (lf 15033720928) (lf 118208171532423) (lf 118208171532423)) (lf 1564839) (lf 1794139) (lf 210014103650366)) (node (node (lf 86441664234464075638292494) (lf 16913031292) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 139100905971885) (lf 6510338135) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3178813) (lf 1335443) (lf 1335443)) (node (lf 18144022437905) (lf 136354475212896) (lf 18144022437905) (lf 18144022437905)) (lf 1581121) (lf 1008928926708908190)) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (lf 96218610196615) (lf 13289160840) (lf 1925347)) (node (node (lf 46732801122309) (lf 10469269532) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 15101206733) (lf 16443547829)) (node (node (lf 10404369013426501148690) (lf 125355600674856) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711688361) (lf 53332555816989) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (lf 88521357631641) (lf 17248559281) (lf 1153045214564941984)) (node (node (lf 113810124972175) (lf 3391869) (lf 113810124972175) (lf 113810124972175)) (lf 368675) (lf 1679437) (lf 909415)) (node (node (lf 117110136283269) (lf 92369580261406) (lf 117110136283269) (lf 117110136283269)) (lf 97318524493969) (lf 14698569875) (lf 1007707)) (node (node (lf 85837127537679366701088780) (lf 136351522422836) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1548349) (lf 105181121531399715726917660) (lf 3522835))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (lf 123708011454609) (lf 14295867589) (lf 130307497681061)) (node (node (lf 7674638247921714299016) (lf 10939924496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1417261) (lf 13758931085) (lf 663601)) (node (node (lf 10268893331) (lf 12080930868) (lf 10268893331) (lf 10268893331)) (lf 33538661834789) (lf 1761367) (lf 141304224653533)) (node (node (lf 121508719730829) (lf 14362894422) (lf 121508719730829) (lf 121508719730829)) (lf 95509714816837451367415836) (lf 139103053717661) (lf 3293467))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 55528894341157) (lf 15503843527) (lf 843877)) (node (node (lf 14161240211) (lf 10939990040) (lf 14161240211) (lf 14161240211)) (lf 15906349229) (lf 16040730831) (lf 2023603)) (node (node (lf 1253401) (lf 15436374118) (lf 1253401) (lf 1253401)) (lf 1581237) (lf 6376087635) (lf 141303956119745)) (node (node (lf 88521357615255) (lf 126458065109076) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808194401697964) (lf 6510338079) (lf 3506473))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 7010483411371519295630) (lf 123159664394326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4362592287) (lf 6376054815)) (node (node (lf 11342520455) (lf 3473761) (lf 11342520455) (lf 11342520455)) (lf 125906229469349) (lf 127008023109831) (lf 8121016361)) (node (node (lf 46730922074131) (lf 13087473688) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 16040845519) (lf 1859763)) (node (node (lf 10330320810210796666888) (lf 16643981347) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1581209) (lf 16846135515) (lf 141303889002688))) (node (node (node (lf 1409359877) (lf 3309887) (lf 1409359877) (lf 1409359877)) (node (lf 18143888220177) (lf 136354743648356) (lf 18143888220177) (lf 18143888220177)) (lf 1441187619047702576) (lf 1585320401457348640)) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 11745419399) (lf 876623) (lf 8389500973)) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 1728595) (lf 16577781975)) (node (node (lf 120407060603027) (lf 138549740404776) (lf 120407060603027) (lf 120407060603027)) (lf 4094124059) (lf 68725987057749) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (lf 123705863954585) (lf 680003) (lf 106993846205060452603936802)) (node (node (lf 927837190414786694) (lf 3359103) (lf 927837190414786694) (lf 927837190414786694)) (lf 483363) (lf 6241755205) (lf 131407143362735)) (node (node (lf 1237015) (lf 116558836432926) (lf 1237015) (lf 1237015)) (lf 864788446912544936) (lf 1531274456545771540) (lf 1135045110511911098)) (node (node (lf 86322065875085) (lf 117660629778496) (lf 86322065875085) (lf 86322065875085)) (lf 35738221977645) (lf 139103053766869) (lf 3293463))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (lf 417827) (lf 15369543813) (lf 9003074083391570215076)) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 1695823) (lf 811059)) (node (node (lf 10268893319) (lf 1335363) (lf 10268893319) (lf 10268893319)) (lf 1387141674136125460) (lf 1540282755446259734) (lf 9445872513899808129212)) (node (node (lf 8117414155484147122316) (lf 15435874371) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843072142) (lf 15772336214) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12953575611) (lf 123710025195679)) (node (node (lf 10268778629) (lf 3228003) (lf 10268778629) (lf 10268778629)) (lf 6641602578041397330052) (lf 14027382981) (lf 991273)) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (lf 7449468943) (lf 6510223439) (lf 16712114405)) (node (node (lf 1261025489527668744) (lf 98967321215016) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 2039961) (lf 14967070875) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777233) (lf 136354877866086) (lf 53328528777233) (lf 53328528777233)) (lf 1441187618913386528) (lf 141302345490653)) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (lf 1384489) (lf 1679555) (lf 139104127590605)) (node (node (lf 99516339658901) (lf 125354795368476) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 6107619411) (lf 3080313)) (node (node (lf 837756402579759250) (lf 116560312827956) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819341499) (lf 68725987057693) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3244363) (lf 1543577607) (lf 1543577607)) (lf 88521223381137) (lf 1728707) (lf 59930162520133)) (node (node (lf 82209907429028706310520840) (lf 3473791) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1417379) (lf 7315496973) (lf 909421)) (node (node (lf 47830836387863) (lf 126454441230366) (lf 47830836387863) (lf 47830836387863)) (lf 11289668610479358230546) (lf 121510330671253) (lf 1711436586065690684)) (node (node (lf 121506572230797) (lf 12885778496) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311917) (lf 139103322218709) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 125908377182341) (lf 127008828350631)) (node (node (lf 82814444134824463330082835) (lf 126453501706256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685025453) (lf 5436465167) (lf 2056437)) (node (node (lf 118208171532435) (lf 14362001443) (lf 118208171532435) (lf 118208171532435)) (lf 12148056213) (lf 1108003719927611542) (lf 210014909087838)) (node (node (lf 34636696838159) (lf 16643981379) (lf 34636696838159) (lf 34636696838159)) (lf 139101174472877) (lf 6510338139) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 18144022470673) (lf 126458870415456) (lf 18144022470673) (lf 18144022470673)) (lf 106115691307167) (lf 122610245099679)) (node (node (lf 11342585993) (lf 3178861) (lf 11342585993) (lf 11342585993)) (lf 1368103) (lf 13960265924) (lf 1007723)) (node (node (lf 46732801155093) (lf 136349643374616) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 15101206735) (lf 16980549845)) (node (node (lf 10404224882845128286226) (lf 116559507521576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711590057) (lf 1810525) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293657) (lf 16912449643) (lf 53330676293657) (lf 53330676293657)) (lf 12953559201) (lf 141302345474209)) (node (node (lf 96216999387271) (lf 3187075) (lf 96216999387271) (lf 96216999387271)) (lf 11342766245) (lf 1794255) (lf 1067481769849749676)) (node (node (lf 99516339626117) (lf 138548935098396) (lf 99516339626117) (lf 99516339626117)) (lf 4362477609) (lf 14295916691) (lf 1024123)) (node (node (lf 51129237069845) (lf 126455917625396) (lf 51129237069845) (lf 51129237069845)) (lf 12550824091) (lf 68725718491165) (lf 3326221))) (node (node (node (lf 2617434119) (lf 3490125) (lf 2617434119) (lf 2617434119)) (lf 123708011454621) (lf 46734412128261) (lf 59930162274341)) (node (node (lf 114908697043081) (lf 85771570872336) (lf 114908697043081) (lf 114908697043081)) (lf 1532079) (lf 15906513101) (lf 909361)) (node (node (lf 10256777027746147745798) (lf 11274616867) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1466515) (lf 1098995421161226388) (lf 1711436585126035516)) (node (node (lf 103914386137229) (lf 14227767363) (lf 103914386137229) (lf 103914386137229)) (lf 68723570810909) (lf 139103322218653) (lf 3162395))) (node (node (node (lf 22541666164743) (lf 3293533) (lf 22541666164743) (lf 22541666164743)) (lf 29139809902597) (lf 56630687883271) (lf 1108012517094375590)) (node (node (lf 14161191059) (lf 85772107743256) (lf 14161191059) (lf 14161191059)) (lf 11611185293) (lf 100949364644900102929432590) (lf 2056439)) (node (node (lf 14429708439) (lf 15301640227) (lf 14429708439) (lf 14429708439)) (lf 1564823) (lf 6376104027) (lf 141304224751841)) (node (node (lf 86441664369572614550798358) (lf 117661971955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971869) (lf 53332690001951) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 35736342749209) (lf 138553498501216) (lf 35736342749209) (lf 35736342749209)) (lf 35738356260913) (lf 1843297)) (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (lf 127005338443943) (lf 13960265864) (lf 2056427)) (node (node (lf 83417800140907063963435012) (lf 10940022812) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226767) (lf 14027432081) (lf 16443416757)) (node (node (lf 87421711769747) (lf 126455112319016) (lf 87421711769747) (lf 87421711769747)) (lf 16711688345) (lf 68725718605909) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (lf 88521357631633) (lf 17248559265) (lf 9445746397716005126304)) (node (node (lf 113811198713999) (lf 3416479) (lf 113811198713999) (lf 113811198713999)) (lf 483373) (lf 5436448837) (lf 909391)) (node (node (lf 6641530511650192507012) (lf 98966650126366) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783057) (lf 8043744303020015894674) (lf 1007675)) (node (node (lf 85837127663781805736280084) (lf 138550545711156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026805) (lf 105181121517887267174711324) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (lf 7084274890716363292816) (lf 15369609413) (lf 1099008066820260036)) (node (node (lf 7674638256168252850316) (lf 92368640737296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703013) (lf 15906611405) (lf 1657385143260282928)) (node (node (lf 118207768879251) (lf 12885426211) (lf 118207768879251) (lf 118207768879251)) (lf 33538661834773) (lf 52232641372183) (lf 141304224653501)) (node (node (lf 6936696433977169445004) (lf 15033172035) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187741) (lf 139103053652125) (lf 3326235))) (node (node (node (lf 9740061023700435124228) (lf 3342687) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 55528894275589) (lf 13893165191) (lf 8121016421)) (node (node (lf 7748434236364146507923) (lf 92369177608216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218125) (lf 14027448463) (lf 2056419)) (node (node (lf 18143619768341) (lf 876579) (lf 18143619768341) (lf 18143619768341)) (lf 1482921) (lf 8255135771) (lf 141304157634784)) (node (node (lf 87421577519247) (lf 14227955796) (lf 87421577519247) (lf 87421577519247)) (lf 1564735) (lf 6376087639) (lf 3522857))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 8191075032088930599054) (lf 125358687682646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4228341791) (lf 6375989279)) (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (lf 125905424130181) (lf 118211393151111) (lf 991333)) (node (node (lf 29139004465171) (lf 116558433779736) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 16040714383) (lf 1728691)) (node (node (lf 1261025489527685140) (lf 16644333688) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 2040001) (lf 14832853147) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3326271) (lf 2483101701) (lf 2483101701)) (node (lf 35736342732825) (lf 138553766936676) (lf 35736342732825) (lf 35736342732825)) (lf 1441187619047702560) (lf 12986944728738600452128)) (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (lf 15503581351) (lf 876635) (lf 68726792429645)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 5839167571) (lf 2023655)) (node (node (lf 102815008776339) (lf 105565196386356) (lf 102815008776339) (lf 102815008776339)) (lf 4228341787) (lf 53332555767837) (lf 3358983))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (lf 106113677910161) (lf 811075) (lf 15504023779)) (node (node (lf 927837191354310790) (lf 3383707) (lf 927837191354310790) (lf 927837191354310790)) (lf 876603) (lf 7315497029) (lf 131407344877774)) (node (node (lf 17044108140563) (lf 117658348077086) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 103914386186389) (lf 123158187999296) (lf 103914386186389) (lf 103914386186389)) (lf 35738221977629) (lf 121510733455517) (lf 3326231))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (lf 811043) (lf 125908377247941) (lf 1099008066820014244)) (node (node (lf 1812127763) (lf 117657408552976) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 5436465223) (lf 679987)) (node (node (lf 118207768879239) (lf 1597603) (lf 118207768879239) (lf 118207768879239)) (lf 1387137825643986964) (lf 1108007568553951430) (lf 9335178535360133824700)) (node (node (lf 8117414157133615890572) (lf 15436636262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 136353804124246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691405471) (lf 123710025162959)) (node (node (lf 11342520453) (lf 3391845) (lf 11342520453) (lf 11342520453)) (lf 8412490009117514285188) (lf 13356277897) (lf 893035)) (node (node (lf 46731190542357) (lf 126454038577176) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 53331750412305) (lf 16712114389)) (node (node (lf 10805780629) (lf 105564391079976) (lf 10805780629) (lf 10805780629)) (lf 12953493673) (lf 14698569883) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 12953575601) (lf 141302345490641)) (node (node (lf 918828892453732493) (lf 3473785) (lf 918828892453732493) (lf 918828892453732493)) (lf 26940786647049) (lf 1794253) (lf 139104127590573)) (node (node (lf 117108525703317) (lf 126454307012636) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 5839151123) (lf 17249018101)) (node (node (lf 981886983818403986) (lf 117659824472116) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107379) (lf 68725718556749) (lf 3293449))) (node (node (node (lf 4764803079) (lf 3260747) (lf 4764803079) (lf 4764803079)) (lf 123705863938201) (lf 1859779) (lf 55531981545509)) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532077) (lf 100344827939109294114897932) (lf 7449976913)) (node (node (lf 47830433718279) (lf 10604077086) (lf 47830433718279) (lf 47830433718279)) (lf 1482931) (lf 1098999269653364932) (lf 1711436586065559612)) (node (node (lf 88521223348365) (lf 15772155968) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311901) (lf 123709890928797) (lf 3473689))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1859747) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 10134659219) (lf 9664552976) (lf 10134659219) (lf 10134659219)) (lf 11879686285) (lf 6375989319) (lf 2007267)) (node (node (lf 14429642899) (lf 14362632278) (lf 14429642899) (lf 14429642899)) (lf 9002857884217955877012) (lf 1108007568553853078) (lf 210014909087806)) (node (node (lf 52228882882575) (lf 16644595832) (lf 52228882882575) (lf 52228882882575)) (lf 139101174472861) (lf 53332690034719) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 35736342749213) (lf 15033262176) (lf 35736342749213) (lf 35736342749213)) (lf 12819325087) (lf 122609976598687)) (node (node (lf 11342651529) (lf 3309933) (lf 11342651529) (lf 11342651529)) (lf 10847144907794593103878) (lf 114362498449544) (lf 1941739)) (node (node (lf 29139004465157) (lf 138548666662936) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 14027448465) (lf 16980549813)) (node (node (lf 10404369013426501156891) (lf 117659019165736) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711590041) (lf 53332555817045) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293649) (lf 16913358972) (lf 53330676293649) (lf 53330676293649)) (lf 17248559293) (lf 1153045214564942032)) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (lf 792726454291169416) (lf 1794243) (lf 1135037413930401964)) (node (node (lf 117108525670533) (lf 10603487262) (lf 117108525670533) (lf 117108525670533)) (lf 3288670225) (lf 14698602707) (lf 8389615707)) (node (node (lf 33537319477269) (lf 12080472116) (lf 33537319477269) (lf 33537319477269)) (lf 16845856923) (lf 105180088500219139439820828) (lf 3522833))) (node (node (node (lf 4764917767) (lf 3359055) (lf 4764917767) (lf 4764917767)) (lf 123705863905425) (lf 55531042021381) (lf 13134568224772871192612)) (node (node (lf 6493974569610265067656) (lf 86871082516496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532067) (lf 14832738501) (lf 7449747505)) (node (node (lf 10256777031044682629126) (lf 11275624488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824083) (lf 9003002017000365523092) (lf 141304224768237)) (node (node (lf 121506572181645) (lf 14228676692) (lf 121506572181645) (lf 121506572181645)) (lf 68723570745373) (lf 139103053717709) (lf 3195163))) (node (node (node (lf 13745036271621) (lf 3342685) (lf 13745036271621) (lf 13745036271621)) (lf 55528894308389) (lf 12027736546106338197510) (lf 1108016365720617126)) (node (node (lf 10403111059) (lf 86871619387416) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 14027448519) (lf 2023651)) (node (node (lf 14429642887) (lf 15302156388) (lf 14429642887) (lf 14429642887)) (lf 1368215) (lf 6241869907) (lf 141304224751809)) (node (node (lf 86441664369572614550798350) (lf 123159530176596) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905906333) (lf 6510338127) (lf 3424553)))) (node (node (node (node (lf 873787397950718084) (lf 3309885) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53328528793625) (lf 126459138850916) (lf 53328528793625) (lf 53328528793625)) (lf 35738356260897) (lf 53332690051153)) (node (node (lf 42333143932933) (lf 3539313) (lf 42333143932933) (lf 42333143932933)) (lf 11342766215) (lf 13960249480) (lf 1941613)) (node (node (lf 86321931657363) (lf 92369446043676) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 123709085556881) (lf 16712130791)) (node (node (lf 102815008792731) (lf 11275165736) (lf 102815008792731) (lf 102815008792731)) (lf 16711491737) (lf 51133398294557) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (lf 106113677910173) (lf 9445602264933595480224) (lf 1153045214564843680)) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (lf 876589) (lf 6241787981) (lf 909359)) (node (node (lf 7822230220957885309074) (lf 105563719991326) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97318390276241) (lf 1744981) (lf 16980599003)) (node (node (lf 85837127663781805736230924) (lf 12885450816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026781) (lf 123709890978005) (lf 3211543))) (node (node (node (lf 11208302727) (lf 3490133) (lf 11208302727) (lf 11208302727)) (lf 1335331) (lf 13758931077) (lf 1099008066820260004)) (node (node (lf 7674638256168252850312) (lf 98965710602256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094042157) (lf 14832738445) (lf 1007699)) (node (node (lf 87421443301511) (lf 12886237248) (lf 87421443301511) (lf 87421443301511)) (lf 33538661720085) (lf 1540282755446358086) (lf 9445872513900345131228)) (node (node (lf 8117288054694580748428) (lf 15033983072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472891) (lf 9298167940976811344076) (lf 3440925))) (node (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (lf 88255274378863047984037892) (lf 15503909063) (lf 6913040425)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 14966972615) (lf 2056403)) (node (node (lf 13745439023113) (lf 1925155) (lf 13745439023113) (lf 13745439023113)) (lf 1482905) (lf 104576584825608357357961242) (lf 141304157634752)) (node (node (lf 122606218076303) (lf 15772319828) (lf 122606218076303) (lf 122606218076303)) (lf 35738356244511) (lf 52232909938719) (lf 3162411))))) (node (node (node (node (node (lf 286727) (lf 3326251) (lf 286727) (lf 286727)) (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228243487) (lf 105784551419033653416149022)) (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (lf 125906229502117) (lf 127008023044231) (lf 827433)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 4228243471) (lf 8781650092566125265038) (lf 9224480056518695862450)) (node (node (lf 1261021641035644936) (lf 16912449571) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1384601) (lf 14967070931) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 53328528777241) (lf 15435915366) (lf 53328528777241) (lf 53328528777241)) (lf 11806208975238779502624) (lf 1585320401457250336)) (node (node (lf 95118293049477) (lf 3408249) (lf 95118293049477) (lf 95118293049477)) (lf 15503515783) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 117110136283283) (lf 117658213859356) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622097) (lf 6107603027) (lf 2023639)) (node (node (lf 120407194820755) (lf 12080144436) (lf 120407194820755) (lf 120407194820755)) (lf 8254873627) (lf 68725987057741) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863954577) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (lf 10994736881380318609442) (lf 5167947789) (lf 131407344877742)) (node (node (lf 47830433718291) (lf 123155906297886) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 12544200348022960848916) (lf 68726792364093)) (node (node (lf 121506572230805) (lf 125357211287616) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311925) (lf 139103053766813) (lf 3375385))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (lf 1351843) (lf 117111747289221) (lf 1892455)) (node (node (lf 5570224147) (lf 123154966773776) (lf 5570224147) (lf 5570224147)) (lf 7315365933) (lf 6376005711) (lf 1666398938913718322)) (node (node (lf 14429659287) (lf 14227767331) (lf 14429659287) (lf 14429659287)) (lf 1387141674136010772) (lf 999917328870719638) (lf 9445872510601273245884)) (node (node (lf 1302559) (lf 876611) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 1826911) (lf 3244321)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 12953575599) (lf 123710025162911)) (node (node (lf 92919001391241) (lf 3359079) (lf 92919001391241) (lf 92919001391241)) (lf 8412526037914533249156) (lf 14027382921) (lf 909419)) (node (node (lf 29138736029701) (lf 10201423896) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 6510223437) (lf 16712114357)) (node (node (lf 10805780617) (lf 11274838056) (lf 10805780617) (lf 10805780617)) (lf 12953493657) (lf 16846119067) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3473729) (lf 4630683653) (lf 4630683653)) (node (lf 35736342700049) (lf 16643981419) (lf 35736342700049) (lf 35736342700049)) (lf 17248559295) (lf 141302345490593)) (node (node (lf 918828892453707908) (lf 3506553) (lf 918828892453707908) (lf 918828892453707908)) (lf 2751766537) (lf 1925325) (lf 130307497500845)) (node (node (lf 117108257235077) (lf 10469859356) (lf 117108257235077) (lf 117108257235077)) (lf 4362477613) (lf 14430150867) (lf 140754200477940)) (node (node (lf 981886983952621714) (lf 123157382692916) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107355) (lf 51132995575837) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3293515) (lf 1543626759) (lf 1543626759)) (lf 106113677893777) (lf 1613893) (lf 7315693637)) (node (node (lf 114909770817679) (lf 3539327) (lf 114909770817679) (lf 114909770817679)) (lf 1925293) (lf 14027432133) (lf 7449976881)) (node (node (lf 47830836371463) (lf 136350046027806) (lf 47830836371463) (lf 47830836371463)) (lf 12148170899) (lf 990909030104334484) (lf 14020088513050138345532)) (node (node (lf 103914654638229) (lf 136352327729216) (lf 103914654638229) (lf 103914654638229)) (lf 33538661785629) (lf 139103322218701) (lf 3490073))) (node (node (node (lf 1122313) (lf 3244381) (lf 1122313) (lf 1122313)) (lf 1351717) (lf 1630279) (lf 1108016365720846534)) (node (node (lf 10403094675) (lf 136349106503696) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 7449731143) (lf 2007251)) (node (node (lf 10671546503) (lf 15033172003) (lf 10671546503) (lf 10671546503)) (lf 1466535) (lf 9076798001593970114710) (lf 210014908956734)) (node (node (lf 52231030431767) (lf 16912449603) (lf 52231030431767) (lf 52231030431767)) (lf 103915996946589) (lf 53332690001999) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 53328528793629) (lf 15772418144) (lf 53328528793629) (lf 53328528793629)) (lf 12819226783) (lf 1008928926708973774)) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745435815) (lf 114362498449544) (lf 1958123)) (node (node (lf 46732801187861) (lf 86871887822876) (lf 46732801187861) (lf 46732801187861)) (lf 11745419407) (lf 123709085573265) (lf 16443547861)) (node (node (lf 10404369013426366930962) (lf 123156577386536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12953395353) (lf 68725987057755) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 87046201075363972919820304) (lf 138555109113976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953460897) (lf 1013431976714698912)) (node (node (lf 96217938927759) (lf 3375485) (lf 96217938927759) (lf 96217938927759)) (lf 385069) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 117110136348821) (lf 10940039198) (lf 117110136348821) (lf 117110136348821)) (lf 4362477585) (lf 14430134419) (lf 8389615675)) (node (node (lf 85835946946058649289785356) (lf 15772057652) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9224227824150620029082) (lf 105181121531399715726983196) (lf 3391763))) (node (node (node (lf 79187223900077411688054791) (lf 3375445) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 123708011454617) (lf 11953940561512599404548) (lf 130307497681093)) (node (node (lf 7674566190327676371080) (lf 9663963152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1053944579064430754) (lf 15906480325) (lf 892977)) (node (node (lf 87421443301523) (lf 12080021539) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 1098999269653250196) (lf 141304224768221)) (node (node (lf 121508719730837) (lf 14362001475) (lf 121508719730837) (lf 121508719730837)) (lf 95509714830349899919622172) (lf 121510330736797) (lf 3277083))) (node (node (node (lf 22541666164741) (lf 3211615) (lf 22541666164741) (lf 22541666164741)) (lf 29140078338053) (lf 14430101703) (lf 9076870067985174806694)) (node (node (lf 14161207443) (lf 10200834072) (lf 14161207443) (lf 14161207443)) (lf 12684992653) (lf 14966989007) (lf 2023635)) (node (node (lf 7895918115861830975622) (lf 15435874339) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107989973884518550) (lf 6241869851) (lf 141304224555201)) (node (node (lf 86441664369572614550765582) (lf 125358553464916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7084401006900703232156) (lf 53332689936415) (lf 3457321)))) (node (node (node (node (lf 1089541) (lf 3162431) (lf 1089541) (lf 1089541)) (node (lf 35736342749201) (lf 15301697636) (lf 35736342749201) (lf 35736342749201)) (lf 35738221944865) (lf 53332555735073)) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15503532199) (lf 647245) (lf 8389501029)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (lf 16040452239) (lf 15101206673) (lf 16712130775)) (node (node (lf 120407194837147) (lf 15771959336) (lf 120407194837147) (lf 120407194837147)) (lf 1116998272785121432) (lf 68725718605853) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (lf 123705863954589) (lf 565315) (lf 1153045214430625952)) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (lf 385059) (lf 7315529805) (lf 7449927759)) (node (node (lf 7822230218758660702340) (lf 10603749406) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766673) (lf 51132995510293) (lf 16980598971)) (node (node (lf 88521223397525) (lf 13087801408) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311931) (lf 139103322218715) (lf 3227927))) (node (node (node (lf 13355786375) (lf 3539285) (lf 13355786375) (lf 13355786375)) (lf 303139) (lf 15369674949) (lf 1062975421309026468)) (node (node (lf 7674638256168252833928) (lf 105562780467216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702989) (lf 15906480269) (lf 1007667)) (node (node (lf 10671562903) (lf 548899) (lf 10671562903) (lf 10671562903)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 9445872513900345131196)) (node (node (lf 8117414157133615939732) (lf 15301640259) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 9298167940976811344028) (lf 3490077))) (node (node (node (lf 9731907719) (lf 3408225) (lf 9731907719) (lf 9731907719)) (lf 95119098552453) (lf 14430036103) (lf 991335)) (node (node (lf 15944596496403) (lf 105563317338136) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 16040714439) (lf 2056371)) (node (node (lf 18143619768329) (lf 1335403) (lf 18143619768329) (lf 18143619768329)) (lf 2039989) (lf 14967087323) (lf 1157563659344150720)) (node (node (lf 122608365592731) (lf 136353669906516) (lf 122608365592731) (lf 122608365592731)) (lf 4362592315) (lf 6376087583) (lf 3195179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28e623885ef0ab9 0xf143b285d91261 0x22ac4404a3b8772 0x6143118a3d8f96) (w 0x1dba51fc1130b46 0x14942af4a418e66 0x291636e876e9487 0x158a446c8bb1119)) (q (w 0x291e3e387a710c2 0x2aa524c5f30312 0x1bac3b144d989b2 0x17cc2b147638ece) (w 0x292e08983628ecf 0x22e2526c8c510c1 0x294643f8a4f9176 0x22529c6230e92))) (q (q (w 0x199252ac07300ee 0x30a32fc65f0dda 0x15fc25b4665863e 0x295e0ed81df09ba) (w 0x1be637c87030ce1 0x6aa52cc6b90ed9 0x6ba0dfc1bf01de 0x296e0ee81e5075e)) (q (w 0x157c52eca4d0f8d 0x184430584b694bf 0x298e372855e94c3 0x154402181250039) (w 0x1bbc2a74a658a9a 0x1bf42a8454f8aae 0x299e389875d0aaf 0x230a534c5250a85)))) (q (q (q (w 0x29b645b8a6b918a 0x1ccc301874d0ede 0x66c09181da94df 0x55c0ae801c94e3) (w 0x159c37b856c94e7 0x15b630684770acf 0x4e453ac4610aa5 0x29e6085836294ef)) (q (w 0x29f63728a7b878a 0x29fe1a983510359 0x1dc23b3c14b0ecd 0x2712540c7a71186) (w 0x2632541c7750ee6 0xb5a1c7c391071e 0x2292542c40d0826 0x1cac543c8c3118a))) (q (q (w 0x2a2e09885509513 0xe56545839513fd 0x2a2e43088c510ad 0x28644a78249139d) (w 0x203c45587dc951b 0x20aa1afc35f037a 0x22d44244a8f9176 0x2a4e462887c9523)) (q (w 0x2a5e3138a959186 0x14942ae8a8b0a89 0x1e9c44f86e69533 0x2a6e384872e913f) (w 0x1dba54ec70d0e5d 0x2a7e41487a71186 0x1892550c8ab101d 0x22ec42c4aa390fe))))) (q (q (q (q (w 0x1caa553c87f154b 0x2632554c79d1152 0x23fa555c383070e 0x2ab655588fb0702) (w 0x1574549ca9310c1 0x2a06540887c955f 0x19ca558c7a71015 0x272423e8723053e)) (q (w 0x19ca559c9c3131a 0x221c4424ab588fa 0x189c55cc831156f 0x2af6547880c9577) (w 0xe9e2bd83a70331 0x1daa2bdc47d0ad5 0x22ac42d4abf8e66 0x6f42a387dd1583))) (q (q (w 0x1e8440983649587 0x183c2b44ac590ba 0x2b2636e876a958f 0x21fc3144acb8aba) (w 0x2202566c8590f36 0x2a5c3b74acf9552 0x2b4e22c854c95a3 0x159a56ac7330ed9)) (q (w 0x23144144ad788fe 0x1e6c453872a95b3 0x20b256ec85915b7 0x2b862148adf9552) (w 0x10a23eac8b50fa9 0x2b8e46187a71052 0x80a572c7bd02a1 0x2b6c4064ae78472)))) (q (q (q (w 0x153a574c36515b7 0x1b7c3b54aeb88b2 0x264c098898a95db 0x1c3c38489ba95df) (w 0x1e563ca87c295e3 0x27fa3e1c7a10fbd 0x262a3efc7090e26 0xe3e1c789a5072e)) (q (w 0x2bce38a87131355 0x213a57ac45f1361 0xb1c253880510f2 0x1c5438489b895ef) (w 0x2bee23f801c95f3 0x2bf638a83e70ec1 0x201e1638799100d 0x2bfe23e867b1391))) (q (q (w 0x1572580c52f0aa1 0x1c543b04b03948a 0x11bc2ae4b0587e6 0x2c2639f82d6960f) (w 0x189a585c5f10c4d 0x10a2442c7a1110a 0x7ae0f681eb1576 0x1dc20f6c8a30f7d)) (q (w 0x1c4c2a847bf8d72 0x175c25b4abb8bb2 0xe1c4c54b0d8b8a 0x133c24d4b0f86fa) (w 0x1e643e24b118932 0x2c4e45d880c8f8b 0x27b64c289ed0039 0x1d8258ac3871339)))))) (q (q (q (q (q (w 0x221c4094b178dde 0x11fc2b54b1990ba 0x175c092854e9637 0x1a144854b1d88b2) (w 0x2c861a9801c963f 0xa7c33ac7250ce9 0x2c9656c88c29647 0x10aa593cae30ee1)) (q (w 0x2b342a44b29957a 0x2cae443885c959b 0x1d8a57dc44915f5 0x22ac4544b2d8d3a) (w 0x229a598c82d165f 0x2cce3958545154a 0x182456b4b358a4a 0x2ce63078566966f))) (q (q (w 0x1dba447c8c5111d 0x1b7c3b74b3b8e72 0x2cfe39e8590967b 0x15125a0c5c7096d) (w 0x20141634b438dca 0x2d16378875c900b 0x2d1e29c81a30b21 0xd925a4c6b70ee1)) (q (w 0x230c406876f0dbe 0x20a441587a70f36 0x2d365718a589697 0x725a7ca450abd) (w 0x56c4a0c9371282 0x25125a8c16102ca 0x2d444b689d914e6 0x2d462d581bc94e7)))) (q (q (q (w 0x29925a9caa11179 0x22ac45e4a65961a 0x2d565a9874c961b 0x9d41998b2906cd) (w 0x2d662d5874c96af 0x270c3ba8a0f0e66 0x203c3ce88bd16ae 0xa7c4ca827506ce)) (q (w 0x283c3ba89c296b7 0x12da5aec3d3078a 0x154c2a7853109b6 0xacc17a828b0082) (w 0x281422f865b0cc2 0x26b40858b5d16b6 0x1c343978a0b04d2 0x1c1a5adc2270e3a))) (q (q (w 0xdfc5ad4b5f8b06 0x116409a854e96b7 0x14cc25b801d0bae 0x249c5b0ca650a62) (w 0x175c5754b5b96b6 0x2d9655e836296c7 0x1d325b3c0910321 0x83c2154b698e66)) (q (w 0x1424037849c96d7 0x2dbe399874a96db 0x2dc61c5837f11f9 0x22e25b9c38b1209) (w 0x2dd62128a8f951e 0x13f45bbc58b0c2d 0x19825bcc20b0406 0x9d44858b7b88be))))) (q (q (q (q (w 0x14c425b4b7d84de 0x242c1168b5696ff 0x10409a8b7b11e6 0x1c342ea854f01fa) (w 0x2d5448a4b8188b2 0x3f42c985d506ce 0x725c1c5530a9a 0x175c299854f026a)) (q (w 0x2d541b04a6594ca 0x2df439983d30b56 0xf145c089150e1a 0x2e1e2f8855c970b) (w 0x22dc5c4c7a710c2 0x16ac5c286df0e9a 0x23ec1e28b81122a 0x23f41c2838911fe))) (q (q (w 0xe1447f8b850dca 0x2e0647e838911f6 0x14cc38387311705 0xf145be8b81003a) (w 0xe241b788ff11f6 0x11bc2248459070a 0x23f4386806b04d2 0x2e06372836296fb)) (q (w 0x1e74430880f0aba 0x1d3445b88bd0f4e 0xf4c2d580fd0be2 0x1cf42c189150aa2) (w 0x1c1a5c1c5310e62 0x14c45c18b8586de 0xdfc47e8b7d096e 0x11e44838b6111e6)))) (q (q (q (w 0x1c74237844908fa 0x2444335806b04d2 0x22ac4324b618e1a 0x15745c1c8c916fb) (w 0x88420184289717 0x2e3e451878c971b 0x1ad25c8c0091002 0x2e4e32d866105ea)) (q (w 0x1fd21f8c3f105ad 0xf841f847f59156 0x245c7884a87e3 0x29443a64b8f894e) (w 0x2e5e2358b92972b 0x215a5ccc8a31095 0x171c2c84b899712 0x1aac32d4b9b833e))) (q (q (w 0x2e7e355865c973b 0x2e861aa873f0e0d 0xf8e1f183f505ad 0x13825a0c5db1681) (w 0x743588ba38086 0x67407784b705ae 0xf8c0f281e1033e 0x1cf45a34ba59682)) (q (w 0x29405084b7003a 0x8ec5a0cb41174a 0x2ea654a876e974f 0x2b4620185f915a1) (w 0x3ea3cbc7990f2d 0xf1c5b84799869e 0x2eb61a887069757 0x2ebe4668ab70c41))))))) (q (q (q (q (q (q (w 0x1e025d8ca4d116d 0x2ec43a44bb38c36 0x1a7c2f887330aba 0x1c2c48a890b0b46) (w 0x1daa5dac5250e12 0x232431087490d9a 0x1e9c3ce887d116e 0x15745dbc86110ca)) (q (w 0x17c439985a31773 0x2eee2928775122a 0x2eca433c88710cd 0x241423e89071776) (w 0x2d025dec46f16c2 0x234447988f5054a 0x1444107822d0442 0x112431086230a12))) (q (q (w 0x17c4488806b04d2 0x3e40ef4b41920e 0x10a4398820f0e0e 0x8ec0614bbf8ede) (w 0x23d40cd81df041a 0x242a5dfcbbf0806 0x1d5432d8bc18d0e 0x3cc2a28707089e)) (q (w 0xdd41b88bbf01fa 0x1e9c42b882906a6 0x21943ce88c910c2 0x24441f185250aba) (w 0x2f025dfc33304d2 0x2f0e02180410cc2 0x12dc0f1858d0e0d 0x196c355803d0eaa)))) (q (q (q (w 0x1a1c48584630cc2 0x2444224836f1786 0x23ec1f18bbf003a 0x1694479829f054a) (w 0x1e9c43e8b410b26 0x2ef42f8855d10c2 0x9a42248bbb11fe 0x11e4488866b00d6)) (q (w 0x11f44838bb50a4a 0x11bc38e8b61120a 0x1d3420e8a4083c7 0x21f445b88c90c46) (w 0x218443287a70f3a 0x168c39985250aba 0x2ed623e89069683 0xf8a5dec7330e91))) (q (q (w 0x8b44798a57054a 0x150c31180fd041e 0x21843d3885710fa 0x112430b858b0aba) (w 0x179c48882690c36 0x23fc29281e309fa 0x241423e89071776 0x186c3c0846f16c2)) (q (w 0x241423e89071776 0x2e1252bc46f16c2 0x11f430b85870e7a 0x295c2d189150e12) (w 0x186c38e81e309fa 0x78e5b089050cd6 0x161c52bc73d0e0d 0x45c2a14b858c2e))))) (q (q (q (q (w 0x1c743974bbb8b4a 0x1b9a0f1c1e3177f 0x150c2a0835b0c96 0x168c399874d0e92) (w 0x1c2438589151216 0x1e9c45b885703c6 0x218c3cd88a110c2 0x149423785f10aba)) (q (w 0x78e5b88b61120a 0x2ed21adca510c51 0x2ae421241e383c6 0x2abc311464b8c46) (w 0x2abe553862294a3 0x10925b0c70b0e5d 0x2f0e1b18bb5957a 0x188a5cacb950c45))) (q (q (w 0x2a3c3a54bc59526 0x2f261e3842b178f 0x29225e5c6a30e95 0x1e8c3e84a498296) (w 0xccc34f8bc88fa3 0x264c1c289c10466 0x26ac4fb8733053e 0x2efc387870d0e16)) (q (w 0x14443134bcd83c6 0x2f46086891e979f 0x22f25e9c5090c51 0x1b742a14bd59582) (w 0x1e8445e885d0e9a 0x1e8640788130f3a 0x203e3c7878d0011 0x1b943ce885b0a85)))) (q (q (q (w 0x1e843a68363117a 0x2176385865a90b7 0x150a5ebc3851385 0x2f5a5ecc5251712) (w 0xf1c2378bd908fa 0x2f6e2d1873310b6 0x2f761b286e50a85 0x2f6a5efc80d10b2)) (q (w 0x2f345edc1e30226 0x2f8e0ce820697c3 0x22dc2a0864f0e91 0x2e1c43087a710ae) (w 0x11f439989ad0a4a 0x11bc387870b1362 0x1e40c4464f8b46 0x17c42fc89448e1f))) (q (q (w 0x2f84327872e97cb 0x216a327c71d179a 0x1d225e6c113078e 0x1e8c3fd44c5898a) (w 0x2f8614d82d68ff7 0xb1a3d1c7a31029 0x1a743a448159722 0x2f9e0898bde9723)) (q (w 0x2fa6137844f0cc1 0x44c42c8be70a92 0x1b7c3d0836297cf 0x2f341e381130f43) (w 0x2fae4c6898b179b 0x150a400c801058d 0x1d225f6c74917aa 0x2fc62a18bef8dba)))))) (q (q (q (q (q (w 0xb5a5f9c84b094d 0x1d4a1efc3ef07be 0x1b743a643ef951e 0x216445c854117eb) (w 0x226c44c4bf78f36 0x2fe637f836c9133 0x62a5fdc19f0b21 0x14dc5d04bfd80de)) (q (w 0x203445d87c89743 0x21645a1836497ff 0x113c42e4c01901a 0x301608983649807) (w 0xbf25e8c11317a1 0x20b42144c078146 0x302e356865c9813 0x2482606c44f0a89))) (q (q (w 0x1f22607c233044e 0x1e140044c11954a 0x9d45124c138f0e 0x289260ac70b15e2) (w 0x226c3fb4c178d0e 0x30662378b869137 0x1e1c41b868708ad 0x51c60dc0090f0a)) (q (w 0x6142d0802700e6 0x1f1c5ef8c010316 0x218443187a70f36 0x268c4e882331832) (w 0x27bc4c3829f070a 0x81a600c1130a4a 0x68c11d87070b12 0x12dc00e89330a72)))) (q (q (q (w 0x10ac23c8463078a 0x254403c82ad11e2 0x1f2441587670316 0x21643d3879b10c2) (w 0x113c26b854510ae 0x9d451286610cba 0xdd41b8836f1346 0x11bc2248233053e)) (q (w 0x19ac03582690e3a 0x9bc0898525146a 0x283c1bf89bb1802 0x274242cc1e308fa) (w 0x216642c8a35870a 0x188a60ec525170d 0x89c3114c1f8b4a 0x268c60a8c009843))) (q (q (w 0x283c42c8af1053e 0x2f6242cc47d03c6 0x17c45a04af18226 0x30060a185629683) (w 0x30462a18c110309 0x11bc39985f11771 0x30125dcc5250b46 0x26b260ac25f04c6)) (q (w 0x21645dc8bdb06fe 0x22e45b4485988fa 0x19844e34bb98f36 0x29225edc26f04ea) (w 0x102452a8a49843a 0x22d43c788210f1a 0x1af425388491096 0xd1c3b5876f0d76))))) (q (q (q (q (w 0x2f6c60286df0692 0x26940898545089e 0x19ac2d0859506fe 0x17c44e589bd12b6) (w 0x21843d388571016 0x2e1c432879d1192 0xa7c4c6846f0a4a 0xdfc57889a49093)) (q (w 0x1c2423789c31092 0x21643ba81e308fa 0x2f7c13a8a049093 0x249a432c11317ce) (w 0x14244a288e5174e 0x7bc03c8b5d0bce 0x10ac21486230c52 0x20ac43f81850316))) (q (q (w 0x11e4432879b0f92 0xa7c15289950666 0x19ac03582690892 0x282c08982330e12) (w 0x2196089846f17b2 0x5344058c151835 0x168421f8185028e 0x8cc3e3818b004e)) (q (w 0x149408988570a8a 0x2bc4288807a95e3 0x243c287870f52 0x51c0a68027087e) (w 0x62c60a85450c4e 0x202c42b887d030a 0x2e1c43087a70f8e 0x8cc23785250be2)))) (q (q (q (w 0x15123c2c8650226 0x1ef422b815501ce 0x1ffc3c3878b106e 0x100c1e182c70ffa) (w 0x10a421583ff0802 0x20a442b81850d0e 0x1cc19981130f8e 0x67c25b478780ee)) (q (w 0x2e940f0851b15e3 0x1f2a5aec3e30476 0x2e9641688ab9156 0x2f7e2148bdb830a) (w 0x2d744a28403028a 0x282c070801d0142 0x6140f5815497cf 0x189c440879d0f96))) (q (q (w 0x17d435d850b09e6 0x1e3c3de884b094e 0x29543c4878d0f16 0x1e1c3d3885517ce) (w 0x1124039807911ca 0x275c4b58a090226 0x7ae23783330466 0x67c279c351076d)) (q (w 0x302c3aa84b705ae 0x28144a2865d173e 0x1a1c1fd840304de 0x20b43fb84290562) (w 0x1f2c3e6879d0f3e 0xccc23c81eb0316 0xa7c152899507c6 0x16543c28a0b124e)))))))) (q (q (q (q (q (q (q (w 0x21942c985a50b42 0xa4c13484490226 0x8cc384866b00d6 0x2845908b8483d7) (w 0x247c46e8b5d174e 0x142428884791276 0x189c20185930b4a 0x21f419984290c46)) (q (w 0xa943d3898b1052 0x17c45c38861053e 0x11244d689b70a4a 0x1ac134861b08de) (w 0x7ac1bf82330cd6 0x11f442c87091092 0x29420f5c71d03c6 0x1a1c4e347858be2))) (q (q (w 0x1c240f5872e8f0f 0x21820f5c71d10b2 0x1c245df478b95b2 0x1c1c3aa885c8f1b) (w 0x2e1c343852313ee 0x189c43e87a710c2 0x1c2423785090916 0x116c42e478f8be2)) (q (w 0x1c1c39e8755096e 0x2e1c343852313ee 0x112443e87a710c2 0x1e764fe870908de) (w 0x24941e28b2914f9 0x1d9c5c38943174e 0x8cc4fe846f0892 0x250c5d389248f3f)))) (q (q (q (w 0x10a42158403078a 0x1e7c43087a71052 0x1e74313851111c6 0x27cc5c285f10f1e) (w 0x264c199847d08f2 0x26ac14f82a506de 0x9a430d871d0892 0x27f4384866b00d6)) (q (w 0x1e343ba89c10466 0x1e3e1bf81e303d6 0x1124505847916b5 0x1e76335806b04d2) (w 0x1e7e38485f108fa 0x1cf43ab8ad3096d 0x142424e47578e0e 0x153c43e80350c4e))) (q (q (w 0x21842c984590f4e 0x2e1c3c284b7003a 0x1d5c29185310a66 0x11244c6899f0466) (w 0x2db431347cb88de 0x153c60780fd0316 0x1f1c25785d514ca 0x2dfc3ab44af90fa)) (q (w 0x1fde3438a208f9b 0x12bc3e6869510ba 0x1f32257c7090eea 0x12bc22c845f0fee) (w 0x1a6c3ab44af8e12 0x21845c385230e0e 0x1e743e584af0f4e 0xa7c1b7847d08f2))))) (q (q (q (q (w 0x9a438e846f0892 0x1dd4384866b00d6 0x78c3c6878f0f3e 0x12be235866083c7) (w 0x188a335c1c10419 0xe143c047578be2 0x78c500864f0c36 0xe144e041eb83d6)) (q (w 0x1e3e087818a8c9f 0x1d323cec19b03bd 0x22e43cfc3630dbe 0x10923cdc79b101a) (w 0x22cc3e947a79056 0x158c54986268f97 0xe140f18bb28f9b 0x1f4e235854e83c7))) (q (q (w 0x1c1a406c5f11329 0x3ea424c53306a6 0x2156092884b8336 0x263242cc53306a6) (w 0x1ccc3a74865853e 0x22e636f83628e9f 0x26de45f88130f3d 0x7ac38e81e31539)) (q (w 0x7ae55c862883c7 0x1fca0f1c38b03c5 0x17642a847f3918a 0x29560cf81de94a3) (w 0x1d22532c0ef0409 0x2edc60e4a7d8d3e 0x15a2549c5a30e66 0x164c3a44ad98a5e)))) (q (q (q (w 0xed41d987069643 0xed62f88a928767 0x2a4e35183d10e95 0x21de2538a9110ed) (w 0x30a1fcc3af07f1 0x50c2b04317862e 0x2d6e198842a9523 0x2bc25aec3d31241)) (q (w 0x298410582070a02 0x183c31b4a618892 0x198426b865c95e3 0x2dfe5ed842a96db) (w 0x10aa5c2c52f0aa5 0x8325cfc3cd044a 0x69620a8169034a 0x2e9e30184030edd))) (q (q (w 0x2ece1e985b110b5 0x29a45dbcbd50e99 0x4342d88a6897b7 0x16c45db854297cf) (w 0x2dc06e4bb78e66 0x308e35c876a9837 0x19ca612c5b10a85 0x5da613c71d0c8a)) (q (w 0x1592614c00d0016 0x15aa615c5350c12 0x1c9c0b68c2d8a6e 0x30c60b689ec985f) (w 0x150a3f9c7f310c1 0xb5a430ca431516 0x1b221edc3db07d2 0xbcc0f243e989fe)))))) (q (q (q (q (q (w 0x1afc3608af69867 0x1b0632286708d7f 0x173c61ac5190c7d 0x1d465ea8750986f) (w 0x1a9622886a50a8e 0x18e2461cab11185 0x1d2a558c6090b82 0x11bc33b4bd58d3e)) (q (w 0x2dc1904c398d6e 0x30f623786729877 0x1d34454cb0d1151 0x30fe52688a4961b) (w 0x310634e844f09c1 0x19ba621c19d076d 0x25c24d4c458d6e 0x311e0ce81de812f))) (q (q (w 0x19ca624c2f301bd 0x4c42a94c4b80be 0x313e01c8660989b 0x22628c4d30c7d) (w 0x1c8c33947978f2e 0x82a62ac64518a7 0x2c406e4c57816e 0x29be2018a6e98b3)) (q (w 0x126a62dc5b10e99 0x16c45374c5d8902 0x20d44194c5f879a 0x109e46784271067) (w 0x157a630c03d03c9 0x2e0e3018ba71706 0xba41a14c638e66 0x319e19a88d098cb)))) (q (q (q (w 0x1542634c0b90a0d 0xf7416b4c6b8b96 0x11bc6224c6d87d6 0x3092637c76b188b) (w 0x1a045154c71822e 0x31d6322866e98e7 0x2e9a430c52510c1 0x109e2018733084e)) (q (w 0x1f9263bc117176d 0x1ccc5d347e5906a 0x31ee2018ae098f3 0x115c2538b991071) (w 0x31e42018ae29733 0x1d7437d866295c7 0x31fe3018a4098fb 0x320601e82f30519))) (q (q (w 0x1362332c5050cc9 0x18c18b44d9807e 0xc5e1338c8080c7 0x1b1234dc69b0e85) (w 0x112424446c58d2e 0x1b1e34b86c68913 0x14ea323c44d0c8d 0x111c236453b8896)) (q (w 0xaa613482a888db 0x1aca364c6970d91 0x1a5435a46b38d2a 0xa36133828c8d6b) (w 0xa3a145c2670515 0x99c148428f84ce 0x1d0e38f8a9c8523 0x1aa21f4c69707d1))))) (q (q (q (q (w 0x98414a46a98d1a 0xd2e131834a852b 0x11d222bc43f08ad 0x1a4432144758882) (w 0x9f612f827c8c87 0x302a5bdc71716f5 0x1c5c2574c0b8e22 0x313638d8c4c895f)) (q (w 0x2eca63ec71118f9 0x8fc5304bb3822e 0x1a962d686a494c3 0x2e5a51dc7131475) (w 0x1a3c35f4b978e2e 0x1e4e3c980088d7f 0x223c4c7890011 0x1e9402b40098f22))) (q (q (w 0x1e463db80ea80af 0xb1a075c7b901d5 0x1ffc16347a58ffa 0xb1e40182c68f6f) (w 0xea21a5c8090695 0x211c25343a9902e 0x1ff642684a68f73 0x129a3ffc84f094d)) (q (w 0x214c26644a790a2 0x15f6435857c899b 0x1b9a321c88b0c85 0x23143f146e79142) (w 0x15e46280568fc7 0x1e422bec8c50af9 0x22ec1d447919176 0x1b9e45d86e68753)))) (q (q (q (w 0x13323e7c8870f9d 0x20d43f044cd910e 0x1ed641a87b48fc3 0x207a075c83501d5) (w 0x22cc3d248039166 0x1ee645987b88f4b 0x1e223f5c8b50fd5 0x22d43db4789916a)) (q (w 0x1fb645187ec8f6f 0x2102404c8a31071 0x228c32148179146 0x207e44b883a8c87) (w 0xb1a004c8970011 0x225c3fe42c7912e 0x1eb643c87ac8ffb 0x1f623d8c8790f61))) (q (q (w 0x21e441e47d990f2 0x20e643c8842906b 0x1e4a41dc87910e5 0x21e43ff479390f2) (w 0x209641388248fff 0x1eba3edc8270fb5 0x209c3d947af904e 0x12c6258801c8f67)) (q (w 0x72225c44b0039 0x258400e4447888e 0x20f64f4801c904f 0x72224c4490039) (w 0x12ac00e444d889a 0x12d625a801c8957 0x72420c9910039 0x275400e484393c2))))))) (q (q (q (q (q (q (w 0x21364df801c908f 0x72427c9f10039 0x279400e485193b2 0x21ae481801c90a7) (w 0x72439c9dd0039 0x238400e48799352 0x76491801c910f 0x12da00dc01b096d)) (q (w 0x4425b488b92ca 0x5e00b84b68023 0x191a25bc9811115 0x974413464784da) (w 0x20f64bf883c904f 0x190a226c26d0899 0x2554420464384ca 0x210e4ba88429083))) (q (q (w 0x2132423c969108d 0x2624427484d92ba 0x21464b68850909f 0x21aa429c97910a5) (w 0x25c4439486b91f2 0x21e64ac887890e7 0x72443c8d9110d 0x884568401d9236)) (q (w 0x225e230844a9117 0x172c2a8854f0a66 0xf1c49948a18e26 0xd1c40a48a3878a) (w 0xd8c13988158692 0x117c24e48b386ce 0x5c00d89ec916b 0x111a45dca310022)))) (q (q (q (w 0x20aa462c16302b2 0x16c421588d98f36 0x27b2470c117078a 0x19ca481c16302b2) (w 0x258614f89238e4a 0x259635982f90ec1 0x153c4c0c4d70dfa 0x172c53387130aa2)) (q (w 0x1cac59884249323 0x4bc42049a98806 0xf144d449bf8242 0x2314224849893ab) (w 0x26c20acc15902c6 0x1a1451249d98d0a 0x278634289f693bb 0x27961e383cd123d))) (q (q (w 0x19c24b2c9650eb9 0x149c5c749e9853e 0xbd435949f18a52 0x2a945a1836295a3) (w 0xbbc5844b319626 0x216a584c7630ec2 0xcec16b47a18f42 0x176c0f0485b867e)) (q (w 0x2cee2f58b3a9903 0x320e285850f094d 0x1dc2642c6fd0ad5 0x4240c54c878daa) (w 0x17b62f686229913 0x2e6a645c3330855 0x2e6e39e86130a6a 0x3ea646c7d11139))))) (q (q (q (q (w 0x27b2647c53702d6 0x216c4774c9180fe 0x1f02649c9851462 0x1aa23e0c1550012) (w 0x188a44ac7ff112a 0x16542f58b3b152a 0x1a2c3438a22992b 0x32662f58622992f)) (q (w 0x16542f64c9b8b2a 0x40c0a28184993b 0x1d7c26d86b2828b 0x29ac52285428ebf) (w 0x188c43f887d154a 0xf64163881a993f 0x32662cc8c9887b3 0x328646f823b1241))) (q (q (w 0x1764651c1370aa1 0x11ec24a4ca58e2a 0x32a62ea8ad2994f 0x32ae30a86131175) (w 0x2132656c0ff0f25 0x32be00880170036 0x32c6050808901bd 0x150a62cc07f18b1)) (q (w 0x1cec2044cb38b26 0x4428a80de996b 0x18a265bc0a10112 0x10143b74cb98a1e) (w 0x1cc0a481889977 0x32fe0b9893c997b 0x18a256bc17115ad 0x1d2c5194cc18b46)))) (q (q (q (w 0x2f52661c68d0d26 0x1a4c3a44cc58e66 0x2c6e0b88b1a998f 0x1d32664c6150acd) (w 0x31644f64ccb8e6e 0x293c5de4ccd9962 0x29de38d8a76999f 0x27b2668c69f1779)) (q (w 0x30c2669c16b02e2 0xc0c3b64c3182ea 0xc0c3b84cd58602 0xd341b643038602) (w 0x33660b9856a99af 0x336e391847d0ac9 0x331a61dc4171875 0xb743a94cc78d1a))) (q (q (w 0x337e1df8cca99bb 0x338603b81110315 0x22c202bc0570f8d 0x11f46294ce38fa2) (w 0x40c07f85ba98a7 0x2fcc3fe880f10e2 0xdb437f876099cb 0x1a4c347876a99cf)) (q (w 0xffc39d876e99d3 0x339e38a8ce699d7 0x1092676c47d0cdd 0x33be3b083fb0772) (w 0x17d431384e90ed5 0x33ce1ff842499e3 0x33d638d852f1945 0x109267bc045088d)))))) (q (q (q (q (q (w 0xdda1fec3bf07fa 0x39c2a14cf9854a 0x17e43114cfb8206 0x6c00b884299fb) (w 0xb8466e4cff8022 0x3406297857a99bb 0x1dba681c7cf0309 0x99c67b4d0587f6)) (q (w 0x341e0b9837699ef 0x15a24e6c9cd195d 0x1cec3b64caf8e0a 0x342e00d84489a13) (w 0x33ca686ca3d0311 0xcac4024cf3877e 0x5c428432b864a 0x282e505801b0022))) (q (q (w 0x3332687c6891409 0x30c42b44ccd8476 0x5d42b54d118e4e 0x1092689c72708fe) (w 0x2a7c2124d159066 0x34666758af69a2f 0x346e455882d0849 0x22ea5d2cba50315)) (q (w 0x338268ec5db0b8e 0x1cfc3b24d1f8fa2 0x348e0b9894e9a43 0x34966698cab0acd) (w 0x336a693c73d1175 0x1adc3b54cdb8a5e 0x34ae23e849a9a53 0x2da2696c67d1455)))) (q (q (q (w 0x2e942144b7596ea 0x514670880e9a5f 0x1ccc5ca4145997a 0x2f1e5e38424997b) (w 0x34c62fa85eb0ffd 0x34ce2fa85eb17e5 0x2d2269acaa50a89 0x2ae43114b4994d6)) (q (w 0x34de45581829573 0x188a69cc5a30c45 0x28f43134d3b8b56 0x19ca69fc18b1a7b) (w 0x342a6a0c56f0e02 0x1122685c47708fe 0x14bc53b4d43824e 0x146c22e849c94ef))) (q (q (w 0x351e39a87489a8b 0xf2c35183ef0855 0x352623e856687df 0x352e23b86150ac9) (w 0x12da6a6c07f0935 0x1134224826b14ae 0x30264558c0894af 0x24aa6a2c0891a89)) (q (w 0x1a643234d4f8d0e 0x126c01c84928c8f 0x354e23684929aa3 0x2c9a6aac37f192d) (w 0x154a6abc4030bf2 0x2a9c2a14d59824e 0x2d326adc623154f 0x160c34d4b4d8e66))))) (q (q (q (q (w 0x11fc0ba85669abb 0x188c54a876a9abf 0x358e39986b91ac3 0x29026b2c403164d) (w 0x13e43644a95952a 0x30960868c249acf 0xad26b4c0b91175 0xcc06d4d6b80de)) (q (w 0xcb42154d6d81ba 0x17de2fb8626865b 0x11226b7c3c70e95 0x17242de80ed0022) (w 0x35c6034854d0aa6 0x177e2f284ad0bbd 0x2ba146c45f0519 0x179606d80dd0066))) (q (q (w 0x18f26b9c22d183d 0x35de3088d758a26 0x81c102831b0185 0x2ba18dc4b30c16) (w 0xbb401d84dd03aa 0x12220eac0d701ba 0x1c342a944dd89fa 0x35ee23e8c2e9af3)) (q (w 0x35f60ab815d1081 0x1dc26bfc5cb0a9d 0x1746254d81919a 0x157a6c1c7251897) (w 0x361e43e8d85949a 0x157a6c4c5f91271 0x176448e4d8b8dba 0x361e6c386229b1b)))) (q (q (q (w 0x26626c7c1670ad1 0x19b41544d918d0a 0x2102336c06b0632 0x2042254d9380be) (w 0x100c2fc87be9b2b 0xa36230828c9b2f 0x3666609883708ad 0x265a1adc35b0ea5)) (q (w 0x1cec57b4d9b8be2 0x1dc43b784ef0d7a 0x36765268a6b0aba 0x367e33781e30ce1) (w 0x189a6c0c8671b01 0x19726d0c2210be6 0x191442e4da38c8a 0x5a40b788409b4b))) (q (q (w 0x36a6297856a9b4f 0x2102146c28d0a9d 0x309a6d5c139024e 0x1b746c24dad854e) (w 0x3616313888b10fa 0x367a5d4cba90c45 0x1daa6d7c71d0c8a 0x11f42494db18d76)) (q (w 0x36d6297854c9b67 0x15326dbc03d01a9 0x172c3b14db988be 0x36a60ba8da89b77) (w 0x165c2f4852b1b0d 0xf2c66e842a9b7b 0x1ccc544876c99bb 0x15cc2bc85429b7f))))))))) (q (q (q (q (q (q (q (q (w 0x30fe61f872a8af3 0x10fc22181131665 0x1c2c32287069667 0x340e68188129b83) (w 0x370e2a680430aa1 0x1f440c24dc58e1a 0x372608581849b8f 0x16942a44dcb844e)) (q (w 0x1adc6d74dcd821a 0x35ce2f88d729b9f 0x82a6e8cb1906c5 0x22943954dd3863e) (w 0x375e230854e9bab 0x147c31b4dd9826a 0x3776060820a9bb7 0x21609480850321))) (q (q (w 0x18da6efc0a914b5 0x33b26f0c60d0a26 0x378e3228ced8e46 0x154a5dccbb9114d) (w 0x1ccc44f4de588be 0x37a608b83629bcf 0x15826f5c8af0e55 0x1c8c2b54ded987e)) (q (w 0x37c617a828a9bdf 0x15ea6f9c3ed0ec5 0xfb43b0457b8e46 0x37763088ddc9beb) (w 0x12625dccbb90e55 0x17643b24df788fa 0x35446a94df98e26 0x37ee3f6827c9aa7)))) (q (q (q (w 0x197a6fec64516f5 0x1c4c6354dff88be 0x375e2ec8dd69c03 0x4a40f280330321) (w 0x10a464386268067 0x219c419887d119a 0x30742f88869149a 0x380e38f872e990f)) (q (w 0x38162b484fd0ad5 0x2d9a703c71f0ad1 0x202c1b142418482 0x1dcc3974e09913e) (w 0x1c246354e0b8e12 0x154426a85529c1b 0x384642d843c9c1f 0x2d82709c3310851))) (q (q (w 0x17242a74e158e3a 0x159403485689c2f 0x386e3848e029c33 0x387638f852f1c31) (w 0x277a70fc1710add 0x8fc31c4e218d0e 0x110c08985449c47 0x1bdc3974e25887e)) (q (w 0x11045c34e279c1a 0x1c5c6f24e298886 0x32a63898ca89bcb 0x8c45e74e2b8a5e) (w 0x1c4c0968a509c5b 0x642717c52f14a3 0x1bf458b4e318102 0x38ce10e8622962f))))) (q (q (q (q (w 0x18e271ac4810931 0x1d8a71bc2570eee 0x3f46f24c5198a2 0x38ee3078ad69c73) (w 0x125271ec5190c6d 0x36fa71fc51908b6 0x1f3c6f54e418d72 0x391610d84249c87)) (q (w 0x4c4723c45f0a9d 0x15b459b80168263 0x39262998550966f 0x2cda56fcadf0855) (w 0x2040b2847f1c7e 0x38fe17d86b4966f 0x1982725c5331bc9 0x184431b4e4d8c8a))) (q (q (w 0x39463048b3e9c9f 0xd8a729cdd10a89 0x38642244e559626 0x396637e875c9caf) (w 0x1c4c26784d30a9a 0x397604584949cb7 0x2eca5e5c3cb1795 0x226436d4bb38e66)) (q (w 0x39861e383609cbf 0x1dc2731c5370af5 0x29406f4a97952e 0x399e22f84929ccb) (w 0x1252734c26f0cbd 0x159c0408e6b89ee 0x17cc3114e6d82ca 0x39c622f8db49cdf)))) (q (q (q (w 0x15a2739c3fb06ed 0x37c432d4e758a6a 0x1bbc3808df18cc2 0xe1c345898e9cef) (w 0x392a73cc38b13d6 0xa143304e7b8242 0x1c9c1bb4e7d8c8a 0x3a0604a849c9cff)) (q (w 0x3a0e2e587130a99 0x157230cc4ad0c31 0x3a1622184410be6 0x2752743c34506c5) (w 0xbcc14549d5842a 0x14e40d180fa9d13 0x3a2e1e384248347 0x211a746c0890929))) (q (q (w 0x27f400b80110036 0x3a3e18986c893fb 0x37b2748c4711839 0x152c2364ded8a4a) (w 0x1c8c680446d8086 0x2eb63928bac9a03 0x2582749c0450515 0x14546344e958c8a)) (q (w 0x168c3998d6098d3 0xb5c1f18d209d2f 0x41c08c87969a43 0x2fde2d18bf69d33) (w 0x4400b801b10d5 0x3b453249119222 0x16fc29a8e5094cb 0x144c28c80169ca3)))))) (q (q (q (q (q (w 0x37261088dc89d37 0x39c240ac81506c5 0xf4c5ac4e718e2e 0xcf415a4b598e66) (w 0x2b4a13fc08704fe 0x1c043768ad38b92 0x3a7e27284749d3b 0x398612f82631cc1)) (q (w 0x2ed64ab83c7176a 0x30fc2af8a891489 0x61261fc6030806 0x1f3c0c54d1b9a36) (w 0x1e41988d2e9d43 0x3740e680d89a5f 0x3a8e3438972839b 0x338e3958ce30315))) (q (q (w 0x189a752ce430309 0x30fa753c5f10462 0x8542124c3f8296 0x3aae5358a449d53) (w 0x3152360c2a50d81 0x164c5c84c5588fa 0x1a2c4a94b918cb6 0x3ab61bf898306f6)) (q (w 0x62a564cac90abd 0x6c4134eaf80f2 0x302a758c011002e 0x14bc6f24eb3850e) (w 0x3ade3808b7a9d6b 0x188275cc72b1305 0x14943734ebb8b26 0x308a75ec26504c6)))) (q (q (q (w 0x25da75fc7330be2 0x373e3b58c231b9e 0x3b0639985f10ed5 0x3af2761c5a314d1) (w 0x3af639588a70e66 0x255a762c67f1305 0x3ac2763cead1cc2 0x3b264be85d70b8a)) (q (w 0x1552765c67f12ed 0x2e42766c71708be 0x1c5c22f8ecd0c8a 0x1a0c344897712e6) (w 0x254c4c180fd1723 0x97c1c0838506ca 0x1b9c2918a4f12ce 0x98c1328ead12ae))) (q (q (w 0x3b3e5898ec712b6 0x3b3a737c21d1cdd 0xe1475c4ecf8e66 0x153422f8ea29da3) (w 0x227c2c985230e1a 0x994131873316d2 0x1e8c460880b078e 0x229c39589831cc2)) (q (w 0x259c75689571d9e 0x1cac4c1838912a6 0x3b3c4538ed112b6 0x2a462378a909cc3) (w 0x196a767c4d30939 0x3af47304ed189a6 0x3af41c589829d7b 0x255c4058c149d7b))))) (q (q (q (q (w 0x9941318de71d5a 0x398475e88f70a4a 0x398656d8c149bcf 0x1aca75ecead12ae) (w 0x260a769c4df05f6 0x32e276ac9530d16 0xe1c76a4ed78b42 0x260c75e88f71dab)) (q (w 0x97c1318ae89d7b 0x1882574cead12ae 0x1c843974ed98be2 0x379c4c38edb8e12) (w 0xe2c47b4edd9d7a 0x3ab44ab8c151dbf 0x44c60684969dc3 0xe2c15288f71ace))) (q (q (w 0x1bc4bb8daf184e 0xac4237868112e6 0x226c5958c1d0d0e 0x202c4088813149a) (w 0x97c13083331dc2 0x3b8e75689570a4a 0x189c03d87af1905 0x2adc39c818b179e)) (q (w 0x202c409889f0f9e 0x23dc089823306ca 0x97c003800504c6 0x14944bd895f04ca) (w 0x3b8c2f88ead12ae 0x1dcc4b7877512b6 0x3af476e8de7130e 0x256c7718953073a)))) (q (q (q (w 0x3b743b9877512de 0x1e6f389871d7a 0x2a7275ec5d30ec1 0x3b8e3b98edd8e42) (w 0x379c4c3800712ce 0x3b9e37e85549dcb 0x254c0be83330561 0x1b741c483650abe)) (q (w 0x1e8c5268a6b1b9e 0x984444887d0ff6 0x3ab44ab825f04c6 0x25bc2f8838512b6) (w 0xd473b4ee99dca 0x153c2a6849d0712 0x188c284859308be 0x1c4c7568ee90c4e))) (q (q (w 0x261c2f8800712ce 0xe144ad82331bce 0x254a772cee512de 0x25cc3438ee98712) (w 0x224276fcedf1dca 0xce460d48918f46 0x3b9627b863e9837 0xd82775c4030849)) (q (w 0x3b7c76a4eed95b6 0x1ce43734eef91ee 0x3bc613282630a56 0x188a779c4bd0b75) (w 0x31aa77ac5f10466 0x259c3898c6b8a46 0x3bde6f38987000e 0x1a2c4a98e951d95))))))) (q (q (q (q (q (q (w 0x37e426f82fb0d66 0x1b9c2ae873108de 0x293445382651dee 0x176411f81e5114a) (w 0x379c4c3800712ce 0x1e8c1b083b901fa 0x98c12f872b1162 0x255c574810b1232)) (q (w 0x260c61f89351d5a 0x82a765ceef1dbe 0x28405b882702de 0xb5c19b841711ae) (w 0x1da46fc8ae105f6 0x7944be825d0e62 0x8fc0ef819d0336 0xee457480fd0bb2))) (q (q (w 0x1cac45887a306c2 0x98c12f8ead12ae 0x31ac44f47698bce 0x229438982650ed2) (w 0x379c4c3800712ce 0x2464131872b01fa 0x3ab44ab8ae90216 0x3b7c4c18c3f126a)) (q (w 0x82a3b4cecb1dde 0xb5c0b780b3082e 0x235c05080a3104e 0x3b2c2f38769045e) (w 0x7940ef819b033a 0xee477a896f047e 0x1e8c55b85d906c2 0x42c45888af1232)))) (q (q (q (w 0x2ba4395893501fa 0x25f412e8263187e 0x259c6f3898704be 0x3bbc7568957000e) (w 0x1362059cedf1306 0xbec20885551c22 0x1d843b1819d0dfa 0x24641f681e503be)) (q (w 0x97457480fd0216 0x3ab44ab871312fa 0x1ddc76f89831dde 0x261c00389670b96) (w 0x24d4635c2491bce 0x19bc4bb4e118c06 0x1adc35c86f30df6 0x158c564876108de))) (q (q (w 0x24645268a6b07da 0x2ba4395810b114a 0x260c75689570e26 0x259c2e587771dbe) (w 0x38446f38987000e 0x3bbc63589350296 0x200c2048a4498d7 0x8740bd88190abe)) (q (w 0x2adc1b0862307ae 0x22bc3d18a4d14d6 0x1cac08588b1114a 0x31ac4b785f115d2) (w 0x97c13180b312b6 0x379c16182bf0572 0x260c7778ead12ae 0x10245a740b39dbe))))) (q (q (q (q (w 0x3bcc313821d02f6 0x206440e88031076 0xb0c15f82b907ae 0x42c2f880071bce) (w 0x2e1a15ccead12ae 0xafe67884e50dba 0x3bcc25e886d0f72 0xd8415c82330c4e)) (q (w 0x3bc45268a6b156e 0x229c45288af0f46 0x2ba4395810b1162 0x257c12f82630be2) (w 0x255c0038de712f6 0x3b7c4c18eef1d5a 0x1c9436042b98166 0x25cc4bb82d70587))) (q (q (w 0x19fc35b80a3033a 0x1b6c0f281df0d0a 0xee420f84c9097a 0x226443683610f72) (w 0x24642db88d70f46 0x8bc07e88b1115a 0x18042fd820f044a 0x1da4574872b126a)) (q (w 0x31ac4ad8c3f1d96 0x2cc2c982b912de 0x97c4be825d04c6 0x1c6f3897b12be) (w 0x260c7778ead12ae 0xd4462140079dbe 0xae628486268167 0x107e2b18c391591)))) (q (q (q (w 0x256a360cead1769 0xdd461347698732 0x25cc4bb8d0108fa 0x1c4b586870d02) (w 0x118c41348039dd2 0x11f46d68c2f0932 0x25cc340806f12ee 0x98419986870562)) (q (w 0x226c003896b04be 0x168c3d042619022 0x1a7c1e38b6e9033 0x9861308ee8903b) (w 0x202469947698ed2 0x44c2a48dcf08ae 0x1a844b9839b11ee 0x1ccc2d187490d3e))) (q (q (w 0x1dd43bc898712de 0x259c4bd895f000a 0x29ac75689571006 0x23044098b2b1016) (w 0x16130895b0f46 0x1da44a9870b1d45 0x1c7c002872e84c3 0x16130800712d6)) (q (w 0x144018ee112cd 0x9862bd8976800b 0x3ae23b4c97d1d61 0x56c7314779800a) (w 0x209e0028ec49007 0x259a44dc0051da9 0x144c185d91cc2 0x3bb246bcead12ae)))))) (q (q (q (q (q (w 0x260c12f82630772 0x257e7568957000a 0x1da424186c30cdd 0x1d8c35686ab05ae) (w 0x1cf4413897712be 0x97437986fb0e7e 0x235c003896b12fa 0x1d8212ec89b11ee)) (q (w 0x235c388825d12be 0x195212ec89b11ee 0x14bc3898555089e 0x44c4538967111a) (w 0x97c574872b01fa 0x260c003896b04ca 0x1a747568957000a 0x9744b9895f0ec6))) (q (q (w 0x97644d88f711ae 0x97e0028ae91305 0x97448c810b15d1 0x144c1889b11ee) (w 0x314212ecead12ae 0x14bc70044838b9e 0x97612e89868cab 0x144c18adb1d8d)) (q (w 0xe044ad476984ba 0x293c5c847698ed2 0x99445386e70a46 0x98c39980051306) (w 0x22c43d18c1512ce 0x254a413cead12ae 0x209e12e88270ed2 0x1da44a9868304c1)))) (q (q (q (w 0x3f441388f702ce 0x229c373852315d2 0x99413187330ef2 0x144c1800712d6) (w 0x44c12f425d84ba 0x260a12fcead12ae 0x24d2130c0051baa 0x1dfc520860f0806)) (q (w 0x3b242a88713130e 0x15a42b585e709fa 0x256c12e8a6b0e4e 0x1412f89670a5e) (w 0x261a12ec00712d6 0x100c10d86c11576 0x98412e8173126a 0x42c4b389190a5e))) (q (q (w 0x3f41c388f704be 0xe044ad800712d6 0x260c5748ead12ae 0x14bc71c425d800a) (w 0x23dc12f896715d2 0x254c344889b12e6 0x25ac002898304ba 0x39e44804005800e)) (q (w 0x9762228642800f 0x11b212fc4df1c7d 0x1c34580426189aa 0x9962978e0684c7) (w 0x367a222ce25000d 0x2ccc003446d8e3a 0x1b0638b8db88c87 0x2b1a3b4c4d11cb5))))) (q (q (q (q (w 0x1c746e047798e3e 0x209e3938da88eff 0x355a446c68d1129 0x8bc69748958442) (w 0x235e1e98c769137 0x36121f7c32f07dd 0x340a048f78be2 0x24c477413d827a)) (q (w 0x20c4f641419342 0x3b461649019342 0x16542d084a69233 0x140848cac926b) (w 0x4dc2ab8b0492a7 0x7924abc7130bb2 0x257e3b1895b9da6 0x36624b3c27b06c9))) (q (q (w 0x2c641b3496b800a 0x1cf42e38b0492df 0x25de26b876292e7 0x290a4bdc51f0c7d) (w 0x33fa4bec18514ba 0x51c2af49839442 0x51c2388b8e930f 0x29760028a430aba)) (q (w 0x1544563c1391a85 0x129c2cd854095b7 0x2ba6002879712d6 0x2a942d684c50a81) (w 0x1eec08d4b19949e 0x24c208dc0051826 0x3b9431c47bb8b56 0x2d3e2e987649667)))) (q (q (q (w 0x1caa5c7c6dd1b61 0x8bc1964b0d961a 0x19c0358566865b 0x16c02f856680d7) (w 0x1c8c23e8c2a9723 0x30562308e8c976b 0x30b639c85fb0ed5 0x30e60a586031591)) (q (w 0x17f60a585fd0abd 0x2bda628c84508e9 0x31ae00285fb0c02 0x42525c3471495) (w 0x1d7263bc51d0a2e 0x1552656c9650d5a 0x188a67fc6ed0e02 0x1afa697c627097a))) (q (q (w 0x1445946bf800a 0x304e0028c129167 0x1e22004c0050011 0x144f84789800a) (w 0x1e5e002879693e3 0x1e4a407c005101d 0x144024793800a 0x201e0028806900b)) (q (w 0x1e92400c0051001 0x143db47a5800a 0xb1e00282c68f6f 0x34623e0c0050f81) (w 0x1457b4d19800a 0xcae002832a95ef 0x5121ecc00507b1 0x146724145800a)))))))) (q (q (q (q (q (q (q (w 0x34ce0028d9c99cb 0x3a6240ac0051029 0x100c7224005800a 0x355e09288409a87) (w 0x361608e812913d9 0x17e459e82211785 0x1ff44384d998806 0x1e5a6cfcef31b3b)) (q (w 0x4140f981f5009e 0x7d2082c1150366 0x65c027c1f3009e 0x4147798107000a) (w 0x129c3dc87db10da 0x188c3138d2f09d2 0x2adc41487e30d1e 0x1cac4f581059062))) (q (q (w 0x884212882d165e 0x1cec59d8a410ee2 0x366420185f90ede 0x6ce3c98804822b) (w 0x98a0a7c14f0abd 0x188c4eb89d30b26 0x2a9455b8e85088a 0x20ac4188105149a)) (q (w 0x3f408a84251052 0x2cec3b7873b1b32 0x100c3b882211482 0x44c5e141058bf2) (w 0x7d632289e8822b 0x233a6ccc3750ce9 0x100c0828d159a2a 0x304c3d441058442)))) (q (q (q (w 0x259c13a87a980f6 0x1e4c3f74da986ca 0xab40128db184fa 0xab60898c051b52) (w 0x356a6d4c6010ee1 0x1dc26dcc5e90b2a 0x5c4394dc18be2 0x285e50b801b0022)) (q (w 0x34ea6e7c797094d 0x5b42b44d3b845a 0x25da6f3c5370e4e 0x9d41b2497789aa) (w 0xd426884949c0f 0x384622c8e0f1b86 0x24925a2c6ff1689 0xbe40f24e258216))) (q (q (w 0x9a45f04e3985f6 0x1ee443685b497c3 0xd8c0168db08f73 0x1e24572402d86c2) (w 0x2b960a5897c90db 0xb4c1fb4db18436 0x121c3394e3f8592 0x46a722c7230542)) (q (w 0x17a45f9411b81c6 0x45c3cf4e5b8bde 0x1e7e5278b130b62 0x398626d84d30c6d) (w 0x37a2056c2fb0159 0x4bc2a74de9878a 0xd424a4e6388c2 0x3a16230854f1cf3))))) (q (q (q (q (w 0x3a36301814b0abd 0x229c3d18aa517b9 0x1c940fa4bdd9162 0x3a8e5f28a409d33) (w 0x27a2756c5f11481 0x11bc33a49e98e4a 0x2fcc40b84749d63 0x387e2438e1e9d73)) (q (w 0x2962762c67f1461 0x3b265358ec78e66 0x2bda765c7d1030d 0x2bb41b14ed58d46) (w 0x31463cb8c509dbf 0x30061bb846f1801 0x1972770c7250cee 0x3a4c32d4ee584de))) (q (q (w 0x1a541678ee98cba 0x3bc22442cf8d32 0xee456f40438086 0x4a408e84488d2b) (w 0x27a2776c24b0322 0x3a0a34bc6990d2e 0x14bc6e146998a5e 0x10a24f4c5cb0e26)) (q (w 0x2c0a777c4030436 0x18fa581ca4d14d6 0xf0c4034ef18efa 0x2af42114ef38776) (w 0x3be6048849a9def 0xdda77dc5a31799 0x10a277ec3fb0286 0x1fb44004eff8466)))) (q (q (q (w 0x3c061918ae08fdb 0x1fda781c0a101ad 0x267c390872f0e16 0x165c35f47f78712) (w 0xdfc1c482ce8d7f 0xe244cf42cf9442 0x1fdc39682cf0d0e 0x1cb61378366859f)) (q (w 0x10aa3fbcab90855 0x2e2c6114a21974a 0x2e2e13a83609573 0x3b1e7638b250845) (w 0x3c16393817315b1 0xd82783c0e70dcd 0x5a442a4f09868e 0x2c0242ac53306a6))) (q (q (w 0xffc6844b018e26 0x3c2e67d87c09a13 0x320a786ca6306c9 0x3c3e31186270b2e) (w 0x3c460a3814d0f2d 0x1cde39b83c10e95 0x1ccc6114f1395ee 0xf2c19784229e2b)) (q (w 0x3c6664186269e2f 0x3a2a78dc44f1669 0x16ac6104e8b8466 0x3c7628f863a9843) (w 0x3c7e20083ff1009 0x22ca58cc5251631 0x37ca790c36704e2 0x1f4a6f9c7770ba6)))))) (q (q (q (q (q (w 0x1a2c51847d3826a 0xb3c7624a31859e 0xb3c34b8a28859f 0x2bda167ca31133e) (w 0x142c49a469789d2 0x28a62848494933f 0x28c66f486e51775 0xad2762c7a3154a)) (q (w 0x4644074f238522 0x1cc0a681869e4b 0x6d60da84229e4f 0x1582794c7931e3d) (w 0x3cae788879708e6 0x2afa6d4cf1f1b51 0x3cb6300855d09de 0x1ff63fe88710b71))) (q (q (w 0x18fa797c31f07d1 0x3a7c2ae4f31848e 0x129c3d7807a9e67 0x166c39a8b0c8f5f) (w 0x1a9e353874a961b 0x257a79acf111269 0x3cde12987770ba6 0x3ce63b287310ed5)) (q (w 0x25aa79dc7311845 0x9c5cc4f3d804e 0x3cfe2b0818709da 0x80a7a0c0270315) (w 0x15e479f4f43833a 0x150c2a284c31486 0x1d1c1b34f3f8a4a 0x1a4c6b789ca9e8b)))) (q (q (q (w 0xf141b34f478d1a 0xb1c40d4f4984ea 0xc2420442c787ae 0xd2e3c9834a87af) (w 0x2aa40dc3ed1e6d 0x1cf4289851f0022 0x18ec0f282fb0d56 0x37cc1f687110ec2)) (q (w 0xb3c12987770ba6 0x5340a3896a9e6f 0x9e41b34f4b8882 0x107459e4f4d8786) (w 0x1a9e1e586a69e9f 0x2e643e2800302a1 0x16542618007126a 0x3d46153867282a3))) (q (q (w 0x3d4e3498691113d 0x3d563468bbd1465 0x3d5e13883c306cd 0x129a65dc73b1975) (w 0x1dc43b784ef0e72 0x3d6e058806c9eb3 0x1cee39d83a10edd 0x115a7aec4e50c4d)) (q (w 0x130c2dc8871103e 0x1aa626486a8903f 0x21c62d6859b17e5 0x25aa784c3c11e11) (w 0x3d7e2a185450986 0x198c7b0c03d1d11 0x9c41e783669ec7 0x3d9e41a87ee9ecb))))) (q (q (q (q (w 0x1bec32d4f6988ae 0x3db6356828a9ed7 0x2a1216bc2cf05ad 0xb3c5cb4a85859e) (w 0xf8e16783e2972f 0x2e4a1efc2cf07bd 0xb3c1ed4b93859e 0x29861678a6087b7)) (q (w 0xfc2636c2cf18d9 0xb3c00843f1859e 0x2c261678b088023 0x5a42dc2cf10b5) (w 0xb3c00d4017859e 0x32de1678cb68037 0x342a6b8c2cf1ae1 0xb3c59b4d0b859e))) (q (q (w 0x3a6e1678e9a966f 0x31da690c2cf1a41 0xb3c5f04c77859e 0x2f8625d8628859f) (w 0x38e00380e310d9 0x213a436c01110f1 0x3a6c0088f6f8036 0x214a7b8c5190a26)) (q (w 0x3dce008801b002e 0x3284122823d11a5 0x6c00b886c9943 0x26bc40d8bd090db) (w 0x6c4204f7581fa 0xf1c3a94f778022 0x3dee02685609ef3 0x3dba7bec6df06c1)))) (q (q (q (w 0x20127b7c011002e 0x24727bfc3bb0786 0x44c4d74f81879a 0x3df43a64f839212) (w 0x23cc08b88fc9f0b 0x44c4854f8797a2 0x2943594f899362 0x3e2e0f287650146)) (q (w 0x19ca7c6c479092d 0xf0c57b4f8f8e06 0xf8c19c80d49f23 0x2840ee81e503f6) (w 0x3e5605b80d49f27 0xb5a7cbc14b1b91 0x7940ef80a3033a 0x94c49e4f9987c6))) (q (q (w 0x105416b4f9b847e 0x1bc5144f9d882e 0x38a514c18b0c4e 0x1bc462140e38232) (w 0x3e862e389cc9f3f 0xa6614c80bd00d9 0x727d1ce390ec9 0x3e96008801b002e)) (q (w 0x37c0f2833907c5 0x1d8a7d3c51b014a 0x134c24b4fa985e2 0x3eb61a988789f57) (w 0x3d7a7d7c0950931 0xfd43b24fb18062 0x9e41b04fb38d5a 0x5c7bb4fb58786))))))) (q (q (q (q (q (q (w 0x3ede20582d69eef 0x311e1f18c4705ad 0x34bc78884e5094d 0x5ec08886271936) (w 0x214a7dcc4410be2 0x3cdc7ba4fbb92c2 0x23f44d780fd1f0e 0x3ede2078fb69eeb)) (q (w 0x3ef60b4816f10e5 0x3efe08181110f2d 0x21aa7ddc44d1f75 0x1af43b64fc182d2) (w 0x308c39c87fc9f87 0xbcc1484fc588e2 0x3f1e15a8cb101be 0x1c9474a83e903e9))) (q (q (w 0x182c308886c83eb 0x3f2e17283609f93 0x3c7c3b686cf0845 0x1ccc1e3874b1526) (w 0x24c28f8fc69f9b 0x3e745f182d69f8f 0x3f3e66a842297c7 0x105c7ce83e31f45)) (q (w 0x1bec376870306ee 0xfa420b8dd29f47 0x15726e9c9610ce2 0xb8c13e4fd19e96) (w 0x3cdc40d4fd386c6 0x16c41e987509037 0x5a44f6475198e2 0xfa43384f3782de)))) (q (q (q (w 0x24c408689129fab 0x3f6622784969faf 0x1e4a7edc25f008d 0x3ee42ae4fdd829a) (w 0x14944338ab71486 0x318e0a58c629f73 0x2a9a7efc4c30ff9 0x2a9e2928d730b4a)) (q (w 0x16bc228809b1585 0x35ce3b98ebc8137 0x27b275ec2811815 0x22ea7f0c15702ba) (w 0x147445d4fe38b82 0x8846c34fe58a2e 0x184445d4fe78be6 0x3fae22887fc9fd3))) (q (q (w 0x304218dc1a70635 0x244c4988fd7044a 0x3fbe06e88ee9fdb 0x25227f8c6ad05ad) (w 0x396a7f9c84302ae 0x20cc44e4ff5901e 0x3fde7658868913b 0x346a7fcc19501d5)) (q (w 0x11c43e64ffb844a 0x30427fec5ef0a16 0x8746c34fff8b46 0x3b563508ed4a003) (w 0x400e2e085d10035 0x22ea800c5f32001 0x50415a5005833e 0x1094211822f0646))))) (q (q (q (q (w 0x30240c450078556 0x402635b8c749813 0x3f8a711c5d31c45 0x173c4364fe38ba2) (w 0x13475c500b8b7e 0x61c52185610c02 0x403629287c910c6 0x12227e7c4011f9d)) (q (w 0x403e24c849d09ea 0x404614284630cbd 0x4042809c5191175 0x3f6e14284631fb6) (w 0x29343e78b2b1e7d 0x2e4a80ac80b1026 0x1f240c350178e02 0x406601880251662))) (q (q (w 0x198280dc0311661 0x290a80ec6e90dea 0x168c2f88b691762 0x2a9e08b8aa69763) (w 0x213a80fd01506c5 0x2bda810c16902de 0x166c57b50238d76 0x19342a250258b5a)) (q (w 0x409e35d8c508c9b 0x1ccc76086cd17d9 0x21fc31085a30a4a 0x150c42b8aa514d6) (w 0x40a62f885a30a4a 0x40ae11885110c51 0x2eec2d28227155d 0x3cce7998620955f)))) (q (q (q (w 0xdda510c3371441 0xa7c0fa902d882e 0x40c610d8184a05f 0x373e23984711b9d) (w 0x3462819c3e912c1 0x7dc3b884eb0616 0x21a443387e5119a 0x23dc7f38a43097a)) (q (w 0x88464a85f10a4a 0xc42a2430b8806 0x2c4c55283651ebe 0x8d419b842891ef) (w 0xd941e1827c992b 0x3fac2a14fe786c6 0x2c4c5528de90a8a 0x40d619c82d69fd7))) (q (q (w 0x10744038db91e31 0x9f281bc5250786 0x17c450c47ed8fda 0x1e2281cc9cf0eee) (w 0x1ec3d587d51ff2 0x217c1dd87a312ce 0x1eba729c5451ca6 0x8bc729845108aa)) (q (w 0x1f240c28187044a 0x61a3d7c1131fd6 0x5343e488631ef6 0x9f43f587aa9ca7) (w 0x61c117802500f6 0xc40f47ab830a 0x2a9447b85450a86 0x30141e187ab0f92)))))) (q (q (q (q (q (w 0x44c80a852506c6 0x3cdc80282068f57 0x116c23183fb18d2 0x306c24b8a590d8e) (w 0x23bc74a851f1456 0x1584117806f08de 0x29345358185030e 0x8fc42f88570fa2)) (q (w 0x15147ef8542903f 0x1ab419e8c069ef7 0x50428f8c1b17c6 0x8fc4c282ab11de) (w 0x147c60d83e2980f 0x8bc4778141180e 0xaac13780250316 0x40ba603c23f130a))) (q (q (w 0x115479a4feb8e4a 0x3cd629285450a86 0x16e435d883b1b51 0xf0c76f4da99fbe) (w 0x130c7ef8da90d76 0x89455288cd0a8a 0x25f480a886310ce 0x44c2928a4310c2)) (q (w 0x2e64112878ea05f 0x28aa3c7c4c31fbe 0x3a5479e878f08e2 0x15142a1846f0986) (w 0x29343e78b2b0aba 0x27ac292880b1026 0x28aa3c7ca230226 0x30b461186b71d32)))) (q (q (q (w 0x3d7460e503b8e72 0x40f61c089ce9ebb 0x40fe0a681471e79 0x41062df85cf1175) (w 0x18e46bb85bf1175 0xf8c4af5043986e 0x411e61b8a18a08b 0x41266bb860b1175)) (q (w 0x253c08283c30615 0x2a9c49889eb0472 0x3e9e2ed8fa68617 0x410a825c5050415) (w 0x410e50c89130486 0x4122826c3b903c9 0x244c1219043208e 0x143c69950439432))) (q (q (w 0x36c2824cb3b0c42 0x413e4a78db18c06 0x3c7c40383270841 0x2c4c4188f4d1496) (w 0xf1408987c90f9e 0x1d47884327844a 0x1ffc19381850316 0x44c292809b094e)) (q (w 0x17ec3008225078a 0x406440484568137 0x1f241b38bf31662 0x3fb40c290150b5e) (w 0x44c0bc89eb0a4a 0xc9e4988225078a 0x2a945988fb106cd 0x3ec641584219626))))) (q (q (q (q (w 0x3dac3ae4fed8856 0x406638886ab08b6 0xb1a828c02506cd 0x34d2163c3a105c6) (w 0x61460887c91fbe 0xcbc2d78c6a8743 0x8d45e74d358802 0x414e20090369fbf)) (q (w 0x2dfc6088a4b1a69 0xf1429290151a36 0x23346164c11844a 0x346e521902f10ce) (w 0x3e8269ac14b2061 0x14945574fa18bb6 0x34a423650318be2 0x2b165628542a0ab))) (q (q (w 0x309a82bcb2b1775 0x1c3a82cc31f16f2 0x8744be470f8462 0x1d7c584505b8296) (w 0x216c19d833f0e7e 0x8c4757475f887a 0x8c45e78a3d20bb 0x3d7c5458a5ca0bf)) (q (w 0x36e46ad8ce10b42 0x290a52ec1130a4a 0xee41b34a8b9fee 0x180c108897c9fef) (w 0x17cc82d50618296 0x41967b288b2a0c7 0x2a2c80a80731e41 0x1adc2364f218226)))) (q (q (q (w 0x1cc4611876b1392 0x1f2c0ca50678df6 0x3ac41b83630746 0x15147af84570692) (w 0x218c03b8073154a 0x40542d0859510d2 0x1494430855f1516 0x3ae08990630be2)) (q (w 0x231c5528c030a89 0x149437d875520ce 0x1e8c1b341958be2 0xc5e18b8bf88f97) (w 0x326c039850b19c9 0x6246c386271dae 0x21a43e881110a4a 0x17c45218a4d10fa))) (q (q (w 0x1c243ba872e906f 0x300e1c588fe97f3 0x310c16b4ce597f2 0x41a62818be2a0cf) (w 0x36a82cc2a520b1 0x14547498c6505e6 0x369432e86c30a0a 0x191438487591f42)) (q (w 0x3a4e83486c898cb 0x3ecc7d0cf9d20b2 0x36bc0a1819518ca 0x3ac49e88df1942) (w 0x1a1c831905f138e 0x186c3848559131a 0x44c1ab895d137a 0x14942f88aaf1242)))))))))) (q (q (q (q (q (w 0x31963288544832b 0x272454d83890329 0x26320cacce517f2 0x6543408a9b8712) (w 0xdfc4d2419597f2 0x1cba0cacbf9032a 0x65638481951506 0x652541c2f10515)) (q (w 0xe144e541958e42 0x7920cac19517f3 0x198432d803d0eb2 0x3ece18f8b7899cb) (w 0x1c44231812919c9 0x29ac43f904899cb 0x14942a08857154a 0x196c7b68660a093))) (q (q (w 0x6541c189129edb 0x3db63888f6ca0b3 0x1982834c08113d9 0x23ea835c4630512) (w 0xaac556506d8d16 0x2112556d05920da 0x14942a18f33000a 0x21161c18aac800b)) (q (w 0x2ab64cb86891421 0x24726c8c68b1b21 0x1cb43304f338d16 0x22c422787a320b3) (w 0x41c6345899aa0df 0x242a839c6851421 0x1a2c4c550758d12 0x39f62318e7ca0ef)))) (q (q (q (w 0x188283cc6851085 0x1a2c4ce507b90fe 0x2864831894ea0fb 0x13ca83fc253047a) (w 0x324c840c19d0e7e 0x17c4831905f129e 0x420e18982c2a0c7 0x418e83185d31431)) (q (w 0x19cc33783752095 0x16fc45d84790c22 0x40c44a78a190b9e 0x2c24831893120c2) (w 0x261421684372106 0x191438887250226 0x10de7ea8672885b 0x412e21e840f06e2))) (q (q (w 0x23bc42f87d120b9 0x253c54682451776 0x149483f893120c2 0x10b482550638226) (w 0x1c948318c970c8a 0x10b60ca8a2b108a 0x10b4825c3811341 0x35a406e442d832a)) (q (w 0x3c7428f85bf0b9e 0x35a6037807911de 0x26e283fc0b901ad 0x10b60ca842d06f2) (w 0x1c0c61ecc3d0ab9 0x50c25383770c02 0x16bc22a900d1e22 0x2cac2a185450b3a))))) (q (q (q (q (w 0x202c4098b13149a 0x1494511827506ce 0x1c9449889eb145e 0x3b2a842ca2b054a) (w 0x15842f388691ad2 0x27ac51785251e42 0x80c3058a7e9ad3 0x50c1bb8a7f8416)) (q (w 0x11bc8188a191ad2 0x19141618673063e 0x253c17f89b90c92 0x1c944988bd120c2) (w 0x28ac2189085054a 0x2a144dc8c6d0772 0x24c45e89061129e 0x26141f583e707da))) (q (q (w 0x10b41f389b920c6 0x6548258845032a 0x35a60ca8c96885b 0x1c941bb82a520cd) (w 0xb5c7d986729d97 0x3c861a8836f0df2 0x1c9477487551d96 0x1b7c6374fb38c8a)) (q (w 0x29345358c050aba 0x151442f88570f46 0x302c32d826f089e 0x3ac0a18fb30d5a) (w 0x15646b486490c8a 0x1c944c289eb145e 0x2abc4988a2b0556 0x44c82d894f0a4a)))) (q (q (q (w 0x65481c8a191372 0x3ac3888c9681d7 0x145466640eb832a 0x67c0cd80a51176) (w 0x3aa557c1df03ca 0x2114217843b06f2 0x412a075c42d0eee 0x40c44dc442f832a)) (q (w 0x3ac1f683e71262 0x10b43bb8a19085e 0x288a075c195108a 0x1a04825442d8e22) (w 0x3ae0758195085f 0x31be22283491ebd 0x2a66220843f1531 0x37aa6b4c7111c99))) (q (w 0xe044c54deb9f72 0x40c61c089549f67 0x5340a3801f12d5 0x150c5218f6d0986) (w 0x2cd45528a4d089e 0x44c32288a7114a 0x262c4cc90710e56 0x82dc525131e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3925396717713596383555582153961607545359867910),(3,548888),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,51177306242105847302383458256748167174),(25,66497856775238581711192197),(33,7342691439533838475398),(39,86441664369572614550798343),(43,84929621543246900267909127),(49,113260906021007),(53,122060220457095),(66,5903665252851260727429),(75,62871448287302216013889668),(77,144296507004969032677219520349741487693841),(86,1067465272343003277),(89,9224227824150619873437),(113,25691629156803867679301638),(117,9334921762001652457536),(130,436884902009806879),(138,210469454010749894714980565017),(141,163423802254450953630540414980),(152,1031445275242569881),(158,954862087519273109),(160,1116968032187777040),(162,983009019136208714960300400665),(167,12617996332616565121031),(168,144296340892049234050952912644575064154118),(172,729667262408097924),(202,1139547600761561152),(209,8080475631340185878675),(210,999901932284960910),(217,262463237744553761983627837444),(218,96716463925149483609071637),(223,837758051981418645),(230,62870636581021727692275848),(234,66800826099900788803485832),(241,1121523314164293729),(245,1445708812874547232),(246,3252503),(250,127008962363561),(288,716156463458975889),(302,218259904036963),(303,16913375373),(304,125359158239381),(305,1121517267924459668),(306,1121518367436087446),(318,10773348923201055662084),(319,779215655408902277),(325,810742502202318980),(326,8117526753722108256404),(327,1026919682362613892),(328,1026919682631049348),(330,1324114368627269638),(332,59848285192545700758487175),(340,1035923583082487942),(342,3434430467545675139617442544597636995849723910),(348,1585381974309847072),(351,945892588104166460805685567520),(353,130857387729071),(355,307041168638461097597651427356),(359,1040433780048076967),(363,102266259734690),(385,210013029539887),(389,337586861802491934195857145817181414924310),(395,621519652608819464237596442765),(397,557139212270719283052967755910),(403,22655015000107631042220583160374725659092641325078),(405,14905446628855839596585),(406,11806208974138261053457),(421,19949416080169151068422148),(429,37782916796576829731733536),(431,1866130252360779871084523250941964),(455,84116934918184),(458,73752592509740249678544980),(464,11327819759493404175905871173449046082901741060116),(467,1270082716897075218),(468,126035017979635242799349786),(473,9076897086833086128283),(474,563003285574426694),(491,11732629165626513375262),(492,307041168527758110209454997532),(493,869298643609600157),(495,851279847053607069),(497,1139514621251829917),(500,16040648878),(503,563000535318634528),(504,1139514621721690274),(508,9298023808193998979227),(510,11806479192865621934111),(527,7748727293939270622022410609287190),(528,69288037731723697135210547218877661190),(531,37782141889192951520952351),(534,1139547061609234532),(535,136352394838119),(539,1108012517094178982),(546,186922681524277),(547,887298196832829572),(548,896305396087570564),(549,950348591616016516),(550,124804368744580),(555,1459221259950268420),(566,1121527164602957921),(570,1468229558850871302),(577,9445872500153832145056),(580,1035945575865442438),(595,15053020595190753755202),(597,923326993851793540),(599,1031448573777313925),(600,932334193106534532),(602,986377388634980484),(603,119860593524899),(610,14020088513049064480837),(614,129661279064764051601522700),(620,108313439240333),(622,1035950524204638342),(633,1126004373065261210),(669,981902380739747986),(679,120960574849172),(683,1130537661654278292),(691,122060220711062),(694,123709488226454),(700,1531276106215890964),(701,127008023134358),(702,124826092304153396034289690),(751,1135030266232471708),(754,515044718053547161499015979150),(758,12986944727639021322271),(763,12986944721041146249247),(766,12617982821817683009561),(780,1008928925903593630),(801,66526158282805),(803,15436906723),(805,29319919527907518889558048),(806,102762421355449467036540948),(807,136903425425472),(810,1139534415213011092),(815,129757741613220),(818,131401304367238),(821,549702808392734963764938588302),(822,131404995559591),(826,130857387475110),(842,851246854388973600),(843,2251609936497483573855380341899308),(844,1139534415213011140),(845,138555311210682),(850,309521885785468468857410125844),(851,14020088513049668362285),(852,13429788191944442880044),(857,130307430383788),(858,138554371571884),(863,2535576054278599099717986134999084),(864,125908847075538),(866,16040902862),(867,16040902830),(868,16040706222),(883,1878068121400131634),(892,130857387319462),(903,10330613552982870114321),(918,1387199398966370324),(923,1711436585125765173),(925,210013029638203),(929,140754200223957),(935,1711436585126035516),(936,37783433354946641343717405),(939,1585320401323089952),(943,42540427918930686869821692343330537617),(945,1153060608667254972),(947,12618009843414641926169),(948,1153060607123661005),(956,9187491976835109216406),(959,9224493560170953719986),(962,3579082729299630407712),(963,125357210992681),(964,1769950938648330244),(965,2810177),(966,140754468937959),(967,127127681858965958334842907779677897064654654062481265892668882950),(968,126033542186047456325828627),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,7748447747163028619411),(973,15385147558008749203476),(974,66497856775239681491239059),(975,15385147554160458506269),(976,4612100396326377136148),(977,3547445),(978,1751958533056086060),(979,1873533183275270176),(980,19948751844240868136501252),(981,6227534774450568299419228198452185511127334798187191391666182),(982,3318025),(983,51015964878429037672283568008560620447151711589685390352371073030),(984,3318029),(985,3350797),(986,3547409),(987,1769972931565568044),(988,2150173130585465956269840052797468),(989,9150287690829337993309),(991,210013633888318),(992,25994340227052891329839108),(993,3514653),(994,3350807),(997,1950091627557322772),(998,29319919505397767626555414),(999,3514649),(1000,3547417),(1001,1031445275242373253),(1002,3219739),(1004,3318043),(1005,3350811),(1007,139104663568468),(1008,3547421),(1009,3383583),(1010,3547423),(1013,3219749),(1014,262473513614020486333089488900),(1017,2810153),(1018,3449129),(1019,29319919527907518755242016),(1021,3547433),(1022,2515281263158786803703400460992540),(1023,14942340130748496445506),(1024,1783483730447679532),(1025,127008022667411),(1026,1819512527466643500),(1027,1842030525603495980),(1028,3252549),(1030,963862685744357416),(1031,1787965337157812228),(1034,51177427936563469212387987540404125700),(1035,3252551),(1036,4612122914324513988628),(1037,9335065933271935459476),(1038,1711436584656052277),(1039,17125453941090102901652970541123105412499025702632507972960276),(1042,3350847),(1043,118211795796103),(1049,3547457),(1050,3318085),(1051,168797668231338786826306289714199779262485),(1052,3318087),(1053,3318109),(1054,80273342496875),(1056,756685010740740136),(1057,1026900988382969956),(1058,9334921743859576209432),(1059,954843394345042004),(1060,9224480056518695886995),(1061,63475173286816934754680979),(1062,864771401797632064),(1063,1134987379439861884),(1064,963850593599782998),(1065,1035908187637710950),(1066,117108659953811),(1068,959354142341644435),(1069,869296994543485073),(1070,1121526064957112516),(1072,3468402264857574031380),(1074,1040437078246555688),(1075,3514711),(1077,684627416702812184),(1078,981897982156111924),(1080,119688268305299409180672066),(1081,1008886589873487968),(1083,12950091770787864870978),(1084,810728206269186100),(1090,1932097572764778528),(1091,657604719426961424),(1093,549492486222389279),(1094,307042076661112988414421516332),(1095,3383655),(1096,2941237),(1098,495449289687171103),(1099,7859263343234412331142),(1100,3481969),(1101,2398355975300804935697),(1102,3023169),(1103,1860053722890649650),(1104,9335065928322052685958),(1105,1134992872366907445),(1108,3121529),(1109,3449113),(1113,51177427936563469212387987541813526534),(1114,125908377272456),(1116,1387176309222187028),(1117,1117012568181407864),(1121,3137845),(1122,887298197302730884),(1131,562996688168853533),(1132,11843372695856515293204),(1136,37782068102212808392048669),(1147,69288037731723697135179020372218626054),(1152,9150242661430939549736),(1153,1116976830361927800),(1160,981897982155882520),(1164,1108003719121903763),(1169,127008761233574),(1178,123314344747336099095494722),(1184,711649014467035166),(1193,14942159953224739758086),(1195,1153060607123431581),(1197,71637267518359673010102420),(1199,633901773084911518938060529812),(1200,127008761233577),(1202,77380587633871626778149068),(1203,11363649242107861958661),(1205,30225949706249592599789572),(1207,1535760461839237140),(1209,1153060607526084765),(1211,1153060606586691772),(1213,1153045214430232721),(1214,28412966877236173258014740),(1216,633901773675283912484691009733),(1217,1026940575633997924),(1219,12617996332616565071891),(1224,9445872501804441968788),(1231,123314344747336099095519298),(1236,544971293066526751),(1243,15790975927630359339028),(1247,7859069664260307075112),(1254,981897982156210240),(1258,544971292596756509),(1260,125356406153268),(1262,138553766936697),(1264,125358553636948),(1266,810733703222796349),(1268,1139534415213011077),(1270,1116972980930379896),(1272,262468981064678267941168398340),(1278,981901280825409620),(1285,981902380337037398),(1291,1008926177124515936),(1296,19647258322155502548688904),(1300,7140101486756447433685257303564308),(1304,102770058298488782395449373),(1306,138555176222784),(1308,12618036870511105556559),(1309,5132068674705623946038599567777845),(1310,2892057),(1311,309514329740841444447195701270),(1312,210015110283326),(1313,1540282755446382614),(1314,210013029818430),(1315,1265563178176659478),(1316,3579060201952221798408),(1317,11363577188362718978073),(1318,3383639),(1319,3416445),(1320,1139527817807241369),(1321,37783433354953239219109920),(1322,66499000599473590939918484),(1323,42041825443638678169279933591151755396),(1324,210014909030462),(1325,544759509646406076895413289100),(1326,1716474333796188703747318046939587219191107065728225918982),(1327,1265563178176757782),(1328,68009604521225754697244822),(1329,1540282755446104086),(1330,8191075032088595030158),(1331,9445872506202152935572),(1332,1531274456680013844),(1333,3383679),(1334,3137917),(1335,4612100397426224365599),(1336,56826191963905616159858828),(1337,689133764974657566),(1338,1098995421160833157),(1339,118211795656837),(1340,11363464594523139842073),(1341,11363487112521276694553),(1342,1711436586065633372),(1343,557130448259507860340447821966),(1344,194071185047614),(1345,851279296895164548),(1346,869299742987010207),(1347,3137913),(1348,3137657),(1349,28412966877232324765974536),(1350,9150310206077084893214),(1351,3121473),(1352,1540340484101824594),(1353,1711436586065240109),(1354,194072191680574),(1355,4058720597062372016160),(1356,423386199433437204),(1357,136902083084328),(1358,140754200477909),(1359,176479804309566),(1360,3449141),(1361,15348127970173423058976),(1362,3416405),(1363,3579060210200840937501),(1364,3448953),(1365,10268180520),(1366,1026943871618064480),(1367,41210530464963848838551576559135891576),(1368,9445746396066401747101),(1369,8338793068526037368872),(1370,1108012517094514854),(1371,3514721),(1372,4501469476429635403846),(1373,1139527817807241364),(1374,2629941),(1375,210015110414430),(1376,3449173),(1377,1866192158128120523177374324523020),(1378,27808430166953311500271636),(1379,7859209291242790887558),(1380,14094852763866106617878),(1381,14094852763866106617926),(1382,29319845709414273399390228),(1383,2891897),(1384,130307430383781),(1385,1099002018432434381),(1386,210015110414398),(1387,122060220391559),(1388,1108007568553975958),(1389,604181237950603219490953248902),(1390,2793593),(1391,544971293066657824),(1392,544971293200875552),(1393,4612077867332318527519),(1394,28412966877236173660692500),(1395,57429843203460139597349006),(1396,3791296842547965798877896812522907600360095748),(1397,120960574922900),(1398,210014103650355),(1399,6198795141428650868776),(1400,8302025743298779676831),(1401,139104663273524),(1402,959375034605666356),(1403,262470492037476332793191841836),(1404,139104663568436),(1405,968383332164452484),(1406,9445872513898734166197),(1407,7932996273582191190080),(1408,1139531666433941652),(1409,1860038328989564990),(1410,9445872513898734067869),(1411,1540340480276619346),(1412,633901773675207329297907171490),(1413,1585320400987488288),(1414,563016479982395452),(1415,10268082216),(1416,13758939272),(1417,3416373),(1418,10268532776),(1419,1153060607593439420),(1420,15385147574503235821645),(1421,1108003719927292039),(1422,117111746961555),(1423,125354527105048),(1424,1711489362825265260),(1425,130857387475113),(1426,3137857),(1427,4058707070319363227680),(1428,1391648023012311072),(1429,3514709),(1430,1153060607593250925),(1431,3449209),(1432,15384967400829514850324),(1433,1153045214430617760),(1434,544983389372448788),(1435,1031448024155627655),(1436,1013428126947205270),(1437,210013231210558),(1438,210013029646387),(1439,9335052421375286984858),(1440,4612122915425703477313),(1441,1531270607113969684),(1442,1153060608667254963),(1443,9224371956933029240979),(1444,227065190924350),(1445,11843233067774922489876),(1446,4612149924927296110624),(1447,76473782561670216627486877),(1448,703187724824897537175839735820),(1449,3121461),(1450,1391681012522254396),(1451,30527775292244086355132436),(1452,1711436584387518493),(1453,11806208974137992675345),(1454,7084252354570109820981),(1455,74357940935342691024781490),(1456,140754200477925),(1457,117111746961556),(1458,1445688469291941908),(1459,720660063086346385),(1460,208915598639164),(1461,1441240395807162416),(1462,1099004218328064164),(1463,208915598770236),(1464,16710533144),(1465,136903425425432),(1466,4612100385331395133472),(1467,1008928926440472731),(1468,554661822473859659052858130574),(1469,125909249728676),(1470,3449175),(1471,19647258394216945212899348),(1472,1387154318989631508),(1473,4501397412237050896406),(1474,1098996520874180756),(1475,1540284404713799750),(1476,1535780805086429254),(1477,11363649245956354228265),(1478,1441205211434975263),(1479,210013029818447),(1480,122060220211335),(1481,9298258017367942070468),(1482,37783433305411993916112928),(1483,9298190461723391656069),(1484,262473514794756239832709087236),(1485,1139531116677685405),(1486,9335151505515361181892),(1487,11806479192864883712025),(1488,76473634987712128721838227),(1489,71334740861516985945653381),(1490,1445673074249859080),(1491,1720442133703827487),(1492,4501442454832206561312),(1493,1121465031054565400),(1494,9224471042172615540923),(1495,1724931989905834064),(1496,4612122915425703395350),(1497,68725181423645),(1498,127008694296791),(1499,4612068869479717904404),(1500,68727597662268),(1501,12544222866021097578525),(1502,208915598770268),(1503,140754200461543),(1504,125354526449688),(1505,19647332235247982129446932),(1506,1544788004811014176),(1507,37783433354935644885319712),(1508,37783433354935644281241632),(1509,1711436586065338413),(1510,4612100396326712680473),(1511,1585320401456857105),(1512,810733700538114069),(1513,1585381974309830688),(1514,1711436586065633340),(1515,136903559659584),(1516,3579082729299831734292),(1517,37783433282890147018801172),(1518,13909259409475521249300),(1519,19647332181193240051105812),(1520,12986944727638082101280),(1521,549697972062271710891632468118),(1522,117658348167263),(1523,12544348967910376710169),(1524,1099004218326949925),(1525,475423382946137693177195593753),(1526,37783433354950489835978772),(1527,1711436585126035539),(1528,114860497212369227316109332),(1529,14610298737421724516418),(1530,1711436584052219964),(1531,15385147560759206117436),(1532,16710983744),(1533,75566055071195379098968221),(1534,1261083214357930004),(1535,2531609),(1536,846825343151766330858523050071),(1537,136902083084312),(1538,11363577184513824161817),(1539,14062258958350073343565888104712124063277797235100365288013829),(1540,19647332181193240051105800),(1541,1139536614974136484),(1542,1531332180906229780),(1543,864776896871931929),(1544,1182075624255238631937928457206652540115140628),(1545,1751936540138848260),(1546,959381083127947397),(1547,138553766936617),(1548,1540340480477945938),(1549,62870599741582824055120008),(1550,1540284404713824326),(1551,12986944728738130296861),(1552,12987070831177568067609),(1553,210014909030494),(1554,12544348966810663755801),(1555,1121523316177813670),(1556,963857191877664901),(1557,1108009218089869510),(1558,210014103625815),(1559,14430027923),(1560,1117010915222388856),(1561,66497856833789775383339156),(1562,1153045214430601376),(1563,1153060607928934560),(1564,14094852763865636397081),(1565,8781442908838572581009),(1566,846825344332520074560618029138),(1567,544983388029968409),(1568,8117504253864033755205),(1569,75564874335441879278280861),(1570,1108012517093662791),(1571,5131994375935777747448446611333268),(1572,62870636653088118829883528),(1573,1108012517093875847),(1574,959382182505652377),(1575,9003042556540749947013),(1576,30830486412040401280090116),(1577,127008761372838),(1578,127008962699430),(1579,67102393539577835217404049),(1580,7674638256169192398983),(1581,14020088513048594579485),(1582,127007552766087),(1583,4612077878328575647773),(1584,66497856797758229383905413),(1585,4612077876679308206105),(1586,12544240880419606929428),(1587,684626311486185496),(1588,8781650092015765151889),(1589,262472003526792244406432153644),(1590,1139516821281816738),(1591,6896266878942124191754822730432516),(1592,12544348966810663952413),(1593,136354877866025),(1594,1108016365720871110),(1595,1013429776952729733),(1596,1720443782971269151),(1597,544971292261220383),(1598,77380587570812985120686244),(1599,1720443782971244575),(1600,76472122102460217629556876),(1601,15053020599039849799746),(1602,1130538760830238870),(1603,29319661241968038544654368),(1604,10330320812410021150725),(1605,1441187618913329184),(1606,3023129),(1607,7932901679850289528979),(1608,9150242665829321703544),(1609,9150454357554480742416),(1610,1441205211435089937),(1611,16644866089),(1612,1585320401255530525),(1613,1585320401255964704),(1614,12986944727088862855199),(1615,29319919527918514005606420),(1616,725166955476254736),(1617,9003002017000365400221),(1618,1139527817807437981),(1619,936862535100989575),(1620,139102516822221),(1621,9150589481488032718968),(1622,77380587633871626241147053),(1623,1108007568553697430),(1624,7674638256169058181253),(1625,1531345375045763092),(1626,11732683208822041722910),(1627,65893984233300869403254917),(1628,1585320401323008032),(1629,210013029621791),(1630,4612122919274463854624),(1631,968379483134885918),(1632,12987070831176964505632),(1633,208924121587772),(1634,208915598712892),(1635,208915598762076),(1636,968387732626989206),(1637,1711436584052031547),(1638,614081130122138649675026276472),(1639,229256563884124),(1640,208915598712924),(1641,9150553421901131186296),(1642,210014908588079),(1643,1098981675319459988),(1644,1108003719927611551),(1645,127008492937429),(1646,114859759342597481028755488),(1647,1711436584052072507),(1648,10330559509787811454981),(1649,544953148775759880),(1650,5213205735017699649397080919842949),(1651,77380587498732848476881044),(1652,25636462686),(1653,210013029670971),(1654,130857387704535),(1655,6491004974942431212025287014883360),(1656,14094897806459651350560),(1657,1441220604597854240),(1658,990910129817165981),(1659,108312969494662),(1660,9076838520244573429910),(1661,12544200348019135275027),(1662,1585320401322639391),(1663,1022438075987951764),(1664,127008023158934),(1665,1391629878721429524),(1666,210019539697758),(1667,9076766462650535428255),(1668,210014103412795),(1669,8043748802220791185540),(1670,1589788262325731336),(1671,1026938370905522217),(1672,9150584977888807780472),(1673,14430126215),(1674,1724914395572043808),(1675,4501428928088392564768),(1676,63472786966907651102848931733105393708),(1677,11327864374596757672120642850157152776184955871254),(1678,9335169515514481582200),(1679,15975263196342934249477),(1680,626471413061253001856599474333),(1681,1117010915222290462),(1682,74961333834901890245099640),(1683,9335183041156771053688),(1684,210022760923230),(1685,127008023117960),(1686,1117019159478968361),(1687,1585320401457225760),(1688,14942340134597927993410),(1689,68623545450574200442419604513853259820),(1690,10330568530181138620436),(1691,15532302638996890222600),(1692,12987070831177568526368),(1693,12987070831177568362525),(1694,1265564827913945120),(1695,29319919473846178935898120),(1696,74357461301979076122427542),(1697,1441187618913247257),(1698,13758505093),(1699,1711436585126035547),(1700,127008492937366),(1701,1108003719927685279),(1702,114362498031751),(1703,125354794885148),(1704,13960265861),(1705,1026937277233332422),(1706,15302303785),(1707,64381498707634834069553192),(1708,9002970490152766840979),(1709,29319919527918515347783700),(1710,138555311235258),(1711,14899929223),(1712,4501501003276764282912),(1713,4612149942521629999136),(1714,4058707070318423572511),(1715,16040730798),(1716,1139537714687279268),(1717,792726454291169289),(1718,7674638256168252850309),(1719,14020088513050138124341),(1720,4949465080691734459407733284421783),(1721,76473782584192612810850461),(1722,1153045214564835488),(1723,1153045213557817503),(1724,1121513419298078868),(1725,15503909011),(1726,6198822165229935296552),(1727,1139534415078654100),(1728,188573626908734),(1729,127008760733831),(1730,9150292209824074612856),(1731,29319919527919614859411478),(1732,756691605327175720),(1733,1540298698834763798),(1734,9335047913923944972316),(1735,1108007568553951385),(1736,15302197369),(1737,7342560826347343609896),(1738,7785255666367503343748),(1739,1720431689014452255),(1740,130857387475095),(1741,1008898681883779112),(1742,12876304794493026664514),(1743,20605184100368234344513846969725632540),(1744,12986944724889504325663),(1745,1099008066954502308),(1746,1121526065091354820),(1747,756692158707171368),(1748,34894734381773292267662026738197350907118994423836),(1749,7859128219301800099880),(1750,1121523316177813639),(1751,1121527164602982497),(1752,3210116310529996955668),(1753,127008023118020),(1754,1098999269787607236),(1755,53198824209243672341971077),(1756,29319808824936074953621524),(1757,9445872506202488479932),(1758,4612122917624860639254),(1759,68727597809726),(1760,1720435537305329726),(1761,1098999269653364869),(1762,1121517267790217349),(1763,1950076232515371028),(1764,10330415389101976133654),(1765,10330613559580208341014),(1766,12544222866020157857817),(1767,2150190460839210870385628521054212),(1768,1535760461839351828),(1769,4990044759108960693772909853008022),(1770,3375225),(1771,1139527814250397829),(1772,120960574529669),(1773,1013431976714305681),(1774,68009715161149554038136982),(1775,4462669916623847844076646281920645),(1776,1013430876867518624),(1777,130857387729111),(1778,125908377288852),(1779,14899929235),(1780,11363577191111095369757),(1781,299613529620373550697803882517),(1782,544983389372465174),(1783,1040449725517054102),(1784,73752924623199418637942916),(1785,1139540463197888669),(1786,77380587633871626241056925),(1787,127008023019656),(1788,9335178530960543547549),(1789,14647165178680061501444),(1790,127008962683044),(1791,129757741752484),(1792,1139534415078768788),(1793,140754200461527),(1794,1108003719927685270),(1795,11363649242107862130708),(1796,36875853429412795251048468),(1797,139104933036257),(1798,9335174021313602404500),(1799,1098995421161300116),(1800,9002970490153370960005),(1801,11806208975237504303121),(1802,140754200355045),(1803,1013427027905642644),(1804,1108007568553951367),(1805,140754468937943),(1806,1121518367436087431),(1807,74357461301979076927676551),(1808,15301369897),(1809,9445872500154972758173),(1810,7822122094977765023765),(1811,77380587629368026949394580),(1812,188022998622275),(1813,139102651064525),(1814,1585320401456799761),(1815,1139528917520195737),(1816,720660063086346375),(1817,12986944728738600050713),(1818,127006747459719),(1819,9335065933273747693721),(1820,8744747577974843482260),(1821,123709487833223),(1822,1013431976714674336),(1823,864795044384989340),(1824,68727597752382),(1825,2302073),(1826,1040455773166313607),(1827,125908847075476),(1828,1098999269652856979),(1829,125908376780947),(1830,1099005318040944804),(1831,8302025739450421870751),(1832,1139534415481462938),(1833,15348082927575582801927),(1834,1878034033519509524),(1835,609133602644441524198700105860),(1836,9445872510601273245907),(1837,119687567288493311217205314),(1838,936857587298803845),(1839,1914090322020401200),(1840,1067476821644779680),(1841,120960574496901),(1842,62871706577752443885592712),(1843,125908377272518),(1844,129757741613093),(1845,1004416529646256264),(1846,7933032305682778628231),(1847,12986944727638752878617),(1848,125908847091925),(1849,1107983376009314367),(1850,1108007568822427798),(1851,8449559153044570308740),(1852,936857587298771077),(1853,125908376821907),(1854,1099005318040723589),(1855,968378385436033174),(1856,114362364010649),(1857,1139534415078768836),(1858,990909029970133125),(1859,1387207095547764756),(1860,810740302977540228),(1861,96718677692073663508422681),(1862,1540278906819698713),(1863,16040706225),(1864,12618036870511105581135),(1865,591787933397974640238202691734),(1866,127008962560169),(1867,4612181467719021535264),(1868,130857387729065),(1869,123709689569415),(1870,124809670992077),(1871,1468229559052197894),(1872,1932061834005872648),(1873,14094276329504162717758),(1874,544953148775776276),(1875,12986944724889503997969),(1876,11806208975238779363357),(1877,227055460048958),(1878,1720443783642538046),(1879,10330361346455935025169),(1880,130857387212871),(1881,1139536614974202029),(1882,125908511531156),(1883,125908377297060),(1884,262474119257666047147430658054),(1885,1585388571379613776),(1886,1139536614974136489),(1887,1720443784045273175),(1888,1720443784515035223),(1889,12544348973408069525524),(1890,130881604994736979389620253),(1891,4612149924927296208944),(1892,227057540587582),(1893,41543060575371105573893892929307779222),(1894,1031445275242807444),(1895,130305886814344),(1896,9003042556543770403012),(1897,15906668685),(1898,309517956961044677848063229998),(1899,1585320400853245984),(1900,1585320401323090000),(1901,17181942009),(1902,17181909205),(1903,115463779462994131352461332),(1904,6937173413731375992848760355668055),(1905,139104932864213),(1906,1099008066820259877),(1907,9261364524271848161428),(1908,73753182891143742128226472),(1909,1441187618913255455),(1910,492749102924242514252317917318),(1911,1441187618107940889),(1912,76171477234213074341724320),(1913,15089914069593136472110),(1914,12986944727638753157145),(1915,1391648023146627120),(1916,114362498097297),(1917,4612122914324849532953),(1918,1107983376008601623),(1919,11806353092076257017881),(1920,797203658860642336),(1921,62870046285209169761992837),(1922,122060220833951),(1923,15385134050507730640915),(1924,1387177408666705956),(1925,56494056015493839417948360825565659140),(1926,846844077627690162641904517140),(1927,1010265462141159845005571407904),(1928,15089828501747556081668),(1929,517249969098023311461261407400700556984364),(1930,210015110357086),(1931,1441220604597878829),(1932,1010265461440143036158426234912),(1933,887275652884635668),(1934,9445746397716004733073),(1935,1819512527936544812),(1936,2743306117881536264119992284664068194002264214),(1937,564555066070044689668406050948),(1938,119989023840511190087385094),(1939,10330568516986596392967),(1940,262463238002884740209226858500),(1941,8296352310013454361379438493581316),(1942,14094852772111974023247),(1943,16040648847),(1944,9445746396615687790737),(1945,92369446707228),(1946,462801633332184017079218392570527962292244),(1947,1116980128896811128),(1948,945862663575195233759448121438),(1949,210023566073950),(1950,30225949706249592599814150),(1951,465562775817001839479646700767038520082452),(1952,10330487447245501399045),(1953,57430876234641815261855886),(1954,93091900287288364071419924),(1955,1711473419906539573),(1956,93091014645392451370721300),(1957,247614304797877565876598923268),(1958,11363649248705133256724),(1959,14093735846417292222497),(1960,1108012517094375559),(1961,227056332455986),(1962,208924121587804),(1963,11363487112520941248532),(1964,1010274528383776625181474701374),(1965,59847953106111429574983815),(1966,871613154393576500822507380768),(1967,6896266878942124250284575321800708),(1968,98967322140813),(1969,604186074244249544311061151885),(1970,11363433064927097757716),(1971,2662693),(1972,1319609671501783044),(1973,1130537662728151236),(1974,76473007717332334281031812),(1975,1135026966690889852),(1976,1135030815786934396),(1977,1035947774888738918),(1978,5131999333438627634973028527800341),(1979,981897982156013608),(1980,14020088505352482988085),(1981,462804624196584106184806590227570263031828),(1982,1387176309222187044),(1983,14905446628856040955950),(1984,6198808639032118452264),(1985,8264952076524132671509),(1986,114859316620739711664037924),(1987,810733705034899477),(1988,8412526029114077519893),(1989,42041906573282533458586650241534165137),(1990,1040445877025013896),(1991,1108012515215171750),(1992,17614096554156082120668584884350394414),(1993,2821343744180241810753128682455294829202047109),(1994,53199193144132843315757192),(1995,10330568523584068886553),(1996,5131994375935408803559223275454609),(1997,1013398437381013534),(1998,105014904504479),(1999,75566903486297736943493277),(2000,2776768125545942603042771451303316847020187798),(2001,344406633689511835010640628095389443211412),(2002,981897982155915292),(2003,5131957236223072967631589717713032),(2004,9445872506202152607909),(2005,1067465824917815432),(2006,810746348211044404),(2007,108864805871769),(2008,53337301782304706660364862495513526278),(2009,106114952101928),(2010,11363649248705133297709),(2011,106115691282594),(2012,1062184593820167800035664404501),(2013,7305671841799350550630),(2014,1008893737839919200),(2015,15089819494548301324294),(2016,5866749245605119295512),(2017,210014908694575),(2018,4259611130587702075563412192950442550274572316),(2019,4624946517058415175555543752482961),(2020,8302039248048468779060),(2021,11363685274753373192237),(2022,1000371018179327175831285407797),(2023,14094753691269427855407),(2024,56826525293524543281516596012574236676),(2025,6247705145132758223095811149037572),(2026,9076838540037192007846),(2027,9150287705672744869909),(2028,114362497957957),(2029,9298190430382947631237),(2030,122406949266701350246432772),(2031,1585320401457127441),(2032,9150301217023463555192),(2033,9150598491985956544632),(2034,9150598490336890331256),(2035,6247705145133200958469876819853316),(2036,74961702855362755492569208),(2037,8523427184236358262934),(2038,1115152969557210032933933118475665126310690822),(2039,614081130122143145027645145104),(2040,9335119980315284979874),(2041,68914417101837637952241694),(2042,2150175607069896720337864199553028),(2043,1387212592636002324),(2044,589415916619536741029447013733910945366035),(2045,19647332235234786312110100),(2046,3800466176182080241686),(2047,309514329408786528776199782420),(2048,29319845718422569682673686),(2049,1013431426018943123),(2050,74961001793487122862399608),(2051,53174150287452250281462485226493542425),(2052,1108012517295702127),(2053,9335065932723052249140),(2054,566247472896414388415185939322684907372564),(2055,1035945575193837702),(2056,129757741392005),(2057,9150598490336890830968),(2058,6267527041043050268294787979460628),(2059,9298258017366935437508),(2060,1153060608197492941),(2061,126033652911562739270451205),(2062,135805055565988),(2063,144296340689205325230745844317963187044372),(2064,1134994527406293116),(2065,274854728576330451827911147564),(2066,2535563671855448907461402672087084),(2067,33551454949888854981656580),(2068,563003285574426644),(2069,1585320401322582033),(2070,9076599821217180147862),(2071,11327819764938919150199221470045541107475671097366),(2072,12953346088),(2073,1076487319702585513),(2074,6862986027123340492945),(2075,263407354616386067517950112335223766003691946814849044),(2076,77682819079699906169593920),(2077,945861151864216597104769589335),(2078,136350784225344),(2079,247614304797868557028076740617),(2080,9335169517714511872120),(2081,77380587624817691030454296),(2082,5192923325111595100091296790061204),(2083,77380587624842982482444384),(2084,17614238570642225417625506765756416044),(2085,136352394838056),(2086,8117288054694178029629),(2087,614066016483033831793846591508),(2088,11363464594521126412293),(2089,32154218092820564882562269572170869873497552101396),(2090,115461603292201560465743966),(2091,15827743311141397766173),(2092,762644817124417448748444459028),(2093,344395666361639311366361304003454840406041),(2094,10330613552982870097937),(2095,3579091711206292094993),(2098,51177427936563469212387985891740778502),(2100,9150274191576469110904),(2101,1099004218327867525),(2102,92369178271768),(2103,933480542545799856865535238164),(2104,126455112474726),(2105,125359358943328),(2106,1026904286044692504),(2107,98967321780276),(2108,1026900988382969977),(2109,1873550777609060432),(2110,11275280491),(2111,62871780292670594124710024),(2112,9334908288592877183133),(2113,127008962388143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2625242,get4 s2625242 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2625242 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c44b587d11e81 0x51c7a0c72b166a 0xe0482d5061829a 0x1a2c1bc86850cfe) (w 0x5e40898f74a0c7 0x420c6598b089eeb 0x1044453843d154a 0x24e439587110492)) (q (w 0xe044cc9071132e 0x179c34585251eea 0x19fc83185f10c06 0x1a2c81883790d0a) (w 0x22c2659c84501d6 0x2cd439586510f96 0x41ba7bacbd11f66 0x266c59a872b0c8a))) (q (q (w 0x262c4cc87110cfe 0x2ffe5ff83669f67 0xee47ba83811f65 0x1a2c1f383ed17a2) (w 0x32ce07588451966 0x192433f85f120b5 0xe043458d91132e 0x32cc3bb80eb108a)) (q (w 0x211633f8a1c81d7 0xd9a075c37901d5 0x218c3d18b310ca2 0x1a144e74cb390d2) (w 0x116c5ce4f75832a 0x3dd60758f74973b 0xd4c1bb81431bd9 0x11bc240831d109a)))) (q (q (q (w 0x3a5474c81f50e4a 0x19fc4e48e7d10ca 0x1c444e7868b131a 0x6540758f75138e) (w 0x6567ce8eca81d7 0xb5a432c08b20d1 0x8cc6ad40b38166 0x2c9459e4ecb8226)) (q (w 0x3ba4174865c9eeb 0x40c60af83769f67 0x416e39e85c70ec9 0x3a22831c38b1219) (w 0xd9a019c1e50066 0x150c42f87a31dca 0x3b967ab88b29d13 0x356a833c6871421))) (q (q (w 0x215c53585f11e9e 0xd9c56285250a86 0x14942a1885f0f46 0x3d3e3408a1c958b) (w 0x35a834c6811425 0x3e7467c506f8a2a 0x2a946708f5ea10b 0x421e46788c70fa2)) (q (w 0x415637d873120a9 0x22ca844c0551485 0x217c13880550f46 0x150c5628bd910c2) (w 0x3d3a5ecc5f10a4a 0x42363c6908b8d0e 0x2e1c1bb846f1f1d 0xf8c6598f9d054a))))) (q (q (q (q (w 0x3e3e29283b907ea 0x266a847c50b0c4d 0x26643c690918cf2 0x424e33c89988f1b) (w 0x41fa3c6d08d0f19 0x359c16b86c90146 0x1c0c790507f8476 0xa946904f219f3a)) (q (w 0x3c840ca83770eaa 0x67c65b813ea11b 0xbbc17d81e101de 0x65265bc23b0d62) (w 0x1d9465b90959e42 0xee484bc23b1f16 0x23a482a8fed1292 0x1a1c4ba89df210e))) (q (q (w 0x14f438e833320be 0x5e43b987090ab2 0x149476585931b62 0x25f40a3814d0286) (w 0x42662f880eb0466 0x308c3e486df11ed 0x277c50e908714ba 0x5342928687143e)) (q (w 0x3ac119897d028e 0x242a52ed0990be2 0x297434390998716 0x426e3d18f4c94bb) (w 0x29763b98a5d20cd 0x419c0758aa71a9d 0x29763c6877314ba 0x3e2284ec6bd2045)))) (q (q (q (w 0x297652e86870716 0x2c9c444909b1e3d 0x24d464186bb0c4e 0x36e47658f110f26) (w 0x25f40a3814d0a4a 0xffc829509b8466 0x20cc43f8eff0856 0x11542a2885f154a)) (q (w 0x414e11985252136 0x21f484b8a6b20a9 0x1b6419b862711b6 0x50c4cd8f8f20a6) (w 0x25f449c86790b26 0x5e41198db11d96 0x267438485250a7a 0x20344cc898f12aa))) (q (q (w 0x265c553891d0ab2 0x23ea7c7c72101d6 0x3e3e7c790978716 0x29747c78113212d) (w 0x20aa3c6c78d0ee6 0x3fb4215843f1662 0x3e3e39f8ff094bb 0x2dfc0a6814714b9)) (q (w 0x3e740594fed8a4a 0x1b6a059c7650d5a 0x176c3ae4ff18d3a 0x2e24222509b8d56) (w 0x2432222c5250882 0x2e2635b86b91b5e 0x3ca284fc6811219 0x20cc199842919c2)))))) (q (q (q (q (q (w 0x40245094f298fa2 0x3ca420e87bf0ee2 0x2934535855d08de 0x276c292885f10ae) (w 0x1cc5455009942a 0x1e444314a8b829a 0x2184817855f0aee 0x284a3c8c349028e)) (q (w 0x7c7e28f6d0c8a 0x15147af844f0986 0x3b944098b2b0a86 0x231c211855d0802) (w 0x2854210882b10c6 0x19243a2852513b6 0x407a7e2c0eb0666 0x360280fc349028e))) (q (q (w 0x38c3c9855f1e3e 0x1c08381190a4a 0xac26c0c5f10226 0x14c0258b870fe6) (w 0x22546c0405380aa 0x233457683608fe7 0x9c443488670f46 0x14940718d810abe)) (q (w 0x40be08285f10226 0x302c4198b6b1f41 0x14c5c3826f10d2 0x186c2ac814300aa) (w 0x3e825b5cdaf0c8a 0x198460584631f82 0x83c36f836104de 0x1e8c466842b0ed6)))) (q (q (q (w 0x157c43488671066 0x24343228daf16d6 0x23d481780490d02 0x3e1c48788f91712) (w 0x1c2429285590716 0xccc2f8861b0226 0x3ae27d0c0eb020a 0x2e1c313850b0d02)) (q (w 0x33a479488691112 0x16840a383c3210e 0x2a2c6dc897d1fda 0x17c429282331d96) (w 0x24327e0c333088a 0x1b6c748869d1b4a 0x54630f844f02a2 0x22642a185451486))) (q (q (w 0x23244658aa516fa 0x14945938771118e 0x225448785f10c92 0x1aa472f461f9712) (w 0x356c4498c831106 0x1e9440390371b72 0x1d142928401083a 0xeec1e184450be2)) (q (w 0x42245c346a981d6 0x1dc430f88c916fa 0x187e5c485f10a4a 0x290c2a281510855) (w 0x293444c8b2b1056 0x202c40888131626 0x22542f885251dca 0x187c2008bd91712))))) (q (q (q (q (w 0x19247e0890f0666 0x233476f4151888a 0x157c43488670f46 0x544340890d16d6) (w 0x225447a861f0d52 0x243c47c88f31712 0x2a9c2f885250716 0x3ac3248fc10666)) (q (w 0x62c81f854482a3 0x25f429287c710ae 0x2cf41e18bc28c3f 0x1aa2408ca6b1a66) (w 0x11141e1841b2046 0x1aa6075840107fe 0x21fc449c8071e31 0x1aa47f68421065e))) (q (q (w 0x187c40883ff0802 0x25f42d0814d028e 0x14941198ecb1b72 0x111622285f101d6) (w 0x19240a8899d212e 0x113c00f8f6c82a3 0x149480485451ebe 0x2a2c4ed864901d6)) (q (w 0x14943c8461f932e 0x41a2354c0eb0e8a 0x265c1e1861f0c8a 0x276c50a86a901d6) (w 0x8947e2461f8c92 0x2a2c354861f1fda 0x1924390838b1212 0x3ac1998a1513b6)))) (q (q (q (w 0x302c84a461f932e 0x1b7c398836504de 0x9cc15847918c8a 0x19c47bf82930f26) (w 0x1e443b686b70d7a 0x15640a1814702fe 0x5fe32283b90666 0x31443ea83491ff1)) (q (w 0x61c23a8077107e 0xf14333817f0ac2 0x1e8c3fd87d10776 0x41a419988330852) (w 0x2a945268a6b1ca6 0x3dec11d885f10ae 0x1d1429283c51252 0x251c50a897113b6))) (q (q (w 0x5fe075889b11ce 0x8944158aa51ef5 0x14940bf8fed0846 0x28544ed86490e8a) (w 0x3ca20bfc0eb0666 0xe8442f814d028e 0xf141e1841d1ef6 0x9ce07587450a4a)) (q (w 0x2a943d18e531dc9 0x3fb41128f7b10be 0x24240bf840104e6 0x1d1429287210716) (w 0xccc50a89db0c92 0x180c30085fb01d6 0x1dcc0a889970c3e 0x100420e889282a3))))))) (q (q (q (q (q (q (w 0x21f44668771185a 0x14c2af8a4d10ce 0xf0c1dd88951b02 0x3e844878b8906ba) (w 0x44c00385250716 0x5fe07583330be2 0x1e4c7bf86bd0fe5 0x44c00381070232)) (q (w 0x5fc84b42738786 0x3e0a0bfc1510226 0x1dcc0a8817f0716 0x267a0a8c78d1db6) (w 0x338431186271e22 0x20c44558ab7030a 0x1cc0c4417f905a 0x187e34089b28743))) (q (q (w 0xb8c15886810529 0x1e4c20087f11e3e 0x5340be84290856 0x44441b88310ff2) (w 0x1d141198fb90206 0xa562f880eb0666 0x402c31c8c371f91 0xb64846478d9aee)) (q (w 0x169448f83d90476 0x26d44ac87450b26 0x15646ad83b9135e 0x26bc2f887090a4a) (w 0x100430f87210ee6 0x10a421583fb07fe 0x5fc49d88dd0286 0x8cc6d8905f12fa)))) (q (q (q (w 0x3ac19989a7136a 0x2dc43b989af0be2 0x5fc14a8b7082ff 0x1dcc4d789a7136a) (w 0x5460a8898b1db6 0x18fa0bfc4d312c9 0x3e3c3b143d9849a 0x1d723c8c3e30ec2)) (q (w 0xa94816417f82fe 0x1ab47d48c0a8fe3 0x1fe66168af68fe7 0x1e42408c3291efd) (w 0xfd477448378ba6 0x294270483f8eb6 0x1aac22d85db0a36 0x321c6228b269137))) (q (q (w 0x14547ec48cb8be2 0x164c68e904908f2 0x267e2f889eb145e 0x1fcc3c88f212109) (w 0x1fce39286450e22 0x19bc60586c31d25 0x3474562847904de 0x8e40af87f30b26)) (q (w 0x186c3c189850ab2 0x3ac55389310832 0x232a545c7250c8a 0x2a2c4a782210806) (w 0x3f0432289130e4a 0x3ac19986871446 0x8945ab48cb98e6 0x3e7467c8d209517))))) (q (q (q (q (w 0x3bdc1b34aa78e4a 0x2dae34389a0958b 0x66c09f4b8982a2 0x3ac20c839e97b3) (w 0x393c3644c8782a2 0x19bc33982a51ace 0x36140c84cf98e4a 0x33e4699c481091a)) (q (w 0x410c6728fe11eda 0x174c11f8c8702f2 0x28641dc83c51262 0x26e44d080eb1196) (w 0x5445c48a230c8a 0x164c3ac8e889b03 0x1043304e5f8e22 0x3a2604584630322))) (q (q (w 0x122c00d860b0c6d 0x3a247b689ed08b6 0x57c67c848108f2 0x33e612186450e22) (w 0x321c0bc90431cbe 0x232c50c85251b02 0x288c32289b91342 0x349a643c1511712)) (q (w 0x174c82387611666 0x349e50c8913049a 0x15143378b4910ad 0x3db4481844f1a66) (w 0x2b125a4c7250c8a 0x1984137803d209a 0x9345a484630252 0x191438889b90ba6)))) (q (q (q (w 0x34ce7ba8bc29693 0x24c41e282150846 0x36c420189131692 0x288c643894f0c06) (w 0x286419985251712 0x26e44d080eb1196 0x5444d08c7302a2 0x267c20e86229197)) (q (w 0x57c04887f30b26 0x2e347ef894f11de 0x21a4526883310fa 0x9cc029830b0abe) (w 0x261451785250ab2 0x24c408989130666 0xd742f8861b022e 0x82a029c0eb0786))) (q (q (w 0x19bc281850506e2 0x1fcc68e84790ce6 0x19144c2872502be 0x14c082894f0472) (w 0x24c408989130ab2 0x106430d8783022e 0x268446586871446 0x31cc0a880eb1372)) (q (w 0x1362029c1511342 0x64401980911816 0x3db4481803383ca 0x1c443228d2719ca) (w 0x26841dc86871446 0x286412685d301fa 0x24c4089891300a6 0x5444dc88cb022e)))))) (q (q (q (q (q (w 0x1574813877084e7 0x20a45268a6b029e 0x253c30184030846 0x9cc3438a2319f2) (w 0xccc4f585250cce 0x41c08c80eb1342 0x244c0298a190ba6 0x232c08b89310226)) (q (w 0x268463981511372 0x1c943f8405382a2 0x6be2c581ae829f 0x3e607c858d0a75) (w 0x29ac5898b3d06c5 0x9ce21188291056 0xd445d680f9076d 0x2b626f80ac8617))) (q (q (w 0x41aa1aec7091ae5 0x1c4484d44d98e32 0x232e22189f08fe3 0x25aa2fec52b0bf9) (w 0x1c8c6a0496b887e 0x46e003811a933f 0x3cf24f8c44118a1 0x4c18d4b498882)) (q (w 0x38e08980e28637 0x1e42628c08d1fb5 0x1c4441b47918e22 0x2b6e38d8ada906f) (w 0x3ae25ccc43f1731 0x1a3476a4c878882 0x34762208dce99f3 0x3e9a693c52b1b71)))) (q (q (q (w 0x11047ac4d418126 0x35ce1288fc68883 0x2ca557c23b155d 0x1bd47d140b38e22) (w 0x36e60078f929b03 0x2d22574c8cb15d1 0xf4c3cf4b49809a 0x373e0a590008f3f)) (q (w 0x2ca220cce90881 0x9b46c040b387c6 0x36e611d8db89b03 0x397e3848773177d) (w 0x542744c46f0925 0x90c6bb415186fe 0x3a4628b8f769aef 0x62c3b586df0559))) (q (q (w 0x21f43e887a314d6 0x1b6436986271112 0x11148298337065e 0x8cc4be814d028e) (w 0xb5a156c5f101d6 0x2cc37d873f1d7a 0x3a4e1c48150888b 0x2a9447b8c6506c9)) (q (w 0x3ae643488630f46 0x3a4c51789eb0559 0xab674989131432 0x374e14f87251ba5) (w 0xad40f0808d17b1 0x65417782f505f6 0x1bec3818d81169e 0x8fc2e9829f1ba6))))) (q (q (q (q (w 0x114439c8da897b3 0x2a9446685450ede 0x218420e886310ce 0x2186292897d1486) (w 0x15740a783451d71 0x2584338846f0d92 0x360614f87250a4a 0x1c0c5a786b10329)) (q (w 0x184445d8d810df6 0x51c0a68bd90c16 0x27ac29e88610286 0xab430d8a2f130a) (w 0x36c44a7874500a6 0xf1449883c30772 0x3a4c4dc891301d6 0x36061a489f0832b))) (q (q (w 0x293472985610f5e 0x3cdc42b8aa5003e 0x18045ec8f7b0286 0x24c40ca85e70bf6) (w 0x149429e83b9078a 0x28bc155898513d6 0x199c02982ad0c36 0x3ac6d8894f0e8a)) (q (w 0x65674989131372 0x27c446384551661 0x1b241fd84e30ee2 0x1c0c35b814f06ee) (w 0x53423789610cea 0x290c2ae8143028e 0xa7c39286670a4a 0xf8c381814e8f5f)))) (q (q (q (w 0x2f6611f8bd91ba6 0x3e7419e8c490569 0x91c6e9870306ee 0x26c0a088ef0a3e) (w 0x27ac29e8bd91262 0x3ac15589b9130a 0xa7c3928a2f1226 0x36041b1409b8bce)) (q (w 0x217c55287a31ca6 0x403458983669893 0x15147bd85af0ca2 0x158400f8c490a86) (w 0x180404d81431e6e 0x65465987af0bf6 0x186c51789eb0a4a 0x1d143338053055a))) (q (q (w 0x26e40758db1129e 0x112204dce931226 0x120479b814f06a6 0x288c74a8e7d03ea) (w 0x26146d8894f0136 0x3a4c48980eb00a6 0x1bcc37f83768137 0x1ebe3058fe8832b)) (q (w 0x82c10380c12009 0x6545a786ab0f5e 0x8fc2228297082e 0xee41e289310ba6) (w 0x1e3c1b14c49930a 0x231c611903b0dbe 0x50c0a68c490842 0x27ac2928d1b0d52)))))))) (q (q (q (q (q (q (q (w 0x28bc33c8a230c36 0x36c44a787450d72 0x1eaa354ce9301d6 0x2a9440f8e530dbe) (w 0x31244988f7b0286 0xaac4f58525078a 0x1d14511861b145e 0x3a4c0758db1129e)) (q (w 0x23bc19688148f1f 0x82c1b380b7180e 0x217c17f84170f46 0x174c11f8f7b088a) (w 0x27ac51787450362 0x2b0a222c61b130a 0x1e4c2d78453013a 0xca41ff8f1f18d6))) (q (q (w 0x89452e8425065e 0x20ac3e484451262 0x14940a1814d0842 0x253c5118a2f13d6) (w 0x179c74980eb1b62 0x207a04ec6010bf6 0x30441b18f7b0dbe 0x407c04e9015064e)) (q (w 0x179c2fd86010f1e 0x1d146d8894f0d52 0x288c30d89eb0a4a 0x3a4c51780eb0cf2) (w 0x14c156809b1456 0x26e74989b91226 0x151443084c318d5 0xf141e183bb0a86)))) (q (q (q (w 0x15844318cb3154a 0xfa417f814f0286 0xa7c4b0867108de 0x28ac4f585250e8a) (w 0x3a4c51780eb0cf2 0x1bc43888a23209e 0x186c04d86e90dda 0x3ac02989b9055a)) (q (w 0x14a04dce931226 0x1b2204dc09b070e 0xa6424d867509f6 0x27624082a100da) (w 0x164c2278f6b0ec9 0x1aec35c89f0855b 0xdec7498b6a864f 0x1cfc18544458136))) (q (q (w 0x3acc1f88f9d05ae 0xd3438a8645029e 0x2f8a229cc7307e3 0x114a27dcf9d18ae) (w 0x136479b4453930a 0x1a04515864507e2 0xdec4d08db1129e 0x3ac4c2853d0ab2)) (q (w 0x111451189130136 0x26e04d837d1d26 0x111628c85130021 0x3d6a354c2250309) (w 0x34cc212478f8902 0x207e62287708f57 0x265a430cbc111f5 0x8bc6044a5da0ce))))) (q (q (q (q (w 0x118c24c4b6b80f2 0x6d60da8428980f 0x1e4c149832b0561 0x50c0be814d06ee) (w 0x27ac14a809a9813 0xa564d08913145e 0x286414a837d00a5 0x1bc24b429582a2)) (q (w 0x7ac64a4c118312 0x41ba0f5c2350a22 0x43448e4c578172 0x8fc31d4c9591f6) (w 0x346e28b863a9967 0x288a699c6bd164d 0x2d3a5c4c1511712 0x1c544ad81e5062e))) (q (q (w 0x2daa18bc3f30ba6 0x52c07583330806 0x9444a7891311de 0x3f418b823f049a) (w 0x5444d082950136 0xdf45c44b6b9712 0x54404d8b6b1fae 0x2e0e0a58b8296d7)) (q (w 0x1ebc0608f370415 0x2e0c4a7823f1f3a 0x1cc414486ab1176 0x2c144b98ce70ec6) (w 0x3ac4dc82c907e6 0x3f5c08985d3106e 0x26c07e85251226 0x2dac0a88985052a)))) (q (q (q (w 0x114a4b9c05306fa 0x290a229c5591e6e 0x180c20184290f16 0x253a3c5c14b0436) (w 0x335c144878b08a6 0x14f44898fd707e6 0x2dac388809b01fa 0x26843bb89cf0666)) (q (w 0x14c0a8829512e6 0x26d2029c05306fa 0xe1c02941518226 0x26c4dc81131226) (w 0xdec029409b9d26 0xca440340538136 0x1a244a4409b865e 0x150a229c939052b))) (q (q (w 0x2a942928b35055a 0xab6029872b114e 0x1e2e4cb86831425 0x25ce47d86831219) (w 0x23ea582c6891255 0x1a2c4cb4b6ba0ea 0x5bc22486729713 0x1c941f8837502d2)) (q (w 0x24e21f8c64509b2 0x1a2c4aa4ce78d16 0x41c41f88ce69b03 0x3644836867f187e) (w 0x1ca429e8559073e 0x14c6c080eb0832 0x22e620e88b887e3 0x189c3b5877101c6)))))) (q (q (q (q (q (w 0x1e8c27284ef1b42 0x22bc55b8a6b1162 0x17c42af8b8700aa 0x149439588a5149a) (w 0x16842ca8c869b63 0x14942af8055000a 0x14942f88b871b62 0x229452688a7154a)) (q (w 0x33a439588af156e 0x1cac4528a6b0be2 0x2cd45f48366800b 0x22c43d18117078a) (w 0x179c61e4be98e56 0x149441b8639054a 0x20de2e987250c8a 0x231459a80fd0065))) (q (q (w 0x174c6728f6d089e 0x2fa4799824d106e 0x145c487110c8a 0x29340bc800720ee) (w 0xfc41be872b114a 0x364433f907101d6 0x20dc41f80531b02 0x2e245f48f33049a)) (q (w 0x1cac4528a4d000a 0x3604075837d20ee 0x1c441f88179000e 0x364433f90710c8a) (w 0x144c727400580a6 0x180c40f855c8067 0x120422443f18806 0xddc1fd8770903f)))) (q (q (q (w 0x19cc33a87030d6e 0x2e1c2af846f0286 0x17c43928a4d14d6 0x243241fcdd5106f) (w 0xe1c47e48c5870e 0x51c1dc842097d3 0x44c79f82ad029a 0x190c38886490a4a)) (q (w 0x229c55288b10fa2 0x14c39588a5149a 0x242c33d890c855b 0x14c292883e99cb) (w 0x3a9241fc005053e 0xdec0024db1845e 0x2d242728f349bab 0x62c5c38ce90c4e))) (q (q (w 0x2a945268a6b156e 0x22bc0a385a10fa2 0x356c45888a7114a 0x8cc3958b3512fa) (w 0x2a662f88a990a4a 0x393e4ba867b12f1 0x44c729c37b13b1 0x140758a991d27)) (q (w 0x211254cc053163e 0x1bb43b048458d0a 0x17ec59e4eb98df6 0xf1420e8da91d97) (w 0x10847a088f70786 0x36a679f814d028e 0x150c261843f143e 0x1f4445385250a8a))))) (q (q (q (q (w 0x22945358a4d1162 0x3b2c2dc4ed58e56 0x3c441bb887507f6 0x27c243ac3450286) (w 0x37b40268ecb8c02 0xf1443a81870abe 0x115460283670692 0x29345358ed50ca2)) (q (w 0x22c445287d10f46 0x2a6433387450e56 0x14422829f0e4a 0x15142a184c3087e) (w 0x14940758b1f15ba 0x14c0028e5300a6 0x21d47498b1e90eb 0x1243ac053000a))) (q (q (w 0x21d643a8a99870e 0x25d2749c6851255 0xc740fa4ed58d0a 0x3cfc11990609db7) (w 0x22c43e88a27121a 0x130c21f88a5149a 0x1cac4538aa50a86 0x20fc33f8b350a4a)) (q (w 0x14c07588750c92 0xd147ce83769dbf 0x23dc4a38725053e 0x51c50986ad0286) (w 0xab479f814d0296 0x25c450a89090cfe 0x2cd421f8edf135e 0x21d432480050a4a)))) (q (q (q (w 0x229c55288b10fa2 0x14c39588a5149a 0x26cc089890c855b 0xab47c1867f107e) (w 0x19fc4d942ad80a6 0x20fe1fd8f00887f 0xdda156ca990559 0x9bc1b283451db6)) (q (w 0x1c4459a844f1c9a 0x50c14f87251d32 0x1474a846f1bda 0x1cac45887a310ea) (w 0xfc447a4edf80a6 0x3e1c08988f917b2 0xab4388853d1dbe 0x37b40a187250c8a))) (q (q (w 0x29342ae85e714d6 0x3ac54c872b114a 0x21d40028e9508de 0x3faa5ecc0530a4a) (w 0x24ec73e84811f5a 0x50c5ec88fd0296 0x3a5454c846f1bda 0x21d4388800500a6)) (q (w 0x19243a28da89533 0x1f44321861b10ea 0x22945358a4d1162 0x229c55285430986) (w 0x3ac59a85250e56 0x2314029867f144e 0x10fc15680050cfe 0x2312075c0531532))))))) (q (q (q (q (q (q (w 0x10fc07581130cfe 0x375400280531532 0x34d40a58a5e800b 0x27dc343899281d7) (w 0x268243ac005055b 0x143ef872f192e 0x297c0c248c58e4a 0x221254cc14314bf)) (q (w 0x2d2c77f48859906 0x51c68183649697 0x2ca47ab4bd98692 0x1e4c2008f1f1efe) (w 0x17c41198bd91696 0x2012594c07700e6 0x297a681cf1f1a66 0x9ca52fc52d028e))) (q (q (w 0x1e4c78f8d030776 0x1cc03b8b2904e2 0x8cc2f88a5f0666 0x20dc15388429653) (w 0x256c2ba8125026a 0x24ac403823b094e 0x25242c9850b0eca 0xee41dd83c50802)) (q (w 0x2e343118d2f0c4e 0x3d5c82a842b0852 0x2c4c53588311112 0x1f243e387cf0fa2) (w 0xccc50f89df0be2 0xeec1e18d02971b 0x2e34594818a9a67 0x277c50f905f11d2)))) (q (q (q (w 0x2e3611985f10d0e 0x210409285331095 0x369c3928377054e 0xb241f486729097) (w 0x1c0c790836f08da 0x24e411d8da71096 0x2d2c46d83fb0806 0x1c9400f802500ea)) (q (w 0x6125a5c80d0c36 0x5340268a47948e 0x34cc5a587929b53 0x20344ce898f0466) (w 0x19d25a5c3c5123a 0xdc45be907f1832 0x53c42588c9082a 0x15644068345167a))) (q (q (w 0x2e1c6978440882b 0x204c5268a6b156e 0x203420a89671016 0x259a20ac01f0ab2) (w 0x11063728a451186 0x3ac49c8da70829 0x236c3c9801f0882 0xcdc20d8f7f100e)) (q (w 0xf1448e8b4b0652 0x26744c783bb0786 0x20346d4806f14be 0x205220ac2330ab2) (w 0x9ee7a6836704f6 0x142c36a832f0ff1 0x20ac69786270856 0x204c5898a6b156e))))) (q (q (q (q (w 0xffc200827b1016 0x8cc6d484150f56 0x1564406899d131e 0x3a7c2ba855c882b) (w 0x34ca20dc8390ffe 0x5342af44419022 0x15d63ff841b0aea 0x15d42208f1f0f55)) (q (w 0x188c69786270a16 0x2c4c52688891e9a 0x62c3e487c70fa2 0x26744cc880d082a) (w 0x199c2ac8b8d131e 0x143ef87830466 0x2c0a20ac61b0832 0x3bfc5938829064e))) (q (q (w 0x26c23fcc5f10466 0x21d420a898b0d0e 0x2e344234415918a 0x544c2895512b2) (w 0x1f7c20a8019001e 0x397c5084415800a 0x1b7c7e148759446 0x231672f89f49187)) (q (w 0x1dcc54e4b0393fe 0x288c4fb8a111697 0x143928b8d8d0e 0x264c5a589969833) (w 0x1420a8c191342 0x1cf44b244158e4a 0x105620a88609833 0xbd43ac80410519)))) (q (q (q (w 0x2dec397885d1eda 0x30b4449486188be 0x2c4c53588891eae 0x10043e487c70fa2) (w 0x2ca4593818b07fe 0x27ec19988938be2 0x1914002886113a6 0x36bc35b82330e3a)) (q (w 0xccc11988929653 0x1f7c4308b029127 0x2ca4581c71d0c8a 0x2ca620a80050fbe) (w 0x2eb4699c5311175 0x19bc16b84790e7e 0x2e7439289850586 0x117c32d8b7b05ea))) (q (q (w 0x1adc4494bad8c8a 0x27ac51787df175a 0x35fa449c00513fe 0x117c5bd8f6d0082) (w 0x145c31b4da98c8a 0x224c6d48a189bab 0x1054594800513fe 0x170c2ea8f769127)) (q (w 0x3b7e38e88609653 0x1f7c44989a11326 0x224e20a8645000a 0x224c4dc8edf1355) (w 0x105432280050fbe 0x244c76f89049127 0x1f7c20a86451126 0x2bb41b24415800a)))))) (q (q (q (q (q (w 0x222443e87a314d6 0x37142408a569127 0x1cf429886731092 0x146c6b389cd054a) (w 0x1c74397877509f2 0x4942998aba94af 0x3b7e03f8f5a95db 0x3b96153848102de)) (q (w 0x1f7c39787750f0d 0x3c0638e8415000a 0x62c3e888891615 0x189c51e81849617) (w 0x263278cc5f30296 0x21843274f21870a 0x1f7c7908f010c8a 0x3c0638e8415000a))) (q (q (w 0x1d7a3d8c7b11009 0x23bc3d182451fee 0x34fc31380791112 0x3ca65118275130a) (w 0x204c06e87cf17f9 0x31b42188367016e 0x23bc122875f0772 0x104479485090a22)) (q (w 0x10c65118275130a 0x1f1c5898a4d1e19 0x253c0a581850f92 0x1f7c51182750862) (w 0x35a218c5f1000a 0x189c28484971e5e 0x9bc01b803d1126 0x2eb45bd8f6d0d6e)))) (q (q (q (w 0x1d7e32289b908be 0x10cc2c98ee70ec1 0x104449894f1cde 0x3db435b826f048a) (w 0x117c5d68b7b0ebe 0x10c4322905f11de 0x26e400289ff0fbe 0x10c62f889131342)) (q (w 0x10f4449c73f1925 0x10442ec83ed0ec2 0x8c4113894f1262 0x1f7c218820f043a) (w 0x10c6489800513fe 0x1f7c64b843b0ebd 0x417c477800513fe 0x273c21889a12072))) (q (q (w 0x10c67808913082a 0x3cdc4f682a70f1d 0x2aba21dc135024a 0xfb44778f8b1126) (w 0x494648843a8ebf 0x1764477875f026a 0x3db40208c608877 0x19142ec845f16f6)) (q (w 0x1e3e020854e8ebf 0x325a449c46b095e 0x89c49883ed0ebe 0x144ff8431041e) (w 0x10544e789a11226 0x1ebc31c44159e02 0x1ddc546894f186e 0x2c22218c9cf1432))))) (q (q (q (q (w 0x325a546c43d0676 0x144ff89a11b52 0x147c4774aaf9432 0x10c431f8219175b) (w 0x273c50c87770b96 0x10545574431841e 0x1e5c64144159e02 0x2e1c221852b155f)) (q (w 0x33a4313850b13e2 0x52c7524bfd8be2 0x10f4840885a986f 0x1044471892507da) (w 0x1ca41cf4c6192d2 0x1d7c6c84c91882a 0xafe15f86269e03 0x61403b814717f9))) (q (q (w 0x29ac55b8f270316 0x229445787d1149a 0x3c36333872b1162 0x1b7c59e83d70ed5) (w 0x208c1b383650e76 0x142c5fe841b004a 0x188c69786270096 0x29ac55b818b030a)) (q (w 0x22bc3e887a3149a 0x297c39588b1114a 0x263c4ce898b101a 0x156464884191e1a) (w 0xf5e20a8c370cce 0x3b7a20dc68b0829 0x3c0276fc2a70902 0xd141bb4f01841e)))) (q (q (q (w 0x3ca627789f09e1b 0x264a797c5e7040d 0xfb448e80051e02 0x8cc4c68227123a) (w 0xf5e1eb84150836 0xd8c7db82a51e19 0x1c941dc83eb18da 0xf5c83684148837)) (q (w 0x3c0628f8f3087af 0x3cc678f832b0851 0x3c7c21288110851 0x3cd634489f69023) (w 0x158279ec4011f85 0x1b941a48a631d96 0x4fc5d189fc9d97 0x67c0cd8cb70172))) (q (q (w 0x28c0f081e501ae 0x4d4450413f87ea 0x28409a81e49747 0x3cfe05c820a996f) (w 0x173c4fe4f418c22 0x1a2c4c94f598b7e 0x3727b5c0051ebf 0x3dd605c820b09ee)) (q (w 0x21246e1813b0aa1 0x3dee389873d0a62 0x1d8458482a50329 0xf5c5c44f83887a) (w 0x9a40ca43d7882a 0xdda7c1c7611f06 0x3e0c20d826b04d2 0x1ab414a441b8e4a))))))))) (q (q (q (q (q (q (q (q (w 0x24dc63682d71b76 0x106c208840f0816 0x172c38981430296 0x36a447442958eee) (w 0x3b2c1b2827512f6 0xa540c3807900ee 0x3c9c3bb85cb0cce 0x52c3c6893a852b)) (q (w 0x25ec46e440f8eee 0xa54207818700f2 0x24e214ac7770b96 0x50c0a5841b0822) (w 0x1d8437e8dc2881f 0x1e363bb85cb0e26 0x13b46ddc04d13e1 0x1b941a48a630ac2))) (q (q (w 0x1e34765c3b906c6 0x104420d8da7003e 0x172c3bb840f0cce 0xfec546441b8e26) (w 0x24742af83ed148a 0x864108860311b6 0x6140c3841b1272 0xa544aa898b081e)) (q (w 0x293445887a30fa2 0x1c4c39588a514d6 0x235210cc7770b96 0x6140a5893900f2) (w 0x83c12482590316 0x1f447b583d70432 0x324420a872b1162 0x2e9c3018d8a8433)))) (q (q (q (w 0x105410c906c84b3 0x141c489fe8433 0xd8c1fd8f0c852b 0x24c42f883c50c96) (w 0xa7c3928389139e 0x103e444875687af 0x303c2c9814307ad 0x1f4420743d78bb2)) (q (w 0x176460783d7030a 0x15d431343d78b26 0x138c22086231a5e 0x233445d8b7d156e) (w 0x1dbc3d586b11192 0x273c4a782331f3a 0xe2451789eb130a 0x50c0a5819507f6))) (q (q (w 0x1cf4398829f0cce 0x2934535841e881f 0x273c11981850f8e 0x1d842f8840f0712) (w 0x143ef8eb90ec6 0x320a207c29f0e4a 0xe243c144158aee 0xa541eb840f0837)) (q (w 0x175445d42958432 0xfec3d543d78b86 0xd143728a9906ee 0x3a3c15a441f86c6) (w 0x1ac618782d68c97 0xa7c39285f1083d 0xee41c489cf0466 0x306a14ac219052a))))) (q (q (q (q (w 0xbe416b83f70476 0x23bc1bb8351168a 0x10ac21280c907f6 0x164c284840f0772) (w 0x189c4a7806f0286 0x34d40c581850c46 0xe244c289cf0466 0x106c14f87250be2)) (q (w 0x2c4c3e78ab71056 0xa5610c82951026 0x86414a83891431 0xa541c489b8852b) (w 0x32a445d42958432 0xfa2207c6fd0e7a 0x1bfc3388961029e 0xa7c39287611d72))) (q (q (w 0x107e20187aa8837 0x4d44f689010139 0x103c51d875792b6 0x24c411f88590066) (w 0xe2415583c51892 0x1d5c5a7478d8b96 0x8fc42c8033081e 0x103e2e583890556)) (q (w 0xd4c4b08dc3103d 0x9ea3abc7030e0a 0x1b7c5358b131f86 0x10945e188291056) (w 0x103c1fd8931044a 0x1e347f583771446 0xa7c3928143029a 0x172c3ab89eb145e)))) (q (q (q (w 0x1f7c1c4898513fe 0x2e8c79b4859800a 0xf143c6893102de 0x24c23c6c389130a) (w 0xddc20783fb1ff6 0x1d5c14f87251fd6 0x103e1c489850b96 0x127429884792025)) (q (w 0x11840468dc30932 0x21643c6840f1e6e 0x1f7c1c489ff0b96 0x103e1c489b9000a) (w 0x401c112806f1749 0xbac1788931056a 0x53c1fd8f9d07c6 0x261414f872506ee))) (q (q (w 0x359c338478d8772 0x12743808e3f10b3 0x11840468dc3026a 0x1e340b78f371142) (w 0x261414f87250eae 0x103c1c489cf0b96 0x1f7c1c489cf13fe 0xfc773440f800a)) (q (w 0x4d44ad81e50eca 0x36e201fc5cb047e 0x3aac3e34757826a 0x100c3018d3501d6) (w 0xe244e7840f129e 0x8641c08219052a 0x33c42008f9081d7 0x1b742958a4506c6)))))) (q (q (q (q (q (w 0x20dc6758d2f0dca 0x29ac45887a30be2 0x1cac4578ab7114a 0x27d44e08233052b) (w 0x144e989fb1356 0x176477a8928881f 0x2b3c311478d8b26 0x1aa477e84249477)) (q (w 0xc8c6b54a99844a 0x3a925d1c42b0316 0x2e0441b4ba78286 0x1cac45888a50f46) (w 0x1db2624c9a5138a 0x6540a18185083a 0x258435b83e9063a 0x1d8475c87310ce2))) (q (q (w 0x1f4414f87250f1a 0x2adc4528a6b1162 0xa7c20783c5115e 0x2a4420d478d8e56) (w 0x251c2ec8eb912c2 0x2a645d182331252 0xd9c1a286e504de 0x103c392878d06c6)) (q (w 0x29343d18833053e 0x22c43e88d35114a 0x21c7de440f8e56 0xf8c19c814f056a) (w 0x25c4494894711ce 0x2a645d18233045e 0xd8c1b3834504de 0x1e8c69a840f0772)))) (q (q (q (w 0x1cac45888330fa2 0x291a043c29f0e4a 0x106c4b0814308de 0x2b3c77a85931d72) (w 0x8cc61b893b0be2 0x1e361978f1e881f 0x293421584250aea 0x1cac45888a51066)) (q (w 0x3bd43138d2f0a16 0x8cc33385f1159e 0x26bc20783b91523 0x21e04389b5134e) (w 0x19c46418ebb1d71 0xb8c35b86bd100e 0x1b7429583650ed6 0x17c441b873b0dca))) (q (q (w 0x272c4de87251892 0x29ac45887a3138a 0x1cac4578ab7114a 0xee462442e3934a) (w 0x21e14f808705c6 0x33a441b84430529 0x1cac4528a6b0be2 0x1cb45d142958466)) (q (w 0xf147438a9885c7 0x191414284ae881f 0x26f639487828e5b 0x21e10c80eb010e) (w 0x1adc33a86f91801 0x1b74522876b07f6 0x293439285f1106e 0xa544e0483794d6))))) (q (q (q (q (w 0x21c3898af313ea 0x86414f80eb000a 0x172c2e98924810f 0xddc00c8f9c852b) (w 0x3b7c1a2813f108e 0x1d41b288e30a3e 0x20443c9801f004a 0x274c4fd8925047e)) (q (w 0x291603782950e4a 0x1d940ff86fb1ba5 0xa4417982f503c2 0xfc2148323056a) (w 0x1c941bb8feb07f6 0x192a0ffc23f053e 0xd944b0826f09fe 0xa7c1a287030df2))) (q (q (w 0x3fac0ff8e928523 0xa4414a829f148a 0x16dc26641ff80de 0x9c01086d50d9e) (w 0x1e4c3b68c6b0bf6 0xca436f8b3d1076 0x24fc4a683651022 0xc8c15a81ff04de)) (q (w 0xa441bb83fb0852 0xb8c1dc83c30776 0x50c0a3814d00de 0x143a281850316) (w 0x229453588af0c36 0x20cc3e8840f1a6a 0xa7c39588b10f46 0x1a1447441ff8e4a)))) (q (q (q (w 0x37c37d8858899b 0xad417a82f30eca 0xcf619e829f0e4a 0x3b547ce45b78126) (w 0x3fac0a784cd0b6e 0x133614f872506ee 0x13322dbd0330ce1 0x20cc3e8840f052a)) (q (w 0xa7c39588b10f46 0x1122266c0050e4a 0xa444b08c4b011a 0x1c94135870306a6) (w 0x1b7c369876c8523 0xfec1dc83630846 0x22945358377099a 0xa44392829f1066))) (q (q (w 0x133639588b10f46 0x78415a819d2069 0x9fc6dc80a10082 0x24944718969108e) (w 0x113422489608c97 0x31dc26f80d68da7 0x1d940d481fb0d66 0xad20fdc73f076e)) (q (w 0xb5c19c80b71b6e 0xfc469827f03f6 0x5bc14f86d30e5a 0xb442db403f82d2) (w 0x7ee14f872504da 0xa5414f803f0c95 0x3b2c1b9816902de 0x61c03786d3003e))))))) (q (q (q (q (q (q (w 0x13340a1816f02d2 0x22945268667000a 0xa7c41987d1081e 0x22c43d182910e4a) (w 0x3a6201fc1fb0e56 0x1a144a4427f9db6 0x22c43e88d3504fe 0x18406b44cd8e56)) (q (w 0x3d40e184d302ee 0x1cfc1db895b0d66 0x7ec19e82d71a42 0x186392829f06ee) (w 0xb240bbc3391e45 0xa7c1bb8c2900c2 0x73445040618e4a 0x1a418f90830a3e))) (q (q (w 0x7ec74a8e9903ea 0xfd40bb83e2839b 0x61c03781cd00c2 0x13341bb81431852) (w 0xfc4a1891711aa 0x83c117829103f6 0xa5469a855903fe 0x1e8c41987d1081e)) (q (w 0x1c9414f872b1162 0x7142aa403f800a 0xc7c530820309ae 0x1c1437c8b4512c2) (w 0xf8c7ce814f0e06 0x172c14f823f07ea 0xd4417882d680c3 0x38fc1128a991746)))) (q (q (q (w 0x106c1dc8061123e 0x172c4ac829f0e4a 0x247c3ab88dc80c3 0x1aa4117887900de) (w 0x2e9c0b78169030e 0x3fac4ec41778286 0x3f2426b8e82839b 0x1c0c38287651ba6)) (q (w 0x8fc2e581cd0dfe 0x80c0e28e0083ff 0x2a9c38286f9063e 0x1d6c1fa83e31f3a) (w 0x256414f823f03fe 0x3dec0d641c58b96 0xc7c53f862f041a 0x1be44b083e9082e))) (q (q (w 0x1c94381835106a6 0x7140e685cb053e 0x20cc3e8817700c2 0x26ac2e5872b1162) (w 0x34d2030c005007e 0xfc030893b1c86 0x18634289c6807f 0x22c43d182911fd6)) (q (w 0x1cb403041778e56 0x5dc0b78169109a 0x158a0bbc0051382 0x30e430186b71d62) (w 0x29ac0bb893d0296 0x269439588a5149a 0x86414f80eb007e 0x35cc471403f810e))))) (q (q (q (q (w 0xfa40a781431b62 0x103c4a189251d1e 0x20cc3e887a31a6a 0x270439584ff1162) (w 0x1c44579867112c2 0xfc37686f10e26 0x1c940758005010e 0x201201fc219053e)) (q (w 0x10aa043c3bd0792 0xfa075c4250f1a 0x3dfa01fc2190702 0x5de40880eb056e) (w 0x20c04e41ad8f26 0x14cc369409d82de 0x3a54240872d0d82 0x24142e588f9163e))) (q (q (w 0x71610c803f000a 0xd8a0e6c29f106d 0x73445241ff868e 0x71448482918e56) (w 0x244a0e2c03f0432 0x86401f81c50712 0x14cc6fa813a807f 0x172c360854f0dfa)) (q (w 0x21e20e2c45f0eee 0x4943ce4219824a 0xede09289ec867b 0x309a1fac51713f9) (w 0xb6c215440f9faa 0x2efa266c3c306ce 0x24822dbc7750e26 0x391c4c8462f9f36)))) (q (q (q (w 0x192e01f80fd0b96 0x2aec2a7898114cd 0x1fca369c5d90e26 0x3ef418f841b0cd6) (w 0x1cb474c81f504fe 0x24a44a385d90da6 0x179c301864b12e2 0xfc08580fd0ab2)) (q (w 0x34a4770427f8e26 0x106e37d86ff0e62 0x106a335c33715bd 0x1cc45268a6b1a0a) (w 0x11bc35b8aca8837 0x30f2369ce951d32 0x135c2aa8cff0a46 0x1c4c2ec875d12ca))) (q (q (w 0x2934535841b0da6 0x1c9414f872b114a 0x3f43258a191252 0x9fe13f803f0216) (w 0x12dc00b801b088d 0x6b2325c46b08ca 0x404087818100e6 0x9fe13f839e8da7)) (q (w 0x3504471822f0cd5 0x27f43f8895f0772 0x179c308860b0836 0x250c11f89691c46) (w 0xa7c00289ff187e 0x1cac14a88a5073e 0x27fc4fa89c1124a 0x42c07e800504fe)))))) (q (q (q (q (q (w 0x306c822427f807e 0x23344a7903b0476 0x14ac39c88671706 0x142c3ff85750282) (w 0x189c0bb88ef0a12 0x21f43118bcf1a5e 0x17640e682331052 0x27ac4c28931139e)) (q (w 0x17c43338291145e 0xfc08580fd0556 0x3f740c4441b84fe 0x20a43e386d302ee) (w 0xe7a2bac101021e 0x7341cf441b8836 0x27fc369c72b114a 0x9fe002827f0836))) (q (q (w 0x6b204ec09d1141 0x404087814d02f6 0x30fc04e8916835b 0x42c07e89211236) (w 0x3f40fd809c8837 0x12043808960813b 0x7ec36ac8a11576 0x9fc3c180fd0836)) (q (w 0x1b5449841fb807e 0x42c07e81fb130a 0xe7c13f8783007e 0x4fc60d8c4683f7) (w 0x1c4471813f8a3e 0x1bc0c081770f26 0xa54080810f01fa 0x8fc4b489fb13a6)))) (q (q (q (w 0x4fa038c10b124a 0x62411788e30126 0x25a414a80fd00e2 0x30fc4a1823f0fa2) (w 0x20cc0d6810b124a 0x274c4ff872b1162 0x3d7c01f800513f6 0x1e0c0fd89ff1382)) (q (w 0x36ea038c27f000a 0x5f42b18ac909de 0x4fe2f88101021e 0xe045c48da91321) (w 0x606038803f01fa 0x17643b086fd1575 0x5340bd8bfc83f7 0x29ac5268101021e))) (q (q (w 0x1cac4578ab7114a 0x106e0858f3284ff 0x106c0fdc3ed03f5 0x6040e6871301fa) (w 0xfc038872b114a 0x13f4281866e8303 0x7942c584df13fa 0x37cc40d8eb903be)) (q (w 0x24941f6829504a6 0x87463089428837 0x9fc0c4870f041e 0x1f440858005027e) (w 0x22945358a4d1162 0x27d41c089930e56 0x140c087250836 0xfc08580fd0cce))))) (q (q (q (q (w 0x7ec498413f80e2 0x1409f87df13fe 0x1c401f810b01fa 0x1ddc1c08b88827f) (w 0x3cca0c0c071027e 0x2aea0fdc10b0702 0x3f413f855f0a46 0x17c439588a5149a)) (q (w 0x3d7a0fdc1fb0cce 0x140c081fb0702 0x325a0c0c071007e 0x17642af85231d9a) (w 0x7ee526800513fe 0x144406687b51111 0x1d7c21d8bcf066a 0x253c11e81e50132))) (q (q (w 0x3f40a5817d02f6 0x27fc2ec87df007e 0xe044d08a19000a 0x2ec190409987da) (w 0x22ec15286c30676 0x1d7c4ad905b1a42 0x79405280a31f6e 0x1f1c38788ef049e)) (q (w 0xe044d0809903f6 0x40e450c83ed0bb2 0x1f7c4c289ff1262 0x106409f87770302) (w 0x3f4002810b00e2 0x27449d4071807e 0x144d589a5187e 0x1c44dc803f20ee)))) (q (q (q (w 0x2b240398f288133 0x26e204ec1890ac6 0x1c404c89af0da6 0x3360a683a08133) (w 0x2644dc838120ed 0x14c45fd407180e2 0x1c204cc5d90e7a 0x225c2a7413f8712)) (q (w 0x26420c0cabb15da 0x2e320fdc7731c2a 0x140fd89971606 0x1c74394803f01fa) (w 0x247213fc13f00e2 0x36bc55d83219a9e 0x157c56485230d6e 0x29342f8810b01fa))) (q (q (w 0x375c42543a194d6 0x302220dc91d1272 0xffc78f87f504e2 0xccc0d687f9105a) (w 0x4040a6810f0f26 0x24842ec81808877 0xa9c20d8e290876 0x20dc1b7837104d2)) (q (w 0x29ac67483a10296 0x42c38e80fd149a 0x12dc22441818be2 0x118422c85330a62) (w 0x12742a884790902 0x164c28483a18936 0x624311862700de 0x21f43e380fd0466)))))))) (q (q (q (q (q (w 0x295c62583a08837 0x1c04230846d0896 0x237c2a8854f15da 0x24844c685d90e1e) (w 0x1c2407e841b12ba 0x1f1c2f8810b0e3a 0x9a4225441b8302 0x1c0429986731896)) (q (w 0x15442a78039091a 0x142401cc71d0742 0x5ec31186270b26 0x3f40c0887d0836) (w 0x1c401f85f10e12 0x1c42db827f027e 0x60600288c482f7 0x27456486d11a79))) (q (q (w 0x8cc2f88101021e 0xac213fca6b149a 0x20b478f87f504e2 0x5f40d687930ff2) (w 0x20dc149827f029a 0xccc0c082330aea 0x274c080810f0cce 0x193c002899313f6)) (q (w 0xfc038800502f6 0x13e4436413f827e 0x1c04298845908da 0x1c2455d854f0072) (w 0x26ac2ec81fb135e 0x5ee07e8005123e 0x14cc2458f510895 0x154401c84610e02)))) (q (q (q (w 0x254a0bec71d0a9e 0x29ac681809d029a 0xf241de87d1149a 0x188c3fb888910fa) (w 0x2694199817d0b26 0x1cbc1c487751316 0x5ec07f8109044e 0x26d438e87090cce)) (q (w 0x26bc2f88959134e 0x3f400289ab03f6 0x3fe2098a8c813b 0x4fc01f809d00e1) (w 0x2765a3801a80e3 0x2002084cd3d0311 0x14ac2af413f84e2 0x391c58f417b8bf6))) (q (q (w 0x172c489803f01fa 0x1403889051212 0x22940e6906c8303 0x1c40c089130e56) (w 0x6b611d8f988303 0xccc1e2822d0fed 0x164c2ec88fb11e6 0x242447c817d0712)) (q (w 0x2efc3ba88ff03f6 0x24242f888fd0e26 0x14482818103f6 0xfe038803f01fa) (w 0x3cf20bec2591281 0x265c1b190650dbe 0x22941c387a314d6 0x1cac1e280491162))))) (w 0x28644948a1510e6 0x3cca0c0c179000e 0x73601f8931070e 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(3,548888),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,51177306242105847302383458256748167174),(25,1013430876330262687),(28,75264635322571110884180116),(31,1139537711398584407),(33,7342691439533838475398),(39,86441664369572614550798343),(41,139096274690133),(43,84929621543246900267909127),(48,125357211459648),(49,113260906021007),(53,122060220457095),(56,9335092931777203462169),(66,5903665252851260727429),(67,14905446628856040898589),(75,62871448287302216013889668),(76,9335052420825128099997),(77,1842030526073356337),(78,75566055071188231870718099),(86,130302598054029),(89,626473226191728006767756697757),(102,10330568516987066195975),(113,3136185199805092503558),(117,14906410421716555104288),(124,117661972979867),(127,348491185511860379796876892069075384262801),(130,436884902009806879),(132,29319919473846178935914504),(138,210469454010749894714980565017),(141,15717068780757343856017412),(152,1031445275242569881),(158,954862087519273109),(159,119687567112829833253822501),(160,1116968032187777040),(162,983009019136208714960300400665),(167,1040429382202810518),(168,810706762503233557),(172,729667262408097924),(187,14906410421716555046944),(189,188022595969046),(190,7748727267339766229658180256276502),(191,77380587633871626778149073),(192,41210611515367149090875685842360639508),(202,138001461330070),(209,8080475631340185878675),(210,999901932284960910),(214,626464157218677831915835392145),(215,1004404982089474194),(217,262463237744553761983627837444),(218,11806208975237974040597),(223,837758051981418645),(226,5132053813682349049976330480976004),(230,76473708716116335676547100),(234,66800826099900788803485832),(241,1121523314164293729),(245,436899745752399889),(246,3252503),(250,127008962363561),(255,1387141674538803220),(268,64381941429492603098791988),(288,716156463458975889),(302,218259904036963),(303,16913375373),(304,125359158239381),(305,1121517267924459668),(306,1121518367436087446),(313,28412155116929533650272276),(317,51177428023221085793878941840464576518),(318,10773348923201055662084),(325,810742502202318980),(326,8117526753722108256404),(327,1026919682362613892),(328,1040424430776098903),(330,1139534415614607388),(332,59848285192545700758487175),(340,1035923583082487942),(342,125358554021972),(348,1585381974309847072),(351,945892588104166464654378917920),(353,130857387729071),(355,307041168638461097597651427356),(359,1040433780048076967),(363,102266259734690),(369,435612610616132115422792332304440208072724),(385,210013029539887),(389,5071206585475893846513996392792251),(395,626466576951970530033482834068),(397,68010157747890537482051728),(400,125355601133596),(403,499938592508919812),(405,14905446628855839596585),(406,11806208974138261053457),(414,66498779238544706425299091),(421,19949416080169151068422148),(429,37782916796576829731733536),(430,9335178538108174434461),(431,1866130252360779871084523250941964),(455,84116934918184),(458,73752592509740249678544980),(467,1270082716897075218),(468,126035017979635242799349786),(473,9076897086833086128283),(474,563003285574426694),(475,74961259836229473207877752),(491,9335169515514951745656),(492,9445746396615687774361),(493,869298643609600157),(495,851279847053607069),(497,1139514621251829917),(500,16040648878),(503,563000535318634528),(504,7748727293939270621978979094503455),(506,68010121088617062100770900),(508,9298023808193998979227),(510,11806479192865621934111),(519,75264709109552354396848294),(522,123314344747336098826960923),(527,28412155107918484695408660),(528,69288037731723697135210547218877661190),(531,37782141889192951520952351),(534,1139547061609234532),(535,136352394838119),(536,626472621138071986244195459097),(539,1108012517094178982),(543,126455917781044),(544,122105418914195276265070624),(546,123709689569413),(547,887298196832829572),(548,896305396087570564),(549,950348591616016516),(550,124804368744580),(553,1026913084621398046),(555,1459221259950268420),(566,1121527164602957921),(570,1468229558850871302),(577,9445872500153832145056),(580,1035945575865442438),(595,15053020595190753755202),(597,923326993851793540),(599,1031448573777313925),(600,932334193106534532),(602,986377388634980484),(603,119860593524899),(610,14020088513049064480837),(614,96725429056282854917668884),(620,125909249466501),(622,1035950524204638342),(633,1126004373065261210),(637,549697367230418014353709252753),(669,981902380739747986),(679,120960574849172),(683,1130537661654278292),(691,122060220711062),(694,123709488226454),(700,1531276106215890964),(701,127008023134358),(702,124826092304153396034289690),(751,1135030266232471708),(754,515044718053547161499015979150),(758,12986944727639021322271),(763,12986944721041146249247),(766,1540281106178498585),(780,1008928925903593630),(783,126455917215785),(791,8301899612812734611484),(801,66526158282805),(803,15436906723),(805,1031444175731146949),(806,102762421355449467036540948),(810,1139534415213011092),(815,129757741613220),(818,131401304367238),(821,544971293066526737),(822,131404995559591),(826,130857387475110),(842,851246854388973600),(843,2251609936497483573855380341899308),(844,1139534415213011140),(845,138555311210682),(850,309521885785468468857410125844),(851,14020088513049668362285),(852,10330469431197724491796),(856,860289795288826018),(857,130307430383788),(858,138554371571884),(863,2535576054278599099717986134999084),(864,125908847075538),(866,16040902862),(867,16040902830),(868,16040706222),(883,1878068121400131634),(918,1040457422299537541),(923,1711436585125765173),(925,210013029638203),(929,140754200223957),(935,1711436585126035516),(936,37783433354946641343717405),(943,5132021627240884795634275759423645),(945,1153060608667254972),(947,12618009843414641926169),(948,1153060607123661005),(956,9187491976835109216406),(959,9224493560170953719986),(962,3579082729299630407712),(963,125357210992681),(964,1769950938648330244),(965,1035951070872805472),(966,1819512527936544817),(967,990909029164556421),(968,77380587539282836839481501),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,7748447747163028619411),(973,15385147558008749203476),(975,1878069769794920477),(976,4612100396326377136148),(977,3547445),(978,1751958533056086060),(979,1873533183275270176),(980,19948751844240868136501252),(981,28412155116929533650141204),(982,3318025),(983,9150598493085333971064),(984,1211526577771626540),(985,3350797),(986,3547409),(987,1769972931565568044),(988,2150173130585465956269840052797468),(989,9150287690829337993309),(991,210013633888318),(992,25994340227052891329839108),(993,3514653),(994,3350807),(997,1950091627557322772),(998,29319919505397767626555414),(999,3514649),(1000,3547417),(1001,1031445275242373253),(1002,3219739),(1004,3318043),(1005,3350811),(1007,139104663568468),(1008,3547421),(1009,3383583),(1010,3547423),(1013,3219749),(1014,262473513614020486333089488900),(1016,9445872513899338244253),(1019,29319919527907518755242016),(1021,3547433),(1022,2515281263158786803703400460992540),(1023,14942340130748496445506),(1024,1783483730447679532),(1025,127008022667411),(1026,1819512527466643500),(1027,1842030525603495980),(1028,3252549),(1030,963862685744357416),(1031,1787965337157812228),(1034,51177427936563469212387987540404125700),(1035,3252551),(1036,4612122914324513988628),(1038,1711436584656052277),(1039,1040440926202380420),(1042,3350847),(1043,118211795796103),(1049,3547457),(1050,3318085),(1051,1860113650837889111),(1052,3318087),(1053,3318109),(1054,80273342496875),(1055,860284843727527968),(1056,756685010740740136),(1057,1026900988382969956),(1058,15436906617),(1059,954843394345042004),(1060,9224480056518695886995),(1062,864771401797632064),(1063,1134987379439861884),(1064,963850593599782998),(1065,1035908187637710950),(1066,117108659953811),(1069,869296994543485073),(1070,1121526064957112516),(1072,5132066198221377685491792622289064),(1074,1116976830026424440),(1075,3514711),(1077,684627416702812184),(1078,981897982156111924),(1080,119688268305299409180672066),(1082,9335092958163335151712),(1083,12950091770787864870978),(1084,810728206269186100),(1090,1062275868051603612512635338784),(1091,657604719426961424),(1093,549492486222389279),(1094,307042076661112988414421516332),(1095,3383655),(1096,2941237),(1097,1031448574247477381),(1098,495449289687171103),(1100,3481969),(1101,1139536613564719249),(1102,3023169),(1103,1860053722890649650),(1104,9335065928322052685958),(1105,1134992872366907445),(1108,3121529),(1109,3449113),(1113,51177427936563469212387987541813526534),(1114,125908377272456),(1116,93091826302137192954470420),(1117,1117012568181407864),(1121,210010882072623),(1125,32039670540121858879045636),(1131,562996688168853533),(1132,11843372695856515293204),(1136,37782068102212808392048669),(1147,69288037731723697135179020372218626054),(1152,9150242661430939549736),(1153,1116976830361927800),(1160,981897982155882520),(1164,1108003719121903763),(1169,127008761233574),(1178,123314344747336099095494722),(1184,711649014467035166),(1195,1153060607123431581),(1202,77380587633871626778149068),(1203,11363649242107861958661),(1205,3689691126247949647876),(1207,1535760461839237140),(1209,1035920283473485848),(1211,1153060606586691772),(1213,1153045214430232721),(1214,28412966877236173258014740),(1217,1026940575633997924),(1219,12617996332616565071891),(1231,8523395679381877997718),(1236,544971293066526751),(1243,15790975927630359339028),(1246,141302278127737),(1247,7859069664260307075112),(1254,981897982156210240),(1258,544971292596756509),(1260,125356406153268),(1262,138553766936697),(1264,125358553636948),(1266,810733703222796349),(1268,1139534415213011077),(1270,1116972980930379896),(1272,3763487110841554223108),(1278,981901280825409620),(1285,981902380337037398),(1291,1008926177124515936),(1296,19647258322155502548688904),(1300,7140101486756447433685257303564308),(1304,102770058298488782395449373),(1306,138555176222784),(1308,12618036870511105556559),(1309,544988887534764064),(1310,2892057),(1311,309514329740841444447195701270),(1312,210015110283326),(1313,1540282755446382614),(1315,28412966809682178847457300),(1316,3579060201952221798408),(1317,11363577188362718978073),(1318,3383639),(1319,3416445),(1320,1139527817807241369),(1321,37783433354953239219109920),(1322,66499000599473590939918484),(1324,210014909030462),(1325,544759509646406076895413289100),(1326,125359359328352),(1327,3468379716618840866835),(1328,68009604521225754697244822),(1329,1540282755446104086),(1330,8191075032088595030158),(1332,1531274456680013844),(1333,3383679),(1334,3137917),(1335,4612100397426224365599),(1336,56826191963905616159858828),(1337,689133764974657566),(1338,1098995421160833157),(1339,118211795656837),(1340,11363464594523139842073),(1341,11363487112521276694553),(1342,1711436586065633372),(1344,194071185047614),(1345,851279296895164548),(1346,869299742987010207),(1347,3137913),(1348,3137657),(1349,250083535194063555421043630100),(1351,3121473),(1352,4685536231973156209945769245376537),(1353,1711436586065240109),(1354,194072191680574),(1355,4058720597062372016160),(1357,136902083084328),(1358,140754200477909),(1359,176479804309566),(1360,3449141),(1361,15348127970173423058976),(1362,3416405),(1364,3448953),(1365,10268180520),(1366,1026943871618064480),(1367,262472608100405034158728986628),(1368,9445746396066401747101),(1369,8338793068526037368872),(1370,1108012517094514854),(1371,3514721),(1372,4501469476429635403846),(1373,1139527817807241364),(1374,2629941),(1375,210015110414430),(1376,3449173),(1377,1866192158128120523177374324523020),(1378,19647332235247981995261972),(1379,7859209291242790887558),(1380,14094852763866106617878),(1382,29319845709414273399390228),(1383,2891897),(1384,130307430383781),(1385,1099002018432434381),(1386,210015110414398),(1387,122060220391559),(1388,1108007568553975958),(1389,66498779337645340180627590),(1390,2793593),(1391,544971293066657824),(1392,544971293200875552),(1393,4612077867332318527519),(1394,28412966877236173660692500),(1395,57429843203460139597349006),(1396,462804790350093481308189430282135533568004),(1397,120960574922900),(1398,139102516387987),(1399,6198795141428650868776),(1400,8302025743298779676831),(1401,139104663273524),(1402,959375034605666356),(1403,262470492037476332793191841836),(1404,139104663568436),(1405,968383332164452484),(1406,9445872513898734166197),(1407,7932996273582191190080),(1408,1139531666433941652),(1410,1026906485067948060),(1411,1540340480276619346),(1412,633901773675207329297907171490),(1413,29319661219429147002175496),(1414,563016479982395452),(1415,10268082216),(1416,13758939272),(1417,3416373),(1418,10268532776),(1419,1153060607593439420),(1420,15385147574503235821645),(1421,1108003719927292039),(1422,117111746961555),(1423,125354527105048),(1424,1711489362825265260),(1425,130857387475113),(1426,3137857),(1427,4058707070319363227680),(1428,9335047913926496157736),(1429,3514709),(1430,1153060607593250925),(1431,3449209),(1432,15384967400829514850324),(1433,1153045214430617760),(1434,544983389372448788),(1435,1031448024155627655),(1436,1013428126947205270),(1437,210013231210558),(1438,210013029646387),(1439,9335052421375286984858),(1440,4612122915425703477313),(1441,1531270607113969684),(1443,9224371956933029240979),(1444,3689691127350883926025),(1445,1139547611433017557),(1446,4612149924927296110624),(1447,76473782561670216627486877),(1448,703187724824897537175839735820),(1449,3121461),(1450,1391681012522254396),(1451,30527775292244086355132436),(1452,1711436584387518493),(1453,11806208974137992675345),(1454,7084252354570109820981),(1455,74357940935342691024781490),(1456,140754200477925),(1457,117111746961556),(1458,1445688469291941908),(1459,720660063086346385),(1460,208915598639164),(1461,1026913084218744856),(1462,1099004218328064164),(1463,208915598770236),(1464,16710533144),(1465,136903425425432),(1466,4612100385331395133472),(1467,1008928926440472731),(1468,554661822473859659052858130574),(1469,125909249728676),(1470,3449175),(1471,19647258394216945212899348),(1472,1387154318989631508),(1473,4501397412237050896409),(1474,1098996520874180756),(1475,1540284404713799750),(1476,123156577591392),(1477,11363649245956354228265),(1479,210013029818447),(1480,122060220211335),(1481,9298258017367942070468),(1482,37783433305411993916112928),(1483,9298190461723391656069),(1484,32040223973969267557703684),(1485,1139531116677685405),(1486,1139544861513105613),(1487,11806479192864883712025),(1488,76473634987712128721838227),(1490,1445673074249859080),(1492,4501442454832206561312),(1493,1121465031054565400),(1494,1117016416672743440),(1495,1724931989905834064),(1496,4612122915425703395350),(1497,68725181423645),(1498,127008694296791),(1499,4612068869479717904404),(1500,68727597662268),(1501,12544222866021097578525),(1502,208915598770268),(1503,140754200461543),(1504,125354526449688),(1505,19647332235247982129446932),(1506,1544788004811014176),(1507,37783433354935644885319712),(1508,37783433354935644281241632),(1509,1711436586065338413),(1510,4612100396326712680473),(1511,1585320401456857105),(1512,810733700538114069),(1513,1585381974309830688),(1514,1711436586065633340),(1515,136903559659584),(1516,26296092093637178211598355),(1517,37783433282890147018801172),(1518,13909259409475521249300),(1519,19647332181193240051105812),(1520,12986944727638082101280),(1521,549697972062271710891632468118),(1522,117658348167263),(1523,12544348967910376710169),(1524,98967388323864),(1525,475423382946137693177195593753),(1526,37783433354950489835978772),(1527,1711436585126035539),(1528,114860497212369227316109332),(1529,14610298737421724516418),(1530,1711436584052219964),(1531,15385147560759206117436),(1532,16710983744),(1535,1265544484197007380),(1537,136902083084312),(1538,11363577184513824161817),(1539,125907370049669),(1541,1139536614974136484),(1542,1531332180906229780),(1543,864776896871931929),(1544,84632482110379185909473302),(1545,1751936540138848260),(1546,959381083127947397),(1547,138553766936617),(1548,77380587606841232384024780),(1550,1540284404713824326),(1551,12986944728738130296861),(1552,12987070831177568067609),(1553,210014909030494),(1554,12544348966810663755801),(1555,1121523316177813670),(1557,1108009218089869510),(1558,210014103625815),(1559,14430027923),(1560,1117010915222388856),(1561,66497856833789775383339156),(1562,1153045214430601376),(1564,14094852763865636397081),(1565,8781442908838572581009),(1567,544983388029968409),(1568,8117504253864033755205),(1569,75564874335441879278280861),(1570,1108012517093662791),(1571,5131994375935777747448446611333268),(1573,1108012517093875847),(1574,959382182505652377),(1575,9003042556540749947013),(1576,1135033011521355909),(1577,127008761372838),(1578,127008962699430),(1579,7637672709877039988872),(1580,7674638256169192398983),(1581,14020088513048594579485),(1582,127007552766087),(1583,4612077878328575647773),(1585,4612077876679308206105),(1586,12544240880419606929428),(1587,684626311486185496),(1588,8781650092015765151889),(1589,262472003526792244406432153644),(1590,1139516821281816738),(1591,6896266878942124191754822730432516),(1592,12544348966810663952413),(1593,136354877866025),(1594,1108016365720871110),(1595,1013429776952729733),(1596,1720443782971269151),(1597,544971292261220383),(1598,77380587570812985120686244),(1599,1720443782971244575),(1600,76472122102460217629556876),(1601,15053020599039849799746),(1602,1130538760830238870),(1603,32040297760945562395926534),(1604,10330320812410021150725),(1605,1441187618913329184),(1606,3023129),(1607,7932901679850289528979),(1609,9150454357554480742416),(1610,6198808653876867432469),(1611,16644866089),(1612,1585320401255530525),(1613,1585320401255964704),(1614,12986944727088862855199),(1615,29319919527918514005606420),(1616,725166955476254736),(1617,9003002017000365400221),(1618,1139527817807437981),(1619,936862535100989575),(1620,139102516822221),(1621,9150589481488032718968),(1622,77380587633871626241147053),(1623,1108007568553697430),(1624,7674638256169058181253),(1625,77379554490089513994674333),(1626,11732683208822041722910),(1627,66498779238544706290983045),(1628,1585320401323008032),(1629,210013029621791),(1630,4612122919274463854624),(1631,968379483134885918),(1632,12987070831176964505632),(1633,208924121587772),(1634,208915598712892),(1635,208915598762076),(1636,968387732626989206),(1637,1711436584052031547),(1638,614081130122138649675026276472),(1639,229256563884124),(1640,208915598712924),(1641,9150553421901131186296),(1642,210014908588079),(1643,1098981675319459988),(1644,1108003719927611551),(1645,127008492937429),(1646,114859759342597481028755488),(1647,1711436584052072507),(1648,10330559509787811454981),(1649,544953148775759880),(1650,1035953268822319128),(1651,92369580924958),(1652,25636462686),(1654,130857387704535),(1655,6491004974942431212025287014883360),(1656,14094897806459651350560),(1657,1441220604597854240),(1658,990910129817165981),(1659,108312969494662),(1660,37782953658532082238308398),(1661,12544200348019135275027),(1662,1585320401322639391),(1663,1022438075987951764),(1664,127008023158934),(1665,1000287591745087701513855664160),(1667,9076766462650535428255),(1668,210014103412795),(1669,8043748802220791185540),(1670,1589788262325731336),(1671,1026938370905522217),(1672,9150584977888807780472),(1673,14430126215),(1674,1724914395572043808),(1675,4501428928088392564768),(1676,63472786966907651102848931733105393708),(1677,77379554490089513927573649),(1678,262474421489161483201370275844),(1679,15975263196342934249477),(1681,1117010915222290462),(1682,74961333834901890245099640),(1683,3579078225700204052500),(1685,127008023117960),(1686,1117019159478968361),(1687,1585320401457225760),(1688,14942340134597927993410),(1689,9150544443292870344824),(1690,10330568530181138620436),(1691,15532302638996890222600),(1692,12987070831177568526368),(1693,12987070831177568362525),(1694,1265564827913945120),(1695,29319919473846178935898120),(1697,1441187618913247257),(1698,13758505093),(1699,1711436585126035547),(1700,127008492937366),(1701,1108003719927685279),(1702,114362498031751),(1703,125354794885148),(1704,13960265861),(1705,1026937277233332422),(1706,15302303785),(1707,64381498707634834069553192),(1708,9002970490152766840979),(1709,29319919527918515347783700),(1710,138555311235258),(1711,14899929223),(1712,4501501003276764282912),(1713,4612149942521629999136),(1714,4058707070318423572511),(1715,16040730798),(1716,1139537714687279268),(1718,7674638256168252850309),(1719,14020088513050138124341),(1720,4949465080691734459407733284421783),(1722,1153045214564835488),(1723,1153045213557809305),(1724,1121513419298078868),(1725,15503909011),(1726,6198822165229935296552),(1727,1139534415078654100),(1728,11275624569),(1729,127008760733831),(1730,9150292209824074612856),(1731,29319919527919614859411478),(1732,756691605327175720),(1734,9335047913923944972316),(1735,1108007568553951385),(1736,15302197369),(1737,7342560826347343609896),(1738,7785255666367503343748),(1739,1720431689014452255),(1740,130857387475095),(1741,1008898681883779112),(1742,12876304794493026664514),(1743,20605184100368234344513846969725632540),(1744,12986944724889504325663),(1745,1099008066954502308),(1746,1121526065091354820),(1748,76473081517835373134643368),(1749,7859128219301800099880),(1750,1121523316177813639),(1751,1121527164602982497),(1753,127008023118020),(1754,1098999269787607236),(1758,4612122917624860639254),(1759,68727597809726),(1760,1720435537305329726),(1761,1098999269653364869),(1762,1121517267790217349),(1763,1950076232515371028),(1764,10330415389101976133654),(1765,10330613559580208341014),(1766,12544222866020157857817),(1767,3579082729299630088217),(1768,1535760461839351828),(1770,8302034753246746378385),(1772,120960574529669),(1773,1013431976714305681),(1774,68009715161149554038136982),(1775,4462669916623847844076646281920645),(1776,1013430876867518624),(1777,130857387729111),(1778,125908377288852),(1779,14899929235),(1780,11363577191111095369757),(1781,299613529620373550697803882517),(1782,544983389372465174),(1783,1040449725517054102),(1784,73752924623199418637942916),(1786,77380587633871626241056925),(1787,127008023019656),(1788,9335178530960543547549),(1789,14647165178680061501444),(1790,127008962683044),(1791,129757741752484),(1792,1139534415078768788),(1793,140754200461527),(1794,1108003719927685270),(1795,11363649242107862130708),(1796,36875853429412795251048468),(1797,139104933036257),(1798,9335174021313602404500),(1799,1098995421161300116),(1800,9002970490153370960005),(1801,11806208975237504303121),(1802,140754200355045),(1803,1013427027905642644),(1804,1108007568553951367),(1805,140754468937943),(1806,1121518367436087431),(1807,74357461301979076927676551),(1808,15301369897),(1810,7822122094977765023765),(1811,77380587629368026949394580),(1812,188022998622275),(1813,139102651064525),(1814,1585320401456799761),(1815,1139528917520195737),(1816,720660063086346375),(1817,12986944728738600050713),(1818,127006747459719),(1819,9335065933273747693721),(1820,8744747577974843482260),(1821,123709487833223),(1822,1013431976714674336),(1823,864795044384989340),(1824,68727597752382),(1826,1040455773166313607),(1827,125908847075476),(1828,1098999269652856979),(1829,125908376780947),(1830,1099005318040944804),(1831,126459139350649),(1832,1139534415481462938),(1833,125355667955764),(1834,1878034033519509524),(1835,609133602644441524198700105860),(1836,9445872510601273245907),(1837,119687567288493311217205314),(1838,936857587298803845),(1839,139104932913377),(1840,1067476821644779680),(1841,120960574496901),(1842,62871706577752443885592712),(1843,125908377272518),(1844,129757741613093),(1845,1004416529646256264),(1846,7933032305682778628231),(1847,12986944727638752878617),(1848,125908847091925),(1849,1107983376009314367),(1850,1108007568822427798),(1851,8449559153044570308740),(1852,936857587298771077),(1853,125908376821907),(1854,1099005318040723589),(1855,968378385436033174),(1856,114362364010649),(1857,1139534415078768836),(1858,990909029970133125),(1860,13960249415),(1861,96718677692073663508422681),(1862,1540278906819698713),(1864,68010121075103512023670824),(1866,127008962560169),(1867,4612181467719021535264),(1868,130857387729065),(1869,123709689569415),(1870,124809670992077),(1871,1468229559052197894),(1872,1932061834005872648),(1873,14094276329504162717758),(1874,544953148775776276),(1875,12986944724889503997969),(1876,11806208975238779363357),(1878,1720443783642538046),(1879,10330361346455935025169),(1881,1139536614974202029),(1882,125908511531156),(1883,125908377297060),(1886,1139536614974136489),(1887,1720443784045273175),(1888,1720443784515035223),(1889,12544348973408069525524),(1890,130881604994736979389620253),(1891,4612149924927296208944),(1892,227057540587582),(1894,1031445275242807444),(1895,130305886814344),(1896,9003042556543770403012),(1897,15906668685),(1898,15302156409),(1899,1585320400853245984),(1900,1585320401323090000),(1902,17181909205),(1903,1040418935164510343),(1905,139104932864213),(1906,127004264505479),(1908,73753182891143742128226472),(1909,1441187618913255455),(1910,492749102924242514252317917318),(1911,1441187618107940889),(1912,76171477234213074341724320),(1913,15089914069593136472110),(1914,12986944727638753157145),(1915,1391648023146627120),(1916,114362498097297),(1917,4612122914324849532953),(1919,11806353092076257017881),(1920,1153045214430224529),(1921,62870046285209169761992837),(1922,122060220833951),(1923,15385134050507730640915),(1924,1387177408666705956),(1925,56494056015493839417948360825565659140),(1927,1010265462141159845005571407904),(1928,15089828501747556081668),(1929,517249969098023311461261407400700556984364),(1930,210015110357086),(1931,1441220604597878829),(1932,29319661219429147404869652),(1933,887275652884635668),(1934,9445746397716004733073),(1935,1819512527936544812),(1936,136900472471592),(1938,119989023840511190087385094),(1939,10330568516986596392967),(1941,8296352310013454361379438493581316),(1942,14094852772111974023247),(1943,7010483411371519295583),(1944,1000352269719158941943463223328),(1945,92369446707228),(1946,1026937271393878057),(1947,1116980128896811128),(1948,945862663575195233759448121438),(1949,210023566073950),(1951,67103020796430335752716433),(1952,68009715161141307633746065),(1953,57430876234641815261855886),(1954,93091900287288364071419924),(1955,1711473419906539573),(1956,93091014645392451370721300),(1957,247614304797877565876598923268),(1958,11363649248705133256724),(1959,126459138834473),(1960,1108012517094375559),(1961,227056332455986),(1962,208924121587804),(1963,11363487112520941248532),(1964,9335065932723455115348),(1965,59847953106111429574983815),(1966,871613154393576500822507380768),(1967,116559507824724),(1968,98967322140813),(1969,604186074244249544311061151885),(1970,11363433064927097757716),(1971,2662693),(1972,1319609671501783044),(1974,76473007717332334281031812),(1975,1135026966690889852),(1976,1135030815786934396),(1977,1035947774888738918),(1978,512564606734553706001419346056),(1979,981897982156013608),(1980,14020088505352482988085),(1982,1387176309222187044),(1984,6198808639032118452264),(1986,114859316620739711664037924),(1987,810733705034899477),(1988,8412526029114077519893),(1990,1040445877025013896),(1994,53199193144132843315757192),(1995,10330568523584068886553),(1998,105014904504479),(1999,75566903486297736943493277),(2002,981897982155915292),(2005,1067465824917815432),(2007,108864805871769),(2008,53337301782304706660364862495513526278),(2009,73753182891143742128267432),(2010,11363649248705133297709),(2013,7305671841799350550630),(2015,15089819494548301324294),(2017,210014908694575),(2021,11363685274753373192237),(2022,1000371018179327175831285407797),(2023,14094753691269427855407),(2024,56826525293524543281516596012574236676),(2025,6247705145132758223095811149037572),(2026,9076838540037192007846),(2033,9150598491985956544632),(2034,9150598490336890331256),(2035,6247705145133200958469876819853316),(2037,8523427184236358262934),(2039,614081130122143145027645145104),(2040,1657454962382864432),(2041,68914417101837637952241694),(2042,2150175607069896720337864199553028),(2043,1387212592636002324),(2046,3800466176182080241686),(2047,309514329408786528776199782420),(2049,1013431426018943123),(2055,1035945575193837702),(2056,129757741392005),(2057,9150598490336890830968),(2059,9298258017366935437508),(2060,1153060608197492941),(2061,126033652911562739270451205),(2062,135805055565988),(2064,1134994527406293116),(2066,2535563671855448907461402672087084),(2068,563003285574426644),(2069,1585320401322582033),(2072,9076653866061976035481),(2078,136350784225344),(2080,9335169517714511872120),(2085,136352394838056),(2088,11363464594521126412293),(2091,15827743311141397766173),(2092,762644817124417448748444459028),(2094,10330613552982870097937),(2095,3579091711206292094993),(2097,136904633532440),(2100,126458870366249),(2102,92369178271768),(2104,126455112474726),(2105,125359358943328),(2107,98967321780276),(2108,1026900988382969977),(2109,1873550777609060432),(2110,11275280491),(2113,127008962388143),(2117,15436906537),(2119,1585320401457242144),(2120,126455112310824),(2121,125355600699432),(2123,136900472274968),(2124,136904499298328),(2126,33551602609415338357899308),(2127,126454038077464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2625242 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210413a8da91085 0x236c76f893883f7 0x109410a8333066e 0xddc1fd842304b3) (w 0xd140fd8163054e 0x20cc3d1836706c6 0xf14392872b1162 0x253c76f88ee83f7)) (q (w 0x21d45ab82150452 0x240c4f689a11b52 0x7341e2838703f6 0x484097812d0302) (w 0x39ca0c0c03f01fa 0x9a44a0842302be 0x210422589d50666 0x236a0e6c3c50e0a))) (q (q (w 0x3e9213ac333066e 0xa9c33b806d0a0a 0x74040848108b2 0x3604223401d8e4a) (w 0x7412681911b06 0x14c429987011afe 0x762e58e631c02 0x398c5358a4d02f9)) (q (w 0x5f60a1816302be 0x1cac4528387003a 0xfc70085330b96 0x58c718401d8302) (w 0x2614498824d1142 0x760c0803f003a 0xddc1fd82590369 0x1c940e681fb054e)))) (q (q (q (w 0x20cc1e285330e0a 0xe1c731872b1162 0xfc39588a502fa 0x5f670085330b96) (w 0x19dc00b850500d9 0x11640408163054e 0x5f44c288a10902 0x35fc3808531003a)) (q (w 0xfc0c087251c02 0x28641c38b88803b 0x7601f801d02c7 0xe0c0bec68b1319) (w 0x60601f8387007e 0x6040dac383139d 0x41da00ec03f003a 0x7401f89b9070e))) (q (q (w 0x60605880d6803b 0x73626784f9002d 0x7601f838b0039 0x144ff83871ebd) (w 0x9661a9837683f7 0x7ee01f801d03f5 0x7ea13fcef71715 0x5e4002801d16e6)) (q (w 0x14c42a6401d807e 0xe8638985c303f7 0xd8a014c02904f9 0x1f1c5898a4d14c6) (w 0x52c0858dc90f92 0x10ee33e8a228837 0x3dd41018b770415 0x4ec2aa448d816e))))) (q (q (q (q (w 0x6c00880170896 0x1c4c355864b096e 0x15d63728b86899f 0xf140858bff0315) (w 0x1c4c2ec8df48b17 0x193e37e854c8b6f 0x18d220dc6030835 0x3b409d46d38a26)) (q (w 0x1b043698d328dab 0x1bfe28c86348df3 0x389a387c6f31695 0x396474147578e26) (w 0x172c389864b099e 0x1d6e25b844a899f 0x1f4c37e87f1002e 0x192c2678e8315da))) (q (q (w 0x1c3c3b044cf8b96 0x2432387c5cb0e26 0x10a23cec92d044e 0x14cc6ca4325864a) (w 0x1f4e73185510322 0x153c0ae8157088d 0x4b42ec8e630fa6 0xc96200832482af)) (q (w 0xbde06d82f70bc9 0x236c42d80bb0bc9 0x1884107822b0a12 0xfac636880d0c46) (w 0x2634594891d07ba 0x17642c9855912aa 0x2c1c24a40bb8baa 0x8ae65480910a46)))) (q (q (q (w 0x12721eec0fd1d99 0x179620d88fb0122 0x35b4355828b18f9 0x24e405b824505ee) (w 0x236c22f833b0bca 0x17c43138bcf0a12 0xfac4aa8c6d0772 0x2adc05d83ed123a)) (q (w 0xf9c4c5872b115e 0x2aac47d40bb931a 0xfb448e80bb044e 0x32d461140bb931a) (w 0x1a2c05d42f78f7e 0x193c3b040bb9b22 0x22bc55b86230b26 0x17c422f87130e56))) (q (q (w 0x17966c880bb07cf 0x236c2ec80ff0f21 0x89c1188939123a 0x1c4c4aa88fb043a) (w 0x36441c1868b041e 0x2ee0be85e50176 0x210424a847b1eed 0x398c048822b0742)) (q (w 0x164c284845f1cf6 0x293455b86230c4e 0x2b7c45288af04ea 0xee42f8868b0e56) (w 0x19fc548907081ff 0x263c4ce80ff11f6 0xee405d8d910d16 0x24e40ab891c81ff)))))) (q (q (q (q (q (w 0x1a2c389895511f6 0x83c1198221045a 0x1d7a07fc0bb01fe 0x83c1168f3312ae) (w 0x3fc33f907107ce 0x2ee5c48d910176 0x8ec6588c591081 0x8ae6ce85ba81ff)) (q (w 0x32221f3c0771e21 0x293415f45bb80ee 0x398c7b642bf94d6 0xfa098c45f0262) (w 0x196c3ac813106f2 0x1c4c33f90710c8a 0x186c05d898d08be 0x15464341319b22))) (q (q (w 0x153a2f2c55d0abe 0x1a2c098464f825a 0x146c28a8f768263 0x1d7e36e8c228eb3) (w 0x27c23dfc7010cc5 0x26f405d47f39a3a 0x2ee09884190c36 0x189c31185991905)) (q (w 0x1fd635c8c2c8263 0x3a020abc71302ad 0x1c045ce47f988be 0x55e11c81569023) (w 0x206e08781010f2d 0x1262425c45f092d 0x25473d845f103e 0x207e6fe82670e5a)))) (q (q (q (w 0x32a242cc67f1219 0x13d424480171022 0x2543fc83a10932 0x24b23fcc45f0e26) (w 0x1fe442c48118cfe 0x49c2a847f9908a 0x4422548738a66 0x1bd4159837690eb)) (q (w 0x3f47fb42b38e06 0x1bec3898cff0eca 0x228633f89c8912f 0x2ea462c67f11d5) (w 0x9b45bd48d38702 0x279c3d248df84ce 0x53413e87e91826 0xd9c18083470692))) (q (q (w 0x10941b18185099a 0x20cc1e2810b15be 0x1cac45887a30fa2 0x176409a8cfe91e7) (w 0xa145bd88f31022 0x10fc34282ab003e 0x8cc422845f06f6 0x2ec3fc88d31142)) (q (w 0x41440c549178ab2 0x1f441e2810b11e6 0x23ce39588b10f46 0xd1438283dd06c9) (w 0x1bf4677837687bb 0x2f943b7491b8dee 0x1d840ca83fb1f3a 0xb8c1b283b90dbe))))) (q (q (q (q (w 0x156448d8ecd01fa 0xf7411988df0e26 0x157c0b78be485c7 0x3b3429185330896) (w 0xf760a1818501fa 0xa741bb883f0569 0x62c226814300de 0x33fc07e8125030a)) (q (w 0x1f4437a87030cb2 0xb8a32cc72b1162 0x1ca43c18791052e 0x1e8c3e888330c36) (w 0x1cac4528a6b1162 0x2dec13786ad11be 0x23cc40885d90cb2 0x8cc48b82ab0d0a))) (q (q (w 0xdec21f88d31142 0x21142ac87f908be 0x22c43e883dd0176 0x237c39588a5149a) (w 0x23cc40885d9122e 0x10fc46988a10466 0x15643fc884506f6 0xb8e05d82ab0d0a)) (q (w 0x196c32f826f112d 0x23cc40885d905c6 0x1e8c46988a10466 0xdec21f872b1162) (w 0x211434287f908be 0x2ec15587130ab2 0xb8c14880ba85c7 0x207c141803e8177)))) (q (q (q (w 0xf414542839bfa 0x127402f849285c7 0x19660b7837687bb 0x3aa23fcc67f20e1) (w 0x40452f4811878a 0x5342398562903f 0x225e2968986907f 0x23ca469c2511bb5)) (q (w 0x3adc36048f3844a 0x20c74d849c922f 0xe84299828510a6 0x211422f86c1122e) (w 0x1fe433f8a130b96 0x102c279491b8176 0x2ec00e891a8817 0x1d94568836c89e7))) (q (q (w 0x254e26b8764927f 0x364232cc2a70cb1 0x246c01f895b870e 0x257c1bd8d9092bf) (w 0xa0c05d8b8892bf 0x124a05dc95f1236 0x49c2258e9b0902 0x172c14686c10742)) (q (w 0x1ab427982890176 0x117c133865b0506 0x246c4af86451bfa 0x19f44d040bb8e26) (w 0x10ac55e8b8a8507 0x24fa146c22d078a 0x1bf43828df909ae 0x4dc1f98ca50a9e))))))) (q (q (q (q (q (q (w 0x2f1a279c7130bb2 0x6c41e46ad878e 0x159248dc0170022 0x2aa445e493f8a5e) (w 0x25865448ce892bf 0xe2c517868b1629 0x261e2978aba9303 0x44c08589fb125e)) (q (w 0x354441e499181fa 0x357c23b85131bce 0x1bbc2b249bd9412 0x35c4230883c93ab) (w 0x1c3456c893f1c3a 0x289a522c97f0a5e 0xe2423e899d0cfa 0xdfc1e389b494af))) (q (q (w 0x100c10d8bc694cf 0x28cc349868d14ce 0x5cc4a68a6797f2 0x35ba52bca570ace) (w 0x272c1fd876d14da 0xdfc1c28e7f136a 0x5d40358e190e0a 0x1a3c349868d107a)) (q (w 0x4162035cde70e4e 0x1c2c1bf89b50226 0x35bc1e388c10f46 0xdfc1c289b51396) (w 0x39d4380891b08d2 0x299c4a681730ef2 0x27ec52b8a1f00d6 0x1a4c3468de7148a)))) (q (q (q (w 0x289a035ca330e4e 0xa4c334846988fa 0x15a4237870506ee 0x1c9c348868f0ace) (w 0x94c07e81e4948b 0x7a405489cb030a 0x5d44a6883d0806 0x379c522814302e6)) (q (w 0xde40a840a987f6 0x100c0f489cb030a 0x5460a18173129a 0x54473a80a91235) (w 0xee42c985b1125e 0x29ac3a58f55157e 0x22943e88a4f111e 0x1cac6df88b1114e))) (q (q (w 0x1c9c34786930d1a 0x2a6519806b145e 0xe044ce868308d1 0x36fa0a8c4031396) (w 0x5cc4a681510d1e 0x2a44fd8ad9127e 0x28cc0358a2f0e4e 0x1024412887a80d7)) (q (w 0xb0416284a30c0e 0x7bc0c240a9894a 0x1ac487415183d2 0x1ae4de8a091302) (w 0x33a20f7c37b20f9 0x29ac0c2876d03d2 0x1cac45888a50fa2 0x1a4c0a18173129a))))) (q (q (q (q (w 0xaac1cf41e98d1e 0x32ba160c4190e52 0x26d4393899103d2 0x2604487806b03de) (w 0x19fc51344699412 0xddc252c29f0947 0x2a4160899d08d2 0x1db467483fb02a2)) (q (w 0x22c445287d114d6 0x26d44c881e90e56 0x1c9c347869303de 0x28244c0890f0c36) (w 0x382c51740a980d6 0x2824393806b0152 0x2a63b98e1a80d7 0x1ab20a8c961145e))) (q (q (w 0x299a0f4c21b0806 0x2afa160c90f02a2 0x28cc1608a2f1512 0x183c4a6868f02a2) (w 0x28244c0806b0bce 0xdfc0f78a2e80d7 0x7be3938cae82a3 0xddc15486c91bc5)) (q (w 0x2e405880b703de 0x287c1cf82450416 0x267482e868911da 0xfec45887d10e52) (w 0x44c34786930eda 0x179c3938ad913f6 0x33a42fc894d02e6 0x26d439588a514d6)))) (q (q (q (w 0x14a43e041ef921e 0xd141b286e7004a 0x62c02584a51cfe 0xe044e58233030a) (w 0x1e8c3e889e70d22 0x1db41fd88a71162 0x27ec089868f0d26 0x5cc2f3872715b2)) (q (w 0x29ac67485f9129a 0x243c4da872b114a 0x1ac50a815103de 0x150a0f7ca091302) (w 0x8cc5fc42459702 0xe24340899c8583 0x3712234c47d144e 0x231c4fd8a4f1642))) (q (q (w 0x50c2f38ce9147e 0x344c2b58565107a 0x11a461786930d1a 0x2fb2252c7270582) (w 0x14bc4fd81130b46 0x1a4c34684a50a46 0x159c0b9894c894b 0x28a2348c5e70bf2)) (q (w 0x14bc4fd8113181a 0x2a9446787d10a46 0x1ab64668ab7118e 0x39e2373c1130309) (w 0xe840088d7909ee 0x1b9c4fd8e2b08c2 0x15ac2b2883d0286 0x233c3e886ad1a26)))))) (q (q (q (q (q (w 0x30bc2528a3319d2 0x11a434887270582 0x5444da81ef145e 0x2604487806b142a) (w 0x1a746b7406b9412 0x182c2de863682a3 0xb063088dd483df 0x31c2234c6eb1f3d)) (q (w 0x6aa252c1171ba2 0x7e407a83af0382 0xbd40df80468d23 0x123c22482cd05f6) (w 0x159470c86b30916 0x1d843b186e90e22 0x6fe07a81f90d22 0x38ec0bf84d913d9))) (q (q (w 0x1cf4360817e85f7 0xbec1fb448f8b7e 0x1ba437a8761195a 0x6fc0d381a91cea) (w 0x1cf425685351ca2 0x261431c8249047e 0x123a17dc5bf0c6a 0x27fc3ef848f8a62)) (q (w 0x1417d8a0c8d23 0xbee2df86350d22 0x2d82356c89d0db5 0x2096384817f0e42) (w 0x18d417d873d0b7e 0x1a543b042fb8b7e 0x2bcc1e28ade8d2b 0x270447183370d2a)))) (q (q (q (w 0x1cf400280bb124a 0x19fc4fc46958b7e 0x123e389848e907b 0x407413382890969) (w 0x38ec2b3848b1cea 0x270c33588e4911f 0x1a540bf888f113b 0x18d4123820f05f6)) (q (w 0xfdc0fc81a70772 0x18e4124823f0352 0x16fc3b0875d05f2 0x394444e41a78e7a) (w 0x1cf43b083b9034e 0x8fc12482fb0d2a 0x16fc31c8247041e 0x26b41e2866a834f))) (q (q (w 0x15a44e1892711ca 0x1bbc38a859103f2 0xbec34a81a70dd2 0x1cf411f8249048e) (w 0x69e2df8639041e 0x39d20d4c6851409 0x1acc16581a9037e 0x1bbc2c881c10ec6)) (q (w 0x1425689650dd2 0xee433541f98e7a 0x1cf40fc87110ec2 0x18d428f825b041e) (w 0x69c2df86390832 0x6fc16a81aa83f3 0xda41fb42d581ea 0x5fc65683af0cc2))))) (q (q (q (q (w 0x1ba437a848b0ec2 0x394416a85690ace 0x69c39e84ad0a6a 0x16fc31c824d0c6a) (w 0x1a56345899485f7 0xebc359c3f70722 0x10643748761195a 0x12240c784988deb)) (q (w 0x5fc38386450cae 0x63e39e84b30eba 0x1432bc7110351 0xd3c009818e8ebb) (w 0x32b41d783f70356 0x163439e84ad0ec2 0x1cf425686f50eba 0x1412684190b7e))) (q (q (w 0x281c0fa8994831f 0x14169867f0d16 0x1d840bf8cad0d66 0xbec0c785910dde) (w 0x12b420c81f9049a 0x140d386390e7a 0x1d820c7c5bf0c6a 0x270c219873d0cae)) (q (w 0x6ae00285bf0c72 0xb540fcc7270ad1 0x15a216ac6350c72 0x25743b081bf0dd2) (w 0x394416a82530382 0x12b40c781ab0a6a 0x18d40d386390e7a 0x147c462418f8b7e)))) (q (q (q (w 0x63c4728bb50c6a 0x142df86350a3e 0x39440df81f8831f 0x20944c28a0d0a6a) (w 0x18d431c873d095a 0x63e0c780050b7e 0x10cc12d839507ed 0x12b465687610a3e)) (q (w 0x3d7a0d5c73d0b7e 0x96c1fb81bf8722 0xebc0e081ab0866 0x123c0d386390b22) (w 0x12b4656818f0a3e 0x1cf42df87610c6a 0x2bf420d89aa8357 0xee44a1892504b6))) (q (q (w 0x19ac4e041c1920a 0x238c10781c104a6 0x3a644fc41c18772 0x1a2c33f8d671326) (w 0x38dc12681bf1c7e 0x2d844f986910382 0x5fc0d586f70a6a 0x69c31c873d0ec2)) (q (w 0x16fc31a851f091e 0x27843ef417f831e 0x63c247817f0e22 0x26a20bfc5bf0c6a) (w 0xd24210418f8436 0x1ec404f41a78dca 0x6fe1238f1c8357 0x706117821b11a9)))))))) (q (q (q (q (q (q (q (w 0x1ddc0fcc60902fd 0x26ac00289ac85ab 0x283402987de85f7 0x27e4341899280a7) (w 0xd3e01f80050176 0xe4605d8005108d 0x14c1a78d0f1329 0x10cc1c087610e22)) (q (w 0x16fc57e8257070a 0x95e3bb873d05aa 0xe5616a83810d29 0xb541ca83851419) (w 0xe561c289fe85ab 0x95c1c286910c7d 0x16fc3bb82d5000a 0xe041c1834e84af))) (q (q (w 0x16fc57e82d504ae 0x3a1212bc7770e7a 0x1be40e2851309fa 0x12a438985cb0eee) (w 0x95c3bb8379099e 0xa0a0e2c0bb070a 0xfc141ca2b0702 0xe1405d81c51446)) (q (w 0xe3401f41c586f2 0x7141c489ff107a 0xb541a7839485ab 0x1a044fc41c5838a) (w 0x7161bc81c485ab 0xd3e4c98f3513fd 0x15921cac6891419 0x4ec70043af88ee)))) (q (q (q (w 0x28121fbc52f13d2 0x12da1cac995072a 0xfb412989771666 0x25a434c83f70b96) (w 0x106e3bb801912da 0x344c6858c2f088d 0x14bc34c89e91c56 0xd3c1c2839504ae)) (q (w 0x7141bc841b070a 0x3544423434f84ae 0x144c23b8d5f1bce 0xb8a1cacf590c1a) (w 0x13843b18c7d07d6 0x1ddc28c845b0d56 0xfae30686d285c7 0xe543bb82e313fa))) (q (q (w 0x7141bc89f304ae 0x183426742e3869e 0x283429789e91a22 0x24fc6f38e56872b) (w 0x14bc4f484cf0c1a 0x1a541ca44338e4e 0x1ddc12b8433070a 0xde420d834f05c6)) (q (w 0x7161c081c504ae 0x3ba2171c0050d29 0x2832179c65d05e6 0x141c0838505c6) (w 0x18341d741c5838a 0x40641f588ba85c7 0xd3e4d08777192e 0x379c1cacd510895))))) (q (q (q (q (w 0x144c23b82e31abe 0x41041d7c60d0e4e 0xe0412b8985069e 0x3f0a1a7c1c5070a) (w 0x18346ba441b880e 0x173c80c8d908867 0x36041d7868b1eee 0xd3c1c082570eee)) (q (w 0x27f20e2c383038a 0x159212bca0b000a 0x198480e834f8e02 0x111c34c448f8e22) (w 0x27f400b801b096e 0x275225bc51d18ee 0x19fc42944cf8dd2 0x195e3798c848b1b))) (q (q (w 0x4440c580270a91 0x21fc55288890fa2 0x5d40b684468cd7 0x62401181848d23) (w 0xf2c1df8c6a8d2b 0x1b4e38e8c748d67 0x3bd46978597094d 0x201c3998cf10be2)) (q (w 0x9c46546f58466 0x62c2a485430096 0xf1408246f9830a 0x1ec61e381048ebb) (w 0x3b1a412c3c70845 0x179c55f488f8666 0x1b7c0a8865e913b 0xf1c1b3836304de)))) (q (q (q (w 0x1405d89f482a3 0x9a41368672918b 0x25b4391847d1197 0x26b405d82fa91ab) (w 0x246e46a897891db 0x2102497c38b1309 0x24bc47c49618d02 0x260626487b8925f)) (q (w 0x40c243bc8770c0d 0xfec20189370e4a 0x21346df826904d6 0x25e400a800f0032) (w 0x26241c888d484d7 0x3c00c86b704d6 0x19c2135c979002a 0x25e413682690e4a))) (q (q (w 0x1a0c420426b84d6 0x3c00c826b070e 0x174471e426b802a 0x23e4135892e926f) (w 0x24be0838f2484d7 0x41c4c8c5290a85 0x26f62e48c349353 0x2756135839b11f1)) (q (w 0x2db24f0ca87157d 0x197435a826d04ce 0x27f6764882893cf 0x9b413382cb13cd) (w 0x28a6259869a93cf 0x246a522c70b13cd 0x3c4f683910cfe 0x210248dc0150032)))))) (q (q (q (q (q (w 0x23e413583970d16 0x5400c800f13da 0xe5e34289ec84d7 0x23e600a8019001e) (w 0x3cac25385971a8d 0x293476685231472 0x229425c84db149e 0x1cac34e86b5114e)) (q (w 0x117c4b688530cc6 0x211c75a8dfd0e2e 0xb2c089810f0202 0x99c00a800f0032) (w 0x26244bf896304da 0x1c644f342cb81fa 0x23e44ba82cb12b2 0x3c4f6891b04d6))) (q (q (w 0x229a135c0150032 0x293c5f842cb999e 0x23e639588a7154a 0x2a942a4844f0cbd) (w 0x23e434e8267114e 0x25d446f89690b46 0x6400789ed04d6 0x1cac48d8989002a)) (q (w 0x5400c800f13da 0x9ae2d188f884cf 0x644f6868504cd 0x2142133c015001e) (w 0x246e4b480051c06 0x23524b1c37f04cd 0x23560bc8963007e 0x29124b1c38904cd)))) (q (q (q (w 0x1a1c4bc897511aa 0x644b188410d02 0x99c4ea8015001e 0x23562e6854e84cf) (w 0x10da207c71d081d 0x1c74168826d04d2 0x25dc0e7863e92c7 0x258c33c885292d3)) (q (w 0x258e00a800f0032 0x258e4b18a4512e9 0x246c13389711dc6 0x644b187090ee6) (w 0x99c4b88015001e 0x246e4f38ed484cf 0x18e24b1c5bd0c71 0x8bc215496d8efa))) (q (q (w 0x8bc7574971866e 0x19fc629897892ef 0x99c4f6826d04d2 0x25fe00a8019001e) (w 0x25e43748fd51195 0x9b4134867f1236 0x3c13389ed05a2 0x27b41c880150032)) (q (w 0x5400c800f04ce 0x5cc208837684cf 0x25fc42842698e4e 0x64007801504ce) (w 0x5628f8af0801f 0x214a133c71f0ac9 0x174c00a426d8cee 0x86c4438fa51282))))) (q (q (q (q (w 0x12c425a822f044a 0xb46007820f0956 0x124a33bc1611671 0x111c22488518a3e) (w 0x16344f648cb801e 0x221a48dc71f0e46 0x19dc4a0821f1196 0x112425a82d11222)) (q (w 0xb4600784ab0962 0x15943918e4110a5 0x112c224826713da 0xb46168884f001e) (w 0x250410f8851110d 0x112422382d10c1e 0x11242b542d1801e 0x29cc48d800f0896))) (q (q (w 0x285c11982211222 0x12ac25884b505a2 0x2502168c559001e 0x112c224840319b2) (w 0xb443938677801e 0x12542f382b885a3 0x2e4c4c148518aca 0x244635087489197)) (q (w 0x2c9c35b86b904d9 0xe241ba88410666 0x250420182d1089a 0x99c2f3871f0ad6) (w 0x336400784490896 0x1c7c007844b0892 0x9b633f8fba84cf 0x112457083331082)))) (q (q (q (w 0x27b41688677001e 0x1e4a133c72704ce 0x1d22168c1030222 0xc64364467799f2) (w 0x11344a0c6730cde 0x246c00784b10892 0x27322c6c58d1237 0x163445d82670732)) (q (w 0x3c25584b50962 0x99e48d885312c2 0x232a2c6c71b0a99 0x1c644c148cb8d0a) (w 0x2142465c6851196 0x1f4455b818900de 0x15ac45888af0286 0x246e3858b9290a3))) (q (q (w 0x15324b0c68b13d9 0x210a4bfc70d0b9a 0x95c4eac91b0d0e 0x12c41338447089a) (w 0x279e00784b50956 0x12ac226874513a9 0x4ea4eac00f088e 0x275442785d90716)) (q (w 0x279c3868d790a9a 0x3c1ab844b088e 0x1c5c2a6496192c2 0x279e0a387a893ab) (w 0x210c2a6870d072d 0x3c225844713aa 0x1c5c83c89ec872f 0x24c29049d58e1a))))))) (q (q (q (q (q (q (w 0x112422384930932 0x210400784ab0962 0x3ebc09d4a4592c2 0x111c2a98a450b9a) (w 0x21041ab844b0892 0x3c4ea839712c2 0x3c224826c872f 0x2e92136c9611082)) (q (w 0x44c1e38971045e 0xe644358887109a 0x126403780950126 0x95c427826d1176) (w 0x25844208397108e 0x12d41338449088e 0x25600784ab0962 0x95e04a839310f1))) (q (q (w 0x9b6429871d1281 0x95c4f683911195 0x99c5058447089a 0x3c25584b1096a) (w 0x22ea04ac09510f2 0x2104345868104da 0x112425a844d012a 0x25600784ab0962)) (q (w 0x38e433182f11865 0x99e10f8ae284af 0x2e4a136c21b15c5 0xe4e24983919da2) (w 0x134c1458037092d 0xe5e5c9865b05ea 0x201c67c83d50e95 0x1bec26a895287ab)))) (q (q (q (w 0x4bc2a944b58dda 0x135603f8180825f 0x8943a78a8f1915 0x11e46a9474f879a) (w 0x213611a8b5a908f 0x214e5898a4f1f09 0x18a2252c3d30949 0x8942c548878b4e)) (q (w 0x391c022828e8b17 0x39dc36048cb8a9e 0x232c020828f08be 0x370c22f828e9197) (w 0x1143c749538a9a 0x254c22f8e768f1f 0x254e3c7828f0e1a 0x20924b0c6131ce9))) (q (q (w 0x39ac2b349d58666 0x19bc2818564948b 0x140c2b34a578e46 0x17140084a6789fe) (w 0x16f40084a738bae 0x1b223c7c78f0b92 0x1c6c6ac4a7f863e 0xb9c1708ade950f)) (q (w 0x2a26322892285cf 0x3d607680f503b5 0x2a3608583d306cd 0x792543c533150d) (w 0x10aa1fcc1dd07f2 0x39d2548c3cd0452 0x1c2c7264a998c12 0x1e8c5278150954f))))) (q (q (q (q (w 0x192a554c8b1114e 0x11840974aab8c26 0x2af62e28550825f 0x3d6a46ac12d11a9) (w 0x2c45bc848d061a 0x123638d8872861b 0x1c6e36f86e50ea1 0x1d464448ec510fd)) (q (w 0x33ec03984c712d5 0x16ec0c581bd0a92 0x1f3c3e18b2b030a 0xb6c1b3410d821a) (w 0x1c2421645bb85ba 0x21ce3408a2c885b 0x384a565c0fd1e91 0x2b3c3144ad1843e))) (q (q (w 0x2bf639589b895e7 0x262a581c5f11979 0x26c43438b078712 0x11f401f89ac962b) (w 0x342c23b80109643 0x21e45d082ce9673 0x39143918ebd156a 0x10fc38886451cfa)) (q (w 0xe52167c9d920ee 0x295c27c806701ee 0x1914613894114ce 0xe5623e871f1b5e) (w 0x250425484f9108d 0xe5458a48478cde 0x2c9a1cac9b912b2 0x2c1a52bca970db2)))) (q (q (q (w 0xe5455ac9b30d02 0x1c7c3978773135e 0xbec16789b915f2 0x26c46fe89b2872b) (w 0x21b257cc6870d02 0x2c562bf84f709a2 0x377a5a2c4651c2d 0x6425a5c4ad0ba2)) (q (w 0x1aec8124b5b8252 0x2dde198826696db 0x36620fdc70d03f5 0xe525c5c8950d6e) (w 0x15aa1cac9bb0a7a 0x38ac56c86131672 0x1a044c54b8d8a5e 0x5cc5c64ba19366))) (q (q (w 0x2e8403889ad171b 0x26ac39088fd12b2 0x34025d0c9bb072a 0x2c844d689af1716) (w 0x26ac4dd803f1cbe 0x2e8449d861f072a 0xe2c4d2898b0666 0x4ea1cac389070a)) (q (w 0x94431f461f8016 0x2e2e2d8874e9643 0x14bc56982e310d9 0x25025d0c71f0e1a) (w 0x11f438f8645075e 0x18b46a888789747 0x15ec2b2817502da 0x211c37687010e5e)))))) (q (q (q (q (q (w 0x2ed423e8ba11746 0x2d325d0c71f12b2 0xa9461d4ba38806 0x14946ad4ba587b6) (w 0x1c345df4ba78b46 0x2fc61c289b8979f 0x2efa5fcc19f10d9 0x31142ae46ed8dda)) (q (w 0x6740ed4bbf957e 0x2ff61aa80fa97f7 0x3c42b485890e0d 0x2c542494bff81da) (w 0x39c421f8cdb08fa 0x15ba600c9d908be 0x153a604c1730e4e 0xb3c4764c0d8922))) (q (q (w 0x23b63938d8e859f 0x26bc2c9850915e5 0x8cc1c089a49837 0x41dc4d78c1b11fa) (w 0xbc02a811a9837 0x150408dc55d1486 0x21f45528a4d0a86 0x14942f8862110fe)) (q (w 0x30a447689ac9853 0x26bc58a85930a12 0x160460d81790362 0xb3c2ef84d10bba) (w 0x8a456f45819356 0x170419b891f13ca 0x2374268851310da 0xb3c4dd85810a3e)))) (q (q (q (w 0x23f456e8be68bbf 0x1704345838f123e 0x26b42ef851310da 0x26ac16789bb09a2) (w 0x2ed4436438f8b02 0x160421f838f0a26 0x144c436438f89a2 0xe3c26885bd0b03)) (q (w 0x17c456786208bbf 0x177c4d785930a12 0xe3e1c78c01135a 0x2f6a2c0c4d10b01) (w 0x17044d589e51f0e 0xe2c2c985810b7a 0xe545f889a50e66 0x23022c0c38f1372))) (q (q (w 0x50c112874d1b8e 0x26ac48f89e51f0e 0x164c2de85c11cea 0xe54399838b11fa) (w 0x133c39745df8e3e 0x1c7c2ef886d09ea 0x134458a8581135a 0xe3c5f889a51372)) (q (w 0x1892267c9af0c62 0x16062fc8403152a 0x39d42c081731275 0x2c542c985090e3e) (w 0x133c11989b9072a 0x16061c78bf1134a 0x26ac5b485c513c9 0x177e2f885931486))))) (q (q (q (q (w 0x18c1bb86f10e5d 0x50c103820d019e 0x1c8452083fb0bbe 0x24ec5278a4d14d6) (w 0x1894445887f10fa 0x8cc2c089ad0be2 0x133c58a85930a12 0x16142598bf1134a)) (q (w 0xe3c4dc83950e66 0x33c1c588fc819f 0x24fa067c38f1372 0x2a742ee45818e3e) (w 0x1d14268861b019e 0xe3c4dc8395099e 0x33e1c789b90e42 0x2c622efc23b0411))) (q (q (w 0x28e457b46258e66 0x186c5f887808c63 0x26e41ca8745099e 0x246a067c0cf071e) (w 0xe3e6f2845f0e02 0x133e2fc84030ee1 0x1d141ca82cf1371 0xbe0178b98859f)) (q (w 0x38ac22f8b390925 0x17e410e86269117 0x191418c867291db 0x1b14364872308fa) (w 0x24fe0458d948d8b 0x31a254ac0a118ad 0x12a430c4acf94ce 0x2b762438dee8c33)))) (q (q (q (w 0x117c29981250aa9 0x2e843c045558e2e 0x1d143a1872917e2 0x86258acab5072a) (w 0x3b42244219826a 0x2f6e2c08e1d04ca 0x38ca600c5c910d9 0xf2c2044c1b8bf2)) (q (w 0x2afc184873b15ee 0x1ffc41187330ede 0x187e009861e8797 0x10e2a680430b21) (w 0x82c10380b917f1 0x2fe6386854c8e77 0x14bc6e28bdb04c5 0x30062de8c0097b7))) (q (q (w 0x45c5c0cb811775 0x21fc55288890f46 0x30a618e86c89777 0x30ce23086911a01) (w 0x93400681291695 0x3c7c26487fe8253 0x1db43a5874d0c02 0x29ac4608c2d157e)) (q (w 0x2d2e399880b0f46 0x1ac215fc5f1057d 0x1352175c3ab05d6 0x10347a146b18a36) (w 0x138261ac23b10b6 0x42c4934c379ec6 0x182c7b74c3d920e 0x17344bd4c458066))))))))) (q (q (q (q (q (q (q (q (w 0x130c4b5497b84a2 0x274a624c5450a86 0x3d42629c9ef0176 0x2d7a62cc7250902) (w 0x1a2c51b4b5f8a72 0x31861bd837f1346 0xc2c1b88c290ce1 0xdd43cc4c6d8e4a)) (q (w 0xb0c18e83768f33 0x31b2161c725054a 0x248c1bb84ff0756 0x1c641a686450e4a) (w 0x3dc29b85330dfa 0x197426b86b498db 0xf841b48c718cc2 0xb3438c86450616))) (q (q (w 0xc2e29b85330dfa 0xc2c1b88c6d0ce1 0x10da185c6450e4a 0xda616987250c8a) (w 0xda43cc836b18e1 0xc2c38383b30e7e 0xd343228725059a 0x2e2c4d0430b8e32)) (q (w 0x27fc49889cf1226 0x229c2d58cce86d3 0xda43958f331712 0x1df44a0848b0c6a) (w 0x28a400d85830b12 0x49c0798c610e0e 0xde41bf811f0246 0x135c34e82f906da)))) (q (q (q (w 0xa1c75986610cba 0x1c9414f82a505ae 0x6438c834d0c8a 0x30a41bb411f8616) (w 0x248c27f834d01da 0x1c94322811f0ce2 0x197417c836c824f 0x6a143c719050e)) (q (w 0x278217ccb9d0e7a 0xda65c4872b17ca 0x273c50c8b411419 0x283a1b4c36913fe) (w 0xda451b8a011bda 0x2b6c5c9848b0c6a 0x1a6c6ae84ad0b12 0x3dc38382f90efa))) (q (q (w 0xdfc0a1816d02d2 0xa1c16b82c306f2 0x13fc35b812706f6 0x47c491867108de) (w 0x1c9400980190616 0x3de38c834d0c8a 0x250208fc64518b1 0x1c9408f84490962)) (q (w 0x191426c80f70c8a 0x12bc22340f7801e 0xa2404a411f8cc2 0x3d4208fc719023e) (w 0x1caa093c725090e 0x12cc36442878596 0x17543b242cb8d36 0xc2e392865885f3))))) (q (q (q (q (w 0x2521b4c603164d 0x241a099c1230266 0x26521b5c905000a 0x28321b6c993000a) (w 0x1a6a1d9c9ff000a 0x2a421f0c3e905a6 0x136c5c944878662 0x12fc57b44d98cb6)) (q (w 0x10ac21287530602 0x185a27fccdd19be 0x2afa2c1c4a9095a 0x151232cca410612) (w 0x172445d469b92de 0x67410447198b7a 0x14e38480528ea7 0x8623ccc60f1e09))) (q (q (w 0x1c445ce4219826e 0x25be1238f409247 0x1c3a3abc7730ead 0x91c00a470f8ee6) (w 0x27863938d06802b 0xe217cc71305f1 0x145c25b40398e1a 0x13ee11d84fa896f)) (q (w 0x3c62207c645081d 0x4045ec4a29843a 0x2e2625e8d9e95b7 0x211a430c70b10c1) (w 0x33a41e548478e3a 0x13fe66384fe8797 0x37c06b83110189 0x252c33d8948818b)))) (q (q (q (w 0x2e7634589a28623 0x37b25ecc67f1459 0x22c43e881871692 0x229c55285430986) (w 0x2f9659a85250e56 0x290c00184ed1731 0x22945268ded17ca 0x44c4dd44ed8e56)) (q (w 0x3cbc5df4be5922a 0x7c20880950336 0x51c0a58c4919ce 0x166c2768143029a) (w 0x29ac12985430986 0x22947998aa5149a 0x1cac5d98b35114e 0x1c9462c90770226))) (q (q (w 0x41b4324864501ee 0x364483e87f9173a 0x149400283830702 0x2aa678d8aa8977f) (w 0x41da614c72b0226 0x2e746148c6181ee 0x5f46c887f9000a 0x1fe46308d9098db)) (q (w 0x2aa6554872a98c3 0x3de4429869d1cd1 0xf1c527844f0a7e 0xfe417881e48a7f) (w 0x38e41fc42f19ec2 0x5640c843f984be 0x197c2318ef10922 0x15042c982f107f2)))))) (q (q (q (q (q (w 0x93455480fd0a7e 0x31841ab88d71e66 0x2e740be8c6d20da 0x2a9400785251b22) (w 0x145df872b114e 0xbc61c381598e52 0x144ee80f717b1 0x12461a28fea87f3)) (q (w 0x50c0a6814711ee 0x254474a846f0ac2 0xfe44dd8be51a6a 0x27bc4ee8bd90c92) (w 0x229c292891513a2 0x229452688b10fa2 0x24f21fcc0050e56 0x51c0a588f70922))) (q (q (w 0x23fc2768143029a 0x2aa4261859b1396 0x2a942928b350a86 0x1924321872b114e) (w 0x50c16181f48923 0x11bc435856106a6 0x31443228e9518b2 0x149424880fd0226)) (q (w 0xfe439588a5149a 0x145df815905e2 0x2284614885883eb 0x56417883f903ea) (w 0x53427641f5977e 0x2cd42618651034e 0x2c34661836706c6 0x2c7c1e38113179a)))) (q (q (q (w 0x1e8c32181f500c2 0x1cac4538a4f1162 0x56417883f9000a 0x56472981a7977e) (w 0x37b42378e9483eb 0x10fa161c1f502b2 0x56416183f986f6 0x3dc1fc42c3834e)) (q (w 0x12460fa8159034e 0x1bc41a98e7d0129 0x124449d8c591fd6 0x50c0a583f90c8a) (w 0x7d40d381590586 0x216407b88fc82b3 0x5640fa81a705e2 0x150c663802e82b3))) (q (q (w 0x311431b402f8a82 0x7d667485e4834f 0x68a161c71b0949 0x182c65941a386a6) (w 0x2c6401742f18b82 0xd2c7a984a6805f 0x35bc0a681471e22 0x129c3468693058a)) (q (w 0x1a244d142c59e22 0x4404a434b944a 0x12460cf819b07f3 0x1d32252c0f71315) (w 0x27da276c7350ae6 0x350a2b0ca05000a 0x124a328cc79164a 0x11b423c86c31ace))))) (q (q (q (q (w 0x174c1f981e48d13 0x27040ac89c28d27 0xf4c53c471b939e 0x21ae231866090a7) (w 0x782358c0a50d61 0x104c54283db0146 0x22860928e488827 0x27e246bc51d1ee5)) (q (w 0x12da47bc0050176 0x9442e9863f1562 0x1a643258844896f 0x29e647b8a0713f2) (w 0x29e4554c6091bb5 0x174c12888f7140e 0x281c2e98aa894f3 0x235a554c251000a))) (q (q (w 0x226c42248d78a2e 0x18347b987731456 0x2aa446b86370c7e 0x1450382510ba6) (w 0x145c306863691af 0x12dc3b98a2b14f2 0x12de46b82510ba6 0x2ec515877312f5)) (q (w 0x235c4fc84b7140e 0x87c07e841e896f 0x252c70689c90772 0x182c2c385b70ec2) (w 0x18e47b985e70e7a 0x12dc47585d31666 0x1dcc4ab89b300a6 0x144fc88f71456)))) (q (q (q (w 0x73c3874053940e 0x1dcc3b480530eae 0x144fc88f71456 0x1bcc54e4053940e) (w 0x14c31f81cf06ba 0x23dc51585d30ee6 0x1d5c503800513f2 0x1447b89f91456)) (q (w 0x1da44b44053940e 0x2f6c131860d1ee6 0x7e42e989790d32 0x3bba28bc0530ee6) (w 0x18d419b85e7153e 0x16de201877309a6 0x252a1f5c3eb1ee5 0x8fc2f38113083e))) (q (q (w 0x18fc31a890d041e 0xee43b985d307b2 0xfcc4d983ed1392 0xfaa1ecc51713f2) (w 0x7e42e983d90a32 0x24321ecc0530ee6 0x9344e4894b0b6e 0xfac2418253047e)) (q (w 0xf641ae87630e62 0x23ac2e9877303f2 0x21121aec053096e 0x28ac2e987630d56) (w 0x2a7c77543d986ba 0xfb44e4821f0806 0x183c4a583d90772 0x174c39886ff0bce))))))) (q (q (q (q (q (q (w 0xf6602984b711d6 0xd7451587f11089 0x174c0fc83eb07b2 0x87c63d41f980a6) (w 0xcdc1ae8a2b07b3 0x23ac0fc87771392 0x144c7b943eb896e 0x252c11f8b9b0c6e)) (q (w 0x120e02985d307d6 0x120c30686091ee5 0xf644a5448380a6 0xd7451580530c1e) (w 0x7e43bb89c9066e 0x24da029c4b711d6 0x14c1f5894b047e 0x139c55f40538906))) (q (q (w 0x33fc33041f989d2 0xd7638b828508d6 0xda21ecc3c715bd 0x2ec4c943698806) (w 0x182c4b143eb9346 0x99454c85e28907 0xe244d144b78e3e 0x145e348856a89d3)) (q (w 0x3dc2045c08b16b5 0x1c3401c85510a62 0x16de1bf83948073 0x21ca2f1c68709d1) (w 0x2c4c1b3826f1bfa 0x228c1128c8b1056 0x376473b46919266 0x117c34885cd12fe)))) (q (q (q (w 0xe2c48a84e90556 0x1222348ca3506ae 0x12742498037154e 0x122600584a90a32) (w 0x246c34cc64510e5 0x178c51284e90912 0x289434c84e88913 0xaac2448df10bc6)) (q (w 0x2894385835709d2 0x66c42744898bc6 0x2e4051820509aa 0x17043158f6f09f6) (w 0x91c810851f034e 0x3bbc4bb895111e2 0x151442f88330fa2 0x1224227846308b6))) (q (q (w 0xccc3908b611312 0x283c29284e9146a 0x1a44500838b122a 0x3ec20d3c5e3144a) (w 0x2dfc2158147029a 0x69c49988a3044a 0xccc3488a010a4a 0x27bc2f18a25146a)) (q (w 0x283c1c5891509d2 0x145c24941a78b6e 0x25047b887011aa2 0x262423e8bb5075e) (w 0x1a0427444898e42 0x69e0d38489145a 0xe2244c5cd1bb1 0x42c50089330b9a))))) (q (q (q (q (w 0x24541bf89bb17ca 0x21cc0d380fd0716 0x17042c8403989d2 0x16f436041a7833e) (w 0x15fc2ee44e98a62 0xafa28bc1e1040a 0x16de3e387d11112 0x17c443488891eb9)) (q (w 0xdfc70389ba8bbb 0x9c51b8c490f52 0x33c436f85450e56 0x229460e8867119a) (w 0xafc272850d10ae 0x17c429289ef0c4e 0x268a286c5dd0f46 0xdfc1c489bb1c0e))) (q (q (w 0x15143958b49146e 0x3074277876b0dbe 0x2a945268a6b165e 0x143443f887d1102) (w 0x17c429285dd0f46 0xe40ac8a3689df 0xafc01387f28a1b 0x293455b818b183a)) (q (w 0x2294457814d0fa2 0x1cac4be8a5f1162 0x356c2d08d27166a 0x37aa2eec5250be2) (w 0x286c51b85f11466 0x286c51985dd0a1a 0x2e722eeca370a1a 0x177411989d10702)))) (q (q (q (w 0x177651b850d1436 0x143450d8291146d 0xafc20e88b28bc7 0x16846e081f50802) (w 0x150c7ab86b70b2a 0x11bc02a80e30cde 0x2adc60e8a4307e2 0x1e8c5528a4d14d6)) (q (w 0x22c445388a5115e 0x191407b872b1376 0x1c942f189a30696 0x14944f78a330cce) (w 0x143450d8a370be2 0x1a0c1c389a28697 0x28b42ee8915146e 0xe0c4e8434b8696))) (q (q (w 0xd2e2ee89150696 0x334670814712d5 0x2a9445585450dce 0xfc6292882b105a) (w 0x218c6708d1d1839 0x16dc670441d8f92 0x3d5c62483bb15ee 0x10745898aa50842)) (q (w 0x16840a683f1064a 0x356c693897d14be 0x2f942f885250466 0x286c4f78a331376) (w 0x27441bf89150a1a 0x268c33e838b070a 0x347c42f43258696 0x13bc0c543f19e22)))))) (q (q (q (q (q (w 0x25f40a68a5f0b6e 0x10762868a1b0be2 0x17947888d1f10d1 0x25f42d0841d094e) (w 0x28cc1198d5b1a4e 0x286c2f8852513de 0xe2c48a441d8a1a 0xd2a20ec34b083a)) (q (w 0xdfc5f244218716 0xd2c4d1841d0842 0xc961a58a35064a 0xd2a20ec11315c9) (w 0x3022192c3250712 0x196a1a5c5350c26 0x126a210c45b1f56 0x15c06644ef88f6))) (q (q (w 0x4447df8f1100e6 0x150c1f88ffe80af 0x3bfc182830700ae 0x129c3ff8af70656) (w 0x17a42f785250466 0xcae2f88d3880af 0xfc61198aa510fe 0x12ec660862510fd)) (q (w 0x149411983f10a82 0x26ac4d682fb064a 0x3341688f3087e3 0x26d441987d119ba) (w 0x14942a18233134e 0xbec4d5832519be 0x2224195450d935a 0xbec19282330a1a)))) (q (q (q (w 0x34e2195c9ab135a 0x1f4455b80cd1fea 0x44419588c1117e 0x269c4da85430206) (w 0xbec19285250466 0x40e1f889ab135a 0x156c2538fbf0309 0x337c02b85ef0bd2)) (q (w 0x22fc66e80cd1a72 0x2cac41987d110fe 0xfc4081885f154a 0x26d44d582fb064a) (w 0x15e4d68233134e 0x40e0c283e70315 0x17a42538c83110d 0x196217dcf0f0bde))) (q (q (w 0x1444753432b8be2 0x41da1f3c9ad11ba 0x22bc55b83e70682 0x2a421f3c8fd17e2) (w 0x3c7c7e143f1866e 0x29ac5278bcb07aa 0x129c07588291056 0x16cc1e687330ffe)) (q (w 0x245c4d843d58b3e 0x322c4158a4f17aa 0x8941c4898b1196 0x1ccc1c588fd079a) (w 0x2be2286c2cf1376 0x262c48f85cd1196 0x4ea2adc9b90712 0xe3c280804114ca))))) (q (q (q (q (w 0x26c422f865f1cce 0x18cc3a7869d0d3e 0x33c60085c90c56 0x156c0d8850d0b26) (w 0xccc4d6826d1276 0xb3c4dd8a9d162a 0x2fc44d2872111fa 0x26e41c4898b0716)) (q (w 0x14362408d4c8a03 0x15e29e85a300ad 0x1402233c4670a9d 0x27945db45018e52) (w 0x26941ca891f1f0e 0x39822adc72917e2 0x157477486b50bce 0x309c207846f0592))) (q (q (w 0x24422d9c6450e16 0xefc35986bb204a 0x108c7e1876d1482 0x20b445e88c91e2e) (w 0x199436943bf8e66 0x24dc105873b14c2 0x11bc4a045b7847e 0x179c30885dd8aba)) (q (w 0xdd41b885e38b6e 0x26cc32285b318b2 0x8fc1df8b7d0d02 0x1ccc5c1855b1276) (w 0xaac34383331362 0x26943a289a7136a 0x1c841ca872917e2 0x23f428089ab0a4a)))) (q (q (q (w 0x30da1dfcb070716 0x1a74316862b08b6 0xdd43a485b714c2 0x1aec3698671204a) (w 0x1c844d389b50d6e 0x26c43228c590e16 0x1ccc5e5898b0d0e 0xe543948bf1134a)) (q (w 0x180481286768b6f 0x2f2c2db8c2d157e 0x269c4da88bd1192 0xffc20087331c2a) (w 0x14044d585250ab6 0x2fc44d284031276 0x2ad41fd83950e52 0xe244c586871362))) (q (q (w 0x178a2dbc38b077e 0x16dc5be85b306ea 0x26ac292855b047e 0xfec3a2850118b2) (w 0x19141c583950e42 0x26c455a84031276 0x26941c4898b0d0e 0xefe1df872917e2)) (q (w 0xefc4d68ba11569 0x1406269865e877f 0x3bb22adc7810e5d 0x156a2d9c47f0122) (w 0x1c2c3948bf1077e 0xe244c586871362 0x156e1ca87450e3e 0x13d428d81fb10d9)))))))) (q (q (q (q (q (q (w 0x127424c88dd019e 0x15c4d5806f00f2 0x156c3948bf1134a 0x7ee1df89af072a) (w 0x16de5fc89531d6d 0x1c0473b803716f5 0x1f3c4188b9e8bc7 0x3f410c818b123e)) (q (w 0x127402f85e30aa6 0x26c42db80cf1cce 0xaac11986870666 0x269402b89ab0e1a) (w 0xe542ad872917e2 0x33e0fd83bf135e 0x1a1c0678af51355 0x2fc44d2839500ae))) (q (q (w 0x156c1df89af0e52 0x2adc15f4057960e 0x3852067c8291062 0x14942a041fb8f02) (w 0x15c5b842198b46 0xf2c1738b6e80af 0x188c69786f50b2e 0x2adc679832b19e2)) (q (w 0x22bc4198a4f14d6 0x8cc45888a7114a 0x17c43998c3f0e56 0xf2c3668b6e857f) (w 0x169c2cb85f11d82 0xefe02b8afc872b 0x189c67888bd0729 0x22bc5978a6b156e)))) (q (q (q (w 0x1ccc4d383bf114a 0xe5601f89bb0be2 0x65c0f880511d3d 0x129c5f987db102e) (w 0x225c3b38cf111da 0x1f945268a6b156e 0x17c445888a5115e 0xe54202872b0296)) (q (w 0x15c4dc87330cce 0x169c2cb89b5134e 0x5e401f89bb0b56 0x13ac0288c86832f) (w 0xe540a581f70ece 0x1f945be8ab70c4e 0x1dbc46788c9119a 0x199c2cb85a7032e))) (q (q (w 0xfc4dd85f10e66 0x26e451d89b502f2 0x368a028c5f100ae 0x2e9421e41978e2e) (w 0x15c4ac83e70ef6 0x1adc208861b0ab2 0x26ec4528a6b1d82 0x247c49d83bf007e)) (q (w 0x8c4113821d11ba 0xafc4d28051041e 0xfc4dd89a7136a 0x14602b89b902f2) (w 0x12a4569878f1ced 0x19146fe845f1726 0x262c34389b10e2e 0xf84424887883e3))))) (q (q (q (q (w 0x1cb474a84e918b2 0x1c9438b86451d32 0x5644d581f113b2 0x26e401f8051135e) (w 0x2c8a028c17900ae 0xb3c4dd41f188fa 0x15c4dc84031b7e 0x26ec44e899e83ef)) (q (w 0x24ec0b982cf08fa 0x1cac4528a6b03ee 0x269414f81f10d6e 0x26b402b89b90702) (w 0x5145f9405180a2 0x7de83b89b883e3 0x7da028c05700a2 0x1e920fbc2ab00ae))) (q (q (w 0x1445f442bf8802 0x26e421f81f71316 0x13fc314405180ae 0x347202bc5ab079a) (w 0x12fc3a441f78d2a 0x7da167c5a70c42 0x8743b3814b112e 0x52c2b141f78be6)) (q (w 0xefe1168056872b 0x1c8c23e834f19d9 0xf363408a06869f 0x34bc31382dd0d2d) (w 0x133c1818b3b1976 0x20cc5358ab71dd6 0x2b8445888a5115e 0x131216ec4030442)))) (q (q (q (w 0x5747f943e78986 0xc34421415d83ce 0x2b9c0ce819b05ae 0x28c0ae823b12ea) (w 0x12fe4ba8f9c887f 0x210c29883ad01f5 0x2dc058898305ae 0xeb64ba82030172)) (q (w 0x2154262c16f1085 0x13ae3958a22899f 0xeb227fc23315bd 0x28c05081d3099e) (w 0x72605281c90476 0x74e30586111305 0xeb60b8816b1085 0x156e30a86131305))) (q (q (w 0x28c4ba8f9d0391 0x34e06985068393 0x121418a831d00da 0x67c0b880170416) (w 0x8ec19e81df1086 0x156c05b81c90142 0xeb41024171814a 0x8ec2ad81710396)) (q (w 0x5c605b80a1014a 0xeb60e584cf0409 0x34a242c0a1099d 0x13d406e40d380be) (w 0xc7418780d300da 0x5c242820b062a 0xcf40ef8843033e 0x284052823b075a)))))) (q (q (q (q (w 0xc32069c0b70392 0x28411d830f099e 0xc562e28a54861b 0x176068805d1875) (w 0x2dc02e830d01b9 0x13dc28181d302e2 0x8ec0e483151306 0x210a02ec0d3014a)) (q (w 0x176050805d10aa 0x12fc068c4cf0405 0x25d402e82d7033a 0x260c05c80a10146) (w 0x29411d81c9062a 0x70c11d80d080bb 0x17409288430162 0x28c4ba8f9d0142))) (q (q (w 0x3461bc8f8880bb 0x2a94453838509d5 0x1451285a30a86 0x27dc0e98a110a4a) (w 0x2942ad8a0500ba 0x1744fb817901a2 0x2cbc1bf84ea81a3 0x3bec69c80511102)) (q (w 0x179c06889c70466 0x156c5028005144a 0x27dc05281d31422 0x256c511405d80ba) (w 0x1f442140d18716 0x8ec101843f0336 0x574052855b03a6 0x34e050805d1216)))) (q (q (q (w 0x210c2c3811d17f9 0x2c40fe898305ae 0x28c4ba80b9016e 0x174485815d014a) (w 0x12fc069405d8142 0x310a02ec0a300ba 0x1d045a3835503b2 0x2c44c182d71086)) (q (w 0x28c4ba80b9016e 0x34e02e80a1014a 0x824105819b0989 0x174050823b01a6) (w 0x1764ba80a31f3a 0x171c5088efb1449 0xeac1d881e1034e 0x25d454282d7138e))) (q (w 0x80405b805d0476 0x3bec20889c681a7 0x171c8018a251422 0x48c028811d1216) (w 0x2bda0aec12513ee 0x29043b684f11f86 0x2e3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(3,548888),(4,1805979735667294212),(7,163),(8,119860593524869),(10,1013430876867125393),(11,119860593524871),(13,119860593524883),(14,1139537711398125655),(20,10773348923201055662093),(22,51177306242105847302383458256748167174),(23,4650222659586080175621638772194707298239266894),(25,1013430876330262687),(28,138555177050236),(31,1139537711398584407),(33,340322912878049595222002457726033773895814),(39,86441664369572614550798343),(40,1474612),(41,1139537164662710374),(43,517287690242321588260864942443869596024861),(46,8412431456273702166628),(48,125357211459648),(49,113260906021007),(53,876630),(56,9335092931777203462169),(66,5903665252851260727429),(67,14905446628856040898589),(69,720662262310944901),(74,9798992004),(75,62871448287302216013889668),(76,9335052420825128099997),(77,1842030526073356337),(78,75566055071188231870718099),(84,139104932864215),(86,130302598054029),(89,626473226191728006767756697757),(93,139102516093015),(98,515045321926098099812703469702),(102,10330568516987066195975),(103,1445708812538994720),(104,15302074468),(105,170629861780959499948788493677845468428222365258129433),(113,3136185199805092503558),(117,14906410421716555104288),(122,6936696433976968110220),(123,15504023733),(124,117661972979867),(127,515036255277603405470345863208),(129,1012719580152844817852717539348),(130,436884902009806879),(132,29319919473846178935914504),(134,8701401335782853755795872046882841),(138,210469454010749894714980565017),(141,56826403581735156358557386622852333589),(143,69219342060625074274320518),(147,127008761372807),(148,8301958157964865118341),(151,1098995421160874117),(152,1010265461440143036156815343645),(153,99516339626118),(158,954862087519273109),(159,119687567112829833253822501),(160,1116968032187777040),(162,983009019136208714960300400665),(167,1040429382202810518),(168,940927525594490895379565289492),(171,9335011857088776478873),(172,123703179010133),(174,37887480834672513331001302188301639780),(177,136354475483232),(184,63473172402019598830568598410757619756),(187,14906410421716555046944),(189,188022595969046),(190,105564391546944),(191,1153060607929073883),(192,62870046294216368882516103),(199,544971293066518553),(202,138001461330070),(203,1062976521022120100),(209,986374640124461203),(210,999901932284960910),(211,75566165760667020611018909),(212,125358687854678),(213,262466260059102798556430442500),(214,626464157218677831915835392145),(215,1004404982089474194),(217,262463237744553761983627837444),(218,136349710483520),(223,9445746397716004724881),(224,711647910324084761),(226,16980385985),(230,1076480171736342663),(233,8412728730136951906404),(234,66800826099900788803485832),(241,1121523314164293729),(244,37783433354935644281102361),(245,436899745752399889),(246,3252503),(247,8302021238599640678559),(248,381133865048022566926482073413704879431705),(250,7748727250412886095486583065657420),(251,56830176156968597781785874137180528665),(252,210015110176847),(253,9298280536465792041152),(255,1387141674538803220),(268,12544348973408069525572),(277,2515281262251981731506388558430236),(288,716156463458975889),(290,102770058275970783923052564),(299,4949474988141426546028659145416852),(300,1107989973079081107),(302,218259904036963),(303,16913375373),(304,125359158239381),(305,1121517267924459668),(306,1121518367436087446),(307,4612077867332318519313),(308,968380034703474847),(309,4612231013362437890068),(310,4612077867332318519321),(313,28412155116929533650272276),(314,92368640942129),(317,51177428023221085793878941840464576518),(318,10773348923201055662084),(319,250083535267882063511752671273),(321,1117019164378071141),(323,68727597793372),(325,810742502202318980),(326,250093206785087918140614320157),(327,1026919682362613892),(328,1040424430776098903),(330,1139534415614607388),(332,59848285192545700758487175),(340,1035923583082487942),(342,125358554021972),(345,1022421580360491158),(348,1585381974309847072),(351,14352044306644888666156),(352,8302025738897511932049),(353,4612172453921891459101),(354,37729248325347791434723999827214144285145443786756),(355,307041168638461097597651427356),(357,1135045110847193262),(359,114860939934234693262360653),(360,14942245541958624911366),(362,126458064961577),(363,102266259734690),(366,933443363538366714278230630431),(369,1108009217821393103),(371,544995482657988640),(373,105016045478050),(376,9445746396065931976861),(377,73753182891143742128193677),(379,115464148366350408420278302),(380,9335178530960543686844),(381,1010265462141159845005101645856),(385,210013029539887),(389,1040435979473903751),(392,1035953269224972318),(394,66196547783641049131622548),(395,626466576951970530033482834068),(397,68010157747890537482051728),(400,125355601133596),(402,138546787311701),(403,499938592508919812),(405,1720443783642538031),(406,11806208974138261053457),(421,120410953269407),(423,130857387671767),(429,37782916796576829731733536),(430,8449599694786327117957),(431,1866130252360779871084523250941964),(436,4058675545121031979039),(437,1139528367697231896),(438,1139528367697362984),(455,9298280535365206507668),(456,9298258017367942111428),(457,9298258017367942021316),(458,12617996332615759814681),(459,5111771404078734205488185505808549),(464,139102919499972),(467,1270082716897075218),(468,126035017979635242799349786),(471,123709488226466),(473,1139547059529613432),(474,563003285574426694),(475,74961259836229473207877752),(479,63145470000283397004500115044417675293),(485,7748189982017836973216184903639070),(486,126458199195689),(490,2535563671855190599000625453989917),(491,9335169515514951745656),(492,4612230989719984799776),(493,869298643609600157),(494,13960249479),(495,851279847053607069),(496,1135045110847455431),(497,1139514621251829917),(499,1711436586065436741),(500,16040648878),(501,6198664521646495924264),(503,563000535318634528),(504,1441220604597608465),(506,68010121088617062100770900),(507,626465669888815059372287918226),(508,981897982155833478),(510,11806479192865621934111),(517,1126006022332702874),(519,1121523316177617062),(521,4462608015390717002396293422858385),(522,123314344747336098826960923),(525,210014908571679),(526,28412966877247718599942169),(527,28412155107918484695408660),(528,9003042556543501910152),(531,37782141889192951520952351),(534,139104663568484),(535,136352394838119),(536,626472621138071986244195459097),(537,1153045214095073440),(539,1108012517094178982),(541,1117018059967356969),(544,122105418914195276265070624),(546,123709689569413),(547,887298196832829572),(548,896305396087570564),(549,950348591616016516),(550,124804368744580),(553,1026913084621398046),(555,1459221259950268420),(563,990909029768396933),(564,9039760383413524357277),(566,1121527164602957921),(570,1468229558850871302),(577,9445746396066267529375),(579,11806479192864413949969),(580,123709353599109),(582,120960574726291),(583,76473007699328382340202660),(584,7600977380114030616710),(593,15436030059),(594,1040457419278680104),(595,15053020595190753755202),(597,923326993851793540),(599,1031448573777313925),(600,932334193106534532),(602,1139535514053419196),(603,5111783782270053769316954046431382),(614,96725429056282854917668884),(618,7674566198024459092103),(620,9298258017367942209732),(622,1035950524204638342),(628,125909182669013),(630,1711436584253612092),(631,114363101937799),(633,1139536064345972893),(637,67101729398243836627697809),(639,4464548950739721256985),(640,1031439227391869092),(646,127007552839815),(651,2810198823244299642069996929578658533418844300),(669,981902380739747986),(671,1032511208379248949119349596181),(679,120960574849172),(682,1031445275242373267),(683,1130537661654278292),(685,8412719718539650654308),(688,1139536064413335652),(691,122060220711062),(694,123709488226454),(698,1540284404713701427),(700,1531276106215890964),(701,127008023134358),(702,124826092304153396034289690),(704,1121518367436087494),(705,123160269340877),(709,2398315440155648008200),(710,990909030104334517),(729,64987105338097116107686033),(731,75264081870705454264778920),(733,1387137825576951828),(750,846825344332520096550850584658),(751,67102393467518591576449166),(754,6936846558568276579038940627583052),(758,12986944727639021322271),(763,12986944721041146249247),(766,1540281106178498585),(780,123160269267102),(783,810733705035423879),(791,8301899612812734611484),(792,3813571725788089097428966604677465285943738412),(801,66526158282805),(803,15436906723),(805,1031444175731146949),(806,102762421355449467036540948),(807,990909029164490905),(808,4612077867333123825689),(810,1139534415213011092),(811,138003139313814),(812,210015110283311),(815,129757741613220),(821,13023815693936053395461),(822,131404995559591),(826,130857387475110),(836,9187519004479986368609),(841,76472859940697968619978892),(842,1261025489527685125),(845,25692699239116721896062996),(850,309521885785468468857410125844),(851,14020088513049668362285),(852,10330469431197724491796),(854,1445715960773869616),(856,7563885733583007129735),(858,138554371571884),(863,2535576054278599099717986134999084),(864,125908847075538),(866,131407009210574),(867,16040902830),(868,16040706222),(874,6641530511650326749316),(883,10330559516384881221654),(886,140754200355043),(892,56497869158019043824780075127055523860),(908,9150598491986426708088),(909,9150598488138068787264),(923,1711436585125765173),(929,140754200223957),(936,13023838211936405069853),(937,67102393593621030745907342),(939,1139547610023633044),(940,981899629007347752),(941,65894242622850078675615876),(942,436884901539864605),(943,210013633888339),(947,12618009843414641926169),(956,9187491976835109216406),(959,9224493560170953719986),(962,3579082729299630407712),(963,125357210992681),(964,1769950938648330244),(965,1035951070872805472),(966,1819512527936544817),(968,77380587539282836839481501),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,123709488275615),(973,15385147558008749203476),(974,8486204919017993150497),(975,1878069769794920477),(976,4612100396326377136148),(977,3547445),(979,1873533183275270176),(981,28412155116929533650141204),(982,3318025),(983,9150598493085333971064),(984,563003284097769503),(985,3350797),(986,3547409),(987,1769972931565568044),(988,2150173130585465956269840052797468),(989,9150287690829337993309),(991,9003074083390563582116),(992,25994340227052891329839108),(993,3514653),(994,3350807),(997,1950091627557322772),(998,29319919505397767626555414),(999,3514649),(1000,3547417),(1001,604181237950387025266483576980),(1002,3219739),(1004,3318043),(1005,3350811),(1007,139104663568468),(1008,3547421),(1009,3383583),(1010,3547423),(1013,3219749),(1014,262473513614020486333089488900),(1018,210013633863767),(1019,29319919527907518755242016),(1020,15436415097),(1021,3547433),(1022,2515281263158786803703400460992540),(1023,14942340130748496445506),(1024,1783483730447679532),(1025,127008022667411),(1026,1819512527466643500),(1027,1842030525603495980),(1028,3252549),(1030,963862685744357416),(1031,1787965337157812228),(1032,11806208975238309601309),(1034,51177427936563469212387987540404125700),(1036,4612122914324513988628),(1037,15089733919008555704326),(1038,1711436584656052277),(1039,3468379728164182761491),(1042,11806479192865823432752),(1043,118211795796103),(1049,3547457),(1050,3318085),(1051,1860113650837889111),(1052,3318087),(1053,3318109),(1054,126458065264724),(1055,12618036868861837647879),(1056,756685010740740136),(1057,1026900988382969956),(1058,15436906617),(1059,9187519005580773195974),(1060,9224480056518695886995),(1061,1031441426616467592),(1062,11806353092076122742801),(1064,7647077552063519485541125124784153),(1065,11363757328498918924313),(1066,117108659953811),(1068,126454038732824),(1069,869296994543485073),(1070,1121526064957112516),(1072,626472924587502962603959156904),(1074,1116976830026424440),(1075,3514711),(1077,1099004218327728261),(1080,119688268305299409180672066),(1081,138553901154345),(1082,65894242622850079749456006),(1083,2150173131189928875084353894891550),(1090,1062275868051603612512635338784),(1093,76473007681313984837451938),(1094,307042076661112988414421516332),(1095,4612149924927296208937),(1096,2941237),(1097,1031448574247477381),(1098,495449289687171103),(1099,1540282755445891091),(1100,3481969),(1101,1139536613564719249),(1103,1860053722890649650),(1104,1098999269652930707),(1105,1134992872366907445),(1108,3121529),(1109,3449113),(1114,125908377272456),(1116,93091826302137192954470420),(1117,1117012568181407864),(1121,210010882072623),(1122,1139533859148005463),(1129,1013431976714281105),(1130,1013427027301343385),(1132,11843372695856515293204),(1135,15369674915),(1136,37782068102212808392048669),(1142,1585320400517324825),(1145,299611715862578624195939508249),(1147,1139537157682937943),(1148,4612231013362102345748),(1152,9150242661430939549736),(1153,1116976830361927800),(1164,1108003719121903763),(1169,139103590695117),(1175,14647097636781151133702),(1178,123314344747336099095494722),(1179,1013431975707672733),(1183,950348592085876873),(1184,1108012517094441158),(1199,3121273),(1200,1108005919286091926),(1202,77380587633871626778149068),(1203,11363649242107861958661),(1206,76171477234214174658658464),(1207,8301967182756440096913),(1208,1441187618913198097),(1209,1035920283473485848),(1211,10330469437794794242065),(1213,1153045213960446097),(1216,2211045119104011747347490360803356),(1217,1026940575633997924),(1219,1139528917520195732),(1224,1531274456545263635),(1231,8523395679381877997718),(1236,1531274456545533971),(1243,15790975927630359339028),(1246,1153045213960839328),(1247,7859069664260307075112),(1254,981897982156210240),(1258,11806479192865823432745),(1262,138553766936697),(1264,968378385436033183),(1267,1764733055693061634021262897496068),(1268,1139534415213011077),(1270,1116972980930379896),(1272,3763487110841554223108),(1278,176480005709886),(1285,981902380337037398),(1291,1008926177124515936),(1296,19647258322155502548688904),(1300,3579060207449779937300),(1304,102770058298488782395449373),(1308,12618036870511105556559),(1309,544988887534764064),(1310,2892057),(1311,309514329740841444447195701270),(1312,210015110283326),(1313,1540282755446382614),(1314,7933032305682778603656),(1315,28412966809682178847457300),(1316,3579060201952221798408),(1317,11363577188362718978073),(1318,3383639),(1319,3416445),(1320,1139527817807241369),(1321,37783433354953239219109920),(1323,4058720597061365383200),(1324,210014909030462),(1325,544759509646406076895413289100),(1326,125359359328352),(1329,1540282755446104086),(1330,8191075032088595030158),(1331,131406069620886),(1332,1531274456680013844),(1333,3383679),(1334,3137917),(1335,4612100397426224365599),(1336,56826191963905616159858828),(1337,995412629462950021),(1338,1098995421160833157),(1339,118211795656837),(1341,11363487112521276694553),(1342,1711436586065633372),(1343,16040706191),(1344,194071185047614),(1345,851279296895164548),(1346,869299742987010207),(1347,117111143178387),(1348,127008962560166),(1349,250083535194063555421043630100),(1350,11363757328497979400217),(1351,3121473),(1353,1711436586065240109),(1354,62567814839319308994150533),(1355,4058720597062372016160),(1356,1108009218089869462),(1357,136902083084328),(1358,140754200477909),(1359,176479804309566),(1360,3449141),(1361,15348127970173423058976),(1362,3416405),(1363,1121523316177797284),(1365,69219231389185426411004063),(1366,1026943871618064480),(1367,262472608100405034158728986628),(1368,9445746396066401747101),(1369,8338793068526037368872),(1371,3514721),(1372,4501469476429635403846),(1373,1139527817807241364),(1374,9002997513400737833108),(1375,210015110414430),(1376,3449173),(1377,1866192158128120523177374324523020),(1378,19647332235247981995261972),(1379,7859209291242790887558),(1380,14094852763866106617878),(1381,93092785694959711948185629),(1382,29319845709414273399390228),(1383,67103316020917599491768465),(1384,11806208975237504294929),(1386,210015110414398),(1387,122060220391559),(1388,1108007568553975958),(1389,3209972179399069605907),(1390,1040449725516660871),(1391,544971293066657824),(1393,4612077867332318527519),(1396,462804790350093481308189430282135533568004),(1397,120960574922900),(1398,139102516387987),(1399,6198795141428650868776),(1400,8302025743298779676831),(1401,544988887400448032),(1403,262470492037476332793191841836),(1405,968383332164452484),(1407,7932996273582191190080),(1408,1139531666433941652),(1409,4612122918174616682528),(1410,1026906485067948060),(1412,633901773675207329297907171490),(1413,29319661219429147002175496),(1415,10268082216),(1416,13758939272),(1417,3416373),(1419,1153060607593439420),(1421,1108003719927292039),(1422,117111746961555),(1423,125354527105048),(1424,9445746396615687774353),(1426,3137857),(1427,4058707070319363227680),(1428,9335047913926496157736),(1429,3514709),(1430,1153060607593250925),(1431,3449209),(1432,15384967400829514850324),(1435,1031448024155627655),(1436,981902929958592674),(1438,210013029646387),(1439,9335052421375286984858),(1440,4612122915425703477313),(1441,1531270607113969684),(1442,1031448024021835924),(1445,6267574085787558647063809985314860),(1446,4612149924927296110624),(1447,76473782561670216627486877),(1448,703187724824897537175839735820),(1449,3121461),(1450,1391681012522254396),(1451,30527775292244086355132436),(1452,1711436584387518493),(1454,7084252354570109820981),(1455,74357940935342691024519315),(1456,140754200477925),(1457,117111746961556),(1458,1445688469291941908),(1459,720660063086346385),(1460,208915598639164),(1461,1026913084218744856),(1462,2535576055185145854442073225543724),(1463,208915598770236),(1465,136903425425432),(1466,4612100385331395133472),(1467,4612077867331848757265),(1468,554661822473859659052858130574),(1469,125909249728676),(1470,3449175),(1472,841892317581220102634742194196),(1474,1098996520874180756),(1475,1540284404713799750),(1476,2515281262251981731508037960089628),(1477,37782916742518788178812953),(1478,9335160505017161760927),(1479,210013029818447),(1480,122060220211335),(1481,9298258017367942070468),(1482,37783433305411993916112928),(1483,9298190461723391656069),(1484,32040223973969267557703684),(1485,1139531116677685405),(1487,11806479192864883712025),(1489,4612149924926356455455),(1491,37782510954693660795731988),(1492,4501442454832206561312),(1493,1121465031054565400),(1494,1117016416672743440),(1495,1724931989905834064),(1496,4612122915425703395350),(1497,68725181423645),(1498,127008694296791),(1500,68727597662268),(1501,13023838211936069525533),(1502,208915598770268),(1504,125354526449688),(1505,19647332235247982129446932),(1506,1544788004811014176),(1507,37783433354935644885319712),(1508,37783433354935644281241632),(1510,4612100396326712680473),(1511,140754200355029),(1512,810733700538114069),(1513,1585381974309830688),(1514,1711436586065633340),(1515,136903559659584),(1516,138553901154425),(1517,9187478468785342161058),(1518,13909259409475521249300),(1519,19647332181193240051105812),(1520,12986944727638082101280),(1521,549697972062271710891632468118),(1523,12544348967910376710169),(1525,475423382946137693177195593753),(1526,37783433354950489835978772),(1527,1711436585126035539),(1529,14610298737421724516418),(1530,1711436584052219964),(1531,15385147560759206117436),(1532,1121517267790217412),(1533,56826413324834500674486412),(1535,609140252142318315476731732115),(1537,136902083084312),(1538,11363577184513824161817),(1539,125907370049669),(1541,1139536614974136484),(1542,990909030036832393),(1543,864776896871931929),(1544,84632482110379185909473302),(1545,1751936540138848260),(1546,959381083127947397),(1547,138553766936617),(1548,77380587606841232384024780),(1549,1585320401322631193),(1551,12986944728738130296861),(1552,12987070831177568067609),(1553,210014909030494),(1554,12544348966810663755801),(1555,1121523316177813670),(1557,1108009218089869510),(1558,210014103625815),(1559,14430027923),(1560,1117010915222388856),(1561,1040449725718372514),(1562,477898356109135971996419629198),(1564,14094852763865636397081),(1566,7895909108658213396501),(1567,544983388029968409),(1568,8117504253864033755205),(1571,5131994375935777747448446611333268),(1573,1108012517093875847),(1574,959382182505652377),(1575,9003042556540749947013),(1576,1135033011521355909),(1577,558512880086581315),(1578,127008962699430),(1579,7637672709877039988872),(1580,15503999111),(1581,14020088513048594579485),(1582,127007552766087),(1583,4612077878328575647773),(1585,4612077876679308206105),(1586,12544240880419606929428),(1587,684626311486185496),(1588,8781650092015765151889),(1589,262472003526792244406432153644),(1591,6896266878942124191754822730432516),(1593,136354877866025),(1596,1720443782971269151),(1599,1720443782971244575),(1600,76472122102460217629556876),(1601,15053020599039849799746),(1605,1441187618913329184),(1606,3023129),(1607,7932901679850289528979),(1609,9150454357554480742416),(1610,6198808653876867432469),(1611,16644866089),(1612,1585320401255530525),(1613,1585320401255964704),(1614,12986944727088862855199),(1615,29319919527918514005606420),(1616,725166955476254736),(1617,9003002017000365400221),(1619,936862535100989575),(1620,139102516822221),(1621,9150589481488032718968),(1624,7674638256169058181253),(1627,66498779238544706290983045),(1628,1585320401323008032),(1629,210013029621791),(1631,968379483134885918),(1634,208915598712892),(1635,208915598762076),(1636,968387732626989206),(1637,1711436584052031547),(1638,614081130122138649675026276472),(1640,208915598712924),(1641,9150553421901131186296),(1642,210014908588079),(1643,1098981675319459988),(1645,127008492937429),(1648,10330559509787811454981),(1649,544953148775759880),(1650,1035953268822319128),(1652,25636462686),(1654,130857387704535),(1656,14094897806459651350560),(1657,1441220604597854240),(1658,990910129817165981),(1659,108312969494662),(1660,37782953658532082238308398),(1661,12544200348019135275027),(1662,1585320401322639391),(1663,1022438075987951764),(1664,127008023158934),(1665,1000287591745087701513855664160),(1668,210014103412795),(1670,1589788262325731336),(1672,9150584977888807780472),(1673,14430126215),(1674,1724914395572043808),(1675,4501428928088392564768),(1676,63472786966907651102848931733105393708),(1677,77379554490089513927573649),(1681,1117010915222290462),(1682,74961333834901890245099640),(1685,127008023117960),(1686,1117019159478968361),(1687,1585320401457225760),(1688,14942340134597927993410),(1691,15532302638996890222600),(1692,12987070831177568526368),(1693,12987070831177568362525),(1694,1265564827913945120),(1695,29319919473846178935898120),(1697,1441187618913247257),(1698,13758505093),(1700,127008492937366),(1701,1108003719927685279),(1703,125354794885148),(1704,13960265861),(1706,15302303785),(1707,64381498707634834069553192),(1709,29319919527918515347783700),(1711,14899929223),(1712,4501501003276764282912),(1713,4612149942521629999136),(1714,4058707070318423572511),(1715,16040730798),(1716,1139537714687279268),(1718,7674638256168252850309),(1719,14020088513050138124341),(1723,1153045213557809305),(1725,15503909011),(1726,6198822165229935296552),(1727,1139534415078654100),(1730,9150292209824074612856),(1731,29319919527919614859411478),(1732,756691605327175720),(1734,9335047913923944972316),(1736,15302197369),(1737,7342560826347343609896),(1739,1720431689014452255),(1741,1008898681883779112),(1744,12986944724889504325663),(1746,1121526065091354820),(1749,7859128219301800099880),(1750,1121523316177813639),(1753,127008023118020),(1754,1098999269787607236),(1758,4612122917624860639254),(1759,68727597809726),(1760,1720435537305329726),(1761,1098999269653364869),(1762,1121517267790217349),(1765,10330613559580208341014),(1766,12544222866020157857817),(1767,3579082729299630088217),(1772,120960574529669),(1773,1013431976714305681),(1774,68009715161149554038136982),(1776,1013430876867518624),(1777,130857387729111),(1778,125908377288852),(1779,14899929235),(1780,11363577191111095369757),(1787,127008023019656),(1789,14647165178680061501444),(1790,127008962683044),(1791,129757741752484),(1792,1139534415078768788),(1794,1108003719927685270),(1795,11363649242107862130708),(1796,36875853429412795251048468),(1797,139104933036257),(1799,1098995421161300116),(1800,9002970490153370960005),(1802,140754200355045),(1804,1108007568553951367),(1805,140754468937943),(1807,74357461301979076927676551),(1808,15301369897),(1810,7822122094977765023765),(1812,188022998622275),(1813,139102651064525),(1814,1585320401456799761),(1815,1139528917520195737),(1818,127006747459719),(1827,125908847075476),(1829,125908376780947),(1831,126459139350649),(1834,1878034033519509524),(1837,119687567288493311217205314),(1838,936857587298803845),(1839,139104932913377),(1841,120960574496901),(1842,62871706577752443885592712),(1843,125908377272518),(1845,1004416529646256264),(1846,7933032305682778628231),(1847,12986944727638752878617),(1848,125908847091925),(1849,1107983376009314367),(1850,1108007568822427798),(1851,8449559153044570308740),(1853,125908376821907),(1855,968378385436033174),(1857,1139534415078768836),(1858,990909029970133125),(1860,13960249415),(1861,96718677692073663508422681),(1862,1540278906819698713),(1864,68010121075103512023670824),(1867,4612181467719021535264),(1869,123709689569415),(1870,124809670992077),(1872,1932061834005872648),(1873,14094276329504162717758),(1874,544953148775776276),(1878,1720443783642538046),(1882,125908511531156),(1887,1720443784045273175),(1888,1720443784515035223),(1889,12544348973408069525524),(1891,4612149924927296208944),(1894,1031445275242807444),(1895,130305886814344),(1897,15906668685),(1899,1585320400853245984),(1900,1585320401323090000),(1902,17181909205),(1906,127004264505479),(1908,73753182891143742128226472),(1911,1441187618107940889),(1913,15089914069593136472110),(1914,12986944727638753157145),(1916,114362498097297),(1917,4612122914324849532953),(1920,1153045214430224529),(1921,62870046285209169761992837),(1923,15385134050507730640915),(1924,1387177408666705956),(1925,56494056015493839417948360825565659140),(1928,15089828501747556081668),(1929,517249969098023311461261407400700556984364),(1930,210015110357086),(1935,1819512527936544812),(1936,136900472471592),(1939,10330568516986596392967),(1941,8296352310013454361379438493581316),(1942,14094852772111974023247),(1947,1116980128896811128),(1948,945862663575195233759448121438),(1949,210023566073950),(1951,67103020796430335752716433),(1954,93091900287288364071419924),(1955,1711473419906539573),(1957,247614304797877565876598923268),(1958,11363649248705133256724),(1959,126459138834473),(1968,98967322140813),(1970,11363433064927097757716),(1971,2662693),(1972,1319609671501783044),(1974,76473007717332334281031812),(1979,981897982156013608),(1980,14020088505352482988085),(1982,1387176309222187044),(1984,6198808639032118452264),(1990,1040445877025013896),(1994,53199193144132843315757192),(1995,10330568523584068886553),(1998,105014904504479),(2009,73753182891143742128267432),(2010,11363649248705133297709),(2017,210014908694575),(2021,11363685274753373192237),(2022,1000371018179327175831285407797),(2023,14094753691269427855407),(2024,56826525293524543281516596012574236676),(2025,6247705145132758223095811149037572),(2033,9150598491985956544632),(2034,9150598490336890331256),(2035,6247705145133200958469876819853316),(2039,614081130122143145027645145104),(2040,1657454962382864432),(2046,3800466176182080241686),(2049,1013431426018943123),(2055,1035945575193837702),(2056,129757741392005),(2057,9150598490336890830968),(2059,9298258017366935437508),(2060,1153060608197492941),(2061,126033652911562739270451205),(2064,1134994527406293116),(2066,2535563671855448907461402672087084),(2068,563003285574426644),(2069,1585320401322582033),(2078,136350784225344),(2080,9335169517714511872120),(2085,136352394838056),(2091,15827743311141397766173),(2094,10330613552982870097937),(2095,3579091711206292094993),(2097,136904633532440),(2100,126458870366249),(2105,125359358943328),(2109,1873550777609060432),(2113,127008962388143),(2117,15436906537),(2119,1585320401457242144),(2120,126455112310824),(2121,125355600699432),(2123,136900472274968),(2124,136904499298328),(2126,33551602609415338357899308),(2127,126454038077464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2625242 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290a0e4c32915ed 0x28140e486011fa2 0xc43958a230ef2 0x2cc45978b7d0846) (w 0x233c46388c91066 0x292c1b186e502e2 0x3bec50889df143e 0x35ba0e4cbcd0b5a)) (q (w 0x23043b684230d9e 0x2c4c3d18a6b1056 0x7241b341d99016 0x1cc41dc89c703b2) (w 0x2740f08413144a 0x34c16c815d167e 0x8ec4ba89830ae2 0x2e41fd819b00ba))) (q (q (w 0x27dc07980fd0402 0x14408e890b024a 0x147431b409d8246 0x24c14740d3a006) (w 0x134426d80df05fa 0x103420983db10b6 0x25d477d89c7150a 0x576028805d0476)) (q (w 0x57451283e31901 0x242c04e80d31422 0x49408e812313ee 0x66c02e823b12ea) (w 0x27610080b70172 0x323c5358ead1409 0xfec5b48353116e 0x164c8018a251422)))) (q (q (q (w 0x76c0ee83b907c6 0x25d405c80b7013a 0x2760cd805d0476 0x36c26884f71305) (w 0x76c0ee82eb0afe 0x1450240d392ea 0x1740e9855b0a2e 0x7264fb823b040a)) (q (w 0x36c512830f02b9 0x174426885db1422 0x81406981d70392 0x5764fb823b00ba) (w 0x74a0e4c2331a7d 0x14240e48a110a3a 0x271c06a80db00de 0x5740f0841305d6))) (q (q (w 0x49408e81231216 0x8142f380d301fa 0x17411d8975013a 0x242a04ec1690336) (w 0x175c4fb8efb01a2 0x15fc80189831422 0xf7c02880b9040e 0x80c05b83e3144a)) (q (w 0x3464ba823b0336 0x29ac069cf2d03e9 0x1512091c525149a 0x22dc42b8d6f1882) (w 0xe2415486670246 0x288c2cd872106ee 0x14940ac8733179a 0x74c50284b90a3a))))) (q (q (q (q (w 0x242c77d8a110c1e 0x49408e80f113ee 0x289406881dd01fa 0x2dc1ef83e300a2) (w 0x5a410382030bce 0x4c02e823b12ea 0x260a068c09d0336 0x13dc0ee857f09a2)) (q (w 0x82410180db01da 0x271c1ed80b70676 0x17411d897501a2 0x3d3a068c09d0336) (w 0x1dec1cc89991b66 0x3bec4e3843d0c2e 0x3c64858a251422 0x3bec4e38385192d))) (q (q (w 0x271c07883411332 0x176c5088a251df6 0x27dc485900309a2 0x47413080b91306) (w 0x80c2bf8051024a 0x78453881db040e 0x66c04e80d101ea 0x1ac204ec05d0476)) (q (w 0x27442180d18476 0x2a94366907a81e3 0x3d62d1854317da 0x3d408c8107064d) (w 0x28445028ec1076a 0x12407881d30ab6 0x1ccc2f3809d1086 0x188428484d4823b)))) (q (q (q (w 0x3c40e98a110b46 0x8ec08e88cd156e 0x179c04e884300ba 0x3c6358855a80bb) (w 0x1745128005140a 0x17604e88430476 0x274421823b01e1 0x17602e8525140a)) (q (w 0x216c19f8a850ea5 0x11f46198498813b 0x47656e809481e3 0x38044f481210129) (w 0x172423341238a5e 0x7260b28adc82bb 0x75e50783251401 0x2520ecc5a30a85))) (q (q (w 0x29d20edc135024a 0x44c40c41f5826a 0x9862fc8c9e8403 0x6ca147c5f1174d) (w 0xf441e0830900aa 0x361c08381191752 0x1e143998b031d2e 0x168c29285f1051e)) (q (w 0x69e30581a68367 0x252147d0171bc9 0x22e04581910102 0xbae1e985b116a9) (w 0xe4a17ec5c915d5 0x36443fc845f0c8a 0xc361c680508613 0x139402681f713e1)))))) (q (q (q (q (q (w 0x36f43b386271a5e 0x2adc4528a4d0be6 0x1f4434a8189115e 0x1272026c21d1162) (w 0x118428c815d006a 0x62615587f882bb 0x7de0ba816d0129 0xc3e0288bd11c49)) (q (w 0xc9e4828159120d 0x25a19ec11317b9 0x2ce204bc2a70cda 0x1c9c0b68c2f1532) (w 0x2dbc172836686ab 0x3dc4a542e587a2 0x14449c84530d06 0xde659c856e86ef))) (q (q (w 0x1afa1c6c8f7140d 0x208420443ab8b4e 0x29ac76043ad8f6e 0x322c08688308763) (w 0xed61d88856821b 0xd821edc6ad0855 0x23243d18b7d0aea 0x292a1efcec1119e)) (q (w 0x136c6d2440d8776 0x19144498b9708d6 0xd8c080802c8827 0x21242098094805b) (w 0x104e322870b0e3a 0x7ee20c861b03f5 0x249a211c6b51dd1 0x3544a283c50476)))) (q (q (q (w 0x420c18f889507b6 0xfa434485090a42 0x3dc028849d0932 0x248c23686b70c36) (w 0x369434e864503f6 0x323436d40d59bee 0xc7e199851112ee 0xdac199823301a9)) (q (w 0x3d8401b8df706da 0xfc385846310d6 0x35607b864503f6 0x1bc11d858b124d) (w 0x223206cc0d901b6 0xc7c2f58acd0992 0x364472905f0a22 0x302c1378f6105d2))) (q (q (w 0x14140d282d705b2 0x1b246b384e30a06 0x22544a28169029e 0x275c19982330226) (w 0x19241b6836b13e6 0x3c3a286b70c8a 0xd4c07b8051007e 0x3db404a844f1af6)) (q (w 0x7ec23680f701aa 0x3561c4864518b2 0x3154362837514cd 0x3561c580d481b3) (w 0x1c7406a838910c1 0x3560fd864501ee 0x33dc1a985370efd 0x3b0a0a7c645024e))))) (q (q (q (q (w 0x1e045e741698226 0x5e401f861b034b 0xed40b441fb81ee 0xfc4e881fb1382) (w 0x1adc07b805102f2 0x7ee601864508da 0x270c32280d908d9 0x3561c280d503f6)) (q (w 0xbd414580371bed 0x36607b8da5154e 0x7da0fdc2c90845 0x195a174c0d908c6) (w 0x3ba40a782c907d2 0x3dc322870b0cba 0x251c10d8d64829f 0x285c73a89610bce))) (q (q (w 0x265c4e289090666 0x250416483e8863f 0x135c18f87730846 0x1adc70a8a67029e) (w 0xe2c06c82e91bc6 0x3dc322870b0e3a 0x249a06cc0d5070a 0x26544f989071716)) (q (w 0x1b7c72a414f9386 0x322c174cbc91056 0x247218fc3c70666 0x24821a9c9930586) (w 0xd4c18f89c10586 0x109a161c051061e 0x23ec47a8bab0666 0x53c161835391fe)))) (q (q (q (w 0x25c06d820f04a2 0x14ec07c800d041a 0x141420987070a46 0xdbc1b884b30a06) (w 0x1b246b382cb1b5a 0xb3417783e9081e 0xe412f84230592 0x1914385871d0ee6)) (q (w 0x1a7470a80f70716 0x280c01f8780801b 0x3626b800c829f 0x2a341b383c71241) (w 0xc3c0c587c91626 0x2382161c35300a2 0x26544f989270666 0x83c12882c31386))) (q (q (w 0x25c106806f01b6 0x104c38380f90936 0xdbc1b885030a0a 0x1b246b382cb1b5a) (w 0xb2416683e9081e 0x3ba4179826f008a 0xe40068fb30cba 0x1c2c38e814f0ee6)) (q (w 0xe141c58e150c8a 0x35ba006c0f700a2 0xd8c34e80458dbe 0x9bc3d188bf0cba) (w 0x151434d885f1656 0x25e1e381130a4a 0x53c1f4877303f5 0x341ba8c2708b6))))))) (q (q (q (q (q (q (w 0xe1407b86450e16 0x2e4a006ce150716 0xdc322870b1d9e 0x3dc6d282f50516) (w 0x1dcc50140f9954e 0x9bc56241fb807e 0x251434e84030cba 0x4f4107823f1792)) (q (w 0x163c2c480fb0c6e 0x44c29c8b5f0efe 0x122c4f98a0b0892 0x117c22d846308f2) (w 0x265448383c70666 0x1914385871d1386 0x3dc028838b001e 0x83601c873301f2))) (q (q (w 0x2344633826711e9 0x19444a1426791f6 0x25e1e38267012e 0x270449e86030839) (w 0x8fc128809711fe 0x3ec31b813d041e 0x14e43bf858f0b12 0x122c224801b16be)) (q (w 0x117c22d846308f2 0x3c322870b0e3a 0xe4106844f00a2 0xa9c1ba836f029e) (w 0x3e400686710cde 0x1c741c58e1503f6 0x361c280f70c8a 0x3204bc0391435)))) (q (q (q (w 0x7a2006c0d501b2 0x2d4c6b740d58e66 0x361c4800c81b3 0x318a07cca810c45) (w 0x53e50289490a4a 0x5da0fdcbc50ac5 0x228404a420d9a62 0xe1447f42679bb2)) (q (w 0x1a1c84b42c38716 0xb2e00690990712 0x1b9436e80d906c5 0x1141b142ef878e) (w 0x18dc2f380d2808b 0x34e5e685930b36 0x3544617844d108d 0x1a94069899508fa))) (q (q (w 0x1b7c128851f0a1a 0x29ac4b8836311b6 0x22dc41987a3149a 0x44c177881d1182) (w 0x1a7c1e386670a7a 0x147c28640d38d0e 0x20cc4b888db04ce 0x1c342e68cc51182)) (q (w 0xf1c34380d31326 0x69c019801681a7 0x28143288949047e 0x209c37d87011d3a) (w 0x1c34133848118b2 0x74a177c3c70b9a 0x18dc0a7805d1a8a 0x17612885590a3e))))) (q (q (q (q (w 0x14346a88c2f0129 0x174502851f08fa 0x288202ec2ef13ee 0x2f3203cc22f00f2) (w 0x1e4474805d0b26 0xbbc4fb8113078e 0x271a02ec0d31332 0x3c82069c05d070a)) (q (w 0xe24069805d0d0e 0x14202ec2cb001a 0x17602e80d386fe 0x127423c84591eed) (w 0x5340c1806f0936 0x147c13d899503de 0x1e6412387d10f46 0x24e446082750652))) (q (q (w 0x1ccc0f48cc51792 0xf4c1c2898d044a 0x266448e869f0216 0x28120a7c99d131e) (w 0x2afc4a486010f32 0xf540b886bb0806 0xd8c5b483470b3e 0x1a845358b13149e)) (q (w 0xc7c414882b0d46 0xccc1128733173e 0x277c50f8385138e 0x14408583d30d0e) (w 0xe24006814f1a9e 0xdfc028805d0596 0x60e3c3898c829f 0x27da0e9cbb31325)))) (q (q (q (w 0x74c343833311c2 0xc841c28183044a 0x1741bf8051029e 0x1761c4800d0596) (w 0x17602e8e5f0071 0x371408ec1f70239 0x26a0a7c5d915da 0x230417d842b0e6e)) (q (w 0x2c4c3d18ab71056 0x60e1e382331026 0x268c77d81a51325 0x23ec4c6899500e2) (w 0xe141c5805d0712 0xbea0d2c37f00a2 0x2adc06681d38f2e 0x322c41688311156))) (q (q (w 0x28140388a25078e 0x8cc1c58687143e 0xdfc0288101021e 0xe2c0388c1683df) (w 0x40c17d427b86fe 0x20b441888ab156e 0x1a1c1e38a1f1916 0x3884119805104f6)) (q (w 0x1a1c502427b86fe 0x3471081ef04f6 0x343c341ef834a 0x2f040f78385034a) (w 0x6961c5800d034a 0x25220f7c47d108d 0x50c0b98bdf0806 0x1a1c0f787010af6)))))) (q (q (q (q (q (w 0x8cc0d2800d0666 0x2224476427b8596 0x354449c87d10a12 0x50c0fb81730dce) (w 0x1c04119847d0af6 0x3413d899303de 0x6941bf80510712 0x34f4373427b8596)) (q (w 0x179c6a8821d0a12 0x159408e8143197e 0x30bc0f787010af6 0x3438e89c108fa) (w 0x6941bf8051070a 0x186429042ef8596 0x11340b9808909ee 0x37dc6d98c2f0aca))) (q (q (w 0x1c7423e8d130af6 0x44c15642f38e02 0x1441c4800d04f6 0x9ee16582ef06fe) (w 0x2d5c3ae8b8d1291 0x353c1198051078a 0xdfc007800d0e3a 0xab616581a504f6)) (q (w 0x34156810b1a9d 0xab6165837f00a2 0x21020a7c52f029d 0x1eac6e283fb04b2) (w 0x2b742f381e31652 0x5cc132856b1c0a 0xf14085875d1272 0xe2438e82ad123a)))) (q (q (q (w 0x303c297837f00a2 0xb2c0d2827b029e 0xbcc344414f870a 0x170c2ea89cd1866) (w 0x53c68081f71b8a 0x9ec297805d001e 0x7ba0a7c385034a 0x69400687430dda)) (q (w 0xe140a7805d0f02 0x6966aa8050829f 0x44c42b80f50761 0x1ccc2f8852502d2) (w 0x5a62928bec81eb 0x78e1e2810b1515 0xe2402e814f14b9 0x86c20f400d801a))) (q (q (w 0x53e5928a4080bb 0x38a0f7c5f11d16 0xf1c581405580aa 0x14761832481c7) (w 0x9ee2e98b2084b3 0x2bda02bc4ed00ad 0x1f422542ad874a 0x36d203ec191010a)) (q (w 0x29cc23340858e1a 0x73424d42cb8022 0x1d0a177c4990cea 0x2a4c78942f38f02) (w 0xc7e1e1909c861f 0x2af2190c1611991 0x312c62e43538a62 0xdbe322892286d7))))) (q (q (q (q (w 0x21d21b8c4451aa1 0xec628c85131d36 0xed62408c4b0931 0x7ea1edc0110eb5) (w 0x3e044d1440f8be2 0x16c03382ee8827 0xbbe209898c80cf 0x37406b82ed015d)) (q (w 0xbb600b83f8815f 0xfe62e890030b82 0xf6a00dc01b05d9 0x1aec67c4017802e) (w 0xf6e1dd8bc285db 0x10762e185d50035 0x111a20fcefb13e5 0x15346e1859101de))) (q (q (w 0x109e28c801a8847 0x10fe82e8a3d2055 0x11161e88fcb0e95 0x111e78a8a6d1989) (w 0x11364a4860f1409 0x114e3608ca912c9 0x22820bfc77302fd 0x27f46a144678b9a)) (q (w 0x14cc1d8446b8806 0x13a4360849d08db 0x3a6c277448588be 0x1854567448b8036) (w 0xfc446d44bf9672 0x17646ec43f18a3e 0x35b418986c6898b 0x1c4c02185508627)))) (q (q (q (w 0x3e2021c73d0b86 0xe8c4038a97082a 0x20cc3f28d4303e6 0x22544678329065e) (w 0x1ae420185f91b2e 0x5cc49c43a38466 0x26744c783a3082b 0x265c3ba898d0286)) (q (w 0x268c006899b0ee6 0x133c0b388fa899f 0xf961f28050899f 0x306226bcb612125) (w 0x2ebc78a44db895a 0x14dc189844a89cb 0x18546a58c690172 0x1d644aa8f771672))) (q (q (w 0x136e2e184da8627 0x2d8a275c7751c35 0x52c02644ed825a 0x229452688970e56) (w 0x13a47bb404d8e56 0x26846c885190a26 0x16945f086f889df 0x267448e8c951b9a)) (q (w 0x11dc19044f191f6 0x159c0b588408643 0x15220b5ca7715ae 0x3ec420450d8ca6) (w 0x1bbc3788081033e 0x11643e981911eee 0x398c327812d1afa 0x2b5c21140fb92aa)))))))) (q (q (q (q (q (q (q (w 0x2c047bb873d0c26 0x1c4c4ca852f1c56 0x25544d183eb1652 0x39c46c844239326) (w 0x214410e89388a2f 0x340423e8c3302e6 0x1fe4393852f12aa 0x29ca29cc3851342)) (q (w 0x21040448dd9152a 0x266c65088551dca 0x3c5449c88db123a 0x20340268e2d1842) (w 0x10644ce8539132a 0x22bc55b88a514d6 0x26841c188fb0e56 0x11b431b4539870a))) (q (q (w 0x3642236c4e90d82 0x1204184453b9d6a 0x26846c887f90e2e 0xa2a184c745070a) (w 0x1abc2e48841091a 0x127432d8b93006e 0x1c5c22f8dfd0c8a 0x26846c887f909de)) (q (w 0x14e44cb83090ab7 0x39b2184c3850e8a 0x1040fb453988ee 0x1fe475a8d011bfa) (w 0xc241f589951b22 0x1061c289a10a7a 0x7dc1bc85371081 0x12cc0938d5112aa)))) (q (q (q (w 0x1b1428184f90952 0x11f43918de30c8a 0xe144d08d910ff2 0x158e5da83708613) (w 0x1b8c370864d1809 0x229c55288b10f46 0x13c44c945758226 0x17e416e44f18bea)) (q (w 0x161e08986f885bb 0x1322c4c1351aad 0xf64252404d8be6 0xf1c06944a59b22) (w 0x268436c84a48b17 0x364a252c233001a 0x1c04249849d1126 0x1c5c22f854d0a66))) (q (q (w 0x2ae422d8e888b1f 0xcc30587331eee 0xd4c74845918c6e 0x4b423286370bab) (w 0x247447d88d50b9a 0x87c10a821b11b6 0x264c38b8997041e 0x384448c884088cb)) (q (w 0x36422f1c52f1c1e 0x39ac7bb45eb8e2e 0x344c42085e3006a 0x14bc2b28b851232) (w 0x178c2a5853a8bc7 0x14bc2b285eb0afe 0x1c8c3fc45178a2e 0xc244ca45178a2e))))) (q (q (q (q (w 0x4de09b80508a77 0x26343a282ef078e 0x1ae4006899a8a97 0x2fd461245e38efa) (w 0x266c3c084d68bd7 0x1c7c30d8385001a 0x185e5b1891c89af 0x51c72d8021101d)) (q (w 0x62c6108b51029a 0x1f2443f87c3030a 0x16ac085879b136e 0x236c3ac80fe8c43) (w 0x1d64c7880f00ea 0x236c052823b0301 0x396c31385090192 0x26744c7832300ea))) (q (q (w 0x51c02484ad0972 0x326037814b1272 0x1b940128a390589 0x1e6c1b183670b2e) (w 0x20ac5268b13149e 0x200207fc3c71052 0x1e8c1b185bb068e 0xc0406480751112)) (q (w 0x3fc745842b0646 0x2474256800d1336 0x26341e382330c42 0x263c4ce84b9070a) (w 0x52c49c81470092 0xd1c180863080eb 0x165c745842b0dca 0x29344188363099a)))) (q (q (q (w 0x1f1c3e78b130f36 0x32611983c70f92 0x3240c280750315 0x3f409a81251082) (w 0x8cc310891d16c6 0x344cd899d131e 0xe144c683c70972 0x17bc16f82ac80eb)) (q (w 0x2d440dd83010bd2 0x1f0c212842b1a76 0x1e6c4db882b10fe 0x24720c0c3c70b56) (w 0x26744c7818109da 0x23ec1c2898d0972 0x38c4c642ad80ea 0x185c2d580e3870a))) (q (q (w 0xab64ca82ad01fa 0x383c4508d7d00f9 0x236c09685d70596 0x8b411a8939123a) (w 0x23ec156820f0442 0x255438680d300ea 0x12a41c2898d1346 0x1d626b8995095a)) (q (w 0x2faa03ec53f17ed 0xe141c588fb06fe 0x1d44c989a30b46 0x8cc4068d3880eb) (w 0x263412c8aa510fe 0x1e82156c995070a 0x15c69d42c5878e 0x4ac48e82ef045a)))))) (q (q (q (q (q (w 0x22fc51c82c500a2 0x2cac4198a4d10fe 0x96442f8857154a 0x268c4c785250b46) (w 0xe144c6800d1336 0x13040de412b81fa 0x26dc43f87c30c52 0x16ac11681810f36)) (q (w 0x2bbc2a5812d123a 0x26744c7812b1326 0x3f41c2898d1346 0x184c3d889388257) (w 0x38640b28e051eee 0x264c577852f137e 0x168c16280d28303 0x4ac4ca871f0302))) (q (q (w 0x1d41c2898d1346 0x3bec069412b81fa 0x263409588fb1346 0x100c0a74181870a) (w 0x3ddc30989391a86 0x26341328e050bce 0x966297871f070a 0x350c20185f9029d)) (q (w 0x152c4c68259082a 0x268c0c08993070a 0x1d609588fb00ea 0x1f2406485a70f35) (w 0x266c4ce898f01a6 0x152c4ca898d001a 0xe1407e82ad1326 0xb8406c84cc8193)))) (q (q (q (w 0x11c401283de81b3 0x3c7c57b83ab0f26 0x169c07f842b01b2 0x2c0c1ff84010b2e) (w 0x51c39980d303de 0x3240c2818b029a 0x265415689930a96 0x344cd899d131e)) (q (w 0xe144c6823301fa 0x268c09588fb00ea 0x3ddc59c8cc880eb 0x3dda064c95512c2) (w 0x165c5ca40d98c2a 0x117c84940ff8e6a 0x1d4006899b0a9e 0x268c2d189930b26))) (q (q (w 0x2634119909680eb 0x268c03a80e3070a 0x1d606984d7132a 0x38e78a8a6d16b1) (w 0x15a2095c21f1745 0x379c0b989610762 0x31ac2c98637132a 0x293c78a8b690bce)) (q (w 0x1a84414882b14d6 0xf1c5e4842b0d46 0x26744c7837f00a2 0x4ac49c873312aa) (w 0x266c5a6840107fe 0x3314016412b8e42 0x1ccc54983c1068e 0x28cc05d89fa805b))))) (q (q (q (q (w 0x89408584cc829f 0x35bc16d8f7c8303 0x7be1e182e70856 0x27cc1ab801d1079) (w 0x250c14a80150c36 0x14741fa401d8362 0x144099869284b3 0x2940f384d5003a)) (q (w 0x6c414a82c10036 0x9ec3b989ff048e 0xa546ed860b04b2 0x4ea00ec1b1048e) (w 0x4e4028413b86ae 0x96638a80508273 0x142132c37b00a1 0xd34028427b86fa))) (q (q (w 0xa261448050852b 0xa2a156c357073d 0xfcc028428b86ae 0xb7e1ab8bea85b7) (w 0x142173cc4d00a1 0x36ac028434d99ae 0xdf667a805086f7 0x1421bfc3571ced)) (q (w 0xd5c09e439f958e 0xc5e18b8050827b 0x1c21d5c3571ed9 0xd5c01f407186ae) (w 0xf7e1ab86d4807f 0x1421f9c35707ed 0x123402843f589e6 0xe5e1ab839687ef)))) (q (q (q (w 0x2a0a20ac58d00a1 0x2a1c028448d86ae 0x13b61ab8f608983 0x14208fc11f00a1) (w 0xd5c30f41338266 0x3de07b805089e7 0x16da29fc69300a1 0x328c028435786ae)) (q (w 0x1460b580508b1b 0x5ae22a8b4312cd 0x11562a286e51809 0x27e22dbc027004a) (w 0xd9a2f4c9ff001a 0x1e8c45381192036 0x15e443b46179162 0x188613883668c3f))) (q (q (w 0x18962e285d70035 0x18c62f48005140d 0x18ce03f8c1513d9 0x1e6a326c8d91915) (w 0x109a327c74505de 0x22406b44278a26 0xcdc17489708caf 0x18fa174c3c7045e)) (q (w 0x10cc7f18ab12026 0x124c240811e8867 0x3792332c4c10c8a 0x17c1cf811f0e02) (w 0x47e2608493093a 0x154c12fc25f0f7d 0x27b41448139008e 0x14447f741398982))))))) (q (q (q (q (q (q (w 0x30d447742898a12 0x8f44c285110512 0xe7e6ec83b68513 0x1165898a4f0089) (w 0x124c27980350891 0x121472385330762 0xede27486c108be 0x11266ec81250955)) (q (w 0x5742558aff1231 0x39c44e389cf12ba 0x2fe417e8d130e4e 0x288a2a9c52f08b2) (w 0x2fe473888450506 0x246423e852f08b2 0x109a141c2fd0e4e 0x2112336ce851856))) (q (q (w 0x39c404a866d08fa 0x19be2978d130e4e 0x288c23e86791455 0x19b41c2866f1ce2) (w 0x344c393866f13da 0xd52336c3850a5e 0xa0e33680190506 0x19b64a7805d1225)) (q (w 0x3392188c7990621 0x19b42f3831100ba 0x2fe407e81211146 0x116417e8553163a) (w 0xd542f3847d1c56 0x641fb8de7185e 0xa0c3cc8e710a5e 0x57472784aa8033)))) (q (q (q (w 0x14bc68980191ce2 0x11f4742811c8243 0x57628c80190a5e 0x244c270869d03d1) (w 0x27b43998e630076 0x5740908a37129e 0xbf42a98bf9082a 0x1e6428c8e2b08b2)) (q (w 0x64141852f1a26 0x147c12d896c8077 0x153c3048035093a 0x398c23089e90022) (w 0xb8c3cc8dc50912 0xec141852f0e4e 0x642978d13012a 0x18e428f825a8023))) (q (q (w 0x1c9c17140198c6a 0x16f42e4801b0a5e 0x173c59c40118022 0x66c04a403b8b7e) (w 0x57600283248243 0x273c03086c51bc5 0x2aca0f4c60d001a 0x1594380817d0556)) (q (w 0x1c8c333855908fa 0x5f60f4800d139e 0x33f212dc3d318b5 0x2a941224283842e) (w 0xf405542459626 0xb8e23d8e668157 0x2832188ccf115ed 0xf1c03e43258716))))) (q (q (q (q (w 0x1caa03ec5a3058a 0x4b46f243f785ba 0x188c2f78056882b 0x26544cb82ef123a) (w 0x237c49f88b480af 0x13442f044619cf6 0xf4c2d5879a89c3 0x134c27a80168aa7)) (q (w 0x117c38b865b0932 0x237c49f85310e02 0x6a230c4611cf6 0x13a42e48e9b194e) (w 0x25404086c108be 0x1c5c230812f1cf6 0x178628a8ca689a7 0x125420e857f09c1))) (q (q (w 0x59423f85390ace 0xe1c3fc44e18102 0x39ec04a80811c6a 0x117c2308717025e) (w 0x85c2f98aa28a73 0x24c451b894f0aa6 0x1a044e442179432 0x8141c582168bdf)) (q (w 0x161419280fd031a 0x19420e801b0afe 0x379417384f500d2 0x25426984e10b26) (w 0x105438b812f1cf6 0x1344284853908be 0x20424c84610d82 0x1c5c0978e7b012a)))) (q (q (q (w 0x20424e845f08c2 0x4bc22f8e7b012a 0x2c0a034c4610e2e 0x2e4424c408187a6) (w 0x73c766412f88fe 0x14cc2988016831b 0xfec7ce8ea2802f 0x1ccc2f88a52839f)) (q (w 0x11bc3e88c10842f 0xb9e31181fb1112 0x3c42040c5ab0101 0x226c3be4415804a) (w 0x17344bd82c10036 0x24c4477894f09d2 0x894117821b1432 0x1a448989cf0466))) (q (q (w 0xf744f642c1841e 0x1c5c244846708c3 0x2864274842708be 0x13d634089a089c3) (w 0x199418685319456 0x1a422f88df0276 0x14cc44984e9084e 0x1c5c2a6854f0e02)) (q (w 0x13841608a1908be 0x3794276825e861b 0x4e40ea80d70682 0x1c5c00580891ada) (w 0x1064218820f08be 0x2e427484270582 0x23bc50c830d0e32 0x24c4108894f0446)))))) (q (q (q (q (q (w 0x4e6034891309c2 0x1fc04a8a651c95 0x1ebc05c8139015e 0x23bc18685c90e32) (w 0x24c41088223129e 0x2864274842709c2 0x2be10780691226 0x178209cc1251c95)) (q (w 0x18cc24a41d580fe 0x2e4666809d09fa 0x1ac400b409d8a2a 0x274312854d04ce) (w 0x117c38b88df0272 0x8c447782c1041e 0x89c498821d129e 0x2760348913015e))) (q (q (w 0x2be5268a6b1591 0x8462f9814b05cd 0x17645c9864518e5 0x50404a85550bae) (w 0x1c5c063808900fe 0x84450640c788be 0x244c22f81251d6a 0x28642c9809d00d2)) (q (w 0x343473742118b9a 0x244c75a8a0d0296 0x28642c9809d00d2 0x10fc48042318b9a) (w 0x84411880fd026a 0x244c2c985cd1432 0x846477806f00d2 0x118212fc5111451)))) (q (q (q (w 0x8442aa845f026a 0x2ac5bd4267818e 0x99c67f8a5b04ae 0x117c38b82110aaa) (w 0x253c25984a9018e 0x117c118854e8157 0x8c612f8a0c8423 0x3f409a89ed025e)) (q (w 0x13dc50c81390422 0x117c4a780ab084e 0x23bc03780691226 0x1532055c4b3018e) (w 0x13dc102837f038e 0x4d409b845f0e2e 0x4d417189ec818f 0x144458541c7824a))) (q (q (w 0x16c06381c68423 0x24044f682ab017e 0x16e0558125026a 0x3794055c5d9202d) (w 0x1c5c254805b0a9e 0x12341f2405b88be 0x137c4f681e50106 0x5c5bd865b006e)) (q (w 0x117c38b8ecd19fe 0x2fe02d86250aaa 0x1c5c491839716f5 0x27b4041805f08be) (w 0x16c3128555026a 0x2e4a02fc0bf026e 0x117c38b805f0756 0x4d44f68083026e))))) (q (q (q (q (w 0x16c3128555017e 0x17c38086c080bf 0x193202dc05b0c4a 0x176451b805f878e) (w 0x153407e89010b26 0x1c0409c8de503ea 0x273c04e845f0e2e 0x175c2ec8b92817f)) (q (w 0xa2c15589010aaa 0x2dec32d803705ea 0x2fe22f8717017e 0x153c6f28b630155) (w 0x117c38b80bf026e 0x52c2f981088157 0x1a44898eb5141a 0x14444a7806f013a))) (q (q (w 0x94c50c824f11de 0x2fe055805b047a 0x3f40e88e710461 0x28644a788ef017e) (w 0x16c129823d049e 0x16e03489130156 0x154c51b807118e5 0x42c037818b0f92)) (q (w 0x8440a040ab9226 0x42c037809d0156 0x1a4489805b1262 0x2fe13289a08157) (w 0x2fe05f80f718e5 0x231c78a40ab8156 0x179c1eb8a370aa6 0x28ac3938d111c0a)))) (q (q (q (w 0x117c26080ed0af6 0x14bc738805b1262 0x283475a803501fa 0x344c04a40c78156) (w 0x3ad42978035018e 0x47a055c0ab141a 0x117c46f80350276 0x13a4213805b00d2)) (q (w 0xa3a063c0ab1432 0x1c5c0638b451afe 0x31e0558a1908be 0x1bc04e8ea1136d) (w 0x164c03489130216 0x28dc1e987170a9a 0x16c49885331d06 0x286422f80c70982))) (q (q (w 0x191426c405b8156 0x17c46b140ab9456 0x13a4213849c818f 0x3b602d845f1432) (w 0x33608180cd1035 0x2834081c4770931 0x2e4c3228a2b018e 0x16c04e845f0e2e)) (q (w 0x18942c98a3701da 0x348c56c41098bae 0x28342f385f90e4e 0x29ac05580c71e2a) (w 0x4244988b59116e 0x27422f87170b26 0x2ae51b80ed017e 0x2aba063c217146d))))))))) (q (q (q (q (q (q (q (q (w 0x17cc52487cd00e6 0x33417d41098296 0x29343e8887d019b 0x26842918b8710d2) (w 0x25409a835d1d9a 0x31c2d589310aaa 0x108434e846f0902 0x1c5c3228b930cb6)) (q (w 0x27451789eb08be 0x283405f8a3700b6 0x244c07680ab1ce2 0x47e29880c780d2) (w 0x2c4c52781512079 0x3f408f80bf146e 0x496055845f19fe 0x62c0c2841505f5))) (q (q (w 0x27ac09287c910fe 0x283451b809d145e 0x1a448980ed1ce2 0x9bc5bd8cff01fa) (w 0x47a0e3c0ab08be 0x73c15941d18702 0x4941408f37118e 0x237c32d8dff2022)) (q (w 0x3b451b845f0e2e 0x49608f80ab1ce2 0x3f42aa8c5113d9 0x60c54683671262) (w 0x27ac0e889cf078e 0x2fc51780691226 0x39c45068a3701da 0x1a740e3811f0156)))) (q (q (q (w 0x1e345e441cf824a 0x43c36f8793178e 0xf1c0c1836706c2 0x73c0248381139e) (w 0x28bc4f581250d3a 0x244c0768adb023e 0x283451b81c700d2 0x27405f80ab1ce2)) (q (w 0x2adc34a81d2823f 0x31444d041258f9e 0x11cc4f68109026a 0x28bc4f580490002) (w 0x253c0a58dbd1456 0x244c0768a37023e 0x39c450680c700d2 0x1260558555013a))) (q (q (w 0x291c3e68023155d 0x8e2f9814b1492 0x169c3508bef1b9d 0x219c41f81248213) (w 0x1243dd81fa824b 0x28ac51b809d08e6 0x1a4489814b018e 0x3b408f894f0be6)) (q (w 0x1260558e71141a 0x43c51485091095 0x124011880f08de 0x49445f810917e6) (w 0x2fc02d8a2f13d6 0x52c7fe8dbd0be6 0x28dc04e811f129e 0x3b40558e71141a))))) (q (q (q (q (w 0x31c51580691226 0x244c05f809d103e 0x47c4a785f300d2 0x2ac7388a0d01da) (w 0x1263c187908047 0x65400b818d0ec1 0x2f420b847b16f2 0x1e0c80c87910532)) (q (w 0x186c02d871711be 0xa7401185d901da 0x50c0a5894f0702 0x2ae2ac80691226) (w 0x11bc44482b91095 0x2ac34a8a470fa2 0x2fc087805b013a 0x27b407680691226))) (q (q (w 0x7c01185d90aaa 0x2fc0388a2b09ea 0x2ae03489130046 0x212c237875f0ab9) (w 0x29ac44486270a12 0x2743e387d1149a 0x1c451580ed00b6 0x1a44898023017e)) (q (w 0x31e1e2903c817b 0x4c43ed83a71845 0x29ac3e18ab7036e 0x31c1b3880b1026) (w 0x3e5c0c580250042 0xc51789eb017a 0x2ac49884f5021e 0x244c01180711456)))) (q (q (q (w 0x1a404e80bf01da 0x2912055c0ed0be2 0xf5c2ec847707be 0x2ac5068eb51ce2) (w 0x16c034845f003e 0xf5a00fc023017e 0x16c22f8e710206 0x11bc20740ab8046)) (q (w 0x2f402d884a817b 0x3b40558a0d0b26 0x1ae456440bd813a 0x31e5268a6b0be2) (w 0x2f4284862910fa 0x28ac076809d0b26 0x2fc0558a0d00e2 0x2f603489130046))) (q (q (w 0x2740c280c70f8d 0x28340388a2b01da 0x244c01180bf0156 0x8aa081c14300d2) (w 0x219c69788cd185a 0x2bc2af8d8710fa 0x2be7fe85f10d72 0x3f40858ecd0a46)) (q (w 0x14f40a180bd0206 0x1d1404e8a2f13d6 0x2fc0388a2b01da 0x283403489130046) (w 0x13ec47740bd8156 0x17c43c88e2d0592 0x3b430d88df0f06 0x1a448980ab141a)))))) (q (q (q (q (q (w 0x8c2ec887d017a 0x253c0a583a28207 0x3b451789eb0206 0x283401180711456) (w 0x244c05f89cf0156 0x5344f3410380d2 0x6140c58c8b12e2 0x40c498810b078a)) (q (w 0x2fc04e89eb139e 0x28340348913003e 0x40e3e388290156 0x17c40988f110309) (w 0x27451789eb0216 0x1a4489801f017e 0x1f1c07680ab141a 0xa244a7410990fa))) (q (q (w 0x2bc04a814b016a 0x15c4295801b196e 0x142c5c4889b049e 0x188c716862711de) (w 0x17642aa83ed0be2 0x21f408181091262 0x27451789eb0a7a 0x28ac076874500b6)) (q (w 0x244c01180bf00e2 0x2f40558a0d00d2 0x6c06080b2815f 0x1aac04c823d0416) (w 0x3ce44a7873107f6 0x1ae461c8c231b82 0x1c5c2ec83ed0be2 0x6e204cca6b149a)))) (q (q (q (w 0x2fcc36d85a90996 0xc0c51c87e11132 0x1b741d388891106 0x308c09882f71906) (w 0x1f5c2f886b9185a 0x1e4c004880f1046 0x5340a3814b1e22 0x31c20c8a2f13d6)) (q (w 0x237c04c89310216 0x28ac076801f013a 0x244c01180bf00e2 0x2f40558a0d00d2) (w 0x260578a6b149a 0x1c451580c701d9 0x2bc0558a0d0046 0x2660348913017e))) (q (q (w 0x5dc61688851061 0x1e4c2f880b38d72 0x2640a681471e22 0x2bc5358009139e) (w 0x7c04e8a2f13d6 0x28340388a2b01da 0x244c01180bf0156 0x2cc4e7400980d2)) (q (w 0x1e5c535809d145e 0x27ac00f88970f26 0x1c45158a4d107e 0x242f38023017e) (w 0x244c07680ab141a 0x1c4515842f00d2 0x1a44898023017e 0x6a00fc0ab141a))))) (q (q (q (q (w 0x6c444d822b0ae2 0x3b3204cc7450a7a 0x2c04c80170276 0x1a426e84fd0026) (w 0x142c2c1884b0b26 0x38b431388ef0a12 0x7c43e86231a5e 0x283403880090bce)) (q (w 0x3b430d80230156 0x28bc04e805b017e 0x2603489eb1226 0x20cc5278ab700ad) (w 0x1cac45888a7115e 0x263c4d180751342 0x265c4c6891d045a 0x1e8c53d80d28017))) (q (q (w 0x188c6b088890dbe 0x2a009c6b9045a 0x186c0d889a30b56 0x7e0ae83ea8017) (w 0x3644277845f07b9 0x265405d87290ab6 0x12944cd40578022 0x17c4119867f0c4e)) (q (w 0x7c39588af156e 0x1c6020898c80b7 0x16e02b899700b6 0x26602d8b0f11f5) (w 0x34643538e471331 0x22bc55b82cf133a 0xf1c5b485970b26 0x26439988a7149e)))) (q (q (q (w 0x1cac4528a6b0656 0x263c00f8057132e 0x27427180fa813b 0x1c41e38b690b26) (w 0x7c2ac8239101a 0x265c39588a7149e 0x2474096809900ae 0x2bda02dc05b11f6)) (q (w 0x3fc1fe83010a16 0x7bc1ec84251a5e 0x17cc1e382211b42 0x267402d893900e2) (w 0x1e8c419801f131e 0x2adc4538a4f1162 0x15c4cb872b115e 0x293c04c8b590132))) (q (q (w 0x265c00f872b114e 0x33cc188401f80ae 0x2b7c2d3859705c2 0x2da46b782331f9e) (w 0x22c44198733078e 0x22bc55b88a514d6 0x265c038805b8e56 0x2664ce898f00ae)) (q (w 0x32ea04ec61301b1 0x33144cc40ab8bf2 0x14bc2c985510e2e 0x265c5ac891d025a) (w 0x265404c88fb00ae 0xf1c0384099803e 0x1d3204cc09900e3 0x1c6399809900e2))))))) (q (q (q (q (q (q (w 0x175c1be409984f6 0x142057c01f132a 0x2554057809d1672 0x146038801f132a) (w 0x265402885c506f9 0x24e2028c071003e 0x2674028807187ee 0x263402b8997131e)) (q (w 0x139c69d40518082 0x22bc4198ab7077e 0x1cd43958af31162 0x247417785ab0e9a) (w 0x1044c6823300a2 0x265c4c7809911f6 0x1464af874500ae 0x268c59484770a2d))) (q (q (w 0x26600f899500a2 0x265c4c7899d07ed 0x106020898d00ae 0x2b5c23b8c2f1081) (w 0x10449c809d0846 0x1c4c65480991b86 0x265429780511346 0x159200fc53d003e)) (q (w 0x2c6c04e801b0086 0x14bc4aa8ca91a96 0x10600f89a10e3e 0x16241bd875d1239) (w 0x7c4d08385131a 0x19e46f2899880a3 0x266c008899700a2 0x7c4d0852f001a)))) (q (q (q (w 0x2ca2028c0411272 0x9d4738845f03aa 0x1ae433c88951332 0x344cd8011132e) (w 0x10449c8385131a 0x10600f89a100a2 0x10426b8011132d 0x662020c01f1342)) (q (w 0x6ec3ec836301d2 0x3c7c5a583ff0fea 0xfbc5ba88c70f86 0x263c4ce864f136e) (w 0x1044ca8385131a 0x2684006899b0d72 0x10aa028c91d003e 0x231c41980450dae))) (q (q (w 0x18046118057919e 0x2d2c42940998e66 0x2641ea82bb068e 0x894069810b00a2) (w 0x26344c7899d123a 0x1ae40208995070a 0x7c4d0800d1336 0x2f24469827480a3)) (q (w 0x7c4d08385131a 0x1ee204ec5cd0e66 0x27435080570fea 0x186c29e898f133a) (w 0x1044ca80990362 0x344cd8385131a 0x2a4a02bc01f1342 0x1ccc3d18b4b1182))))) (q (q (q (q (w 0x2743fa8cf8815f 0x2dd41a388c70802 0x26402b83630f36 0x344cd86b9015e) (w 0xe144c68041132a 0x26744c7801f1342 0x15441a983b080af 0x173438688a112aa)) (q (w 0x236a04cc01f1342 0x3f402b822f11a6 0xe144c680d30132 0x1442e6823f0c6e) (w 0x23ec00f89a103ce 0x15e1c589a080a3 0x18da028c051003e 0x228411f858d0762))) (q (q (w 0xbbc1e383530b9a 0x1c344aa80510a96 0x7c4d08385131a 0x109c31a40518e8a) (w 0x1dcc2e5809982fe 0x7c4d080510072 0x26843b980988073 0xbbc2354051803e)) (q (w 0x2634006899b11a6 0x2b8a04cc9a3070a 0x1444d1809904ea 0x1044ca8385131a) (w 0xe449c801f1342 0x7c4d09097041e 0xbbc28e85d480a3 0xda421282750a96)))) (q (q (q (w 0x233c41984030e1a 0x268c020899518f2 0x7c4d08385131a 0x26423290928133) (w 0x18dc31c87730bc6 0x344cd853d00a2 0x268430d8385131a 0x14601c8939003e)) (q (w 0x85463c84031a29 0x17344d1891d05de 0xe449c80510b96 0x7c4d08385131a) (w 0x340a01cc041132a 0xf241de80870652 0x189c28587ff01d6 0x146116882910fa))) (q (q (w 0x42c1e28b6502ed 0x1b7451c80d30ffe 0x29345358c230dbe 0x4c2d4859900a2) (w 0x344cd898f133a 0x26341168041132a 0x4e00f89a1070a 0x7c4d0880d212e)) (q (w 0x10601c89970082 0x268400690931335 0xdfc5fc4051803e 0x1314028845f01a6) (w 0x1d4020891d0bb2 0x7c4d08039132e 0xd5c0098d8c8073 0x1c8470580d3132e)))))) (q (q (q (q (q (w 0x23ec22f80390bce 0x424c00f89a100d2 0x7c4d0800d1336 0x7c76e89a08027) (w 0x18ac316858e8083 0x4c03a89970082 0x4e01c801f1342 0xe64d0800d2121)) (q (w 0x4c4cc401f803e 0x14942c84013803e 0x91c00a851f132a 0x11ac4b8893911b6) (w 0x168c4cb88cf1066 0x3c544638a4f16d2 0x162c84b80131326 0x564c6867f1342))) (q (q (w 0x7e1c2867f1341 0x22443344015802a 0xee4149846f06ce 0x1d9473f856b04de) (w 0x1c0c38086410cbe 0x248c355845b0df6 0x24e408981730192 0x295c1fd840301a6)) (q (w 0x382c4cb86b90466 0x263433f89a10e3e 0x26544d18711003e 0x4c4c9801502ba) (w 0x5633f89a1212e 0x344d082331475 0x7e00989930b46 0x106009830906d9)))) (q (q (q (w 0xa1c53586cb0ed5 0x265c39585a3114a 0x1ccc184899502b2 0x344d080411346) (w 0x762020c0131326 0x1f452682190236 0x7c45388a5154a 0x5644cb872b0016)) (q (w 0x26541b6815d0a4a 0x4c4c9800d1342 0x116c1aa400b931a 0xdc41b584931082) (w 0x19144aa8bb5084e 0x148200fc47d0e46 0x1d6427c80370a02 0x1462318d510932))) (q (q (w 0x21041da81cd06d5 0x1c8c3228c2f00a2 0x14600f847d1bc6 0x544cd80410016) (w 0x1f41a5807080fb 0x2c23e801f132e 0x344d08041131a 0x263c4ce80151336)) (q (w 0x11f41a58d888017 0x2c028801f132e 0x44c7a2833c802b 0x1152028c8b10f46) (w 0x196c32e844f04de 0x543fc40718226 0x1c7c267856880fb 0xe2c23588fa810f))))) (q (q (q (q (w 0x26341e381731272 0x21c0698099870a 0x179c38080878ad2 0x2d8400a899b0016) (w 0x27603e89a10e3e 0x266c00585e7010d 0x268438f8b61002a 0x17e44cb401580fa)) (q (w 0x2e4422d89390916 0x21e2f3812f15ae 0x301c1c98037091d 0x3b3a059c4630e16) (w 0x2cc3308b39006e 0x21c225846310ba 0x27400a85370a6a 0x255403e89a10e16))) (q (q (w 0x13c200ac00b0bce 0x5646cd40378026 0x264c00a89950016 0x15e02b807d8026) (w 0x236c19b822f0255 0xe144c6800d11a6 0x5742f3805711f6 0x1d44cb823f1326)) (q (w 0x4c1b6807d1342 0x544ca86031272 0xfc431b40578016 0x2b045f388fb0486) (w 0x1d3446088bd1066 0x15c48e82ef0b62 0x265c30187331272 0x26841c28075131a)))) (q (q (q (w 0x26541b6815d00fa 0x264c00585e7002a 0x317c0ae400b8026 0x14dc0b6856e802b) (w 0x2ee44d040578e4e 0x3b5c415820c80fb 0xf143a882450c46 0x164c4c7899d01a6)) (q (w 0x5e464a891d0466 0x276009800b1326 0x2a9455b8037183d 0x22c445388af0fa2) (w 0x247404e89a10e56 0x4c4c9823302f2 0x12ec0888b98806f 0x1be204ec5410a86))) (q (q (w 0x15a2059c5490976 0x274291872702e6 0x188c4ca85e70bea 0x2adc77a86291936) (w 0x229c4578939154a 0x263c4ce872b05ba 0x8cc00585930c92 0xc4a04ec0131326)) (q (w 0x17e404389390476 0x164c0f580f911b6 0xdc2ed85c70466 0xdb435c871f0016) (w 0x344cd80750026 0x322043c09d1342 0x21c201893902e6 0x1d41b685db0e3e)))))))) (q (q (q (q (q (w 0x4c01b809d1342 0xf1c13d40378016 0x3242ed89a316d2 0x57c00585930e4e) (w 0x3b043688ed880eb 0x2adc03a899502ba 0x22944578a4f14d6 0xfdc3958939114e)) (q (w 0x263c4ce838b1342 0x2c2c980131326 0x9ea03ac03711f6 0x229c3d18aa51462) (w 0xe2c4d0872b1162 0xdc47d8075123a 0x263201bc0131326 0x1fe203ac0370a76))) (q (q (w 0x268403a85f10082 0xde01b898d070a 0x231c527858b16d1 0x263400585931846) (w 0x1ccc006899b070a 0xdc4cb81591342 0x106009899302ba 0x14945528a4f005d)) (q (w 0x44c069402f82ba 0x33e41c58bed11f6 0x231c52c8d090802 0x164c324898f005e) (w 0xe144c685250016 0x266c35c815d0e66 0x10430085fb001a 0x4c4c981591342)))) (q (q (q (w 0x1fe2017c037132e 0x265c0178995003e 0x34c4d04041806e 0x104c2f540418082) (w 0x1d140098993123a 0x17442e08f7680eb 0x21e01b89970016 0x3dda04ec02f0a75)) (q (w 0x50c2e785bf0ada 0x263403a86a91346 0x164c48e8c95013a 0x2a9445887d10016) (w 0x23ec39588a7149e 0xbc4ca80131326 0xb7a03ac037132e 0x264c2e989a3013a))) (q (q (w 0x265c00585930026 0x27602088fb006e 0x9d425b8d451081 0x238404c8d5f1bce) (w 0x26344d1862b044a 0xe1438f80a916c2 0x27448e80751342 0x4c4c988fb0082)) (q (w 0x265400f899b0016 0x4e01b8997005e 0x164c03e401f8716 0xbbc4d1801f0016) (w 0x21042318e5c803f 0x106289856d02b6 0x173c2df803b1eee 0x4c59b800b12aa))))) (w 0xbc4ca8037132e 0x77 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,16979255381),(3,548888),(4,136354811519096),(5,125908846706728),(6,2040039),(7,163),(8,15101255893),(9,125905356914728),(10,391859901187743773),(11,117112150016204),(12,633893310382813289848211996824),(13,14631420108),(14,76472860080309007312625748),(15,9298190443028673691688),(17,1135043460908884088),(20,10773348923201055662093),(22,7708078258233201654265702477144070),(23,125905356382248),(25,1013430876330262687),(27,125905356464168),(28,92367030624296),(29,139103590219816),(31,1139537709519003701),(32,4645228937241311596345554510069800),(33,626464763342024317485643481222),(34,126035128867268016761905172),(36,5132063717202626471055029488074909),(38,37783396452457892075003929),(39,86441664369572614550798343),(40,113945870675636319288590361),(41,1139537164662710374),(42,3136266277243238670357),(43,122060220711059),(45,7707625170971373296140291330711577),(46,28412155107918484628250644),(47,37782326356629839856009236),(48,125357211459648),(49,113260906021007),(51,1040451373978804359),(52,15369674905),(53,876630),(56,6896781910058950629535139049676825),(60,2398346968101550194705),(64,4612122915423555682333),(66,1121517267924459716),(67,1031437575641079848),(69,5903665252851260752018),(74,9798992004),(75,138555176222816),(77,1842030526073356337),(84,139104932864215),(85,210013230948383),(86,130302598054029),(87,6267574085787558647063809985314869),(89,56497869158019043824793587025449263124),(93,139102516093015),(95,136354810757172),(98,515045321926098099812703469702),(102,479164098140097501676431540513022643798041),(103,1445708812538994720),(104,923325345322639495),(105,2039860),(106,4612172442924828844057),(113,4612149942521629679645),(120,1040449725718085768),(122,4612122915425703338009),(123,15504023604),(130,436884902009806879),(134,2028468767024467566144278549995545),(138,210469454010749894714980565017),(142,1040449725516628100),(144,716158662817661060),(145,9335065929424986906758),(147,127008761372807),(148,8301958157964865118341),(153,86321663098932),(155,117108525670452),(156,125908376854675),(157,5756068780064155664437),(158,954848893111279669),(159,119687567112829833253822501),(160,1116968032187777040),(162,983009019136208714960300400665),(167,558512881428783188),(168,940927525594490895379565289492),(171,9335011857088776478873),(172,123703179010133),(174,8322211925),(177,136354475483232),(180,37783433354950489970221076),(181,102770058316503180099354629),(184,63473172402019598830568598410757619756),(187,14906410421716555046944),(189,188022595969046),(190,1040455223410688064),(192,96725429056282854917644313),(196,15436029993),(199,544971293066518553),(202,138001461330070),(203,1062976521022120100),(209,986374640124461203),(210,15301247017),(211,9224385467181551575197),(212,125358687854678),(213,262466260059102798556430442500),(214,626464157218677831915835392145),(215,1004404982089474194),(217,309517049934625066598818816032),(218,136349710483520),(223,9445746397716004724881),(224,711647910324084761),(226,16980385985),(228,1040449725516685447),(234,113812608000135),(235,138552828133500),(236,12544348973407935283220),(237,117108525670534),(241,3726535066004918345753),(244,8523409194579947683904),(246,3252503),(248,381133865048022566926482073413704879431705),(251,14429642884),(252,210015110176847),(255,1387141674538803220),(256,4612122914324513988633),(262,6490633545776819385620021253677088),(288,716156463458975889),(290,15384998935372755279892),(300,16980549684),(301,14020088513048594522141),(302,218259904036963),(304,29319845709404375378812948),(305,1121517267924459668),(306,1384500),(308,968380034703474847),(309,4612231013362437890068),(310,4612077867332318519321),(313,28412155116929533650272276),(317,1253428),(318,10773348923201055662084),(319,250083535267882063511752671273),(321,1585320401322631197),(325,774711505958502453),(326,250093206785087918140614320157),(328,1040424430776098903),(330,1466420),(340,1035923583082487942),(342,1116998271979683893),(351,14352044306644888666156),(353,16710631448),(354,4612100396326712680468),(355,307041168638461097597651427356),(357,8043739796118229385349),(359,114860939934234693262360653),(360,14942245541958624911366),(362,126458064961577),(363,102266259734690),(365,139100905775156),(366,113945723088179528672485407),(370,14020912673427523215380),(372,37782916652440197487820817),(373,11400650854581838192669),(374,37783027531083367066320942),(376,9445746396065931976861),(377,9298280532616561729728),(380,9335178530960543686844),(382,123709353992340),(388,118210453372968),(389,1040435979473903751),(391,517249969381982002508687944186045084901422),(394,66196547783641049131622548),(395,626466576951911978840079106100),(397,68010157747890537482051728),(399,2251609936497299061378097418289205),(400,118211392823449),(402,117658012811350),(403,8301998720047989596184),(405,1720443783642538031),(406,11806208974138261053457),(414,13909259409475521249305),(422,1098981674178478132),(423,130857387671767),(429,37782916796576829731733536),(431,1866130252360779871084523250941964),(437,1108012517094457479),(439,139103724937421),(443,756691606937436190),(444,609133602755144512689226924182),(454,1139537163924217958),(455,9298280535365206507668),(456,9298258017367942111428),(458,12617996332615759814681),(463,74961518342852483327508600),(464,139102919499972),(468,126035017979635242799349786),(470,32038895686787773401235486),(471,123709488226466),(473,1139547059529613432),(475,567044548187584237018620821557),(485,7748189982017836973216184903639070),(486,126458199195689),(493,19647332230744382502076436),(494,13960249479),(495,5756068781163868618805),(496,1135045110847455431),(497,1139514621251829917),(499,1711436586065436741),(500,16040648878),(503,563000535318634528),(505,626465669888815046177879900213),(506,1139536064345776180),(508,123709890871453),(517,1126006022332702874),(518,11363577191111498047513),(525,210014908571679),(526,139103053717710),(527,529902414494705247877689942041),(531,15101280465),(534,139104663568484),(535,136352394838119),(537,77380403053824951515848824),(539,1108012517094178982),(541,1117018059967356969),(543,3579082704007037354001),(544,122105418914195276265070624),(546,114859316620756203868667949),(547,563006585048907836),(548,66498779315106999467942022),(550,8412728730129971986462),(553,77380587633871626241220818),(555,1459221259950268420),(563,1099002018432000147),(564,9039760383413524357277),(565,4612149924927161753625),(566,69219305207690767400976544),(570,1468229558850871302),(577,9445746396066267529375),(578,8449622216635707572360),(579,11806479192864413949969),(580,123709353599109),(584,7600977380114030616710),(593,15436030059),(595,15053020595190753755202),(597,923326993851793540),(599,1031448573777313925),(600,932334193106534532),(602,1139535514053419196),(607,539806844529100956085009957009),(610,139102516387973),(614,96725429056282854917668884),(617,125909182619801),(618,7674566198024459092103),(621,9445872510600736366805),(622,1035950524204638342),(626,4612149942521629999184),(628,125909182669013),(629,139104932782273),(633,702645114753835061),(637,67101729398243836627697809),(639,4464548950739721256985),(646,102762716512365694136131604),(671,76472859846120726573711412),(682,1031445275242373267),(683,1130537661654278292),(688,1139536064413335652),(689,1040455223410737285),(691,122060220711062),(694,123709488226454),(698,13909299949570896601113),(700,1531276106215890964),(702,124826092304153396034289690),(704,1121518367436087494),(707,56497869158019043824780075128464867353),(729,64987105338097116107686033),(731,841892317138354110433968857093),(733,1387137825576951828),(750,846825344332520096550850584658),(751,67102393467518591576449166),(754,6936846558568276579038940627583052),(756,116556286443604),(758,12986944727639021322271),(759,126456722620457),(763,12986944721041146249247),(766,1540281106178498585),(779,1697903792789823493),(780,123160269267102),(783,462801633230767016998571444031535125348372),(784,11363464594522804396052),(786,121510330744989),(791,8301899612812734611484),(792,9335088446873300566118),(801,66526158282805),(803,15436906723),(805,1031444175731146949),(806,309512817513543179895493099540),(808,4612077867333123825689),(810,1139534415213011092),(811,7674566190327676371077),(812,210015110283311),(815,129757741613220),(821,13023815693936053395461),(826,130857387475110),(852,10330469431197724491796),(856,7563885733583007129735),(866,131407009210574),(868,16040706222),(883,10330559516384881221654),(909,9150598488138068787264),(939,1139547610023633044),(942,436884901539864605),(964,1769950938648330244),(965,1035951070872805472),(968,77380587539282836839481501),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,123709488275615),(973,15385147558008749203476),(974,8486204919017993150497),(975,1878069769794920477),(977,3547445),(979,1873533183275270176),(981,28412155116929533650141204),(982,3318025),(983,9150598493085333971064),(984,563003284097769503),(985,3350797),(986,3547409),(987,1769972931565568044),(992,25994340227052891329839108),(993,3514653),(994,3350807),(997,1950091627557322772),(999,3514649),(1000,3547417),(1002,3219739),(1007,139104663568468),(1008,3547421),(1009,3383583),(1013,3219749),(1014,262473513614020486333089488900),(1019,29319919527907518755242016),(1021,3547433),(1022,2515281263158786803703400460992540),(1023,14942340130748496445506),(1025,127008022667411),(1026,1819512527466643500),(1028,3252549),(1032,11806208975238309601309),(1034,51177427936563469212387987540404125700),(1042,11806479192865823432752),(1049,3547457),(1050,3318085),(1051,1860113650837889111),(1052,3318087),(1053,3318109),(1058,15436906617),(1060,9224480056518695886995),(1062,11806353092076122742801),(1066,117108659953811),(1068,126454038732824),(1069,869296994543485073),(1074,1116976830026424440),(1075,3514711),(1080,119688268305299409180672066),(1081,138553901154345),(1083,2150173131189928875084353894891550),(1093,76473007681313984837451938),(1095,4612149924927296208937),(1098,495449289687171103),(1099,1540282755445891091),(1100,3481969),(1101,1139536613564719249),(1103,1860053722890649650),(1108,3121529),(1109,3449113),(1116,93091826302137192954470420),(1117,1117012568181407864),(1121,210010882072623),(1122,1139533859148005463),(1129,1013431976714281105),(1135,15369674915),(1136,37782068102212808392048669),(1145,299611715862578624195939508249),(1148,4612231013362102345748),(1153,1116976830361927800),(1169,139103590695117),(1175,14647097636781151133702),(1178,123314344747336099095494722),(1179,1013431975707672733),(1200,1108005919286091926),(1207,8301967182756440096913),(1208,1441187618913198097),(1209,1035920283473485848),(1216,2211045119104011747347490360803356),(1219,1139528917520195732),(1224,1531274456545263635),(1231,8523395679381877997718),(1236,1531274456545533971),(1243,15790975927630359339028),(1246,1153045213960839328),(1258,11806479192865823432745),(1262,138553766936697),(1264,968378385436033183),(1270,1116972980930379896),(1285,981902380337037398),(1311,309514329740841444447195701270),(1312,210015110283326),(1313,1540282755446382614),(1317,11363577188362718978073),(1318,3383639),(1319,3416445),(1320,1139527817807241369),(1321,37783433354953239219109920),(1324,210014909030462),(1329,1540282755446104086),(1332,1531274456680013844),(1333,3383679),(1335,4612100397426224365599),(1337,995412629462950021),(1342,1711436586065633372),(1343,16040706191),(1348,127008962560166),(1350,11363757328497979400217),(1351,3121473),(1353,1711436586065240109),(1355,4058720597062372016160),(1356,1108009218089869462),(1357,136902083084328),(1358,140754200477909),(1359,176479804309566),(1360,3449141),(1362,3416405),(1365,69219231389185426411004063),(1366,1026943871618064480),(1371,3514721),(1372,4501469476429635403846),(1373,1139527817807241364),(1375,210015110414430),(1376,3449173),(1377,1866192158128120523177374324523020),(1381,93092785694959711948185629),(1384,11806208975237504294929),(1386,210015110414398),(1388,1108007568553975958),(1391,544971293066657824),(1396,462804790350093481308189430282135533568004),(1398,139102516387987),(1400,8302025743298779676831),(1403,262470492037476332793191841836),(1405,968383332164452484),(1408,1139531666433941652),(1410,1026906485067948060),(1412,633901773675207329297907171490),(1416,13758939272),(1417,3416373),(1419,1153060607593439420),(1421,1108003719927292039),(1423,125354527105048),(1426,3137857),(1427,4058707070319363227680),(1429,3514709),(1430,1153060607593250925),(1432,15384967400829514850324),(1435,1031448024155627655),(1436,981902929958592674),(1438,210013029646387),(1440,4612122915425703477313),(1447,76473782561670216627486877),(1451,30527775292244086355132436),(1454,7084252354570109820981),(1456,140754200477925),(1459,720660063086346385),(1460,208915598639164),(1461,1026913084218744856),(1462,2535576055185145854442073225543724),(1463,208915598770236),(1465,136903425425432),(1467,4612077867331848757265),(1470,3449175),(1472,841892317581220102634742194196),(1474,1098996520874180756),(1479,210013029818447),(1481,9298258017367942070468),(1484,32040223973969267557703684),(1485,1139531116677685405),(1487,11806479192864883712025),(1494,1117016416672743440),(1496,4612122915425703395350),(1497,68725181423645),(1498,127008694296791),(1500,68727597662268),(1501,13023838211936069525533),(1502,208915598770268),(1505,19647332235247982129446932),(1508,37783433354935644281241632),(1510,4612100396326712680473),(1513,1585381974309830688),(1514,1711436586065633340),(1515,136903559659584),(1516,138553901154425),(1517,9187478468785342161058),(1521,549697972062271710891632468118),(1526,37783433354950489835978772),(1529,14610298737421724516418),(1532,1121517267790217412),(1533,56826413324834500674486412),(1535,609140252142318315476731732115),(1538,11363577184513824161817),(1542,990909030036832393),(1545,1751936540138848260),(1549,1585320401322631193),(1559,14430027923),(1560,1117010915222388856),(1561,1040449725718372514),(1562,477898356109135971996419629198),(1564,14094852763865636397081),(1566,7895909108658213396501),(1567,544983388029968409),(1571,5131994375935777747448446611333268),(1575,9003042556540749947013),(1577,558512880086581315),(1578,127008962699430),(1579,7637672709877039988872),(1580,15503999111),(1586,12544240880419606929428),(1589,262472003526792244406432153644),(1591,6896266878942124191754822730432516),(1593,136354877866025),(1599,1720443782971244575),(1601,15053020599039849799746),(1605,1441187618913329184),(1609,9150454357554480742416),(1611,16644866089),(1612,1585320401255530525),(1613,1585320401255964704),(1614,12986944727088862855199),(1615,29319919527918514005606420),(1620,139102516822221),(1621,9150589481488032718968),(1624,7674638256169058181253),(1628,1585320401323008032),(1634,208915598712892),(1635,208915598762076),(1637,1711436584052031547),(1638,614081130122138649675026276472),(1640,208915598712924),(1641,9150553421901131186296),(1642,210014908588079),(1645,127008492937429),(1648,10330559509787811454981),(1649,544953148775759880),(1652,25636462686),(1654,130857387704535),(1660,37782953658532082238308398),(1661,12544200348019135275027),(1664,127008023158934),(1672,9150584977888807780472),(1673,14430126215),(1675,4501428928088392564768),(1677,77379554490089513927573649),(1682,74961333834901890245099640),(1685,127008023117960),(1686,1117019159478968361),(1688,14942340134597927993410),(1691,15532302638996890222600),(1695,29319919473846178935898120),(1697,1441187618913247257),(1700,127008492937366),(1701,1108003719927685279),(1704,13960265861),(1709,29319919527918515347783700),(1711,14899929223),(1715,16040730798),(1716,1139537714687279268),(1723,1153045213557809305),(1730,9150292209824074612856),(1736,15302197369),(1759,68727597809726),(1761,1098999269653364869),(1762,1121517267790217349),(1765,10330613559580208341014),(1772,120960574529669),(1774,68009715161149554038136982),(1776,1013430876867518624),(1777,130857387729111),(1779,14899929235),(1780,11363577191111095369757),(1789,14647165178680061501444),(1790,127008962683044),(1794,1108003719927685270),(1795,11363649242107862130708),(1796,36875853429412795251048468),(1807,74357461301979076927676551),(1812,188022998622275),(1813,139102651064525),(1815,1139528917520195737),(1842,62871706577752443885592712),(1848,125908847091925),(1849,1107983376009314367),(1855,968378385436033174),(1858,990909029970133125),(1862,1540278906819698713),(1874,544953148775776276),(1882,125908511531156),(1887,1720443784045273175),(1888,1720443784515035223),(1891,4612149924927296208944),(1897,15906668685),(1899,1585320400853245984),(1906,127004264505479),(1911,1441187618107940889),(1913,15089914069593136472110),(1916,114362498097297),(1917,4612122914324849532953),(1920,1153045214430224529),(1921,62870046285209169761992837),(1923,15385134050507730640915),(1924,1387177408666705956),(1925,56494056015493839417948360825565659140),(1935,1819512527936544812),(1939,10330568516986596392967),(1941,8296352310013454361379438493581316),(1942,14094852772111974023247),(1948,945862663575195233759448121438),(1949,210023566073950),(1951,67103020796430335752716433),(1955,1711473419906539573),(1957,247614304797877565876598923268),(1958,11363649248705133256724),(1970,11363433064927097757716),(1971,2662693),(1972,1319609671501783044),(1980,14020088505352482988085),(1990,1040445877025013896),(1994,53199193144132843315757192),(1998,105014904504479),(2010,11363649248705133297709),(2017,210014908694575),(2022,1000371018179327175831285407797),(2023,14094753691269427855407),(2025,6247705145132758223095811149037572),(2034,9150598490336890331256),(2035,6247705145133200958469876819853316),(2040,1657454962382864432),(2055,1035945575193837702),(2060,1153060608197492941),(2064,1134994527406293116),(2066,2535563671855448907461402672087084),(2068,563003285574426644),(2069,1585320401322582033),(2080,9335169517714511872120),(2085,136352394838056),(2091,15827743311141397766173),(2095,3579091711206292094993),(2097,136904633532440),(2100,126458870366249),(2105,125359358943328),(2113,127008962388143),(2117,15436906537),(2119,1585320401457242144),(2126,33551602609415338357899308),(2127,126454038077464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2625242 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc4ca8309003d 0x2ce4020401f8076 0x7c2e885c1010e 0xbc4ca8013166e) (w 0x25540058037132e 0x26646c880388017 0x4640b5400b8016 0x1b741758de88027)) (q (w 0x26dc59585470dca 0xbe3088d1a803f 0x78201bc6091175 0x55c1d940399da6) (w 0x2daa01dc98502c2 0x25ca020c0f704ca 0x39fa020c04104ca 0x1d60ba82a3082e))) (q (q (w 0x2a03ec68b0015 0x168c2f4408784ca 0x266333800d146e 0xe24005800d0799) (w 0x7e08b801e813b 0x27b205ac3c50f55 0x41a205ec15b02ca 0x2451140c1801a)) (q (w 0x3263438a1c818f 0x14bc71580431671 0xc0440a404388fe 0x20cc3d184250302) (w 0x3a9456f88b10096 0x42c1e2872b19c6 0x23bc0ac88e281b3 0x147c26a40e991ca)))) (q (q (q (w 0x234411988e681d7 0x8bc11a890881db 0x253c10d891281f3 0x24c4112891281f7) (w 0x40e07b8b0481ff 0x24b203ec26500f9 0x99400586830206 0x9ec06980ff044a)) (q (w 0x42607b8b6a8207 0x34c07f81030081 0x104489410384f6 0x23ba020c27b01a6) (w 0x34c307807d11a6 0x40c2e98041045e 0xecc09b81ac80fb 0x34c03e868b11de))) (q (q (w 0x10411782650016 0x1f608182c90ba6 0x22943558a6b1e71 0x182c0ac872b1416) (w 0x13ec00e86b90bce 0x174c07483b312de 0x1aac17c401d9f3a 0x3774151801b032a)) (q (w 0x7409b8315188e 0x5bc2e982db04b2 0xa547ce830b00a6 0x80c0e180ea803b) (w 0xc5c1fa80e90162 0x767ce816f003a 0xd340ef803d0241 0xb6c12c81330a7e))))) (q (q (q (q (w 0x1d45f140e98ba6 0x3a40b7801d0c1e 0x994107807d052a 0x40c020822f01a6) (w 0xdcc102401d801e 0x22425840758412 0x66c0e580d709aa 0x184405c802f00ea)) (q (w 0x195c255402f8a3e 0x4cc0ee819b03fa 0x6c31d80a50d62 0x147c178802f07f2) (w 0x1df40078103041e 0x7620c801d01a6 0x34c00e868b11dd 0x10411782650016))) (q (q (w 0x2ab407b878a803b 0x104119801d1432 0x25ca00ec0d304ca 0x9941bb821b0212) (w 0x9ec069801d01f6 0xbe1c4800a803b 0x39ca020c2910015 0x57462940758e4e)) (q (w 0x3a60ae814e80fb 0x3b2075c38d0c61 0x2d040ae40ed81f2 0x40e09a82ca81f3) (w 0x572084c71309b5 0x237c23640f581ea 0x3ce0798bfe8237 0x121208fc8df1115)))) (q (q (q (w 0x1af4176412191be 0x1161e38044824b 0x3f3a095c1b302b9 0x4442db412f8e66) (w 0x7e1e9801e8223 0x415a098c39d0015 0x1ccc12d88bf0a4a 0xe64005413382ba)) (q (w 0x51e1c0800a826f 0x2a0a7c3390015 0x24c005408f811e 0x20e041800a8127) (w 0x2a0abc3870015 0xa6c005415b852e 0x5ae150800a82cb 0x2a0b6c29f0015))) (q (q (w 0x234005416f850a 0x2e15a800a811b 0xa2a0bac2ab0551 0xaac1a1417f8556) (w 0x63615582ac8307 0x17b20b8c68d02e1 0x109c24941958b2e 0x196c17a817e8333)) (q (w 0x5b4339417f8cc2 0x22a402d41ad8e4a 0xb941d6405b8e56 0x61c01283648367) (w 0x120454441b7821e 0x2f644ee868b02da 0x71e3728c6e8387 0x72e2a284c308ad)))))) (q (q (q (q (q (w 0x25425683e11091 0x37f422f816f1726 0x315433881d70e2e 0x1a2c3928a890c8a) (w 0x1f2a0e6c9dd17b2 0x36467188b1004a 0x36608583c50e56 0x70e0b681c30399)) (q (w 0x1e4a06cc22501b1 0x1f020e6c2d11322 0x9143e4818b0096 0x2b0a0e7c0e50226) (w 0x9c010835f0dca 0x2a845c04021804a 0x73c0dd87dd1582 0x9143e4818b0042))) (q (q (w 0x340469640258226 0x2de05b85de804f 0x316465880570129 0x378c36284f90a06) (w 0x272202bc47d0c8a 0x73e006890d0736 0xe7a01bc60d006d 0x14bc2ec8abb1a26)) (q (w 0x27cc307894283a3 0x37c02c80da83a7 0x137c01e866280b3 0xb5c0d08094807b) (w 0x241206dc2a5054e 0x3aa0d0c9150176 0x7762ac803f0176 0x13e41b58d510129)))) (q (q (q (w 0x1c8c6f186450d8a 0xd241b241df88fa 0x29cc6ec41018202 0x44c75a89f483d7) (w 0x5ac33a41ef81fa 0x5bc257416b8902 0x370c1ef41f58c8a 0x7f640181de83f7)) (q (w 0x5fa101c6e90a99 0x1ae4057417f8e02 0x58e1c58162840b 0x2a220ffc3c103fd) (w 0x5fc5fc420982da 0x27020bfc70d08be 0x184400d4211838a 0x16f421342178906))) (q (q (w 0x129a10cc63d0c72 0x142c2fb409b8136 0xc47b48fe68457 0x8c62a185450b42) (w 0x95e22b8f6704f9 0x242212cc42715e1 0x2c4400d416382c6 0x8c6632823084b7)) (q (w 0x25212fc11304d5 0x1fe044807f1bce 0x3b5c1158c9d03e1 0x7c62d38cb88113) (w 0x764ea801d0851 0x9962d1850d04d5 0x6a133c3c11995 0xf1c5ae426b89c6))))) (q (q (q (q (w 0x303422483de84eb 0x124c033808d09a2 0x116423e8d010932 0x22e43b84067801e) (w 0x1d459e427b8ed6 0xb1c1b24075868a 0x55c489427d86c6 0xd1c1ed4281805e)) (q (w 0x2c9c285809a850b 0xa143d5831f152e 0xa260188b98850f 0x1332145c131121d) (w 0xa22147c8330f46 0x2c4c59883671e9a 0x2bdc77987a70513 0xa142d08595126a))) (q (q (w 0xf8c59686da8523 0x20bc17f86bd1132 0x187410682910136 0x164c14382850bea) (w 0xa4600785a10b2a 0x32ac1bc87051cfd 0x1c9c3c8901902b6 0x56e00781731736)) (q (w 0x5b40d687031cfd 0x288c33c8a2b08fa 0x100c4a7817302b6 0xa04089829107f6) (w 0x186c20c85930f06 0x96a0adc9eb145e 0xec2d98b9b0642 0x5044778913129e)))) (q (q (q (w 0x56c11a82330442 0xa24415403b801e 0x1ffc57b8ef302ee 0x56e2d08595126a) (w 0x27fa01dc02f0075 0xee017803b03a2 0x370c65580431a49 0x24c43ae894f1c56)) (q (w 0x31a021c00f0a5e 0x8d651580c78cf2 0x16943ef804313fd 0xbc01d85931262) (w 0x6c32380f28077 0x38147158e710087 0x3ce29783df0276 0x344c12dc8550129))) (q (q (w 0x164c3d8894f1bb2 0x27fc29785ab1262 0xbc01d8a370b46 0x253c66980268077) (w 0x8c6ec8a23020a 0xf1c3a289ff1262 0x252c33e8948804f 0x352c309801a8523)) (q (w 0x39c422c87b10522 0x342978bdb010a 0x27da148c00f0e3e 0x10643c0868716c2) (w 0x1c7c30d82910e8a 0xec2d185ab004e 0x185455540278b26 0x9c0e88a368523))))))) (q (q (q (q (q (q (w 0x2421d42939262 0x2c040fd8d00852b 0x6c4389852f02f2 0x7ec14a8a2a83f7) (w 0x28dc01d85930526 0xc6402441fb804e 0x106464b8de318aa 0x28ac2d289310c36)) (q (w 0x9c51b81fb13fe 0x12600785930076 0x1240fdc6810075 0x1a1c0ef8a228093) (w 0x244c01d8a2b1006 0x92c5b340498092 0x1260fd80488497 0xa4e0068e710191))) (q (q (w 0xa56006811320c5 0x22541e183bb2139 0xa5e4f18a27020a 0x23ac0ad889b04d5) (w 0xa1c82f83ff0802 0x8cc2d2892d0b42 0x278c2ca8687143a 0x1c04491415b944e)) (q (w 0x179c2b385691672 0x5cc3438a1d02b6 0x16944968b9b0e3e 0x252c831800f001a) (w 0x16542d08295052e 0x164c19982930bd2 0x340138a2d0076 0x12fc00d40278092)))) (q (q (q (w 0xee0078b9b1136 0x284a013c1fb004d 0x34340804980a6 0x251a029c027005e) (w 0x2424508805d0522 0x242a0adc5e7078e 0x56a0fdc44d00ba 0xf1c0068a13088e)) (q (w 0x7ea0adc5e7012e 0x252a0fdc5e7078e 0x7ec223890d00ba 0x183c32585e7078e) (w 0x3f40ad860d0c12 0x15645ed808504c6 0x56e0078097001a 0x25840fdc4270c6d))) (q (q (w 0x74c4a1823f02e6 0xf1c38f855908d6 0x56c2f489f5120a 0x164c029838b012e) (w 0x304017415b804e 0x109a143c02704d7 0x18dc38f81731532 0x223a148c23f0c1e)) (q (w 0x172149c8f50806 0x1a04486894b0226 0xa561e3800d0bce 0x2c4c527846302a1) (w 0x379c6af882b012a 0x234c19981c10856 0xa541e382930226 0x29ac0b841518522))))) (q (q (q (q (w 0x35414288290d46 0xccc10d84031dde 0x278c486894b0226 0x1ccc148800d02a2) (w 0x1a1c235894882a3 0x54406483c70526 0x166c2c98291001a 0x9c02980970b5a)) (q (w 0xbc1c5828702b6 0x39c422c804280a7 0x1c341ef813b1c0a 0x14bc04282631b8a) (w 0xba021c71f001a 0x10c2f480858d02 0x9ac05480968087 0x34340892c8153))) (q (q (w 0x10c01780a90b62 0xe2c02980270b26 0x14e00889fe8087 0x2a602180271432) (w 0x183c11f8b9b03f5 0x30bc0ef8c9682a3 0x10c3408a2b08fa 0x5bc627800a82b7)) (q (w 0x49c21b80952106 0x5b439387110c8a 0x23bc1288e648017 0x109c19183370282) (w 0x179c3048037164e 0x12f426486da824f 0x15cc30288990ffa 0xcdc7778b27105e)))) (q (q (q (w 0x164c09388d311de 0x6c44f58a2f1432 0xf8c25a41418806 0x664676803702ca) (w 0x11f45da834f0cea 0x50435b86b91456 0x244c0a8894f01f6 0x164c0138a190e8a)) (q (w 0x506007815b0086 0x9c50c823f0865 0x106402181410efa 0x4945358ad482b7) (w 0x3546a182851052 0x56c4a780fb0806 0x50451b83c70b36 0x244c054811313d6))) (q (q (w 0x1bcc0d340a98086 0x18dc21385351532 0x496126860f02c2 0x179c13980fd0495) (w 0x4a405e894f0806 0x28642c98037024a 0x10c19980a9004e 0xb4c0c18058817b)) (q (w 0x3bc0d78d85059a 0x2f41dc81e103ca 0x2a4092824d0832 0x2943048fe50b26) (w 0x10c0138a19006e 0x3140328ef880b3 0x29402c808f01ae 0x1824306824d1fca)))))) (q (q (q (q (q (w 0x28642c98125006e 0x16602180a9004e 0xd841d4892f027d 0x2d3a032cb1304e6) (w 0x384355811d0dfa 0x1a1c0a98a23085a 0x1941dc84410f2a 0x1ce42bb81f3009e)) (q (w 0x1d1471787fd13fe 0x6c44f58a2f0ab2 0xdc09484b902f2 0x1f8c35d86bd1056) (w 0xcdc59386b91456 0x20a45358b3d043e 0x100c02c88ef15a2 0x164c0548125129e))) (q (q (w 0x10c0138a190bce 0x1ccc3658bc8806f 0x179c5938037146e 0x4944a7821f0806) (w 0x164c0138a190152 0x10c02c88ef066e 0x13e0bc8280806f 0x352201bc0a9006e)) (q (w 0xdc3408a2b02ce 0x2a402780430152 0x183c02e894e806f 0x244c08583c50bce) (w 0x1e644ff404f9262 0x24c40138a190b62 0x34da02cc043006e 0x350c2b4882d0286)))) (q (q (q (w 0xf1402c894f0e4e 0x13c489810b01fe 0x27fc29780271432 0x10c01b89310b62) (w 0x14e2d8805280cb 0x2ed4639408f946e 0x164c0138a1904b2 0x1e447782470086)) (q (w 0x244c08580271432 0x10c01b8931078a 0x10344618af68153 0xfcc4ff85af1bd2) (w 0x1742b986051bce 0x28bc054894f0806 0x9c50c804f13d6 0x2c4c7b2882914d6))) (q (q (w 0xf1407f8c8b1056 0xdc49889130216 0xabc03240a98086 0x2c4c1b380a9146e) (w 0x3fc1e28c8b1056 0xdc49889130216 0xf451140658086 0x11740468679008e)) (q (w 0x11f457d8b391456 0x20ac589836704de 0x96412388ef12e2 0x15a454c86ef0e02) (w 0x1c9c0b98de70ace 0x42c1e28799027a 0x3c02789311226 0x3d340058a22807b))))) (q (q (q (q (w 0x3f0c52c8af71456 0x16bc08a840d0dbe 0x2c4c6f383f313fe 0x20ac2b9860514d6) (w 0x100c6a1805d1052 0x27ac517803d129e 0x244c08580ff078a 0x286401b804f1262)) (q (w 0x10c0328593004e 0x1df402c80188017 0x13c20c800b146e 0x164c0138a19006e) (w 0x179c05a400b8086 0x183c4a78403042a 0x45c32a89fe8033 0x72411a405981fa))) (q (q (w 0x1964ff852f0246 0x55a054c24304b1 0x3f0c1b3880504e2 0x18145358b130ffe) (w 0xa14414882b0dbe 0x100c4088bc30f56 0x27ac51780a9129e 0x2a63938a99078a)) (q (w 0x83c1148bad0c6d 0x16742d781670152 0x164c02c801900ca 0x286400580371262) (w 0x24c404780270086 0x9c0218a19006e 0x27142d189d08017 0x164c73840199382)))) (q (q (q (w 0x2a6c00685ee804f 0x10e0a78f94806f 0xde00584eb006d 0x6600582f30031) (w 0x4dc00680272115 0x27e2013c0370032 0x22202cca2d0b46 0x233c46687d1156e)) (q (w 0x34340805880cb 0x2263d1827c80b3 0x188202cc059026d 0x30409b408f87a2) (w 0xdc00c802700b2 0x370c61980f28033 0x325a013cb010a9a 0x14bc01340378012))) (q (q (w 0x164c00787270e26 0x3fc2013c01903a2 0x412c4e740599132 0x6405ac00b0153) (w 0x11a401c8764817b 0x1b1201cc73f033a 0x1a045158de30a0a 0x10440b9820b192e)) (q (w 0x179c2fc894f047a 0x273c4ff85a51262 0x2c50c8027017a 0xabc60240c58032) (w 0x1cc3d18aa5038e 0x34fc444887f00ee 0x22ea06bc1130c4e 0x10440b98cab1e7e)))))))) (q (q (q (q (q (q (q (w 0x3c0a070c24f1736 0x1d5420580db00fe 0xcfc58485030a0a 0x1b14361807110b6) (w 0x378c3228c5500ae 0x2c4c55286811456 0x3844a781450f92 0x35c284850b17e6)) (q (w 0xfb44f58a2f1136 0x44c82f88ef049e 0x15e00787110c92 0x8744a7889b01c1) (w 0x44c82f88ef00ae 0x15e50c891313fe 0x324c0f0819b1999 0x10440708039014a))) (q (q (w 0xe6477824f07da 0x2f40628057192d 0x165400589cf0b26 0x27fc2d289310b42) (w 0x9e00c8a19004e 0x25469687231c3d 0x24511852f1bb2 0x168c4ff85ab1262)) (q (w 0x185408140578b26 0x80c58d40718c26 0x32ac038809508b2 0x24c405a852f00ae) (w 0x28dc2d189ff0b56 0x642c98a19004e 0x27fc2d5893110aa 0x28640138a370b46)))) (q (q (q (w 0x164c6ec40578032 0x16ac49885a313fe 0x30c456c4071946e 0x1c9c2d189ff00e2) (w 0x640138a371432 0x2bec0d18b3880e3 0x30c42b58d13073e 0x1c9c03886191bb2)) (q (w 0x16ac498859300ae 0x28dc2d189ff0a5e 0x3c00c8a19004e 0x28dc02989308033) (w 0x6400589cf038a 0x14e63980b4804f 0x79202bc6bd16d9 0x37a01ac035086a))) (q (q (w 0x94c31d80350872 0x1b141a740718142 0x94c2c980531bc2 0x6400589cf004e) (w 0x1b146f18c72804f 0x2d401380538c1a 0x6605a8c970032 0x640058a9b026e)) (q (w 0x17bc1c28018804f 0x64006800b004e 0x6400581b48033 0x19a005c0190716) (w 0x8d466d8cab0c26 0x643ae894e8033 0x217c3d188148033 0xcbc194804b0042))))) (q (q (q (q (w 0x10ac354818b0b0e 0x18a441587c90a16 0x27fc5dd82451dae 0x2c1e2810b0032) (w 0x244c11989eb145e 0x2adc10686228033 0x230445f850f1066 0xf1c34f8f7906b6)) (q (w 0x7440048a371446 0x8cc4f58a2f0016 0x188a010ca19139e 0x22240bb8ed71a62) (w 0x9e3e787d11062 0x1ec552887f2055 0x1e540aa800319f6 0x3c2a03fc04b0f5a))) (q (q (w 0x20ac5898aa50222 0x1b9c025807f02ee 0x44c11980270316 0x296201826080ff) (w 0x27fc089823300fe 0x156400c89310042 0x273c4f58a2f0016 0x6650c89132096)) (q (w 0x62010c0a5129d 0x1f243734037806e 0x89c0898245004a 0x9bc6b48c72804b) (w 0x113c7038c051446 0x2a942a185490dca 0x44c5d98a371626 0x1f840dc407f93fe)))) (q (q (q (w 0x1ecc072885f013e 0x17d464187c10166 0x3264311862900e6 0x3384373818b1dae) (w 0xf3c03f87c910fe 0x89c089843f004a 0x2c51789eb13fe 0x1fc43f40258ab2)) (q (w 0x286400580250506 0x146c44d8038804b 0xe647780e10bb6 0x222420386e50111) (w 0x17e460d8c9f1ab6 0x10fc5178039129e 0x286400589ff0226 0x273c01b80251262))) (q (q (w 0x1ce3a289130032 0x1cc10e8039129d 0x2c4ff8113087e 0xdc01289311432) (w 0xe64898019139e 0x1b241348de302e9 0xcec1a880b90162 0x104421e885b186a)) (q (w 0x1ce007824f02e6 0x14a40a48aa515d1 0x21fc3358b8f0d42 0x1945298d5b147e) (w 0x253c10e85f91836 0xee464b864900e6 0x28dc3bd82010e66 0x23bc4f58a2f0072)))))) (q (q (q (q (q (w 0x2c4ff8113087e 0xdc01289311432 0x964898019139e 0xe61e281e30219) (w 0x374051831d0305 0x14542838c570416 0x22ec6558b390172 0x325a032c00f0476)) (q (w 0x2e6c03240739136 0x50c03780730042 0x28bc01386e70316 0x3bec51b841913d6) (w 0x24c4089843f11de 0x2c50c82330072 0x244c01b89ff0032 0x7ac04a4019804a))) (q (q (w 0x1c9c42a8d131a96 0x2a6400d40218a5e 0x3c16b40258ada 0x19600783e2806f) (w 0x3e72039c00f1671 0x3c5f1407f801e 0x27e00783ae8113 0xeda051c00f1865)) (q (w 0x3c07840b1801e 0x1a040ef8a2a801f 0x325c0298c971bce 0x2b2029c0a90032) (w 0x11c24e865f0a3e 0x11e046846302de 0x13c49187011a21 0x14c3938c31004a)))) (q (q (q (w 0x4409e80470032 0x114457b40478032 0x2a947e18f4d0a8e 0x1b7c3728a6b1626) (w 0x20a441585ff0c0a 0x350c02e8285022a 0x4102027c1130806 0x253c01e81730ada)) (q (w 0x27ac517800b009e 0x6400889ff1226 0x14c49883c501fe 0x6aa01ec0471446) (w 0x6f41d2802b098e 0x20ac3e184250376 0x1e7c4db83370652 0x28bc1f788e1003e))) (q (q (w 0x3fc01e8a37078a 0x444ff81131262 0x2c02989130032 0x20bc2848058803f) (w 0x5bc214849d0cbe 0x25419b808d08c6 0x234c6af8de711de 0x378c51586b9024e)) (q (w 0x100c07d809f0d8a 0x7c2e98151129e 0x158a015c0530032 0x25433c8a2b08fa) (w 0x19d201ecd5f1bce 0x1ae4515847d02da 0x288c01e81270d6e 0x253c07d84030056))))) (q (q (q (q (w 0x6402985d302a2 0x1df4219402b803e 0x20ac4b888ef04a2 0xac51b83c70f36) (w 0x44c02984190016 0x244c00c801113fe 0x14c20c818d003e 0x7e0fe8c968033)) (q (w 0x1a04015c1570031 0x2fec01b403d9456 0x275201bc04300ca 0xf1c2018b69151e) (w 0x6400f803c8087 0x10c4a540198056 0x89401c401f9392 0x1cc27b85808057))) (q (q (w 0x39c41d0841d023e 0xe62978ca908be 0x272201ec02f0031 0x1a04021c00d070a) (w 0x422a023c03d0032 0x2944a5404f801a 0x24b437381430076 0x10fc015802711d6)) (q (w 0x24344fc82330226 0xe4340800d13c6 0x1ac38f8b610f02 0x13c20c861b0ab2) (w 0x11c00c803d0016 0x343b99068804f 0xa42015c71f16c2 0x3400f892d07f2)))) (q (q (q (w 0x20cc5cf86810832 0xf1c04f8b691182 0x2d8401580970f02 0x422c19984190e3e) (w 0x6401e800d0016 0x427a005c047004e 0x6401e800b001a 0x28b2005c0190716)) (q (w 0xeca00cc9f91df6 0x283451b803f046a 0x180455c401f8016 0x23c635402788e2) (w 0xc3c46087a303fe 0x3e34031402b8e66 0x29c31d8071006a 0x67c4f6842708c6))) (q (q (w 0x82c04482070336 0x10443228c5904a6 0x1c94322843706ea 0x33e41a38e08806b) (w 0xd417f802b0e8e 0x164c2f38603129e 0x2c50685250e66 0x16c449880991432)) (q (w 0x28bc2cd8bf304ba 0x8c4ff85ad13d6 0xae32486670e8a 0x7fc04786592049) (w 0x21a443387a3119a 0x28bc4f5802b0bca 0x283429281130cce 0x27fc2cd85ad0016))))))) (q (q (q (q (q (q (w 0x1772015c7450046 0x2afc4648b7d0e4a 0xac27186bb0c02 0x8c32289ff0a4a) (w 0x325c3a2800b141a 0x273c00f80a918e6 0x3c0450c402b9226 0x23bc11a816d106e)) (q (w 0x230445b883312e2 0x8c5118687198a 0x19444a787450b26 0xd60058a0d078e) (w 0xa2413b88631e55 0x26c1a48ec71e3e 0x814206836306ce 0x1ffc2928113078e))) (q (q (w 0x179c2f24039894e 0x1144778863037e 0x14940898a2f05d2 0x3bec50c800b141a) (w 0x209201dc91313fe 0xd1c04d8171164a 0x1a8c12e8f1f1c12 0x1ffc01c803b0d3e)) (q (w 0x14942d6859b10e2 0x27ac01a89ff0226 0x1df43998593145e 0x19444a784190e8a) (w 0x244c0058a0d078e 0x3d2a01ac02b003e 0x2cc41b3855d0062 0x27fc08985251486)))) (q (q (q (w 0x2df45ea8a230046 0x2afc46388c9149e 0x127c35d8601015e 0x1d141e38733006a) (w 0x28bc4f5802b003e 0xae0058a0d1226 0xd64ff811314d1 0x8c51186872095)) (q (w 0x1dc3cb403b8e8a 0x10dc0b68f270562 0x227c392834906b2 0xbfc66a825d060a) (w 0x2bdc5f984a702e2 0x191479682670e9a 0x1fec5268a6b117e 0x215c5958a230fa2))) (q (q (w 0x150c34f86a310be 0x27fc089852517da 0x244c51789eb0076 0x1ccc015800b141a) (w 0x7a01eca2b003e 0x5a201dc9cf0076 0x1a8401d89ff0226 0x244c0058a0d007a)) (q (w 0x273c00f87330056 0x64c13b8a8c8077 0xeb441087d50f12 0x19641d2814d0812) (w 0x5ec2fe88971482 0x1e8c5268a6b0afa 0x28bc4f588c1116e 0x283429585fb0e66))))) (q (q (q (q (w 0x19641d6403d8016 0x293453585fd1482 0xf43a640478bf6 0x29f2027c7331226) (w 0x1d140118a23007a 0x11c42b403d8e66 0xf44ff81130a86 0x14ac02783c107a2)) (q (w 0x28344898a2f0076 0xee00f802b0016 0x22f456080c70069 0x273a01ac00b141a) (w 0x86201dc03b085e 0x286412389bd0f5e 0x288c343816d106e 0x1d140058a0d0046))) (q (q (w 0x8c01a8a2a8047 0x25c44778bcd13fe 0x230445b894f1066 0xf1c5b4877d14de) (w 0x7c3a2803b0832 0x244c0058a0d0056 0x8e3758556803f 0xae322816d0ce1)) (q (w 0x1ccc5b489810e95 0xee244825a806b 0x7201ec1b5003d 0x763998333153e) (w 0x1792027c157003d 0x16a42cc8a4d0cfa 0x1fdc41480cf0dca 0x17c4198884d051a)))) (q (q (q (w 0x2d5a029c3c5045a 0x14c477824101fa 0x4cc4ff80091446 0x2834517822d078a) (w 0x57c01e804f0016 0x21940c84009803e 0x57c4ff8855025a 0x15416240538472)) (q (w 0x3e41e385a31762 0x24498805302ba 0x7c0058a0d03ce 0x1e0c58b4009807a) (w 0xee44ff85d914a2 0x4140958a371262 0x253c11087b10eba 0x283451789eb0012))) (q (q (w 0x106430d801f0016 0x172c1d94009807a 0x2d5c2698a22807b 0x3f41e282290766) (w 0xe0c0c889cf0efa 0x18dc213831b10ca 0x2c121815f0c72 0x2450c801f009e)) (q (w 0xe0c00f405591de 0x134c13f8a2280b3 0x100c68b89ff0dbe 0x1644e783c5002a) (w 0x253c30180158426 0x2450c801f00aa 0x23bc19a800b141a 0x288a02ac931009e)))))) (q (q (q (q (q (w 0x134c17e8b131596 0x8a421583b31056 0xe0c4e7877d078a 0x90c3d785190c7e) (w 0x2450c801f0016 0x16602788ef066a 0x179c02c8015129d 0x2450c801f00aa)) (q (w 0x23bc19a800b141a 0x6d200ac931009e 0x1d344608833090e 0xf451b83d30e66) (w 0x2c49880150b26 0x2450c801f009e 0x14643d7401591de 0x35dc1fc86390c7e))) (q (q (w 0x14c1c180050efa 0x240c045403d849a 0xecc2628aed025a 0x28dc5bb81b480a7) (w 0x93401e894f00a6 0x13c0058a0d002a 0x23bc0048a19003e 0xecc2698c96802b)) (q (w 0x2450c804f0016 0x113c24e4055803e 0x16c44db8b2b0a8e 0x134c4ff8525022e) (w 0x28dc1e986871446 0x2834027893100aa 0x2450c851f0016 0x15600f80150122)))) (q (q (q (w 0x7c0058053146d 0x2c01e8a0c80a7 0x15400f80091432 0x273c201801c807b) (w 0xf44a786030706 0x2834027805500a6 0x286400a82550016 0x272004c01f0012)) (q (w 0x114a00ac0090016 0x1c2454e86f30dee 0x243c1cd89ca803b 0x242c1cd89c6803f) (w 0xbc1c285ee807b 0x22027c009001a 0xabc0c54053805e 0x20b458988ab06ce))) (q (q (w 0xf140858c8b1056 0x287202ac04f00a6 0x1a0402cc90d00d2 0x2dcc017800d0d0e) (w 0x156004815d00aa 0x154113822d0585 0x38a02ac0150012 0xe6c4e0405d8be2)) (q (w 0x20402a4063920a 0x1740e74065802a 0x240328227045a 0x24b202ac055002a) (w 0x33202ec00d010a 0x20b441888ab156e 0x17400440659916 0x1a0409b405580aa))))) (q (q (q (q (w 0x154135800880bb 0x1a6192890680ab 0x1410885cb0039 0x25c3b9800b013a) (w 0x7602a80090c36 0x4ec5358f3b1091 0x2d5c7428829143a 0x83c2f384dd1916)) (q (w 0x13cc213863f0c6a 0x172c3ab810901fa 0x2d84323838b0016 0x1c84017800d0ee6) (w 0x1c602a80090e12 0x1c45b981e30ac1 0x143908b61005e 0x25c3b9800b013a))) (q (q (w 0xf1402a80090c36 0x2c5eb4005803a 0x2c1e6401d8012 0xf2017c009001a) (w 0x164c058403d8cf2 0x5e408582250c9a 0xf4c0068059143a 0x15400486810d0e)) (q (w 0x1560298005009e 0x16c41c58bcd1219 0x154340800d13f2 0x24029804f000a) (w 0x1563408052800b 0x240068005125a 0x16609b89c0800b 0xe42038c1311219)))) (q (q (q (w 0x117c24e8bf90e02 0x5fc06440738e1a 0x1a042ec800d098a 0x1de0298009000a) (w 0x206004800d10e5 0x202042cdd902fd 0x3aa03bc05300ee 0x1dc500800d00aa)) (q (w 0x2c004809d02ba 0x234041809480ab 0x403c23d862480ef 0x4e403b80730932) (w 0x212039c00d08be 0x1a1c3fb8a1d0b26 0x10c1e382330666 0xbc340800d0be2))) (q (q (w 0x14c02a80050012 0xbe02980090182 0x58a021c00d00e1 0xbc00580690be2) (w 0x206098890a80e3 0x1cc017803d039d 0x2400280550e8a 0x111c040403d8016)) (q (w 0x1c401e83c70086 0x1d14002800900e6 0xf6005802f00aa 0xbc01e8681039d) (w 0x75407640438012 0xe3c07e81db00be 0x2142c986250bae 0x1a1c3a2890b08be))))))))) (q (q (q (q (q (q (q (w 0x2401e80430716 0xbe0178055000a 0x3402980852115 0x1401785cd0012) (w 0xf620f8a02805f 0x16200cc0191425 0x74017800901ea 0x3d400682d48087)) (q (w 0x7401780090086 0x284c02e89c4803b 0x76004800d003a 0x2a945278cd115d1) (w 0x2ae4463850f08e6 0x3b04083811909ca 0x1ae481485f1004e 0x10e2d185250e66))) (q (q (w 0xbc031801f039e 0x154003800b00d2 0x7600e81630012 0x27ec4e9806500a5) (w 0xf41e38efb0466 0x2c02a802f003a 0x1ccc0138038803f 0x2f342cd85ad0a4a)) (q (w 0x7c4ed8a1513ea 0x34005803d0032 0x7401787450012 0x2dcc004401980aa) (w 0x34831401d805e 0x740048043003f 0x1c005816300d2 0x2414580550032)))) (q (q (q (w 0x6400f86810032 0x137424940078012 0x182c00d845b01a2 0xcc475851f11a6) (w 0x44c11f859300f2 0x27e450e894b179a 0xbc002800d0016 0x9b40048687078e)) (q (w 0x14c1998007002a 0x14c3408055009e 0x14340801e800b 0x1daa002c00900a6) (w 0xaa003c6bb0bea 0xe3451640098e4a 0x24cc05d89268017 0x560be89c8801b))) (q (q (w 0xd9a00cc1c51385 0x283a00eca4b0fda 0x53401640198032 0x2a4c526817b008e) (w 0x23cc4e4401f8e66 0x271a013c005125a 0x9c0cb892b11e6 0x9bc5ea874b0d3a)) (q (w 0x9d41b183670dbe 0x3640024027800a 0x2c0b68836805b 0x1439588a50ab2) (w 0xe60a389c8805f 0xf63478ec11429 0x23a2021c8c51435 0x11e47288eb1bc6))))) (q (q (q (q (w 0x13e50881c51449 0x12651680491259 0x1da00cc0191405 0x7a42b2849b0a6e) (w 0x11f43918bb5084e 0x2ed42138d2a80a7 0x1560048a051422 0x11e02a8093008d)) (q (w 0x1660fa85550129 0x2c0202ec1471389 0x17e31180fd0b26 0x190c03b800f13a5) (w 0x278c4eb847d185e 0x2f4c08f4063800a 0x164c2ec85c30f3a 0x83484740659ce2))) (q (q (w 0x1a664d8ed70ffe 0x5dc422806513f2 0x22bc55b88b11066 0x8c2032c0050e56) (w 0x1f041a4810101ce 0x1b9c0c5804b0222 0x8cc03240718226 0x28b401c802d0092)) (q (w 0x17c0c2406580c6 0x1ce23e820880bf 0x14039814700c1 0x306c4d487c080e7) (w 0x62c02585a50222 0x1f4408582271b96 0x229c55288b10f46 0x1439588af156e)))) (q (q (q (w 0x184c033801a80f3 0x2742033ccdb0c2a 0x1cc0324081828e 0x50c2f3805e80e7) (w 0x27da02fcd0119b6 0x17c4a840858412 0x1a4042405f80ce 0x22c4419868502ee)) (q (w 0x1439588af156e 0x1c6119807080d3 0xb7423e805f00d1 0x1f4403180730466) (w 0x1cac4578ab71162 0x77a02fc065000a 0x448398069985e 0x13c030407388fa))) (q (q (w 0x11f400286850412 0x1fa415f842880c3 0x1ec0e38fe7066e 0x62c3d6804b0222) (w 0x1f444198177030a 0x103408988a7154a 0x1439588b10f46 0x5cc10d894880f7)) (q (w 0x179c0b68209133e 0x8bc02386b704f6 0x1cc042811300f6 0x29ac45887a30d0a) (w 0x14395847d114a 0x1ac032805f00c2 0x1860a389c280bf 0x316402c406580be)))))) (q (q (q (q (q (w 0x27cc2ec81a90c8a 0xb740168071124e 0x1f443d18aa500ca 0x18c39588b1114e) (w 0x17c5078a071412 0x4840d44065800a 0x174c389846700ee 0x179c24880b680e3)) (q (w 0x8bc13d894511ca 0x1adc03d831d0436 0xac62c843708f2 0x1924322836f1512) (w 0x29ac45887a31412 0x44c002872b114a 0x27cc0d4872502da 0x18c016892700e2))) (q (q (w 0x280c0028a071412 0x17c50780650032 0x5ac53f806c8033 0xcc81080770902) (w 0x122442a803b047e 0x344a8816d0b9a 0x10c040802d187e 0x75c03e80e9005e)) (q (w 0x3600285590016 0x66002801903ba 0x42c4fc89871259 0x122015c0fd0226) (w 0xe41e1818109fe 0x22c441987a30b76 0x14516802b0e56 0x61c037800e8057)))) (q (q (q (w 0x1439588b10fa2 0x2e12017cd010286 0x1c4c01780fd0146 0x35a402789c68077) (w 0x21403c8b31089e 0xf3c1b3826f04f2 0x1cac45887a3114e 0x1fc4f04043800a)) (q (w 0x1240a3893c8093 0xb640b681ad0e06 0x9f43b8404f88fa 0x5b433a80750d6e) (w 0x8742fc8ea50286 0x1e8c15e82b7009e 0x1cac4528a6b1162 0xac23e8043000a))) (q (q (w 0x2712021c55900c6 0xac021814700a6 0x44c34280848087 0x14015847d0086) (w 0x16e4404886e8087 0x1dac26184570af2 0x9dc1228b310d6e 0x8cc04280470dbe)) (q (w 0xa3c7a6836306ce 0x229c55287a30056 0x18c01688a514d6 0xf0c19682bd0ab2) (w 0x1439588b11066 0x3ed41a28048809f 0x44c042816d1286 0x10c1e18d43009e))))) (q (q (q (q (w 0x22c441987a30076 0xac23e82d90e56 0xac0e180050032 0xda015c019000a) (w 0x215404a80a1026a 0x9bc6b440378476 0x3d341b3844f140a 0xdc4f981131662)) (q (w 0x23944a280931dca 0xb41968d43124e 0x22c445388330f46 0x1415e82d90e56) (w 0x18c01f80610786 0xac0058019007e 0x34507400b800a 0x12005c02b0016))) (q (q (w 0x2e005800d8d16 0x2c00cc67f0009 0x71c7e98c048017 0x39c0e5402b8226) (w 0x1fbc6098835039a 0xae089802b0fd2 0xaa01bc1ef1421 0x6140c581110096)) (q (w 0x444e9402b8226 0x26f410b403b93ae 0x19c030403f8432 0x10c01789448087) (w 0x51c4e0402f8072 0x2e642fa8b8e8093 0x152413283e70062 0x168c12f80510a4e)))) (q (q (q (w 0x1ac017804903b2 0x229c5278aa50e66 0x2c39588a514d6 0x2340fb4031800a) (w 0x10c4a28d01001e 0x122021c039001f 0x3e0898039001e 0x65457b40318062)) (q (w 0x106c0358a9303e2 0xc410e80ab0456 0x229c527873300c6 0x22bc55b88a514d6) (w 0xc6002800b0e56 0x3c22027c1ff0365 0xeb45f98cc51bf6 0x2a4c003801f0796))) (q (q (w 0x1ccc1678a4d1c52 0x13c08788af156e 0xf419585f11482 0x293c4528a6b0c36) (w 0x1cac45887a3114e 0xc401e804d000a 0x1cac4528a6b0c36 0x18a003c0050016)) (q (w 0x10647a3805b1c52 0x22945278a4d000e 0x14005872b114e 0x1e8c17240078032) (w 0x7e4538a4f1162 0x3c1a018ca63036d 0x4442ba87c10692 0x12c01780490056))))))) (q (q (q (q (q (q (w 0x1ccc0318ea519c6 0x2a9445887a30fa2 0x14005872b114e 0x281c3cc89f88057) (w 0x1b240238a131296 0x13c43b82ff09c6 0x1a842cf8dbf157e 0x88c5b78bb90d96)) (q (w 0x18c5d983d30d0a 0x229c52788b10f46 0x1439588a514d6 0x32c0148050805f) (w 0x15e430381f90db6 0x3f0c11b8abf060e 0x21ec3f38cd50d7a 0x1f140f687eb0f6e))) (q (q (w 0x4440c381550f7a 0x1ccc00180010026 0x2a943da87d1003e 0x22644528a6b114e) (w 0x22c43d181ff115a 0x1522000c0050e56 0x125c30f844f0b5a 0xfa43648d6709c6)) (q (w 0x36fc55f804f05fe 0x2a9445887a30d6e 0x229453588a7149e 0x12001c0050e56) (w 0xc02a40138d0a 0x82c49e400380c6 0x138c17f80c3028e 0x21dc1fd804f0bce)))) (q (q (q (w 0x15c2d68dbf157e 0x229c527801f0b36 0x1e8c0ff88a514d6 0xc04180931162) (w 0x18c002872b0026 0x1a8412b40298072 0xa45de833d0a92 0xc03781870286)) (q (w 0xe402480010026 0x1f4400f802f0086 0x229c5278aa51162 0x14003800b0e56) (w 0x27d2000c02b041e 0x284c4a38a0300ce 0x5c0d3801a8007 0x173417e80330046))) (q (q (w 0x19fc0078000802f 0x9c38d4001800a 0x156439481b1028e 0x22c43d188a7149e) (w 0xfa007c0050e56 0x24f438d801b8efa 0x17400781470c5e 0x142ac87450e52)) (q (w 0x1df4317803e801f 0x143948147127a 0x44c3a2805d0092 0x1c000800f0216) (w 0x128a000c0190016 0x23e42c98259176a 0x282400889fb0226 0x272c124868d000a))))) (q (q (q (q (w 0x46c3428a1e801f 0x331c67485930bce 0x229c4528a4f14d6 0x3c0ac872b13f6) (w 0x272c50a894d0492 0x1c00580050002 0x51c00a89c28003 0x3e00c800700ba)) (q (w 0x51c4e48009138d 0x20143c984730d0a 0xe5401886b7088a 0x14b4202840719d2) (w 0x180c61c86e50886 0x52c3998e8d18fe 0x29ac4538a4f0f46 0x229452688b10fa2))) (q (q (w 0x400780050e56 0x53423a40018016 0x17ec295817b0aba 0x185c00e40098942) (w 0x20ec00485b50226 0x2a4c47986a11072 0x2ee46628b6f1f9a 0x20cc1e38733025e)) (q (w 0x29ac52688b10f46 0x229c5278f47114a 0x6400284190e56 0x3e11f80168013) (w 0x2c00380090001 0x17fc30280348013 0x20ac3468d17149e 0x86c6a180d50806)))) (q (q (q (w 0x1ccc0858113078e 0x30f40078944802b 0x92007c0fd0022 0x1c9c11f8173126e) (w 0x24944f981d31286 0x54085800f002f 0x400481130076 0xa007c00b000e)) (q (w 0x280c01b80150cf6 0x14089800f13b6 0x2400080070016 0xf1c0c780048007) (w 0x251411f801a801f 0x72008c011124e 0x29ac1b38653025e 0x20cc3d180451662))) (q (q (w 0x229c452801f00d6 0xf1c39586171162 0x4400b4015800a 0x3c20c87450e52) (w 0xb2007c015000a 0x5401d800f00d6 0x2c00080030012 0x350c0108946801f)) (q (w 0xb445889291066 0x276c50189f50e56 0x1400a800f142a 0x2c00083c7000e) (w 0x600680030012 0x242c42c847d00d1 0x241c00080050026 0x16405840038002)))))) (q (q (q (w 0x2e4c21385c907ba 0x191422f84e90e2e 0xc2ac83270176 0x1458f8001000a) (w 0x1448488590002 0xc02080078002 0x3afc4864009800a 0x1cac4528a6b0012)) (q (w 0x40018007000a 0x1c0ae81a0800f 0x3400280010006 0x21c000c00d02ae) (w 0x407b81890007 0x40698001017e 0xc00081a4800b 0xa))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h27 h28 h44 h52 h56 h58 h59 h63 h64 h91 h92 h100 h108 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2625242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z770,Z4122,Z770,Z770⟩,(R u63 Z1562 63),(R u63 Z2399 63)⟩,⟨⟨(R u100 Z176 100),Z3760,(R u100 Z176 100),(R u100 Z176 100)⟩,Z922,(R u100 Z1801 100),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z462,Z3926,Z462,Z462⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨⟨Z576,Z4008,Z576,Z576⟩,(R u92 (R u91 Z1425 91) 92),(R u101 Z2307 101),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3608,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z787,Z4143,Z787,Z787⟩,(R Z1627 u28 28),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z284,Z3835,Z284,Z284⟩,Z972,(R u37 Z1879 37),(R u56 Z2767 56)⟩,⟨⟨Z489,Z3946,Z489,Z489⟩,Z1180,(R Z2061 u120 120),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z650,Z4031,Z650,Z650⟩,(R u21 Z1449 21),Z2340,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,Z808,(R u37 (R u1 Z1672 1) 37),Z2488⟩,⟨⟨Z346,Z3879,Z346,Z346⟩,(R u21 Z1052 21),(R u37 Z1909 37),(R u63 Z2824 63)⟩,⟨⟨Z511,Z3968,Z511,Z511⟩,Z1225,(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z700,Z4068,Z700,Z700⟩,Z1507,Z2359,Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 (R u1 Z842 1) 21),(R u100 Z1753 100),(R Z2591 u116 116)⟩,⟨⟨Z406,Z3905,Z406,Z406⟩,(R u21 Z1080 21),Z1957,(R u57 Z2926 57)⟩,⟨⟨Z545,Z3990,Z545,Z545⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3207⟩,⟨⟨Z721,Z4088,Z721,Z721⟩,Z1533,Z2379,Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3560,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z774,Z4127,Z774,Z774⟩,(R Z1574 u27 27),Z2409⟩,⟨⟨(R u100 Z180 100),Z3764,(R u100 Z180 100),(R u100 Z180 100)⟩,Z929,Z1817,(R u52 Z2662 52)⟩,⟨⟨Z470,Z3931,Z470,Z470⟩,(R u21 Z1144 21),Z2011,(R u121 Z2973 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4014,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 (R u91 Z1429 91) 92),(R u101 Z2316 101),Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z791,Z4149,Z791,Z791⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z291,Z3860,Z291,Z291⟩,Z985,(R u101 Z1889 101),Z2778⟩,⟨⟨Z496,Z3952,Z496,Z496⟩,(R u56 Z1191 56),(R u57 Z2074 57),Z3052⟩,⟨⟨Z660,Z4037,Z660,Z660⟩,Z1470,Z2344,Z3351⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,Z813,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨Z372,Z3883,Z372,Z372⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z517,Z3973,Z517,Z517⟩,(R u57 Z1245 57),(R (R Z2143 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z705,Z4072,Z705,Z705⟩,Z1514,Z2366,Z3433⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R u65 Z868 65) 85),Z1757,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z423 1),Z3910,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u121 Z2930 121)⟩,⟨⟨(R u91 Z550 91),Z3996,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u92 Z1325 92),(R Z2219 u108 108),(R u63 Z3227 63)⟩,⟨⟨Z734,Z4093,Z734,Z734⟩,Z1540,Z2383,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z778,Z4133,Z778,Z778⟩,(R u91 Z1585 91),Z2417⟩,⟨⟨(R u100 Z185 100),Z3792,(R u100 Z185 100),(R u100 Z185 100)⟩,Z934,(R u100 Z1857 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z474,Z3935,Z474,Z474⟩,(R u85 Z1158 85),(R u56 Z2031 56),(R u121 Z2977 121)⟩,⟨⟨(R Z613 u108 108),Z4021,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u92 Z1434 92),Z2325,Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z795,Z4157,Z795,Z795⟩,(R u92 Z1643 92),Z2475⟩,⟨⟨Z331,Z3864,Z331,Z331⟩,(R Z1010 u28 28),(R u101 Z1894 101),Z2799⟩,⟨⟨Z501,Z3958,Z501,Z501⟩,Z1199,(R u121 Z2096 121),Z3105⟩,⟨⟨Z671,Z4042,Z671,Z671⟩,(R u85 Z1488 85),Z2348,Z3378⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R u1 Z101 1),(R u1 Z101 1)⟩,Z818,Z1729,(R u52 Z2557 52)⟩,⟨⟨Z391,Z3895,Z391,Z391⟩,(R u85 Z1065 85),(R u101 Z1933 101),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R Z533 u27 27),Z3979,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2166 u108 108),(R Z3183 u58 58)⟩,⟨⟨Z710,Z4077,Z710,Z710⟩,Z1518,Z2370,Z3439⟩⟩,⟨⟨⟨Z146,Z3746,Z146,Z146⟩,Z894,Z1782,(R Z2642 u116 116)⟩,⟨⟨(R u65 Z440 65),Z3916,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u121 Z2934 121)⟩,⟨⟨Z556,Z4000,Z556,Z556⟩,(R u92 (R u91 Z1372 91) 92),Z2276,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z746,Z4100,Z746,Z746⟩,Z1544,(R u63 Z2388 63),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3598,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z782,Z4138,Z782,Z782⟩,Z1606,(R Z2432 u127 127)⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,Z968,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z479,Z3941,Z479,Z479⟩,(R u85 Z1168 85),(R u100 Z2048 100),(R u121 Z2981 121)⟩,⟨⟨(R Z644 u5 5),Z4026,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1438 92),Z2333,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,Z804,(R u92 Z1650 92),(R Z2484 u108 108)⟩,⟨⟨Z335,Z3874,Z335,Z335⟩,(R u21 Z1045 21),Z1905,(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z505,Z3963,Z505,Z505⟩,Z1214,(R u121 Z2109 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z693,Z4047,Z693,Z693⟩,Z1500,Z2353,Z3410⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,Z823,(R u100 Z1749 100),Z2574⟩,⟨⟨Z402,Z3899,Z402,Z402⟩,Z1076,(R u101 Z1938 101),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R u91 Z541 91),Z3984,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1293,Z2170,Z3198⟩,⟨⟨Z717,Z4084,Z717,Z717⟩,Z1525,Z2374,Z3447⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,Z901,(R u100 Z1797 100),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u65 Z450 65),Z3921,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨⟨Z565,Z4004,Z565,Z565⟩,(R u92 (R u91 Z1421 91) 92),(R u37 Z2287 37),Z3309⟩,⟨⟨Z751,Z4117,Z751,Z751⟩,Z1548,(R u63 Z2392 63),Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,Z4124,Z771,Z771⟩,(R u63 Z1563 63),(R u63 Z2401 63)⟩,⟨⟨(R u100 Z177 100),Z3761,(R u100 Z177 100),(R u100 Z177 100)⟩,Z924,Z1808,(R u52 Z2656 52)⟩,⟨⟨Z463,Z3927,Z463,Z463⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨⟨(R Z586 u28 28),Z4011,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 (R u91 Z1426 91) 92),(R u101 Z2310 101),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3611,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z788,Z4145,Z788,Z788⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z287,Z3854,Z287,Z287⟩,(R u91 Z979 91),(R u37 Z1880 37),(R u56 Z2768 56)⟩,⟨⟨Z491,Z3948,Z491,Z491⟩,Z1182,Z2064,(R u121 Z3039 121)⟩,⟨⟨Z651,Z4032,Z651,Z651⟩,(R u21 Z1455 21),Z2341,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,Z810,(R u37 (R u1 Z1677 1) 37),Z2511⟩,⟨⟨(R Z349 u69 69),Z3880,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1053 21),(R u37 Z1910 37),Z2851⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,(R Z1230 u120 120),(R (R Z2140 u44 44) u58 58),(R Z3155 u127 127)⟩,⟨⟨Z702,Z4069,Z702,Z702⟩,Z1511,Z2361,Z3428⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R u1 Z847 1) 21),(R u100 Z1754 100),Z2592⟩,⟨⟨(R u1 Z408 1),Z3907,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1081 21),Z1958,(R u57 Z2927 57)⟩,⟨⟨(R u91 Z546 91),Z3991,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3208⟩,⟨⟨Z722,Z4089,Z722,Z722⟩,Z1536,Z2380,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z775,Z4128,Z775,Z775⟩,(R u91 Z1580 91),Z2412⟩,⟨⟨(R u100 Z182 100),Z3769,(R u100 Z182 100),(R u100 Z182 100)⟩,Z930,(R u100 Z1845 100),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨Z471,Z3932,Z471,Z471⟩,(R u21 Z1145 21),(R u56 Z2019 56),(R u121 Z2974 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4017,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 (R u91 Z1430 91) 92),(R u101 Z2317 101),Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z792,Z4151,Z792,Z792⟩,(R (R Z1632 u28 28) u64 64),Z2464⟩,⟨⟨(R Z296 u69 69),Z3861,(R Z296 u69 69),(R Z296 u69 69)⟩,Z989,(R u101 Z1890 101),Z2796⟩,⟨⟨Z497,Z3953,Z497,Z497⟩,Z1193,(R u57 Z2076 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z665 u69 69),Z4039,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1475 85),Z2345,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R u1 Z90 1),(R u1 Z90 1)⟩,Z814,(R u101 (R u65 Z1703 65) 101),Z2547⟩,⟨⟨Z376,Z3884,Z376,Z376⟩,(R u85 Z1061 85),(R u37 Z1915 37),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z519,Z3974,Z519,Z519⟩,(R Z1256 u27 27),Z2161,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z706,Z4073,Z706,Z706⟩,Z1515,Z2367,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R u65 Z873 65) 85),Z1758,Z2636⟩,⟨⟨Z429,Z3911,Z429,Z429⟩,(R u85 Z1104 85),(R u37 Z1962 37),(R u121 Z2931 121)⟩,⟨⟨Z551,Z3997,Z551,Z551⟩,(R u92 Z1328 92),(R Z2220 u108 108),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z741,Z4097,Z741,Z741⟩,Z1541,(R u63 Z2385 63),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z779,Z4134,Z779,Z779⟩,Z1587,Z2421⟩,⟨⟨(R u100 Z186 100),Z3810,(R u100 Z186 100),(R u100 Z186 100)⟩,Z936,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z475,Z3937,Z475,Z475⟩,(R u85 Z1159 85),(R u100 Z2042 100),(R u121 Z2978 121)⟩,⟨⟨(R Z639 u5 5),Z4023,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u92 Z1435 92),Z2329,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z796,Z4158,Z796,Z796⟩,(R u92 Z1644 92),Z2477⟩,⟨⟨Z332,Z3866,Z332,Z332⟩,(R u92 Z1017 92),(R u101 Z1895 101),(R Z2802 u120 120)⟩,⟨⟨Z502,Z3959,Z502,Z502⟩,(R u56 Z1200 56),(R u121 Z2100 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z678,Z4043,Z678,Z678⟩,(R u85 Z1490 85),Z2349,Z3380⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R u1 Z102 1),(R u1 Z102 1)⟩,Z819,Z1730,Z2560⟩,⟨⟨Z392,Z3896,Z392,Z392⟩,(R u85 Z1066 85),(R u101 Z1934 101),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨(R Z536 u27 27),Z3981,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2167 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z714,Z4081,Z714,Z714⟩,Z1519,Z2371,Z3441⟩⟩,⟨⟨⟨Z149,Z3747,Z149,Z149⟩,Z897,Z1785,(R Z2644 u116 116)⟩,⟨⟨(R u65 Z441 65),Z3918,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1108 85),Z1983,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z557 91),Z4001,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u92 (R u91 Z1373 91) 92),(R u37 Z2278 37),Z3302⟩,⟨⟨Z747,Z4114,Z747,Z747⟩,Z1545,Z2389,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z783,Z4139,Z783,Z783⟩,Z1608,Z2435⟩,⟨⟨Z262,Z3830,Z262,Z262⟩,Z969,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z480,Z3942,Z480,Z480⟩,(R u85 Z1169 85),(R u100 Z2050 100),(R u121 Z2982 121)⟩,⟨⟨Z645,Z4027,Z645,Z645⟩,(R u92 Z1439 92),Z2335,Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,Z805,(R u92 Z1651 92),Z2485⟩,⟨⟨Z336,Z3875,Z336,Z336⟩,(R u21 Z1046 21),(R u37 Z1906 37),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z506,Z3964,Z506,Z506⟩,Z1216,Z2112,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z694,Z4048,Z694,Z694⟩,Z1501,Z2354,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,Z824,(R u100 Z1750 100),(R Z2588 u116 116)⟩,⟨⟨Z403,Z3900,Z403,Z403⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z542,Z3987,Z542,Z542⟩,Z1294,Z2188,Z3199⟩,⟨⟨Z718,Z4085,Z718,Z718⟩,Z1529,Z2375,Z3449⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3757,(R Z164 u36 36),(R Z164 u36 36)⟩,Z903,(R u100 Z1798 100),(R u52 Z2649 52)⟩,⟨⟨Z455,Z3922,Z455,Z455⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨⟨Z566,Z4005,Z566,Z566⟩,(R u92 (R u91 Z1422 91) 92),(R u37 Z2296 37),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z761,Z4118,Z761,Z761⟩,Z1553,(R u63 Z2394 63),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z772,Z4125,Z772,Z772⟩,(R u63 Z1569 63),(R u63 Z2402 63)⟩,⟨⟨Z178,Z3762,Z178,Z178⟩,Z925,Z1809,(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z465,Z3929,Z465,Z465⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4012,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 (R u91 Z1427 91) 92),(R u101 Z2311 101),Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3612,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z789,Z4146,Z789,Z789⟩,(R (R Z1629 u28 28) u64 64),(R Z2459 u64 64)⟩,⟨⟨Z288,Z3858,Z288,Z288⟩,(R u91 Z980 91),(R u37 Z1885 37),Z2770⟩,⟨⟨Z492,Z3950,Z492,Z492⟩,Z1187,(R u57 Z2067 57),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z656,Z4035,Z656,Z656⟩,(R u21 Z1461 21),Z2342,Z3340⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,Z811,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121)⟩,⟨⟨(R Z352 u69 69),Z3881,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1057 21),(R u37 Z1911 37),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z513,Z3971,Z513,Z513⟩,Z1235,(R (R Z2141 u44 44) u58 58),Z3158⟩,⟨⟨Z703,Z4070,Z703,Z703⟩,Z1512,Z2362,Z3430⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R u1 Z849 1) 21),Z1755,(R Z2593 u116 116)⟩,⟨⟨(R u1 Z417 1),Z3908,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨Z547,Z3992,Z547,Z547⟩,(R (R Z1312 u28 28) u58 58),(R Z2217 u108 108),Z3209⟩,⟨⟨Z723,Z4090,Z723,Z723⟩,Z1538,Z2381,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,Z4130,Z776,Z776⟩,Z1582,Z2413⟩,⟨⟨(R u100 Z183 100),Z3776,(R u100 Z183 100),(R u100 Z183 100)⟩,Z932,(R u100 Z1848 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z472,Z3933,Z472,Z472⟩,(R u85 Z1156 85),Z2020,(R u121 Z2975 121)⟩,⟨⟨(R u92 Z603 92),Z4019,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1431 92),(R u101 Z2320 101),Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z793,Z4152,Z793,Z793⟩,(R u92 Z1637 92),Z2469⟩,⟨⟨(R Z297 u69 69),Z3862,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1001,(R u101 Z1891 101),Z2797⟩,⟨⟨Z498,Z3954,Z498,Z498⟩,Z1196,(R u57 Z2080 57),(R u92 Z3091 92)⟩,⟨⟨(R Z669 u69 69),Z4040,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1478 85),Z2346,Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R u1 Z92 1),(R u1 Z92 1)⟩,Z816,(R u101 (R u65 Z1704 65) 101),Z2551⟩,⟨⟨Z379,Z3885,Z379,Z379⟩,(R u85 Z1062 85),Z1931,(R u56 Z2862 56)⟩,⟨⟨Z521,Z3975,Z521,Z521⟩,(R u121 (R u91 Z1265 91) 121),(R Z2164 u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z708,Z4074,Z708,Z708⟩,Z1516,Z2368,Z3436⟩⟩,⟨⟨⟨Z139,Z3742,Z139,Z139⟩,(R u85 (R u65 Z875 65) 85),Z1763,Z2639⟩,⟨⟨(R u65 Z434 65),Z3912,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R u121 Z2932 121)⟩,⟨⟨(R u91 Z554 91),Z3998,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1339,(R Z2221 u108 108),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z742,Z4098,Z742,Z742⟩,Z1542,Z2386,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z780,Z4135,Z780,Z780⟩,(R u91 Z1591 91),Z2426⟩,⟨⟨(R u100 Z187 100),Z3816,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z962 u27 27),(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z476,Z3938,Z476,Z476⟩,(R u85 Z1166 85),(R u100 Z2044 100),(R u121 Z2979 121)⟩,⟨⟨(R Z642 u5 5),Z4024,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1436 92),Z2330,Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z797,Z4159,Z797,Z797⟩,(R u92 Z1645 92),(R Z2482 u108 108)⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,(R Z1038 u116 116),(R u101 Z1898 101),(R Z2803 u120 120)⟩,⟨⟨Z503,Z3961,Z503,Z503⟩,(R u56 Z1201 56),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨⟨Z683,Z4044,Z683,Z683⟩,(R u85 Z1493 85),Z2351,Z3399⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R u1 Z103 1),(R u1 Z103 1)⟩,Z821,Z1732,(R Z2566 u58 58)⟩,⟨⟨Z400,Z3897,Z400,Z400⟩,(R u85 Z1069 85),(R u101 Z1936 101),(R u56 Z2869 56)⟩,⟨⟨(R Z538 u27 27),Z3982,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u121 Z1280 121),Z2168,Z3186⟩,⟨⟨Z715,Z4082,Z715,Z715⟩,Z1520,Z2372,Z3443⟩⟩,⟨⟨⟨Z152,Z3749,Z152,Z152⟩,Z898,(R Z1788 u36 36),(R Z2645 u116 116)⟩,⟨⟨(R u65 Z443 65),Z3919,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨⟨(R u91 Z558 91),Z4002,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u92 (R u91 Z1375 91) 92),(R u37 Z2281 37),Z3303⟩,⟨⟨Z748,Z4115,Z748,Z748⟩,Z1546,(R u63 Z2390 63),Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3603,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z784,Z4141,Z784,Z784⟩,Z1609,Z2437⟩,⟨⟨Z265,Z3832,Z265,Z265⟩,(R u91 Z970 91),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2753⟩,⟨⟨Z486,Z3943,Z486,Z486⟩,(R u85 Z1170 85),Z2052,(R u121 Z3027 121)⟩,⟨⟨Z647,Z4028,Z647,Z647⟩,(R u92 Z1440 92),Z2336,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,Z806,Z1656,(R Z2486 u108 108)⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,(R u21 Z1048 21),(R u37 Z1907 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z508,Z3966,Z508,Z508⟩,Z1220,Z2117,(R u121 Z3137 121)⟩,⟨⟨Z697,Z4065,Z697,Z697⟩,Z1503,Z2356,Z3424⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,(R u65 Z117 65),(R u65 Z117 65)⟩,Z830,(R u100 Z1751 100),(R Z2589 u116 116)⟩,⟨⟨Z404,Z3901,Z404,Z404⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z543,Z3988,Z543,Z543⟩,Z1305,(R (R Z2191 u44 44) u59 59),Z3205⟩,⟨⟨Z719,Z4086,Z719,Z719⟩,Z1530,Z2376,Z3454⟩⟩,⟨⟨⟨Z172,Z3758,Z172,Z172⟩,Z906,(R u100 Z1799 100),(R u52 Z2651 52)⟩,⟨⟨Z459,Z3923,Z459,Z459⟩,Z1128,(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨⟨Z567,Z4006,Z567,Z567⟩,(R u92 (R u91 Z1423 91) 92),Z2299,(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z765,Z4119,Z765,Z765⟩,Z1556,Z2395,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3525,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z773,Z4126,Z773,Z773⟩,(R u63 Z1573 63),Z2404⟩,⟨⟨Z179,Z3763,Z179,Z179⟩,Z927,Z1811,(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z469,Z3930,Z469,Z469⟩,(R u21 Z1143 21),Z2009,(R u121 Z2945 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4013,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u92 (R u91 Z1428 91) 92),(R u101 Z2313 101),Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z790,Z4148,Z790,Z790⟩,(R Z1630 u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z290,Z3859,Z290,Z290⟩,(R u91 Z982 91),(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨Z495,Z3951,Z495,Z495⟩,Z1190,(R u57 Z2070 57),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z657,Z4036,Z657,Z657⟩,(R u21 Z1467 21),Z2343,Z3341⟩⟩,⟨⟨⟨Z87,Z3661,Z87,Z87⟩,Z812,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨Z516,Z3972,Z516,Z516⟩,(R u57 Z1242 57),(R Z2142 u58 58),Z3178⟩,⟨⟨Z704,Z4071,Z704,Z704⟩,Z1513,Z2365,Z3432⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R u65 Z862 65) 85),Z1756,Z2594⟩,⟨⟨(R u1 Z421 1),Z3909,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u91 Z548 91),Z3995,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R Z1314 u28 28) u58 58),(R Z2218 u108 108),Z3210⟩,⟨⟨Z724,Z4091,Z724,Z724⟩,Z1539,Z2382,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z777,Z4131,Z777,Z777⟩,(R u91 Z1584 91),Z2415⟩,⟨⟨Z184,Z3784,Z184,Z184⟩,Z933,(R u100 Z1851 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z473,Z3934,Z473,Z473⟩,(R u85 Z1157 85),(R u56 Z2025 56),(R u121 Z2976 121)⟩,⟨⟨(R u92 Z608 92),Z4020,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u92 Z1432 92),(R u101 Z2322 101),Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z794,Z4156,Z794,Z794⟩,(R u92 Z1639 92),Z2471⟩,⟨⟨(R Z298 u69 69),Z3863,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u52 Z1005 52),(R u101 Z1892 101),Z2798⟩,⟨⟨Z500,Z3955,Z500,Z500⟩,(R u56 Z1197 56),(R u121 Z2093 121),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R Z670 u69 69),Z4041,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1481 85),Z2347,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3668,(R u1 Z99 1),(R u1 Z99 1)⟩,Z817,Z1712,(R u52 Z2553 52)⟩,⟨⟨Z388,Z3886,Z388,Z388⟩,(R u85 Z1064 85),(R u101 Z1932 101),(R u56 Z2863 56)⟩,⟨⟨Z530,Z3978,Z530,Z530⟩,(R u121 Z1271 121),(R Z2165 u108 108),(R Z3182 u64 64)⟩,⟨⟨Z709,Z4076,Z709,Z709⟩,Z1517,Z2369,Z3437⟩⟩,⟨⟨⟨Z141,Z3745,Z141,Z141⟩,Z883,Z1765,(R Z2641 u116 116)⟩,⟨⟨(R u65 Z437 65),Z3915,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z2933 121)⟩,⟨⟨(R u91 Z555 91),Z3999,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u92 (R u91 Z1369 91) 92),Z2222,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z743,Z4099,Z743,Z743⟩,Z1543,Z2387,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z781,Z4136,Z781,Z781⟩,(R u91 Z1596 91),(R Z2429 u127 127)⟩,⟨⟨Z188,Z3823,Z188,Z188⟩,(R u91 Z967 91),(R (R u100 Z1867 100) u116 116),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z478,Z3940,Z478,Z478⟩,(R u85 Z1167 85),Z2046,(R u121 Z2980 121)⟩,⟨⟨(R Z643 u5 5),Z4025,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1437 92),Z2332,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z801,Z4165,Z801,Z801⟩,(R u92 Z1649 92),(R Z2483 u108 108)⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z504,Z3962,Z504,Z504⟩,(R u56 Z1202 56),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨Z692,Z4045,Z692,Z692⟩,Z1496,Z2352,Z3403⟩⟩,⟨⟨⟨Z113,Z3707,Z113,Z113⟩,Z822,(R Z1735 u36 36),Z2573⟩,⟨⟨Z401,Z3898,Z401,Z401⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z539,Z3983,Z539,Z539⟩,Z1288,(R Z2169 u108 108),Z3187⟩,⟨⟨Z716,Z4083,Z716,Z716⟩,Z1524,Z2373,Z3446⟩⟩,⟨⟨⟨Z155,Z3752,Z155,Z155⟩,Z900,(R u100 Z1796 100),Z2646⟩,⟨⟨(R u65 Z447 65),Z3920,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R u121 Z2937 121)⟩,⟨⟨Z560,Z4003,Z560,Z560⟩,(R u91 Z1393 91),(R u37 Z2285 37),Z3306⟩,⟨⟨Z749,Z4116,Z749,Z749⟩,Z1547,Z2391,Z3512⟩⟩⟩,⟨⟨⟨⟨Z35,Z3606,Z35,Z35⟩,⟨Z785,Z4142,Z785,Z785⟩,Z1620,Z2450⟩,⟨⟨(R Z270 u5 5),Z3833,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z971 91),(R u37 Z1873 37),(R u56 Z2764 56)⟩,⟨⟨Z488,Z3944,Z488,Z488⟩,(R u85 Z1171 85),(R u100 Z2055 100),(R u121 Z3028 121)⟩,⟨⟨Z648,Z4029,Z648,Z648⟩,(R u92 Z1446 92),Z2339,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,Z807,(R u37 (R u1 Z1666 1) 37),(R Z2487 u108 108)⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,(R u21 Z1049 21),(R u37 Z1908 37),(R u63 Z2823 63)⟩,⟨⟨Z509,Z3967,Z509,Z509⟩,Z1222,Z2135,(R u121 Z3138 121)⟩,⟨⟨Z698,Z4066,Z698,Z698⟩,Z1504,Z2358,Z3425⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1752 100),(R Z2590 u116 116)⟩,⟨⟨Z405,Z3903,Z405,Z405⟩,(R u21 Z1079 21),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨(R u91 Z544 91),Z3989,(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1309 u28 28),(R (R Z2193 u44 44) u59 59),Z3206⟩,⟨⟨Z720,Z4087,Z720,Z720⟩,Z1532,Z2378,Z3456⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3759,(R u100 Z174 100),(R u100 Z174 100)⟩,Z921,(R u100 Z1800 100),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z460,Z3925,Z460,Z460⟩,Z1129,(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨⟨Z570,Z4007,Z570,Z570⟩,(R u92 (R u91 Z1424 91) 92),(R u101 Z2304 101),(R Z3313 u127 127)⟩,⟨⟨Z766,Z4121,Z766,Z766⟩,(R u63 Z1557 63),(R u63 Z2398 63),Z3519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
