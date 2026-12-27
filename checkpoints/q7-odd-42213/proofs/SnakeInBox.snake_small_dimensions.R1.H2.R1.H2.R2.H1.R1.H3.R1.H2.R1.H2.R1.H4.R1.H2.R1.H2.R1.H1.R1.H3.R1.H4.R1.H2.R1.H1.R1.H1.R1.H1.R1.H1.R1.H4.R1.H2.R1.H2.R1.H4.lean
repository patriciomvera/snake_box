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
private def s2659175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (lf 35736342732817) (lf 35738289143856) (lf 1843297)) (node (node (lf 10268778629) (lf 12885426211) (lf 10268778629) (lf 10268778629)) (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 46731190509573) (lf 15436636262) (lf 46731190509573) (lf 46731190509573)) (lf 16040468655) (lf 1843409) (lf 16846119099)) (node (lf 87421711769747) (lf 1531963) (lf 53332555816989) (lf 3309867))) (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 87420906365063) (lf 876579) (lf 87420906365063) (lf 87420906365063)) (lf 11342766217) (lf 7315497029) (lf 16040730801)) (node (node (lf 117108525670533) (lf 14362173526) (lf 117108525670533) (lf 117108525670533)) (lf 11879702697) (lf 8043744303020015894674) (lf 9335178535360133824700)) (node (lf 3394471143134332092428) (lf 35738221977629) (lf 139103322218715) (lf 3326271))) (node (node (node (lf 7231862348606289805445) (lf 92369446043676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 319523) (lf 117111747289221) (lf 495452590436827174)) (node (node (lf 97316511015049) (lf 15771959336) (lf 97316511015049) (lf 97316511015049)) (lf 1532077) (lf 5436465167) (lf 2056437)) (node (node (lf 87421443301511) (lf 16913358972) (lf 87421443301511) (lf 87421443301511)) (lf 1482931) (lf 1761367) (lf 3187075)) (node (lf 52231030448159) (lf 139101174472885) (lf 8265136760400524181660) (lf 3293521))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (lf 99517413531813) (lf 127008023044231) (lf 909419)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 16040714383) (lf 16980549845)) (node (lf 18143619768329) (lf 1564839) (lf 8255152219) (lf 3162391)) (node (lf 8191210140627843104910) (lf 4362592303) (lf 6376054863) (lf 3195245)))) (node (node (node (node (lf 286739) (lf 116557896908816) (lf 286739) (lf 286739)) (lf 53328528744465) (lf 12953559217) (lf 53332622835744)) (node (node (lf 11342651529) (lf 1335363) (lf 11342651529) (lf 11342651529)) (lf 127004935774343) (lf 1925325) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 16912449603) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 1728595) (lf 68726792364093)) (node (lf 120409073885339) (lf 12819341499) (lf 68725987057749) (lf 3277107))) (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 1613893) (lf 7315693637)) (node (node (lf 113811198828687) (lf 16912449571) (lf 113811198828687) (lf 113811198828687)) (lf 792726454291169416) (lf 15906513101) (lf 140753462198448)) (node (node (lf 7822230218758660702340) (lf 126458870415456) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879686313) (lf 50583239802900) (lf 8255168575)) (node (lf 121506840682637) (lf 68723839311901) (lf 139103053766813) (lf 3293509))) (node (node (node (lf 1543626759) (lf 13087506460) (lf 1543626759) (lf 1543626759)) (lf 1368227) (lf 1630279) (lf 1108016365720846534)) (node (node (lf 7674638256168252850316) (lf 13087703092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1925295) (lf 7449862223) (lf 2056439)) (node (lf 118207768879239) (lf 1482805) (lf 47834259308566) (lf 3260675)) (node (lf 105014166282395) (lf 103915996946589) (lf 53332690034775) (lf 3293533))) (node (node (node (lf 22541129293831) (lf 116558836432926) (lf 22541129293831) (lf 22541129293831)) (lf 125906229469349) (lf 14027366537) (lf 1958123)) (node (node (lf 15944596496403) (lf 12885778496) (lf 15944596496403) (lf 15944596496403)) (lf 11611185293) (lf 53331750395921) (lf 16443416757)) (node (lf 17593863946248) (lf 1107989973884518550) (lf 14967087323) (lf 3244315)) (node (lf 18144022470681) (lf 11732417495893935505438) (lf 123710025195735) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 126453501706256) (lf 1335429) (lf 1335429)) (lf 88521357631633) (lf 12953460897) (lf 1013431976714698912)) (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 8486285992611741450374) (lf 1794243) (lf 16040911055)) (node (node (lf 117108525670547) (lf 125358553464916) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 6107619411) (lf 68726725247036)) (node (lf 120409073868947) (lf 16845856923) (lf 68725718556749) (lf 3244349))) (node (node (node (lf 10000343173) (lf 125354526933016) (lf 10000343173) (lf 10000343173)) (lf 123708011454617) (lf 11953940561512599404548) (lf 1099008066820260036)) (node (node (lf 927837191354310790) (lf 11274838056) (lf 927837191354310790) (lf 927837191354310790)) (lf 876589) (lf 15906611405) (lf 140753327751344)) (node (node (lf 17044108140551) (lf 126459138850916) (lf 17044108140551) (lf 17044108140551)) (lf 12953460905) (lf 121510330671253) (lf 8188051518)) (node (lf 8117414157133615939732) (lf 95507501207548606221221916) (lf 139103322218701) (lf 3162443))) (node (node (node (lf 10134560903) (lf 125354795368476) (lf 10134560903) (lf 10134560903)) (lf 29140078370853) (lf 12027736546106338197510) (lf 9076870067985174806694)) (node (node (lf 1812111379) (lf 125356405981236) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 14966989007) (lf 2056419)) (node (lf 14429642899) (lf 32988905898004) (lf 999917328870719638) (lf 3178761)) (node (lf 105014166282383) (lf 7084401006900703232156) (lf 6510338135) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 126454441230366) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565637) (lf 13289160840) (lf 68726792429645)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 15906218125) (lf 14027448465) (lf 2056315)) (node (lf 10805780629) (lf 1581225) (lf 14967070931) (lf 3227941)) (node (lf 35736342749209) (lf 12953575583) (lf 123710025097375) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 85772107743256) (lf 1597575) (lf 1597575)) (lf 106113677910169) (lf 565315) (lf 1153045214430625952)) (node (node (lf 918828891648401540) (lf 15301640227) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670217) (lf 5436448837) (lf 17248936173)) (node (node (lf 117108525703317) (lf 138552693194836) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 14295916691) (lf 9445872513900345131228)) (node (lf 33537319477275) (lf 35738222026781) (lf 105180088500219139439820828) (lf 3162431))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624741008) (lf 15369674949) (lf 9003074083391570215076)) (node (node (lf 44533509398537) (lf 123156577386536) (lf 44533509398537) (lf 44533509398537)) (lf 876603) (lf 1695823) (lf 811059)) (node (node (lf 10256777031044682629126) (lf 15435915366) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1466419) (lf 1098999269653364884) (lf 141304224555201)) (node (lf 1302559) (lf 139101174472891) (lf 121510330736797) (lf 3293515))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 55528894341157) (lf 15503909063) (lf 827433)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 4094009381) (lf 16040714439) (lf 1859763)) (node (lf 14429642887) (lf 12148056213) (lf 9076798001593970114710) (lf 3326223)) (node (lf 122608365592719) (lf 1564735) (lf 6510338079) (lf 3309923))) (node (node (node (lf 10268778631) (lf 11274616867) (lf 10268778631) (lf 10268778631)) (lf 8412490009117514285188) (lf 876621) (lf 15906676941)) (node (node (lf 29138736029701) (lf 15033983072) (lf 29138736029701) (lf 29138736029701)) (lf 7449485359) (lf 1712333) (lf 1007707)) (node (lf 1269787) (lf 12953493657) (lf 9224371956933029675162) (lf 3162411)) (node (lf 53330676293663) (lf 864796144299262110) (lf 1008928926708973726) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (lf 53328528777233) (lf 35738289143840) (lf 53332690051153)) (node (node (lf 11342520453) (lf 12886237248) (lf 11342520453) (lf 11342520453)) (lf 127005338443943) (lf 1695949) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 876611) (lf 46732801187861) (lf 46732801187861)) (lf 11745419407) (lf 15101206673) (lf 1135045110511911098)) (node (lf 102815008792731) (lf 4228358203) (lf 68725718605909) (lf 3326251))) (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (lf 88521223381137) (lf 1630403) (lf 1876069)) (node (node (lf 96217938927759) (lf 1925155) (lf 96217938927759) (lf 96217938927759)) (lf 11879653541) (lf 7315628109) (lf 17248919729)) (node (node (lf 117110136348821) (lf 15772336214) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783057) (lf 1744981) (lf 9445872510601273245884)) (node (lf 86322065875085) (lf 68723839311925) (lf 123709890977949) (lf 3350935))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (lf 417827) (lf 125907840311429) (lf 131407143526599)) (node (node (lf 97317584773257) (lf 138549740404776) (lf 97317584773257) (lf 97317584773257)) (lf 1925293) (lf 6375989319) (lf 2007267)) (node (lf 10671562903) (lf 12148170899) (lf 52232641372183) (lf 3195139)) (node (lf 52231030431767) (lf 106115557073053) (lf 9298167940976811278492) (lf 3178845))) (node (node (node (lf 7305658333200028598407) (lf 105563719991326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 95119098552453) (lf 8486466157489704943750) (lf 876643)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (lf 12685025453) (lf 8781650092566125265038) (lf 16980549813)) (node (lf 144128933447761928) (lf 1564823) (lf 6241869851) (lf 3211543)) (node (lf 8191210140627843072142) (lf 4362592287) (lf 6376054815) (lf 3309933)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53330676293657) (lf 12953559201) (lf 53332488618016)) (node (node (lf 6198790635083801870468) (lf 1597603) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745419399) (lf 1695939) (lf 7449927759)) (node (node (lf 86321931657363) (lf 16913031292) (lf 86321931657363) (lf 86321931657363)) (lf 16040452239) (lf 5839167571) (lf 68727664902236)) (node (lf 102815008776339) (lf 12685107355) (lf 53332555767837) (lf 3309875))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (lf 123705863938193) (lf 55531042086981) (lf 6778560549)) (node (node (lf 927828394321764486) (lf 16912769148) (lf 927828394321764486) (lf 927828394321764486)) (lf 385069) (lf 14832738501) (lf 130857723101360)) (node (node (lf 1237015) (lf 15033262176) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 46734747664404) (lf 7449862207)) (node (lf 121508719763613) (lf 33538661785629) (lf 123709890928845) (lf 3227975))) (node (node (node (lf 2617434119) (lf 116558702215196) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 56630687948871) (lf 1108016365720846502)) (node (node (lf 7674638256168252850312) (lf 116560312827956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532067) (lf 7449731087) (lf 2023651)) (node (lf 14429659287) (lf 32988906012708) (lf 51682885550102) (lf 3293443)) (node (lf 122606352326811) (lf 139100905971885) (lf 6510338139) (lf 3342685))) (node (node (node (lf 22541666164743) (lf 117658348077086) (lf 22541666164743) (lf 22541666164743)) (lf 125905424130181) (lf 13960265924) (lf 1925347)) (node (node (lf 29138736029715) (lf 15772155968) (lf 29138736029715) (lf 29138736029715)) (lf 15906218149) (lf 1513254010252525584) (lf 16577781975)) (node (lf 17593863929864) (lf 1581237) (lf 14832853203) (lf 3277083)) (node (lf 35736342749213) (lf 12953575611) (lf 123710025195679) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 9664552976) (lf 1597573) (lf 1597573)) (lf 106113677910173) (lf 17248559281) (lf 1153045214564941984)) (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 1925339) (lf 16040911023)) (node (node (lf 117110136283283) (lf 126458065109076) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622097) (lf 5839151123) (lf 139105067180221)) (node (lf 981871590655615122) (lf 9224227824150620029082) (lf 51132995575837) (lf 3277117))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 123708011454609) (lf 14295867589) (lf 1099008066820260004)) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 385059) (lf 14832738445) (lf 1007699)) (node (node (lf 47830836387863) (lf 15301697636) (lf 47830836387863) (lf 47830836387863)) (lf 11879653521) (lf 134704470204565) (lf 7382745150)) (node (lf 8117414157133615939724) (lf 95509714830349899919622172) (lf 123709890863261) (lf 3195211))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 29139809902597) (lf 14430101703) (lf 843877)) (node (node (lf 3422724115) (lf 126455917625396) (lf 3422724115) (lf 3422724115)) (lf 3288703013) (lf 16040730831) (lf 2056403)) (node (lf 10671546503) (lf 12685058213) (lf 1108007568553951382) (lf 3227913)) (node (lf 122606352326799) (lf 9298023808194401697964) (lf 53332690001951) (lf 3342687))) (node (node (node (lf 9740061023700435124228) (lf 10604077086) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125906229436549) (lf 13960265864) (lf 68726792429613)) (node (node (lf 15944596496389) (lf 14362001475) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488437388) (lf 15101206735) (lf 1024123)) (node (lf 10268876937) (lf 1581209) (lf 16846151899) (lf 3309861)) (node (lf 53328528793625) (lf 106115691307167) (lf 122610245099679) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 86871619387416) (lf 1335443) (lf 1335443)) (lf 123705863954585) (lf 581699) (lf 1859683)) (node (node (lf 918828892453707908) (lf 15302156388) (lf 918828892453707908) (lf 918828892453707908)) (lf 216195324652584968) (lf 6241787981) (lf 16040960209)) (node (node (lf 117108257235077) (lf 123159664394326) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 14698602707) (lf 9445872513900345131196)) (node (lf 33537319477269) (lf 68723839311931) (lf 105181121531399715726917660) (lf 3211583))) (node (node (node (lf 11074183301) (lf 86871887822876) (lf 11074183301) (lf 11074183301)) (lf 8265006124671490523280) (lf 14295801989) (lf 1099008066820014244)) (node (node (lf 1771031555610981269512) (lf 125355600674856) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 10994736881380318609442) (lf 5436465223) (lf 679987)) (node (node (lf 87421443301523) (lf 15772467302) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 1098995421161226388) (lf 17248821441)) (node (lf 34636831121435) (lf 103916399665309) (lf 139103053717661) (lf 3342667))) (node (node (node (lf 13355835527) (lf 10603487262) (lf 13355835527) (lf 13355835527)) (lf 55528894275589) (lf 14430036103) (lf 197918938923048)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 7315234853) (lf 13893165199) (lf 1728691)) (node (lf 7895918115861830975622) (lf 103915996881045) (lf 1794139) (lf 3178773)) (node (lf 7010483411371519295630) (lf 35738356244511) (lf 6376087639) (lf 3342691))) (node (node (node (lf 11342520455) (lf 11275624488) (lf 11342520455) (lf 11342520455)) (lf 8412526037914533249156) (lf 745551) (lf 15906676909)) (node (node (lf 46730922074117) (lf 15301640259) (lf 46730922074117) (lf 46730922074117)) (lf 7449600047) (lf 14027432081) (lf 1007675)) (node (lf 10404224882845128286226) (lf 12148088985) (lf 1810525) (lf 3195179)) (node (lf 18143888220177) (lf 1581121) (lf 1008928926708908190) (lf 86871082516496))))) (node (node (node (node (node (lf 286725) (lf 105562780467216) (lf 286725) (lf 286725)) (lf 53330676293661) (lf 35738289045536) (lf 53332622934096)) (node (node (lf 10268844169) (lf 548899) (lf 10268844169) (lf 10268844169)) (lf 11342766215) (lf 1679555) (lf 139104127590573)) (node (node (lf 46732801122309) (lf 1925187) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 1712273) (lf 2072701)) (node (lf 120407194837147) (lf 4094124083) (lf 68725718605853) (lf 3178801))) (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 106113677893785) (lf 1728707) (lf 6778806341)) (node (node (lf 113810124972175) (lf 1335403) (lf 113810124972175) (lf 113810124972175)) (lf 97318121808009) (lf 14027432133) (lf 15906513073)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 12953460911) (lf 51132995510293) (lf 8255299679)) (node (lf 103914386186381) (lf 35738221912093) (lf 139103053766869) (lf 3178821))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (lf 811043) (lf 125908377182341) (lf 131407143526567)) (node (node (lf 6493974569610265067656) (lf 105565196386356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433763) (lf 7449731143) (lf 2007251)) (node (lf 118208171548823) (lf 1532083) (lf 51682885648454) (lf 3227907)) (node (lf 3468267126628559306766) (lf 139101174472877) (lf 9298154428528259072156) (lf 3244381))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (lf 125905692598437) (lf 14027382981) (lf 1007723)) (node (node (lf 7748434236364146507923) (lf 125357211287616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906250925) (lf 1712209) (lf 16443547861)) (node (lf 17593863946260) (lf 1368215) (lf 6376087635) (lf 3277079)) (node (lf 8191210140077751713934) (lf 4228341791) (lf 6375989279) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 53330676293649) (lf 17248559293) (lf 141302345474209)) (node (node (lf 15944059559941) (lf 14227767331) (lf 15944059559941) (lf 15944059559941)) (lf 15503581351) (lf 1794255) (lf 7449927727)) (node (node (lf 117108257235091) (lf 117661971955796) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715618958) (lf 6107603027) (lf 68727664902204)) (node (lf 120407194820755) (lf 16845873339) (lf 68725987057741) (lf 3326259))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 123708011454621) (lf 46734412128261) (lf 59930162274341)) (node (node (lf 927837190414786694) (lf 98967321215016) (lf 927837190414786694) (lf 927837190414786694)) (lf 368675) (lf 15906480325) (lf 1153052362329948336)) (node (node (lf 17044108140563) (lf 15772418144) (lf 17044108140563) (lf 17044108140563)) (lf 12953460909) (lf 414377900465750036) (lf 8188182622)) (node (lf 6936696433977169445004) (lf 68723570810925) (lf 139103322218709) (lf 3293511))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 1859747) (lf 47834057990151) (lf 1108012517094375590)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1925307) (lf 4058707078566841466894) (lf 2023635)) (node (lf 10671546515) (lf 32988906012692) (lf 122609976533143) (lf 3326211)) (node (lf 88521357582479) (lf 139100905971869) (lf 53332690034719) (lf 3211615))) (node (node (node (lf 13745036271621) (lf 123155906297886) (lf 13745036271621) (lf 13745036271621)) (lf 99517413499013) (lf 114362498449544) (lf 2056427)) (node (node (lf 46730922074131) (lf 138551351017536) (lf 46730922074131) (lf 46730922074131)) (lf 12684992653) (lf 15101206735) (lf 2023655)) (node (lf 10268893321) (lf 1482921) (lf 16846135515) (lf 3293467)) (node (lf 53328528793629) (lf 106115691405471) (lf 123710025162959) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 15771762704) (lf 1204359) (lf 1204359)) (lf 123705863954589) (lf 9445602264933595480224) (lf 9445746397716005126304)) (node (node (lf 112710479093893) (lf 15033172003) (lf 112710479093893) (lf 112710479093893)) (lf 26940786647049) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 86321931657349) (lf 14227955796) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 14430150867) (lf 141304224653501)) (node (lf 981886983952621714) (lf 1548349) (lf 68725718556701) (lf 3309885))) (node (node (node (lf 13221568645) (lf 10201423896) (lf 13221568645) (lf 13221568645)) (lf 7084274890716363292816) (lf 15369609413) (lf 1062975421309026468)) (node (node (lf 44533509398543) (lf 116559507521576) (lf 44533509398543) (lf 44533509398543)) (lf 876591) (lf 15906480269) (lf 1007667)) (node (node (lf 47830433718279) (lf 15772450916) (lf 47830433718279) (lf 47830433718279)) (lf 12953460881) (lf 1098999269653364932) (lf 17249050849)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3244363))) (node (node (node (lf 13355786375) (lf 10469859356) (lf 13355786375) (lf 13355786375)) (lf 55528894308389) (lf 15503843527) (lf 6913040425)) (node (node (lf 3422740499) (lf 12080472116) (lf 3422740499) (lf 3422740499)) (lf 4094042157) (lf 14027448463) (lf 2056371)) (node (lf 118208171532423) (lf 12685058197) (lf 1108003719927611542) (lf 3293449)) (node (lf 87421577519247) (lf 9298023808194401697948) (lf 6510338127) (lf 3195235))) (node (node (node (lf 84122371432583) (lf 15771877406) (lf 84122371432583) (lf 84122371432583)) (lf 6641602578041397330052) (lf 13960249480) (lf 13429720636300764741676)) (node (node (lf 29139004497941) (lf 14362894422) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 14027448465) (lf 8389615707)) (node (lf 10805780617) (lf 1384601) (lf 14967070875) (lf 3326245)) (node (lf 35736342749201) (lf 12819325087) (lf 122609976598687) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 106113677910161) (lf 680003) (lf 106993846205060452603936802)) (node (node (lf 9961593105863934074886) (lf 15435874339) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11342766245) (lf 7315529805) (lf 16040960177)) (node (node (lf 117110136316053) (lf 125358687682646) (lf 117110136316053) (lf 117110136316053)) (lf 11215908654132681342992) (lf 14430134419) (lf 9445872513900345000124)) (node (lf 51131384569877) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3277119))) (node (node (node (lf 13221666949) (lf 10469269532) (lf 13221666949) (lf 13221666949)) (lf 1335331) (lf 15369543813) (lf 1892455)) (node (node (lf 2951695242168969052172) (lf 126455112319016) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1433773) (lf 6376005711) (lf 67076786634802)) (node (node (lf 10268893331) (lf 138553901154406) (lf 10268893331) (lf 10268893331)) (lf 3557187603) (lf 9003002017000365523092) (lf 141304157438144)) (node (lf 34636831121431) (lf 139100906021045) (lf 139103053652125) (lf 3178833))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (lf 88253503491431971867082756) (lf 15503777927) (lf 1925227)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 4094009357) (lf 16040845519) (lf 9224480056518695862450)) (node (lf 1253401) (lf 9002857884217955877012) (lf 6376104027) (lf 3227925)) (node (lf 8191075032088930599054) (lf 4362592315) (lf 52232909938719) (lf 3211625))) (node (node (node (lf 84122371432581) (lf 12080021539) (lf 84122371432581) (lf 84122371432581)) (lf 8412526040113556504708) (lf 876623) (lf 16980484301)) (node (node (lf 46732801155093) (lf 15302418532) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 15101206733) (lf 16980599003)) (node (lf 10404369013426366930962) (lf 12953395353) (lf 53332555817045) (lf 3244331)) (node (lf 35736342732825) (lf 35738356260897) (lf 1008928926440472734) (lf 9663963152))))) (node (node (node (node (node (lf 286727) (lf 13087408144) (lf 286727) (lf 286727)) (lf 35736342700049) (lf 35738154827808) (lf 53332622934048)) (node (node (lf 11342585993) (lf 1597475) (lf 11342585993) (lf 11342585993)) (lf 15503532199) (lf 1794253) (lf 9298226494919463764140)) (node (node (lf 83417800140907063963435012) (lf 1597547) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226767) (lf 15101206673) (lf 68727732019293)) (node (lf 120407060603027) (lf 4228341811) (lf 53332555767885) (lf 3211569))) (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 1859779) (lf 55531981545509)) (node (node (lf 96217938911367) (lf 1925283) (lf 96217938911367) (lf 96217938911367)) (lf 11342749833) (lf 14832771277) (lf 140753462198480)) (node (node (lf 6641530511650192507012) (lf 125359358771296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702673) (lf 50583239802948) (lf 8255299647)) (node (lf 121506572230797) (lf 68723839311917) (lf 121510733455517) (lf 3227973))) (node (node (node (lf 4764803079) (lf 10469531676) (lf 4764803079) (lf 4764803079)) (lf 1351843) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532079) (lf 5302181903) (lf 2007219)) (node (lf 10268893319) (lf 1466515) (lf 51682885648406) (lf 3252619)) (node (lf 88521357615255) (lf 139101174472861) (lf 1826911) (lf 3277149))) (node (node (node (lf 13745036271623) (lf 13087522846) (lf 13745036271623) (lf 13745036271623)) (lf 99517145063557) (lf 13356277897) (lf 1941739)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 12684992677) (lf 53331750412305) (lf 16443547829)) (node (lf 13745371906056) (lf 2023575) (lf 4501428942933745877018) (lf 3326231)) (node (lf 1318945) (lf 4228243487) (lf 105784551419033653416149022) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 125353990062096) (lf 1204357) (lf 1204357)) (lf 88521357631641) (lf 106115557105825) (lf 1153045214564942032)) (node (node (lf 86321394720901) (lf 14228414548) (lf 86321394720901) (lf 86321394720901)) (lf 15503515783) (lf 1925327) (lf 13503516619794991923246)) (node (node (lf 99516339626131) (lf 123159530176596) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 5704933395) (lf 68727664771132)) (node (lf 120409073901723) (lf 12550824091) (lf 68725987057693) (lf 3178813))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 123705863905425) (lf 55531042021381) (lf 486444291670442020)) (node (node (lf 927837191354318991) (lf 105564391079976) (lf 927837191354318991) (lf 927837191354318991)) (lf 483373) (lf 13758931085) (lf 140753461969072)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 11879686289) (lf 50583239688212) (lf 8188182590)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 123709890928797) (lf 3342663))) (node (node (node (lf 9597689991) (lf 123155772080156) (lf 9597689991) (lf 9597689991)) (lf 1351717) (lf 56630687883271) (lf 1108016365720617126)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430754) (lf 14027448519) (lf 2023603)) (node (lf 118208171532435) (lf 29140413874196) (lf 1108007568553951430) (lf 3350935)) (node (lf 122606352326807) (lf 139100905906333) (lf 53332690001999) (lf 3293535))) (node (node (node (lf 22541666164741) (lf 125354929586206) (lf 22541666164741) (lf 22541666164741)) (lf 125906229502117) (lf 114362498449544) (lf 1941613)) (node (node (lf 29139004465171) (lf 14227767363) (lf 29139004465171) (lf 29139004465171)) (lf 15906349229) (lf 1712335) (lf 2023639)) (node (lf 88520954912905) (lf 1482905) (lf 14832853147) (lf 3178789)) (node (lf 18144022437905) (lf 12953575599) (lf 123710025162911) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 88521357598865) (lf 1597507) (lf 1153045214564843680)) (node (node (lf 112711552966797) (lf 15033720928) (lf 112711552966797) (lf 112711552966797)) (lf 2751766537) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 99516339658901) (lf 15772319828) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 14698586323) (lf 139104127525053)) (node (lf 1286173) (lf 35738222026805) (lf 68725718491165) (lf 3326269))) (node (node (node (lf 11074117765) (lf 15771828248) (lf 11074117765) (lf 11074117765)) (lf 8264866511433774596240) (lf 13758931077) (lf 1099004218327990436)) (node (node (lf 26939175837705) (lf 117659019165736) (lf 26939175837705) (lf 26939175837705)) (lf 483363) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 10256524826167014998022) (lf 138553766936676) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7084346957107568115856) (lf 990909030104334484) (lf 17249050817)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 139103053717709) (lf 3260747))) (node (node (node (lf 10134610055) (lf 15771861020) (lf 10134610055) (lf 10134610055)) (lf 29140078338053) (lf 13893165191) (lf 843817)) (node (node (lf 5570224147) (lf 15772057652) (lf 5570224147) (lf 5570224147)) (lf 7315267629) (lf 14966972615) (lf 1859795)) (node (lf 14429708439) (lf 16443220149) (lf 1108007568553853078) (lf 3211535)) (node (lf 122606218076303) (lf 9298023808193998979228) (lf 53332689936415) (lf 3228003))) (node (node (node (lf 9731907719) (lf 138549069316126) (lf 9731907719) (lf 9731907719)) (lf 8412526040113757855906) (lf 745549) (lf 16980484325)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 15101206733) (lf 8389615675)) (node (lf 720660063086346376) (lf 12953493673) (lf 14698569883) (lf 3260711)) (node (lf 53328528793617) (lf 12819226783) (lf 1008928926708973774) (lf 83572547584016)))) (node (node (node (node (lf 873787397950718084) (lf 10939990040) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863954577) (lf 811075) (lf 15504023779)) (node (node (lf 9961593105864873598982) (lf 15436374118) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879653543) (lf 6241755205) (lf 17248936145)) (node (node (lf 99516339626117) (lf 126458199326806) (lf 99516339626117) (lf 99516339626117)) (lf 97318524493969) (lf 14698569875) (lf 9445872513899808129212)) (node (lf 2213753419977885646860) (lf 35738221977645) (lf 123709890978005) (lf 3309887))) (node (node (node (lf 13221798021) (lf 10940022812) (lf 13221798021) (lf 13221798021)) (lf 303139) (lf 125908377247941) (lf 7449927751)) (node (node (lf 79724190736521) (lf 11275165736) (lf 79724190736521) (lf 79724190736521)) (lf 1417379) (lf 7449747535) (lf 2023669)) (node (node (lf 118207768879251) (lf 16912449643) (lf 118207768879251) (lf 118207768879251)) (lf 11289668610479358230546) (lf 1098999269653250196) (lf 3162371)) (node (lf 52229017165847) (lf 139100906021021) (lf 9298167940976811344076) (lf 3211601))) (node (node (node (lf 13355901063) (lf 92369580261406) (lf 13355901063) (lf 13355901063)) (lf 88255274378863047984037892) (lf 127008023109831) (lf 893035)) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (lf 7315365933) (lf 14966972559) (lf 16980549861)) (node (lf 18143619768341) (lf 1466535) (lf 6241869907) (lf 3326229)) (node (lf 8191210140627843104918) (lf 35738356146207) (lf 6376087583) (lf 3178861))) (node (node (node (lf 9731907717) (lf 12080930868) (lf 9731907717) (lf 9731907717)) (lf 1368103) (lf 876635) (lf 16980484269)) (node (node (lf 29139004465157) (lf 15435874371) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 14027432081) (lf 16980598971)) (node (lf 10404369013426501148690) (lf 105565197238424) (lf 68725987057755) (lf 3260715)) (node (lf 53328528777241) (lf 35738356162593) (lf 1004422578034032798) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x151a4a1c6f30e61 0x1acc29349458a16 0x1acc39849478e16 0x252e25780989293) (w 0x253637386e9088d 0x1c7e39186c10e3d 0xd32391c5d30a95 0x1b0c31d494f81fa)) (q (w 0xc2c05646358c6a 0x1b3c36c864a8c77 0x6dc1c581948d9f 0x17ac24a4195835e) (w 0x1aec2a349518be2 0x14fc362853692a7 0x14fe36985388a6f 0x155a4aac50b0a51))) (q (q (w 0x114c2a8c5510d9a 0x10ec29d45578bda 0x3d41a64957824a 0x1c8e099872292b3) (w 0x23423bbc7eb0eed 0x24424adc8d90cee 0x1c624aec9190cee 0x88443b495f8d92)) (q (w 0x22ba4b0c92f11da 0xb3a1bdc37b06f2 0x1eca1f6c3ed07e6 0x140430743f38fea) (w 0x2596285854492c7 0x18c24b3c45b00c5 0xdd445749698cee 0xdc4412496b86e6)))) (q (q (q (w 0x25be4b5896d9042 0x116437582870c99 0x238445788e712e3 0x20b44b8882092e7) (w 0x11642aa49719066 0x25de379872c92eb 0x1cb24bcc5ef0aa5 0x25f62a2897b8d66)) (q (w 0xdec41083771049 0x2606219853492ff 0xb3a4c1c6f30e5d 0x91c1308269126a) (w 0x261e22d8550930b 0x11ca4c4c653124d 0x1d8c09b498b8a02 0x263610781da8ec7))) (q (q (w 0x263e421811d1095 0x18624c8c4330a6d 0x1ad439649938a02 0x265e33b871e932b) (w 0xdec462837d1159 0x1b8c37088ca86f7 0x1e043e887b89333 0x25f24cdc2bb0902)) (q (w 0x1c72263c4c70996 0x1c72265c6e30782 0x1d3c3c1497d872a 0x194c47347838576) (w 0x145429c499d88b2 0xf34371871c933f 0x268e37f82ce9343 0x5da4d2c5d10c11))))) (q (q (q (q (w 0x46446549a7841e 0x14e208bc98f022e 0x217a4c7c5bb0dc2 0xdd445649a9841e) (w 0xdd442049ab86de 0x11c42528472935b 0x1d9e3a78766935f 0x1c7a4d8c375117d)) (q (w 0x26d62de89b38cfa 0x10cc2dc81110a6d 0x26e6376864e936f 0x83c43649bb850e) (w 0x142c29549bd844e 0x27062f48986937f 0x1a9a4e1c6f90e61 0x271639a85010cee))) (q (q (w 0x183a4e3c6b50e61 0x19dc35449c98b62 0x273635d852a9397 0x1a5a3c0c7810575) (w 0x171c39649cf89b2 0x274e25686a693a3 0x135c2b484ab0929 0x1c624eac6170c32)) (q (w 0xca435849d78d8e 0x25242a349d98cfe 0x2174433801e93b7 0x27762c7870e90cf) (w 0x26424efc56d0db9 0x2140bb49e18b72 0x2796379870e93c7 0x279e272806508e9)))) (q (q (q (w 0x19bc4f4c6f30e19 0x27b62ba85f693d7 0x27be0f181db09ae 0x1b724f8c4390c6d) (w 0x17442a249f38e02 0x27de35d834c93eb 0x1f9a4fcc1f91035 0x27ee347848107e6)) (q (w 0x1fc43a249fd87c2 0x2806005877d13ff 0x280e1de83cb059d 0x120400589ff0f69) (w 0x28163f887b493ff 0x281e0c285a90af1 0xb3a504c6830c61 0x1d321dfc3bf079e))) (q (q (w 0xd0c072474d8e9e 0x282e1a286dc8e9f 0x283629384290c61 0x1c2a068c0d102f5) (w 0x1bf436e417b8de6 0x28460818528941f 0xb943534a138b16 0x285635386870d5e)) (q (w 0x14a250bc0f71085 0x1d140054a198d66 0x1aec29447458e8e 0x1a1a50dc34f0e8f) (w 0x287635486af0952 0x5a250fc18303bd 0x17644354a2180e2 0x146c4f94a238ba2)))))) (q (q (q (q (q (w 0x28961d1870e93e7 0x592513c7830fdd 0x12843854a298256 0x28b6073852e9457) (w 0xaea517c3d90e5d 0x19bc3854a019402 0x28ce35a834c9463 0x289651283a301fa)) (q (w 0x1c2a3bec77d0575 0x120251ac5290d66 0xeec16747b58f6a 0x1acc38743bb8792) (w 0x6142bc4a378a4e 0x28ee4e6834e9473 0x285a51ec0fd069d 0x23c0db4a1781fa))) (q (q (w 0x29063428632947f 0x290e10581ff1089 0x1cfe3a0873f0015 0x27d23a0c18103bd) (w 0x162c3034a458a16 0x29260ff8606948f 0x28f2525c12b0a95 0x149a526c23f0486)) (q (w 0x61424a4a4f8852 0x294e1a2839294a3 0xbec34783dd144d 0x18da513c72d0e62) (w 0x17443034a55888a 0x296607c816a94af 0x1c3a52dc1810361 0x297e1a68a5d8d6a)))) (q (q (q (w 0x14da530c32f0191 0x174445b4a63888a 0x14641a386dc94cb 0x29a60c080e494cf) (w 0x14641a38a6b8222 0x29be14388ae94db 0x14e2538c4f908e9 0x6140d84a738b76)) (q (w 0x1f443e084ea94eb 0x29de28a85528f83 0xe3e1c8838f0db9 0xe4624083f30f99) (w 0x2b21f9c38b07a5 0x4ac2a447cd8606 0x29ee18c840694f3 0xb061ea82c107ad))) (q (q (w 0x29421eac0711019 0x25440f181df09b6 0x17bc30843d78846 0x29f628a853a94a3) (w 0x29fe1d481fd080d 0x2a062f183e30e61 0xebc541c5950e1d 0x2c618180b0950b)) (q (w 0x2a1e07b859512a9 0x153a544c0a30195 0x17a42a74a8b8bda 0x14742aa4a8d8a36) (w 0x2a463778151151f 0xb3a549c13310d1 0x266a1dbc3b70786 0x192a54ac68b0d1a))))) (q (q (q (q (w 0x13dc30c4a978c3e 0x218254dc5b11533 0x254646488d712a2 0x185a54ec5ef0c2d) (w 0x184a54fc4f30bda 0x21da550c5e90b46 0x14da551c9250bc6 0x28c1864aa58af6)) (q (w 0x2aa60c18392954f 0x11ca555c6890c91 0x19dc38d4aad8116 0x2ac602a864c955f) (w 0x1aba559c11d0a75 0x12d404d4ab58a02 0x1d363a6800a956f 0x2ae630f86eb0c99))) (q (q (w 0x32a55dc0a303c5 0x11742394abd8142 0x2b0628380cc957f 0x2a02561c6f10e41) (w 0x16b429c4ac58de6 0x19e421a8630958f 0x2b2e2e386129593 0x2b361e283b9059d)) (q (w 0x1922567c4491555 0x11744c54ad18c3e 0x2b561f1840495a7 0x214a56bc44908d9) (w 0x1e9a56cc93d0752 0x28162188481140a 0x2b6e38c86d10c71 0x9e256ec5e31285)))) (q (q (q (w 0x18ea56fc03705d2 0xe44a5463b89c2 0x2c602c80b09297 0x2b7a3e6c0590f99) (w 0x19b43814adf848e 0x1a5e33486968e07 0x1882231c42308c5 0x10942904621884e)) (q (w 0x111e21084468a43 0xa424a6c4211299 0x199c34342918492 0x9e612382788d0f) (w 0x9ea13ac24704e9 0x91c13e427b848e 0x9de123827684fb 0x19d24e7c669139d))) (q (q (w 0x90414046758cbe 0xcfe121833e8503 0x1142218c4190861 0x8fc12e44518836) (w 0x1a3e330868e84bb 0x97a30ec6630c39 0x1b944f8425f847e 0x290636f8a4093e3)) (q (w 0x2aca52ac6e514a9 0x1b7c56d4ab38dd2 0x275621089d495b7 0x131a1ebc21507ad) (w 0x198454a44c78bc2 0x1d2e3a5800a952b 0x2a3a1c7430015 0x1de415d400b8e92))))))) (q (q (q (q (q (q (w 0x1de63bd82ba8e93 0xcfa15dc77f0575 0x1e2c19f477b8f12 0xcfe3c6833e8eff) (w 0x12023c4c7b10901 0x1edc240478b8f66 0x1ec63dc84808f1b 0x1872240c7bb0901)) (q (w 0x1f6c30e47b38fae 0x1ee63ea861c8f6f 0x1e6230ec7d90c39 0x1fcc3b047998fe6) (w 0x1d263f987488ec3 0x1f823c4c7f30f11 0x1fd43a147bb8fea 0x1de63fa87788e87))) (q (q (w 0x1ee23c5c7f50f15 0x1fc43a947b98fea 0x1d763f8875c8ea7 0x1e9a3b8c7f10ee1) (w 0x1fc43d547a78fe2 0x1ece3f887b28f57 0xaea005c7eb0015 0x1fac3c642bb8fd6)) (q (w 0x1d563e887548f1b 0x1ea23b6c7d10ed9 0x1f443d647a98fa2 0x1f263e887c88f5b) (w 0x1d2a3e7c7d10f9d 0x1f443d8474b8fa2 0x1e863d187a08f63 0x1dd23acc7a30eb1)))) (q (q (q (w 0x1e8c3af47758f46 0x1e5e3d187968ebf 0x7a19fc7a3067d 0x109400f448b8916) (w 0x1086210801e884b 0x7a3d1c887003d 0x105c00f47d1920e 0x108e211801e882f)) (q (w 0x7a213c427003d 0x124400f4485890a 0x1f56459801e8923 0x7a3ebc8fd003d) (w 0x237400f47d991e2 0x1f86485801e8fb7 0x7a3f5c8f5003d 0x20a400f47f19202))) (q (q (w 0x1fd647c801e8fe7 0x7a414c8c9003d 0x212400f4807900e 0x7600e8494803f) (w 0x1252424c88b0929 0x6424a40138026 0x125645388488033 0x1e8a310c24d0c41)) (q (w 0x22943e847a3847a 0x105e44484168fa3 0x1eda213c24d084d 0x91430e47b7848a) (w 0x1ee612287b88c3b 0x1f523d9c2450f65 0x226c3eb47d590f6 0x1f6644787d88faf))))) (q (q (q (q (w 0x1f823edc8830fb5 0x224c3f547e19156 0x1fc644f87f08fd7 0x1fd23f9c81f0fe5) (w 0x21fc41447f5912e 0x1ffe3ff88069053 0x2b4a00fc83f003d 0x10ec212480780f2)) (q (w 0x16b429c85370a32 0xe8c42c48498dc2 0xcec50048878742 0xd34129888b867a) (w 0x10e423a48b386a2 0x11d246ec5011193 0x1082478c501087a 0x193247ac147027a))) (q (q (w 0x23f614388f98dda 0x1ac437f832907a1 0x1b7c33b871f0e32 0x19e427e86a69203) (w 0x242e1f18402920f 0x2806086811b0fa9 0x210a570c3a11215 0x183a571c3a30752)) (q (w 0x4f44144ae589e6 0xa1c3254ae7828e 0x2bae56f81b695d3 0x27fe287850d13fd) (w 0x268a576c9cd0699 0xb9638f871d05ca 0xcae1958323059d 0x1f624d1c5cb1385)))) (q (q (q (w 0x173430349c3821e 0x17cc28d8a068b9b 0x53c0724a078dfa 0x43c0c083430a3a) (w 0x2bbe07b85288687 0x2bc6437821d101d 0x2e09c800b0ec9 0x149a3b2c1e71451)) (q (w 0x172c3034a298afa 0x173257ac57d15e7 0x4b40b24af78afa 0x1bfc38e4af981da) (w 0xed415d879295f7 0x2bce2c08af295fb 0x260257fc1230a71 0x743ed4b018b6e))) (q (q (w 0x332581c0130032 0x2af2582c08f00fe 0xf943984abd80ee 0x1ac0988168960f) (w 0x2c2e0ab88629613 0x182a4c3c155130d 0x1c3449f4b0d8b12 0xec2587c65f0cca)) (q (w 0x39c29c4b118f1e 0x2c56332870a9627 0x1c3a58bc5f50aa1 0x1ba44ab4b198dee) (w 0xbdc17c872e92af 0x107420c85269637 0xbdc17c8732963b 0x2c861a0835c963f)))))) (q (q (q (q (q (w 0x1ef627587890f79 0x2c8e37584590a9d 0x280a553c3f7154d 0x2c961248669060a) (w 0x2c9e0ac81510fc1 0x1c4258ac65f1629 0xe6c58c4b2985aa 0x1bc07d816a9657)) (q (w 0x14bc21589fe965b 0x1d0a597cb1d0a52 0x2cc65848169025a 0x13aa04ec4c10139) (w 0x1672275c47b08ee 0x1d143e380ed01d2 0xfb2599c7b50f1a 0x1b5438e4b358cfe))) (q (q (w 0x1b8c1e08b3786ba 0x1994330872c9673 0xf7437d87309677 0x2cde3718b36967b) (w 0x11ba59fc4590c91 0x12fc3964b418a0a 0x100a5a1c5d50c12 0x145457f4b4587ba)) (q (w 0x13043044aff8dd2 0x2d1e01f84208983 0x2d261cd83db0805 0x14e422d81130fad) (w 0x2d2e28a855512ae 0x2c4e28a8b1302c9 0x2d3607680d70a51 0x4c00e80190fad)))) (q (q (q (w 0x2ca616b8b28969f 0x14f25a8c51512e9 0x2c825a9c5150246 0xf643984b5595d6) (w 0x2d1e1238b4696af 0x2c0a5acc15706d1 0x1b6c2a94b0391d6 0x2d7619786ac96b7)) (q (w 0x1cba5afc3df0809 0x16ec41d4b618df6 0x12ac2e14b6390d2 0x1a245ae4b658a76) (w 0x28be3448a2e96bb 0x13d4348845f09c5 0x205a5b3c5f5014a 0x2d2a5b4c7f90b76))) (q (q (w 0x2c4e3748b130256 0x251a5a5c01d0845 0x19d25b5c499093a 0x1a3a5b6c7b10fc6) (w 0x2af43eb4b6f8fde 0x1ac25b8c505160a 0x162439e870b0cde 0x2dce30087050de6)) (q (w 0x71430487570139 0x17641f18b091662 0x8440da886f02f2 0xf345908b5515be) (w 0x21445b989370dc6 0x2cb40b580e701ee 0xc64188880f0a0a 0x2264149830f0532))))) (q (q (q (q (w 0x2394589891111f6 0x196432b89310dd6 0x182c24e899a813b 0x16241d38b430e16) (w 0x2aa20bccaf50de6 0x2bf416882cf0dfe 0x24cc49a889b10a2 0x1d5e49b83951132)) (q (w 0x5940358b4d0015 0x1d5c2c580f702d6 0x55c1b4828d02f2 0xf842038b2d0682) (w 0x101443783d907ba 0x2c4c488809d15aa 0x23ec44c89330692 0x239432b89310dd6))) (q (q (w 0x171c303409d8cb2 0x2dc2589c5150a9e 0x214443783430422 0x5ac30380f70bb2) (w 0xc644078b131222 0x1164375830f0532 0x2cc632c86571262 0xa342848aef0ead)) (q (w 0x5e42e383690ab2 0x101c303834102ae 0x21bc1ec83dd07c2 0x2c4c4888ad5080a) (w 0x239404e857b1662 0x23ec44c89330692 0x195c49884590dd6 0x2cd4358409d8cb2)))) (q (q (q (w 0xdac04e4179882a 0xd0c19a8b70813b 0x2144472886f101e 0x7fc10581f30412) (w 0x27632c809d03ce 0x1e023abc39b1689 0x192a577c311062a 0x1faa589c693051a)) (q (w 0x248c00e80130032 0x2cd632c891c9663 0x5642aa409d813a 0x11b25a2c6ef08b6) (w 0x2cf44cd4b4d8866 0x2dce286852696e3 0x2ea5bac6ff0e41 0x1a3a024c2dd0092))) (q (q (w 0x87420a40bb8fda 0x8740bc4b77866a 0x5e639b83350a0a 0x1cb2591c5151645) (w 0xc141674b798d12 0x1b4437f864d0c92 0x2dee38f871d0cfe 0x1c6a5bec45908e5)) (q (w 0x12fc3de4b7f8dfe 0x2e0e25e86069703 0x193a5c2c5d910ed 0x1bc43984b878d26) (w 0x2be459687449713 0x645a34b099612 0x17542e587b09717 0x17542e587b4971b)))))))) (q (q (q (q (q (q (q (w 0x1a4422a864e971f 0x28a62868a289723 0x15625c9c3cd166d 0x16243034b958dae) (w 0x2e662c78606972f 0x2e6e1968325059d 0x2e762ac86d70c99 0x2e7e0918125003d)) (q (w 0x2d2e229845b1695 0x108a5d0c3270191 0x14544ab4ba38226 0x2e9e21b8474974b) (w 0x153a5d4c4590aa1 0x11c25d5c4530bea 0x2e7a5d6c9af088e 0x283c24a4b9f8226))) (q (q (w 0x2ebe21384230496 0x11aa310c66b0c41 0x11aa01ac473006a 0x44c29d4bb1888e) (w 0x2ed627d846c9767 0x2ede22d81590aa1 0x3225dcc51d0849 0x247a5ddc3270146)) (q (w 0x14c41ae4bbd88aa 0x2efe1b688ba8a63 0x1f8a5afc31316bd 0x2f0633a84310f52) (w 0x2f0e29482df0056 0x251e338842b128d 0xaa25c1cb830c15 0xbc0644bc580ca)))) (q (q (q (w 0xc5c2034bc78196 0x1cf6300873c9793 0x2f2e21780fb0a5d 0x19d25e6c3a30e19) (w 0x10e413c4bcf8fbe 0x32c017809a84f3 0x814523402f8192 0x2f462ca88408137)) (q (w 0x2f4e2f884ed0c2d 0x1f525eac4d708c5 0x5043ea4bd780f2 0x1cd438c4bd98276) (w 0x2f762d6853697b7 0x1f525efc6770e31 0x2b1442f4be18302 0x25e60a2897897c7))) (q (q (w 0x1ac2558c0531561 0x176442f4be58cf2 0x2fa60a5855297cf 0x18418286470521) (w 0x2fb603a87d497d7 0x9e25f7c0790849 0x1e9421842798876 0x174445c47a58e7e)) (q (w 0x2fce28b853c97e3 0x2fd633d826f0c65 0x2fde08581150fa9 0x2fe60fc85d30c11) (w 0x1f525fdc61f0c65 0x1f525fec14d02a6 0x9e429b4bff821e 0x49408987d484f3))))) (q (q (q (q (w 0x131e26384cc9803 0x14d2266c5150a69 0xbf41484c038872 0x301e2d6871e980b) (w 0x2ffa604c5010d61 0x17243034bff823e 0x2ca42034c0b8afe 0x140430b4b29874e)) (q (w 0x15742b28528981b 0x107407e852a8acb 0xdac4634c0f8832 0x187c36e4c11981e) (w 0x14d401e85389827 0x2c762c48b1c982b 0x7fc60bc0f502c9 0x3dc2c5852e9833))) (q (q (w 0x30762e8809a9837 0x48460fc43b0a6d 0x308e21c88fa9843 0x1852612c5030c21) (w 0x30a639a8c278a0e 0x1922615c5010c21 0x2540ca4c2d88aa 0x30be073852a832b)) (q (w 0x17b4618c4ed0c21 0x2cfe3758b3e9867 0x4c20b4c358c3e 0x10e429d4c37803a) (w 0x30ee26a81e29873 0x40c1a64c3d8c2e 0x310632c88b0987f 0x9d2621c6eb0aa9)))) (q (q (q (w 0xf1c38f4c4585d6 0x25d63758974988f 0x1c82624c65311f5 0x2ec2625c6e10b76) (w 0x140433e8bb1806a 0x8a40654c4d9812 0x314630f89f0989f 0x2b1a629c4390c69)) (q (w 0x16ec60f4c558dc2 0x154c26b8554983f 0x278e10b89e298af 0x10525b2cb650a71) (w 0x7e43034c598656 0x317618c840498b7 0x185262fc459135d 0x17c2a94c61845a))) (q (q (w 0x19dc3194c638a9e 0x319e02e855498cb 0x27d2634c4390c61 0xd32635c41d0836) (w 0x1b9461c4c6d81ce 0x2c063708b009873 0x4645394c6f8a2a 0x30bc0bb4a738dc2)) (q (w 0x11d2617c419083a 0x116c4d74c7189de 0x31d662488fe98e7 0x181a63bc5f5130d) (w 0x11742384c7983e6 0x2f7e36f8bde98f7 0x31f611887390c25 0x30e263fc6d30e39)))))) (q (q (q (q (q (w 0x7f42014c8181ce 0x32162f789869907 0x11b2643c4f70c21 0x100a644c4f7086a) (w 0xcc43584c8b83e2 0x323e21c8536991b 0x270400c4c91823a 0x146429c49c18aae)) (q (w 0x30de00c8c369927 0x30da5bfc67716fd 0x2044784c37920a 0x116c64489c0992b) (w 0x30e24e0c0790292 0x187c31b4c898a32 0x32662f88610992f 0x30da557c6df155d))) (q (q (w 0x11b264dc5e90bda 0x11643274c9d8102 0x854308464f8dd6 0x2a12650c5b3193f) (w 0xe8c1a54a858de6 0x329628e89749947 0x329e27f80930199 0x32a634a84ef0d5d)) (q (w 0x1ac4655c4d30d51 0x1d763ae8790995b 0x10e43c8c61f0c61 0x122c03c8470995f) (w 0x32ce21c846a9963 0x18d265ac45309de 0x1a543544cb7849e 0x32ee4fa88f69973)))) (q (q (q (w 0x133265ec5d30c0d 0x2a4465844cd8872 0x24144448b4b186e 0x23bc2c5852c9963) (w 0x39c085810d108e 0x105c47b834701ca 0x154c5a285751936 0x106420e8cb10a36)) (q (w 0xda264dc14b0dde 0x29c464d4cb187b2 0x32fe32b88fe9937 0x22c420b851d12ea) (w 0x52c64d808900f2 0x330628d85529937 0x23fc1ba86571161 0x326c040847108b2))) (q (q (w 0x330e36b86309937 0x18c2662c3010d2d 0x1b1436b8637188a 0x174c61588f6988b) (w 0x171c423818110ca 0x149c2a281030af6 0x106420e841b0a56 0x32244778c4501ca)) (q (w 0x20403c8417068e 0xdd40b9817502da 0x326c479836f118e 0x5ce280847482db) (w 0x83c47b85d310c9 0x5dc4238cc7844e 0x151407381030256 0x107420d852b0a92))))) (q (q (q (q (w 0x187c65f4cc98832 0x1b941a8824f0c6e 0x46407388470742 0x332447786e50a76) (w 0x231c1ba88b102da 0x23cc1b988db06de 0x221c3884cbf9936 0x15ec2d685af1212)) (q (w 0x46c33785371976 0x32fc36b8c450c62 0x5b466488ef0dca 0xdbc1ba88db118e) (w 0x23cc20e841b06e6 0x434644416d9936 0x32ee36f89689937 0xda265fc735132d))) (q (q (w 0xdd46204cc98dde 0x11d20b6c16d11f6 0x332e2808c418112 0x33362d686e10a69) (w 0xd32667c6ef14ed 0x7ac5704cd18672 0x22c432c8c2295c3 0x25d2611c16d06ea)) (q (w 0x15ec3904cd38296 0x335e174827499ab 0x2ae4548828f082d 0x10f432b88ff08b2) (w 0xdd4458865911f6 0x61c0724cd982da 0x1a4461b81878a3e 0x42c0bb84670c92)))) (q (q (q (w 0x10d41af828f082e 0x195c47f861f0dda 0x196447d843d11ea 0x5b444483751162) (w 0x19342338c2e986f 0x187c3768c2311de 0x10f447a865711fe 0xdd4458865911f6)) (q (w 0x331c61b816d1112 0x26fc08188470a8a 0x107420d8cd911e6 0x231c61188ef0832) (w 0x1fc236416d86de 0x4c00e87d888cf 0x2ee2444c9170032 0x1bac2a8855308c2))) (q (q (w 0x42c08a87d891eb 0x1a4c19086a89773 0x1522611c71f077e 0x1542314c2f8a16) (w 0x30de235847509b2 0x331e251855d0901 0x282a5a8c6eb16a1 0xfc13a4a0b8dda)) (q (w 0x336e1e6884499b3 0x27e266ec61f11f9 0x1cdc38f49f98416 0xefc5ba4cdf878e) (w 0x4143a64b75859e 0x162451b4ce181e2 0x6400e87f299c7 0x62672c8370026))))))) (q (q (q (q (q (q (w 0xb3a673c4ed09ee 0x1c7438c82ef0712 0x305e0f48c1699d3 0x33ae02b81d50155) (w 0x1332445c88b0699 0xebc4ee44cd8dca 0xeb438749dd8de6 0x33be0a5855099db)) (q (w 0x1c42678c5ab1301 0x33ce1d6834b05b6 0x328a67ac4bb08a1 0x33de43e823f0486) (w 0x71267cc0850ff9 0x2b541f1817d016a 0x1e34111876b0ffa 0x2bdc25d849b107a))) (q (q (w 0x15145fc8607148e 0x221415b80090a16 0x276a05ac5d31142 0x1dae09985e307c6) (w 0x2a5a67dc5010d55 0x195c43c4a97851a 0x1a4c54b4cfd86da 0x227437686591132)) (q (w 0x33f61b6887919fa 0x226455cc4591571 0x283c00e4cff8cb2 0x18c45a384350a3a) (w 0x153a507c6770c66 0x1af439685090b8e 0x1a4450788a90de6 0x116414786490d12)))) (q (q (q (w 0x914451824319fe 0x196444c861f0dda 0x28c2507c657113a 0x300c518c6310af6) (w 0x1424285888d0872 0x91412186f30d7a 0x224432b889d0c3e 0x196444c86e7141e)) (q (w 0x33fe1a0836d10f2 0x1bfc2858cd50a4d 0x10a421c82cf111a 0x19dc319863104de) (w 0x224467f88a91406 0xd04451823d141e 0x226430f86e719fa 0x21e432b889d0cb2))) (q (q (w 0x25ec2a34a0f86da 0x33fe038816a99fb 0x30e2680c26f1481 0x8343fe4d038a2a) (w 0x1ff627285050c12 0x1af2682c3950e41 0x341e12282430a16 0x342637985d10e59)) (q (w 0x2552685c6750e19 0x137400c49558b12 0xa0e1418b869a1b 0x5aa5c3c6f31a0d) (w 0x283c67b4d0783f6 0x343e0af854a99ef 0x344637284390a79 0x10e4688861f1461))))) (q (q (q (q (w 0x196444e88990dca 0xd3c43c80e70cae 0x1424446823f06e2 0x914507887d0d7a) (w 0x28c667b88810486 0x28c265ec1f31979 0x21f2518cb870de6 0x293a526ca0f149a)) (q (w 0xe841a54b878af6 0x8c41138881107a 0x283c43e823f0486 0x20f2688c7351326) (w 0x15ec2da85290206 0x22a46888a0f10fa 0x293440e850b1462 0x1b7c33b87209a23))) (q (q (w 0x6dc01c84af088e 0x148c21485270af6 0x15143fe8ad69a27 0x1ff644a850b0ba2) (w 0x19414d831919f1 0xdcc4408d130ffa 0x1bc451888a90482 0xd2c1ca82450d7a)) (q (w 0x2254509883d047e 0x34442858a0f10fa 0x21e41218a4d103a 0x906526881d06ea) (w 0x83c44080b510b5 0xd3a05ac1e7044a 0x283c43e823f0486 0x2d412080e7044b)))) (q (q (q (w 0x344444a8a13107a 0x21f42858a4d103a 0x174430240b5941e 0x1ff62da871c8483) (w 0xe8438e85bb1079 0x1b84507887d072a 0x2a2618f8a8895af 0x2b1a67cc08902ed)) (q (w 0x31fe37085ad18fe 0x2b5c41e86d314e5 0x223451888a90742 0x3446507887d016a) (w 0x141d9875d0211 0x1d7615b82ad0012 0x1d740ce819b14ad 0x2d440e8d110337))) (q (q (w 0x90c1a5834f1462 0x676507887d047e 0x31f43aec4d10c31 0x12b444080190462) (w 0x1e8c41e8ccd0742 0x46408686d30dfa 0x31fc603871d0236 0x283c43e88a3072a)) (q (w 0x22541a585ad0dc2 0x22a411f8243033a 0x21f405a888d1462 0x22a20cec81d141e) (w 0x6760ce8a310e6a 0x66e05a8a310335 0x90c28886f90d79 0x4dc4ed4c7d848a)))))) (q (q (q (q (q (w 0x18245fc8c7f87fa 0x34462e88009000e 0x31fa689c49b0b39 0x3444689860703f2) (w 0x1d843e585d118fa 0xe84084875b0ebe 0x2254112834b0336 0x1c0028243033a)) (q (w 0x2d4518823f0012 0x181a002ca0f10fa 0x2b1a003c5d10416 0x2d444686e10a12) (w 0x2b5a004ca311152 0x2435e86f10e6a 0x22a405a888d048a 0x8fc1a580e71462))) (q (q (w 0x283c43e82250486 0x1400388950013 0x14f462c894a8337 0x60c36982f107e2) (w 0x6dc0d8871d0e3e 0x39c07a883d078e 0x1b84451823d044a 0x1ce40028a0f10fa)) (q (w 0x22a405a888d0b5a 0x264a0cec2211462 0x2d444685ad0e72 0x20f211eca311152) (w 0x4cc11e822d182e 0x283c43e819d10b6 0xfa44a4419d800a 0x57c3c785470f32)))) (q (q (q (w 0xd2c30383b303e6 0x22542e8822501ea 0x90c0cd8881033a 0xadc15982ad047e) (w 0x14507887d1462 0x57c1f489da8337 0x1f24689860903e6 0xecc3c787950f32)) (q (w 0x28c415b82b3055a 0x21f407a85d1016a 0x1acc4fa423d941e 0x1e24122cb430976) (w 0x1824689849b0f86 0x31f41a5823d0416 0x90c2e8822501ea 0x28c44508885047e))) (q (q (w 0x14507887d016a 0x1bb454b40058336 0x6740048880816b 0x2aa2002c005112a) (w 0x2042384009868a 0x4fc652419b887a 0x26bc28d8d0c833b 0x52455889750aa2)) (q (w 0x19240cd819d0f46 0x228c375861f08b2 0x196444c80051122 0x19f427e86b08337) (w 0x8bc2838616847b 0x90e1e389b4847f 0x145467b898f1151 0x293407a888d107a))))) (q (q (q (q (w 0x22440738375103a 0x21f41b88881000a 0x2272156c225141e 0xab443c86570336) (w 0x89428a8c808337 0x226440e8a4d111a 0xab443c86590336 0x209a002c0051122)) (q (w 0x107c30e416d82da 0x89620f87b28337 0x1ee2156c41f0f6d 0x303c0b642b3883e) (w 0x90e39b8242856f 0x300a30ec6e916a5 0x1b7c5bf475f8dca 0x1e6632f8cc68f1f))) (q (q (w 0x2d7a3d1c591128d 0x30440b647b383ea 0x1ee639a8c4c8f6f 0x17e62fc848d0bf9) (w 0x24c22fec59116d5 0x204240ec6570cb2 0x2a3a413c80f0ca6 0x161c240483d81b2)) (q (w 0x745c5485b8afa 0x48c29f89a090f3 0xd3a43ec6e10b76 0x143d2488184b6) (w 0x22162da88448f4b 0x223637e85a91341 0x1862448c4ad0e3d 0x140430a48958a06)))) (q (q (q (w 0x227649a8b4e9133 0xf2e33f83cb0e3d 0x1862450c12f0a8d 0x1cec28085af045a) (w 0x4960928ba29147 0x28ac29348a98a72 0x1d6c08349478b22 0x20ea083c0050e7e)) (q (w 0x1fe24d0c7fb0406 0x26864d081ed03ee 0x64009801d0ffd 0x1d743094a0f902a) (w 0x13f42d986148ebb 0x29361d3870e9463 0x1542547c2071791 0x2a3254bc05100aa))) (q (q (w 0x119a546c6eb08b2 0x176c39644678876 0x178c67e4ac78df2 0x17742a34ad78266) (w 0x1ebc22845dd8266 0x2d4e2bd8528969f 0x142ed85e11335 0x2dae19d894e96bf)) (q (w 0x2dfe36186d70a79 0x126e304849b0c0d 0x2a52513c005144d 0x144594a95800a) (w 0x1cfe002873e9167 0x27fa3a1c0050e85 0x143a649ff800a 0x1d1600287448e9b))))))))) (q (q (q (q (q (q (q (q (w 0x1e023a5c0050e95 0x143c14781800a 0x1df6002877c8f07 0x1de23a4c0050e91) (w 0x1415d4779800a 0x2cbe0028b2e8577 0x2dc2005c0050015 0x144cd4b71800a)) (q (w 0x2bbe0028aee9337 0x2c2257ec00515f9 0x145994b09800a 0x222e002888a9667) (w 0x322a002c00519c1 0xdd441c4b8b87c6 0x2f263c687c69747 0x7e42014c0f9a26))) (q (q (w 0x10e448e4c1187c6 0x1ef418b899a982f 0x316630f8ae8989b 0x31f648e8255116d) (w 0x1aaa63fc6970d55 0x1d42640c2eb05c2 0x1dca3a8c0730e7e 0x1cca645c25f0e96)) (q (w 0x15f43034ca58bc2 0x17443994cc78b92 0x4c00c87f499c3 0x1a9a67bc92d003a) (w 0x1202686c67d09f2 0x16a46724d118e9a 0x8145cc4d158b7a 0x1bbc0a885529a2f)))) (q (q (q (w 0x19dc3584d198a3a 0x12ac4484d1b8a02 0x347612a834e9123 0x20ea4ebc6d513ad) (w 0x212a68fc1ef03f6 0x348e07e8d2181ea 0x1662667c14b199d 0x1d8a3e1c7890f86)) (q (w 0x33c08347438e86 0x1d8e17c868e820f 0x34962ca810314bd 0x316a61fc3a1187d) (w 0x46c29b4d278b12 0x4cc2a34d298876 0xcc44604d2b8bc6 0x1a9a697c6591a5b))) (q (q (w 0x34c633386690a02 0x31a262cc6ed18b1 0x24d433586670dca 0x34be48b8d2f18d3) (w 0x26e2574c6ed15d1 0x1843244d338892 0x34d633586690c96 0x34de3da87ab08a1)) (q (w 0x123c24486531139 0x195c6964d398926 0x250c2ef8a949a5b 0x7bc0b44d3b8e5e) (w 0x34fe07e81669a7b 0x34ba6a0c2330c31 0x1bb43248449148a 0x19a43358b3f1246))))) (q (q (q (q (w 0x34c467b8d2d1276 0x1226244848f0926 0x292a5a7c74d169d 0x1944525c3690892) (w 0x104c24446518dda 0x18cc66c86308827 0x278c35d8c6c8913 0x171c2f789230a8a)) (q (w 0xf8c2bd88750c22 0xe8c11784010e1e 0x141c18788d706fe 0x1bcc16482c3066e) (w 0x31b6224841311d6 0x142c36e86e9122d 0x248c2a28d2d8a12 0x15ec30885c70bde))) (q (q (w 0x2e2c38781e710ea 0xc3c335866d080e 0x34be379841311d6 0x19b6335866d1a59) (w 0x16bc0b98a4f122d 0x78c30880c10af6 0x21d433685450b8e 0xea442b822b0ed6)) (q (w 0x1cd44a084491a5e 0x19a433385070d4e 0xb0c209833711d6 0x116449140c18592) (w 0x31b41b788370182 0x25041af836506c2 0x199c28386a70e6a 0xb241618413066e)))) (q (q (q (w 0x1bb4334866b0c96 0x19ac37686488183 0x3060608a4f8cd2 0x31b601e80db0845) (w 0x77a696c459149d 0x11d44f18c6d06c2 0x31b60428143042e 0xd7c1bf866d0a89)) (q (w 0x174422488a718da 0x104c16183370a0a 0x7e420243378592 0x17dc19b887507c6) (w 0x192c69a8d2d1246 0x124c24786690dda 0x304496830f0cd6 0x306527841311d6))) (q (q (w 0x5dc08a810b0845 0x261431943378446 0x199c16682c9126a 0x19a457442c98cd6) (w 0x1454666435f8cd6 0x1b8428a8c14891f 0x7c420244938b5a 0x302336c3e30bef)) (q (w 0x2e1c39040c186be 0x6dc199894a86bf 0x34942bd80e710ae 0x25041e98a3715da) (w 0x1b9436f8429122e 0x79c15186330c6a 0x199c16682c3080e 0x104c475830f0cd6)))))) (q (q (q (q (q (w 0xa8c31942c38692 0xb0c1d189410dbe 0x104c475866b0cce 0xa8e060893b1a72) (w 0xb0e49a86e70591 0xa8c164c8d70ca6 0x31a2151c0c11276 0xe7c3c142cd8ca6)) (q (w 0x21423943d3872e 0x215e37286328827 0x24ea453c74d0f5d 0xa8c46080c10cae) (w 0xf6409583688183 0x24d610584048547 0x1c2a4a5c7710ef9 0x15424c2c6f50b06))) (q (q (w 0x1846334a37828a 0x19a406086a8949f 0x93c1a84ae98cce 0x31b612a834a98cf) (w 0x3336377815714ed 0x176448b892310ea 0x18242c485c70ba2 0x141440a82090c16)) (q (w 0x19a406086ab09ca 0x250439d892d0cce 0x1af243ac8eb0e6e 0xcec1a54d2581ae) (w 0x1754345872c9a5b 0x20dc43a8ae89a5f 0x1c141fd873c90eb 0x2ba63a487de8e7b)))) (q (q (q (w 0x29aa698c0fd06a1 0x29ae28c8347029a 0x24b269ac5e10901 0x199c334873d19f6) (w 0x19a435488750182 0x248a39ec0c10cce 0x24ec2728b3f134a 0x199c33486570d56)) (q (w 0x82c46080c10cd6 0x250439a892d10ea 0x19a435488370e7a 0xb224d2c0c10cce) (w 0x1b844cf42c981fa 0x267c1648916933f 0x15ec4a0816b01ce 0x19a43358b3f1276))) (q (q (w 0x14502852a8593 0x235c2c3885b13fe 0x194c16682c3122e 0x205403680671276) (w 0x197428282c9167e 0x30435589050cd6 0x174449186670cd2 0x182c304855d0baa)) (q (w 0x24b410586ab09ca 0x30433386690e6a 0x1cf44d286a91282 0x304333866910ea) (w 0xf745b042c3906e 0x4bc09a874c8593 0x1bdc1ce870c859b 0x1cf659f893a8cbb))))) (q (q (q (q (w 0x292241bc429137d 0xf743c048758b1e 0x142c4a348d787c2 0x1ce42da8c46920b) (w 0x29260908a62934b 0x304333866919f5 0x83440a492d925a 0x24b427285050c12)) (q (w 0x298e25f899a902b 0x29a25b0c4e508d9 0x83462e4d39868e 0x30fc35d8a129a87) (w 0x351e02d81dc9a8b 0x2cfc49185d11029 0x230432b893b0d56 0x30433586670cd2))) (q (q (w 0xdd41614815925a 0x16241204815902a 0x1aa427287371282 0x30433386690d56) (w 0xdf446040c1925a 0x23ac06089228ccf 0x195c39e40c1902a 0xb0c333866b0cd2)) (q (w 0x30640a88eb0182 0x31a2333c37d11d5 0x30606089170cb2 0x30446088150ccd) (w 0x4d40b340c18586 0x229c67a42c380d6 0xe1c1c284008ccf 0xf343fe46698efe)))) (q (q (q (w 0x16d45c9466b8e6a 0x13144bb473d8e6a 0x20562f085450ffb 0x1f1e3c687c70b35) (w 0x32c26d80a108c5 0x130c3fe48a788de 0x166c23d84508ffb 0xb340fe87af0f96)) (q (w 0x1940b3816b026a 0x1512460c44908e2 0x1bd438748eb99ea 0x19cc38649178b06) (w 0x24b61e08cda9247 0x2c0a1c3c3870efd 0x216a49dc5a30b66 0xf644c14941859a))) (q (q (w 0x1ce42da88989727 0x1bc43964c69845a 0x1bdc6854cdb8e42 0x17843c546f78fbe) (w 0x84c116886c9a93 0x353601487a49a97 0x59c26180291409 0xa40b54d4f8a92)) (q (w 0x25142b28d4e9aa3 0x142c294852b093e 0x354e38483509a9f 0x19946aacbcd11d1) (w 0xaec3c94d578cbe 0x1d2c3bf42bb8766 0xb342ed8d348767 0xe7c12c83509a6b))))))) (q (q (q (q (q (q (w 0x248e1d389229ab3 0x86c6adc7351325 0x357e280846a9abb 0x28143b38003026d) (w 0x15f424f816d10b6 0x1d9e2628d36826f 0x20e26b0c28f0c99 0x198c35e4d6386de)) (q (w 0x5ec49f4d658cca 0xe7c1a84d678cbe 0x1bec5834d6984a2 0x35ae37c8480960f) (w 0x18a6b6c3350829 0xe0c3984d6f8142 0x1ec40cd46fb8df6 0x35c611389928337))) (q (q (w 0x35ce2c885830f69 0x35d649385b510a1 0x238a6bbc6770c69 0xe746964885910a) (w 0x14ac24f87a49a5b 0xf1c20a4d798a52 0x23941b988309af7 0xe546338ada9afb)) (q (w 0x35c26bfc677132e 0x86c41d4d718b6a 0x1cd439b88e29b03 0x335e01b8cd69b07) (w 0xd42682cd050699 0x233a6c2c2510756 0x1ea43b94d878e6a 0x1b443184d898862)))) (q (q (q (w 0x363634282749b17 0x234c4ad86df0f21 0x304167495b91a2 0x275606089d4859f) (w 0x28721f6c0c107d9 0x3041df4a1d8182 0xeee06083ba877f 0xf5a1dbc0c1076d)) (q (w 0x30450a43d78182 0x2b360608acc942b 0x4a501c0c11405 0x30417240138182) (w 0xcae060832a85cb 0x7200cc0c10031 0x3040bc401d8182 0x2dee0608b7a82f3))) (q (q (w 0x2d2a5cdc0c11735 0x3044e04b4b8182 0x33a60608ce89383 0x339a611c0c11845) (w 0x3045ba4ce78182 0x306060887896eb 0x1d0a43cc4990c15 0x20a26c7c16d019e)) (q (w 0x1d245884d918026 0x2a9e3498aa69623 0x1f826c9c28d064e 0x643f84d95803a) (w 0x1aba6cbc013003a 0x11242a44d998d12 0x213c110883a9b37 0x646c84d4b9a96))))) (q (q (q (q (w 0x19ec3194d91803a 0x18d26cfc2651b3b 0x285a6d0c2650cf6 0x1f526d1c8cf18d2) (w 0x21826d2c013003a 0x1026d3c81b01fa 0xe8c3884da9811e 0x36b635a834a9b57)) (q (w 0x365600980191b29 0x36be1cb839f0f01 0x1c3a6d8c3a91081 0x2244c54db39b5a) (w 0x206408188229b6b 0x3f44184db7942e 0x36044274db991a2 0xe7c4cd49bd937a))) (q (q (w 0x26a64d488409b03 0x3126ddc0810fa9 0x6dc0ea83bf063e 0x3120eac08f035e) (w 0x19c0b440c58146 0xc8419482ce9b7b 0xb3a6e0c2a91b7f 0x6dc0d880910306)) (q (w 0x8b44314dc3877e 0xfd41674dc5842a 0x1945b043f587ee 0x363a5b0c16b0c12) (w 0x16a45814dc7820a 0x7400c801e9b93 0x1bd42b34dcb8026 0x37362148cca8acf)))) (q (q (q (w 0x249a6e7c02d1af1 0xd2a6e8c92919ba 0x36926e9c39f04b2 0xe7c6454da58032) (w 0xfac1674c8b805a 0xb3425d84809bab 0x3ec3048af50936 0x375e20d85d102be)) (q (w 0x2ad26ecc8fd0fe1 0x208a6edc331186e 0xfbc6ea4da39b46 0x5340a987f49bab) (w 0x3b407d874c9bbb 0x37662138dd89bbf 0x37862f585f11b21 0x260a6f1c2db0695))) (q (q (w 0x1d8c2004de591ae 0x13cc30a4de78e5e 0x287c1674de98e6a 0x2c6c2004a1f87ea) (w 0x37b61fa81de9bd7 0x2f7c33b86df1b15 0x33e61138cf89bdf 0x37c61a682d904bd)) (q (w 0x15126f9cb9b0829 0x375e28589451bae 0x1f1a6fac2df1621 0x99452047c7893e) (w 0x37de349864a9483 0x37a26fcc7351129 0x1a543564dfb8be2 0x280c38b83211bfb)))))) (q (q (q (q (q (w 0x37fe39a8bde8e2f 0x192a700c685059d 0x782701c72f0d12 0x16cc00e4e058302) (w 0x17c6a34e078b46 0x1c5e27987169a8f 0x36d4118850113a9 0x10d431a4e099996)) (q (w 0x15a42e04e0b8cf2 0x16842d88d909c1b 0x37ae1f08dea9c1f 0x11c423a84cf08c5) (w 0x384e34489b89c23 0x9ac70ac43d0c69 0x38660168aec9c2f 0x386e35f86cb0c6d))) (q (q (w 0x266a62dc5d318b5 0x14aa70ec5910b06 0x2ba433a46278c4e 0x387e19486aa95d3) (w 0x14046da89d51995 0x23ae475860493ab 0x1ac2710c3f706d1 0x16cc6724e2389f2)) (q (w 0x389e0f881649c4b 0x2062714c185035d 0x112c6884e2b8b2a 0x11247094d11889e) (w 0x35e4016852a9c27 0x161c5024e2d869e 0x14ac29480031c5f 0x2940654e319c5a)))) (q (q (q (w 0xd3c1cf825e9c67 0x47174e35869a 0x252e4a5825e9c5f 0x1f1e29587c70a51) (w 0x3f41a68c8b1479 0x14a421789409917 0x2d824a0c50b0a56 0x1b446324b618892)) (q (w 0xb3271bc6df1bfe 0x1f341b44e3980da 0x38f66fb82ce9c77 0xfd41b486d9068a) (w 0x13f40604e3f8dda 0x24046f786fd09e6 0xd42480cdff1c6e 0x1c626e7caed1b9e))) (q (q (w 0x1b7c34184351b16 0x390601383509c6f 0x390e38e86c50af1 0xaee1c182d90575) (w 0x2dea453c087114d 0x391e1418e45877e 0x389a722c5b51c89 0x16f46e44e278266)) (q (w 0x39261238c649b93 0x33fa725c2091441 0xe541a84e4d8412 0x39460f481649c9f) (w 0x36144594e538266 0x115434889b89cab 0x2c0c37e871c9caf 0x2aa41674e599b92))))) (q (q (q (q (w 0x396e1468e3e9553 0x2a2272ec62b0a55 0x88442f4a89810e 0x398634886ae9cbf) (w 0x26e2731c6910d4d 0x363431b4e6585fa 0x18da6c6c6df0c62 0x302733c43d04e6)) (q (w 0x2abc35486fd0d22 0x10d466c83c5065a 0x187c33b86330c62 0x208432c88310dbe) (w 0x3364149896e99b3 0x1eba734c8330692 0x142c29488eb000a 0x1afc361864891d7))) (q (q (w 0x79c20a871d0d3a 0x1cb430483d90de2 0x34dc26284bb194a 0x15ec2c3857d0e3e) (w 0x2514224804d11d6 0x329628585d113ea 0x196442085b51171 0x32b40604d759aea)) (q (w 0x18c437e8b9b086a 0xdcc7344cad8c66 0x214434989ca9cd3 0x210441f8659159a) (w 0x196449349cb878e 0x19dc736c8b91cd7 0x39be35786a90a02 0x226c632c6df18c9)))) (q (q (q (w 0x91c126887b0cb2 0x1e3c3688cac9ce3 0x32b633b86df155e 0x214c6048a131251) (w 0x32b41dc83c71736 0x227c45e881d0cee 0x39d632c88309ce7 0x39de7388821195a)) (q (w 0xde41bd865911a1 0x234432c88ac9cf3 0x39dc6568e789cf7 0x1aa273bce691ce2) (w 0x2b3433b8b9b0d26 0xee41e0887f1cf6 0x208a73bce691cee 0xa4c734897f06fa))) (q (q (w 0xdf440f4e779cee 0x227c656881c86fb 0x20cc1bc88d29cf3 0x199a734ce691cee) (w 0x18140678101009a 0x142c29489f5128a 0x39a2080c58b0ba2 0x32b449946678e6e)) (q (w 0x22ea734c8a50cb2 0x21ba73bc87b195a 0x346c45c4e7d995a 0x195c4b74e7f9176) (w 0x1b4450646678cce 0x19dc4cb8aaf0af6 0x1bfc5294a0d8dbe 0xa345544e818306)))))))) (q (q (q (q (q (q (q (w 0x35e2554c6ed06d2 0x1cb2741c2b7067a 0x27d4216857d0ece 0x38b46bc85290d6a) (w 0x10b628582b7137e 0x21426bcccad124d 0x1bfc1a28aa91a0e 0x203c5cd832d00e2)) (q (w 0x8841f88179082a 0x196473c8cad1cfa 0x106c4b24aa98cae 0x2aa65548d789cf3) (w 0x2aa2742c2931ce1 0x4bc0998e69085a 0x3f44a2812b026a 0x2aa674286570cb2))) (q (q (w 0x3a141498cad1cf5 0x2ce41168aea9cd3 0x19641498d7510a2 0x2aa41b58e689673) (w 0x35e46568b389553 0x39a42e88e850cb2 0x2ce607380f701fa 0x39a61108b531131)) (q (w 0x2ce42e3850b1cfa 0x2aa42e88d790bc6 0x37ca554c6591d0a 0x2e6c4e54b3987da) (w 0x272e1e383b910a6 0x39be5cd86931cdd 0x39ca64bc6df192d 0xa4c743c50b1cde)))) (q (q (q (w 0x195c73c81011d0a 0x39be73788d29d13 0x195c14981011d12 0x3a1a744ce791d0a) (w 0x17447378acd0772 0xf0456689cb1d12 0x195c7428aa90772 0xdc473949cb8526)) (q (w 0x39da554c50b194a 0x1edc554865306e2 0xdc445647b79676 0x2d4a3dbc7b71553) (w 0x19f46d24ca58a16 0x63c652871f1bf6 0x2e6c37f83450726 0x217c11083f1082a))) (q (q (w 0x272c45c89450266 0x27641f64e6f81fa 0x39ba739c4150a02 0x272c3db8aa906e2) (w 0x8b4575873c8f6f 0x39c07b88411aea 0xdac3db473d9172 0x2bae1b8887a8f6f)) (q (w 0x1e923dbc9cb0f6e 0x14a26a8c9bf1aa2 0x164e2858d510b26 0x368e0ae80fd1b45) (w 0x142c45c8e6910bd 0x39a62e885e30b8e 0x17446d189cb06e2 0x27626d1c7b70b8e))))) (q (q (q (q (w 0x8847394e6f8a02 0x39dc6bc8e7d0662 0x174439e8e689af3 0x35e43118da306ee) (w 0x1edc2e885e31396 0x4d4097859286ef 0x164e4df841902ca 0x199c4e58aeb06ed)) (q (w 0x26fc315835086ef 0x1ede50b8aa90e7b 0x21045098b9b1cfd 0x37ba509c50b115a) (w 0x142c4df842916a6 0x1edc1b88a1296a7 0xf041e383b9072a 0x199c1bb89cb15d6))) (q (q (w 0x18fc2168dd086ef 0x112471686b50e5a 0x151459d8135025e 0x10b615b850b128a) (w 0x35fa1bbc73706ed 0x17c461e46678af6 0x272e3c78b9a8f6f 0x1aa437e86911605)) (q (w 0xb9c1708891155e 0x187c31984890c62 0x239447386df0cee 0x284e14986590cae) (w 0x25ba4eac21b13a9 0x271a575c3771426 0x28f44a283390546 0x3f42e889bf0c56)))) (q (q (q (w 0x38fc0958944987b 0x39626bcc3771106 0x22144da8b7b08aa 0x35e44318e53108a) (w 0x22161bb86ed1106 0x1b0c326844912c9 0x1bb461e80fd110a 0x22161bb865311ce)) (q (w 0x25962d085b11605 0x71c58186fd1c85 0x259438f88990cfa 0x178c4318e3f1cae) (w 0x14044ec88850b8e 0x29bc3768c3d11c6 0x2314441865311ce 0x2bac1bb8a13115e))) (q (q (w 0x22145a988e4910b 0xddc4628aeb01fa 0x4cc71f8862910b 0x2c0a5bdc8830256) (w 0x1c641c5867d0af2 0x1b4436186d7059e 0x11242e388fd0506 0x27645bd8549128a)) (q (w 0x30f4471850112ca 0x2bac53786ed1cae 0x220c285865311ce 0x221450988af118a) (w 0x3f45a9488586ee 0x231444288e515d6 0x10d4504488586ee 0x395c14f86ae92cb)))))) (q (q (q (q (q (w 0x26d458184ef0d22 0x223607b8845111a 0x1ac2504c4ef1cc1 0x282458184f90cfa) (w 0x220c37e86ff1b7e 0x2234652871c95d7 0x239c57586e312fe 0x221432c88af0ca6)) (q (w 0x404471488d86ee 0x24b43498321156a 0x220c46d888d1406 0x239c32c88af110a) (w 0x1a9a446c3770ca6 0x2c0c349892d89de 0x2abc3c786fd059e 0x39924bfc6771106))) (q (q (w 0x1a4c35386a908ca 0x18c421a897f1406 0x195c473861f1a02 0x119633b86e31106) (w 0x1ac459284691b81 0x280c1de83210d52 0x35dc31986d1155e 0x19dc23288af04d2)) (q (w 0xddc441888d11ca 0x25ba1dec8850dc6 0x1bb461e48858cb2 0x194c473865914de) (w 0x23141de8d83110a 0x1d9c66d488586ee 0x25142bd8587009a 0xf3c2938a2913ea)))) (q (q (q (w 0x211431884890852 0x195c47381010c3e 0x23a446d850b0526 0x221447286770dbe) (w 0xef46c185d106ee 0x25bc07e842c8203 0x17444428735118a 0x40445783bd1b06)) (q (w 0x4ac617410186ee 0x26fa3b3c369085b 0x2092442c5d11bae 0x18c4214888506de) (w 0x239c6c186770c3e 0x23a432c865711ca 0x40437183bd06ee 0x4041b688ae877b))) (q (q (w 0x398a080c377077a 0x19fc167437789de 0x1bfc589871f077b 0x1aa2442c71d0da2) (w 0x4a446c67f05c6 0x1b44589497f8bd6 0x28a6376872116ea 0x1aa2575c6911859)) (q (w 0x241674b2585fa 0x2c961828b248013 0xb8624482e10c65 0x1c825a9c14306d1) (w 0x1aaa5bdc6fd0b52 0xf7454a4c2d85fa 0xb3a61ec7310e5a 0x329636886ff1626))))) (q (q (q (q (w 0x12226bcc3f503c5 0x13c40634da38da2 0x37060978dce89e3 0x374627685f10c1d) (w 0x3802716c4e70c11 0xfd40044e018dfe 0x14aa004c7210d0a 0x38be71885291c5e)) (q (w 0xd2a6d1cda30e31 0x1346c74995932a 0x184c54d8de09b1f 0x266a718cbd31c1e) (w 0x380438f4e438676 0xf42700c3bf0e3a 0x1bc44be4e598712 0x38861468e2092fb))) (q (q (w 0x12da730c5b51c01 0x10d42de84fb0126 0x9441a54e658d06 0x28fe08a8a3e9cd3) (w 0x181a739c3fb06fd 0x1bb47104e7787fa 0x38c2bb85209c43 0x14861a28a0b0726)) (q (w 0x8f22bbc1191771 0x1b8c335423d8e6a 0x282e39a8d708cd7 0x3922117c22f1849) (w 0x1b9c7334bb9849a 0x346e39a8d1a9ae3 0x27fa589c6ed1625 0x14442ee49ff883a)))) (q (q (q (w 0x1e9620c87a48bbb 0x1d0a5cec6eb1739 0x5b4083474382da 0x256e382895a820f) (w 0x35325a7c41b169d 0x3f46e34d4d8836 0x380636f8e009b8f 0x22a2724c6df1cc1)) (q (w 0x106450248a98dd2 0x281620d8d368833 0x1ee2688c41b1a21 0x1cd438b47b99a36) (w 0x11962328a128e2f 0x289a004c6df0011 0x440ea4a279676 0x34de39a8e4483ab))) (q (q (w 0x35325dcc6df1771 0x3dc7294d4d808e 0x261df80089c8b 0x249a0eac21103a9) (w 0x16843074e618caa 0x1bfc1de4e678bd6 0xefc1dec71d0e3e 0x1b2436a83689cfb)) (q (w 0x15ec36887209cff 0x10a46c587209d0b 0x1e42394d8b8af6 0xb3c3688d009d0f) (w 0xc04501878f155e 0x2aec50f43018d4e 0x13b40094abb87ea 0x7f40b24e8989ee))))))) (q (q (q (q (q (q (w 0x3a360c281de9d17 0x346a747c253069d 0x2b3c39943018602 0x3a4e01c84469d23) (w 0x3a56102820b1031 0x5a474bc06508dd 0x13c605284f09d33 0x3a6e41080f71081)) (q (w 0x214a74ec2150c29 0x214274fc8d30206 0x2352750c8d10206 0x14145444ea381fa) (w 0x12c22786409513 0x3dc429404b8e86 0x19643eb4ea59066 0xb3c1368ea78faa))) (q (q (w 0x71c1b48e21051e 0x6dc0e481810306 0x2b7c3768341036a 0xac6c785469d53) (w 0x149c2e889f5000e 0x3aa42bd8d750a52 0x65c080850b0372 0x27e43034d8f879a)) (q (w 0x4042bd8d750ba2 0x3aae32c886e9d53 0xc5457e4ead90be 0x2c1c41088350622) (w 0x1dac2f18ad51216 0x3aa40db81e71d5a 0xd243828adf1b1e 0x4041e68b21032e)))) (q (q (q (w 0x2e1c5144d8f8dc6 0x19dc30f826f0c62 0x2c84738850b1b1e 0x22f2514c6e3079a) (w 0x207445d8b878ca6 0x26fc6c585289b1f 0x195c4944d8b8a16 0x195c4194ea99172)) (q (w 0x375c758c8211d5f 0x362c75485d11676 0xf345148d8f0cee 0x82c5b04a298dc6) (w 0x21425b0c5d113ea 0x30744208eb38cb2 0x32941af4eb59cda 0x2fec680863106a6))) (q (q (w 0x19dc37186ed0c3e 0x210432b885286bf 0x3ad41af8ea9183a 0xfec1bf850b1452) (w 0x2082514ce710202 0x39b45b08c1d9cea 0x2d8433b8d8a96c3 0x39c1aa89bf0852)) (q (w 0xdfc371850b1452 0x375a1aac10107f6 0x1d9a514c5d11676 0x26e4357844905fe) (w 0xbfe376828d0d26 0x20c42da86591d35 0x15ec6ba852901ee 0x140417f47678c02))))) (q (q (q (q (w 0x1bb43b388851406 0xd04371850b1b1e 0xc023b3c7351ce2 0x1cd43b386770a02) (w 0x4041fd837f1ce2 0xff4519430186aa 0x182439687331b8e 0x13425d84c517f2)) (q (w 0x142c2e8854713ea 0x161c2be8a0486ab 0x142c2a3804d11d6 0x17444fa83550ecf) (w 0x357443748eb8a16 0x21442948ae10af6 0x23ac7368a0b1d42 0x5740b6850b1266))) (q (q (w 0x40473d8d8f0c7a 0x40c1d0873c9467 0x23ac45c8a0b135a 0x39ec5198659117e) (w 0x5740b6810106de 0x1cf66c7863d0602 0x26aa519ce671139 0x13145134b618cb2)) (q (w 0x142c2e889f519b6 0x340639086f10202 0x40c42789bd036d 0x1bc45408d01119e) (w 0x28342bd87350e42 0xba44df80e70a4e 0xdbc24482d105ce 0x18f418081010a16)))) (q (q (q (w 0x187c318842917f6 0xba639e86770dbe 0x1a9c74f8837186d 0x3aa439a85011416) (w 0x1504469893911d6 0x2836080815d02da 0xf8c35a8dc71c5d 0x18fc56387330e5a)) (q (w 0x27d41aa8945009a 0x20da680c50b0ba2 0x1a9c4d68c370206 0x22e439a85011416) (w 0x195c45f89ab1a02 0x4042a0836f141a 0x188c180815d02da 0xba6174873d0cee))) (q (q (w 0xc062e88b3b11d5 0x234a39ec4ed1931 0x106c262863f0ece 0x2fec17384888ecf) (w 0xadc1804a0b8c3e 0x178c74885448603 0x11742114a0d87c6 0x4ac2248c2e9933)) (q (w 0x35761438e3f11fa 0x35d6468865311a5 0x15124c4c9891251 0x10bc4608c2f1a6a) (w 0x26fc2948429093e 0x34d615b850b01fa 0x34d4717c375105d 0xc0631e83011256)))))) (q (q (q (q (q (w 0x1a241b483d90e65 0x4ac32689b90db2 0x1bb44fa85470892 0x142c4678e678ba2) (w 0x399c4934e91850e 0x142c1438e910602 0xc06382810105d2 0x10bc71f88c10859)) (q (w 0x14a445284790852 0x142c07e8d35137e 0x20da216c2b70c7a 0x20c69b84711b6e) (w 0x30bc21382ff0892 0x5340a986c30db2 0x207c71f8d5d0256 0x14041ba89d9085a))) (q (q (w 0x1bb439a86010e0a 0x10b608082e9050e 0x3784009838b0af1 0x2f6c17f867d059e) (w 0x1b6436b8829110a 0x32940a681530d86 0x27647078e3f1aba 0x10b443f85011cae)) (q (w 0x1cd417486ed050e 0x4ac6a742ff8602 0x27646dc88311c7e 0xc0439a850106ea) (w 0xbfc44d893311f6 0x34d217fc2e9050e 0x391a216c76b10e6 0x151436185b50892)))) (q (q (q (w 0x2b842f18a0d1032 0xba4285881b103e 0x10b41ba81010e6a 0x18f417481010e0a) (w 0x208a216c6ed0c02 0x10b443083750ed6 0xbfc18082e90202 0x1dac1ba88308603)) (q (w 0xbfc180842d90de 0x24a217fc10105d2 0xadc329893911d6 0xc0608082ff1aea) (w 0x24c44998d01124d 0xbfc6ba8301056e 0xdd441943018202 0x1c1432989391a6a))) (q (q (w 0x35d423cc10105d2 0x2306180860105fe 0xff444c85c7138d 0x35446458dcf03ce) (w 0x127c2bd8135025e 0x20c44df85291a9e 0x230449989d51b72 0xadc17482930a16)) (q (w 0x1cd408082ff1aea 0x180423c48c18602 0x35d418088c1085a 0xbfe174810105fe) (w 0x27d42a3804d0e85 0x29046ae43018ba2 0xbfc174861f1772 0x399c506886c885b))))) (q (q (q (q (w 0x11e628586ed050e 0x11e23a1c3751045 0x187c1748101085a 0x16d4611442d85fe) (w 0x11e639a8bb90cee 0x16c406085011cc5 0x1cd423c89010b42 0x187c5fd8631085a)) (q (w 0x1b7c174810107f6 0x3702060c2ff0cee 0x5ac0b28395008a 0x142c07e820b1b16) (w 0x40415b86df0c46 0x208c6db8592885b 0x4dc29544799086 0x4de0268dc70a52))) (q (q (w 0x4dc1f187670e65 0x27d41aa8b3b0a8e 0x188c28585d1085a 0xe546e741378202) (w 0x353c6c58135025e 0x1b7c311850b01fa 0x93c6bb4355856e 0x14ac1ca842906a2)) (q (w 0x19dc36f850b1b16 0x164e31f8544885b 0x4dc49583551c5d 0x30417f867705d2) (w 0x4bc24d8d508183 0x27d4026820b1452 0x1d0c28585d10a8e 0x40431188cf118e)))) (q (q (q (w 0x30617482ff0182 0x16d470083211a35 0xdd439a8bb91032 0xba4216810301fa) (w 0x11e209bc0c105fe 0x383c10084d91b6a 0x200c72489011086 0x346c35383330642)) (q (w 0x30439a81370a02 0xbfc31186771772 0x306174810107f6 0x40641886531065) (w 0x306060836d05d1 0x18246a684bb1281 0x161c0b589f51676 0x26fc0b28607025e))) (q (q (w 0x174473c850b0416 0xbfe3298850826f 0x1b8c5018afb059d 0x226c329889e86ab) (w 0x740098426885b 0x1b0c38e44798032 0x17845a747678da2 0x1cb45a189fc9183)) (q (w 0x4bc0b248eb9292 0x44428c8a689203 0x1bb41b4828f0faa 0x4d40b2494197fa) (w 0xd4412d888a93ab 0x157c2a249d99ab2 0x1eb63d687b119ea 0x157c4fec1350a8d)))))))))) (q (q (q (q (q (w 0x100a2afc7b10f5a 0x5344144a6991ae 0x1bf438c4afb82a6 0x25a621c89689917) (w 0x27c46c6803b17b9 0x32fa5eec61f0872 0x369267ac6771416 0x263a680c5a50b6e)) (q (w 0x35ba69ac1110a32 0x11740a98d3780ee 0x16ec6234d4f851e 0x354634986ae988f) (w 0x5e419a8d5d959a 0x35ee19a8d7a9adf 0x111452a803b0a6d 0x2b342078d509b17))) (q (q (w 0x1bb42808993110a 0xb926dcc7390b5a 0x1252191c4150646 0x1bb44428aeb0cfa) (w 0x1c7437e871f0ece 0x20247388d6e9b83 0x1abc35a8b789bc3 0x37041ca8409069a)) (q (w 0x3046f0cde10dc2 0x35744424e2f8ba2 0x21a43fd86e1066a 0x1bb40608e2f10ba) (w 0x21846b788029abb 0x18242728d5d10fe 0x5926aece4d0ba2 0x35745094d6f8266)))) (q (q (q (w 0x35bc7398a570af6 0xf1472d8acc9abb 0x4ac2bd8e2f9b82 0x1b8453281650c0e) (w 0x21ec45a88af10be 0x39cc06085411aba 0x82c5094d5d9ade 0x20fc2dd87d89427)) (q (w 0x35be00d8011002e 0x391e4048d7b1095 0x396e566828d154d 0x391c5b48335082a) (w 0x391e1f88d6f0e0a 0xf1c20a8e810655 0xcae1f888091096 0x3045b180c11c8d))) (q (q (w 0xcae447832a96c7 0x1052731c3c70645 0x39e61e38e7d064a 0x1fe419183351cb5) (w 0x1ffa72dc3f11cf2 0x4400b883f1af6 0x1b841f88e5b0036 0x2e226bdc0c10656)) (q (w 0xf1c191871d07b2 0x1fec41d86e10ba2 0x2d8c6bd885d10d2 0x7cc0f380c11426) (w 0x398a509c1ff0412 0x210437083f10b76 0x22d4457885f1002 0x79c0608a1310f6))))) (q (q (q (q (w 0x7fc10481f30416 0x9143044a139aba 0x284c39b837e96c7 0xa3c22e8d369427) (w 0x34de19c83689713 0x22ba6aec4c5169d 0xa3469b4d7b8e6e 0xf14566834d1baa)) (q (w 0x370272dc6ed072a 0x1b84303857b0e6e 0xdfc72d85d11056 0x398e411881f0182) (w 0x1fdc6b6c3f11ad9 0x20640f682031036 0x79c3708dc10b76 0x304415881f1cb6))) (q (q (w 0x208c0958e630e6e 0x33f2731ca1306fe 0x954418861f1556 0x152c4a98449069e) (w 0x208437685d11cc6 0x2442509ca131046 0x23042a44aab8cb2 0x230635d833d12a6)) (q (w 0x398e0478121036d 0x39e62f880a503c5 0x3a462d085b11111 0x3a4461385c71bc1) (w 0x140c11983f11cf2 0x4ac099880910d2 0x22d40b5816500e2 0x1f626f0c7390182)))) (w 0x26cc72d801b0022 0x309c2f588891712 0xfc439c8e791d22 0x184f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,436899747228819481),(4,626473226191728006767756697757),(5,25994340227052891329839108),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,515044718053547161499015979150),(26,13960265861),(36,151043193563002863555249766407),(37,2231320101671668984119251607633924),(77,436900846606229533),(78,8412530502476195242009),(88,113260906135695),(90,130857387729071),(93,1819515279198765102),(96,16979255381),(98,53199193144132843315757192),(104,10404224882845128286229),(128,126459139260440),(131,15717068780757343856017412),(139,689132662241525788),(146,7859209291242790887558),(155,3579060210200840708116),(182,548888),(185,15101100168),(188,9334921799390081573009),(189,8389492828),(195,8080475631340185878675),(202,4462669916623847844076646281920645),(205,262474119626695511910847709250),(206,127008022667411),(234,42041297915282561720822145164371886213),(274,218259904036963),(279,1013431976714248337),(286,139103322087600),(287,1153045214564393105),(288,53332488675408),(289,139101979811997),(290,436896998047211552),(302,10773132750418941878276),(303,10773348923201055662084),(314,810742502202318980),(315,1026919682631073957),(316,8117526753722108256404),(317,1026919682362613892),(318,1026919682631049348),(320,1324114368627269638),(321,1108012515215138985),(328,1035923583082487942),(337,1107983376008601623),(342,224307217989731),(345,216060880781411),(347,5704802357),(349,307041168638461097597651427356),(352,1135012671898681500),(353,391835709247488007),(356,7382507579),(358,15089828501747556081668),(359,102266259734690),(368,73753182891143742128267432),(370,633901773675207329297907171490),(372,139099495915605),(383,125354795393052),(384,29319661228435246678163460),(401,42540427918928269018182463084981125265),(405,5192923320274895634400750623490064),(411,492749102924242514252317917318),(415,1842004136921817106),(417,968373436358566035),(426,77380587498728999716487330),(431,76473081517811180455501906),(443,140753327939791),(445,84116934918184),(446,106114214813720),(451,1819488887564034066),(455,9076897086833086128283),(456,12950091770787864870978),(473,19949416080169151068422148),(475,869298643609600157),(477,851279847053607069),(478,77380587606836832189661346),(479,1139514621251829917),(485,1153060607593193645),(489,15089914069593136472110),(490,8264789916147530276873),(491,68009604521225754697244822),(502,869299742987010207),(505,9298023808193998979227),(506,105014904504479),(521,114362498097297),(523,80273342496835),(524,32040223973969267557703684),(528,887298196832829572),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(534,15436906659),(536,1459221259950268420),(547,1026937276964839556),(552,1468229558850871302),(561,1035945575865442438),(562,9445872502351981969449),(563,959381083127947397),(572,124809201172684),(576,15053020595190753755202),(578,923326993851793540),(580,73753182891143742128226472),(581,932334193106534532),(583,1139534415213011140),(584,986377388634980484),(585,1139534415213011077),(586,119860593524899),(589,53332622811168),(608,436900846203305999),(611,4058707082415199346758),(613,9445872513898734166197),(614,125908847091925),(629,184724061036560),(632,7637672709877039988872),(656,5071206585475893846513996392792251),(664,604181540181999570305777287332),(667,120960574849172),(671,1130537661654278292),(680,122060220711062),(683,123709488226454),(687,551275048751903001356574278560723528859673),(690,52232909922324),(691,4612109407376003186714),(699,707149264137011284),(713,499956189795901522),(742,436899747496984607),(750,50033617788953),(763,292768063861022745),(764,123160269340830),(766,68725181653069),(782,8117535783463230546077),(784,15436906723),(787,3726688205987186515988),(794,129757741613220),(797,131401304367238),(807,130857387614374),(808,589329282504707858800415850583),(814,68726724976693),(819,77380587539269637263237140),(820,14905261974123822055442),(821,1139548159779184797),(822,35737349382169),(826,1639370194458083372),(835,1135037413527748780),(839,1648378493358686254),(843,131407076245678),(871,130857387319462),(891,117270416639039205540323372),(893,6308732987),(897,138555311210682),(907,626465670110148971608518500514),(911,1153060608667254972),(913,436896997308620825),(926,1013430876330262687),(927,1751936540138848260),(928,67102393472023290916814995),(929,98967388323864),(930,1787965337157812228),(931,50583239548948),(932,1751958533056086060),(933,1823994134176776196),(934,1842008532686258180),(935,7748447747163028619411),(936,19948751844240868136501252),(937,3252489),(938,3318025),(939,68723839295520),(940,3350799),(942,1153045214430617760),(943,125908847075538),(944,3186967),(945,1648378493358686257),(946,88520819679252),(947,1153060608063275196),(949,47833118138393),(950,3318043),(952,3252517),(954,3350821),(955,3285287),(956,1769972931565568044),(957,1801471740275482642),(958,1783483730447679532),(959,1819486138784964626),(960,1819512527466643500),(961,1842030525603495980),(964,14352044320389790793794),(965,14499618272979467206722),(966,14794766178158820032578),(967,1153060608197230779),(968,1099008066954502340),(971,3350845),(972,15053034108739421585474),(976,3350847),(977,68726255427661),(978,3689691126247949647876),(979,3252549),(980,3318085),(981,3252551),(982,551275048751903001356574278560723528859654),(984,14942340130748496445506),(985,35737282273297),(986,14610298737421724516418),(987,77379554422519023688474774),(988,1139534415011561648),(989,3219821),(990,32039854998555396720312336),(992,1824002384541089808),(993,2150173130585465956269840052797468),(995,20605184107795874617124120365495451668),(996,3318109),(998,113260906021007),(999,3318111),(1000,80273342496875),(1002,756685010740740136),(1003,1026900988382969956),(1004,954843394345042004),(1005,864771401797632064),(1008,1134987379439861884),(1013,963850593599782998),(1016,1035908187637710950),(1017,684627416702812184),(1018,1008886589873487968),(1022,8389255239),(1023,657604719426961424),(1027,127008693756039),(1034,68725315878991),(1038,15436906537),(1043,126459139194896),(1044,810728206269186100),(1051,108307734503444),(1054,1108003719121903763),(1060,9335065928322052685958),(1067,1062975421309165732),(1069,123314344747336099095494722),(1075,711649014467035166),(1082,563003286043729945),(1084,436899746557763616),(1086,1153060607123431581),(1088,454892702778163205),(1090,633901773749102415626188062882),(1091,1134992872366907445),(1092,981901280825409620),(1093,2150098844208105591415719610859524),(1094,1153060608801218733),(1096,1153060606586691772),(1098,1153045214430232721),(1100,1153045214564941984),(1102,1026940575633997924),(1104,423386199231766547),(1105,123709353894045),(1107,4665484110048072876629589738381457),(1108,66498779337645340180627590),(1113,2150098844208105591415721020260358),(1120,30830818372360688690577412),(1124,125908377272456),(1131,1819512527936544812),(1134,125909182619784),(1141,166075409397408088658612079603809931239456),(1144,125909181988997),(1146,8523395679379461947524),(1148,127008761233574),(1150,127008761233577),(1152,391830761445163027),(1154,563017029469773901),(1155,1153052361860325581),(1157,35738154696735),(1163,68725584339004),(1169,563017030409134125),(1174,140753462198479),(1178,436884902143983641),(1181,8302030241949530955840),(1184,4685764038330815669206207582732328),(1185,8389378110),(1186,51682885672982),(1187,563017029335531597),(1188,6308913214),(1189,262473513614020486333089488900),(1190,1103494072113733764),(1191,382838957232504857),(1192,8302039248048467902494),(1193,51682885394454),(1194,563003285574426644),(1195,117112082702469),(1196,270245118056046617),(1197,9334935305786890158132),(1198,1067469668241670228),(1199,9445872512251077689564),(1200,9297884160865784561694),(1201,140752589668572),(1202,1139544861513105613),(1203,7932847631706153353351),(1204,1139544861513105621),(1205,10268180520),(1206,83567179005976),(1207,4295295000),(1208,8338612924540942352408),(1209,8338793068526037368872),(1210,127008023134358),(1211,8389509214),(1212,9076811512392851906713),(1213,7382745171),(1214,9445872510600198709309),(1215,8302039249149591019653),(1216,1098999269653364941),(1217,8389509182),(1218,68726725238869),(1219,122060220391559),(1220,126459139850336),(1221,15101116552),(1222,57429843203460139597349006),(1223,1139527817807241364),(1224,120960574922900),(1225,140752589652128),(1226,495447640084226084),(1227,1153060608197492924),(1228,139104663273524),(1229,262470492037476332793191841836),(1230,968383334177349696),(1231,1139531666433941652),(1232,711654512695975969),(1233,6510305342),(1234,1139540463197888669),(1235,5866771764703841648776),(1236,6198831172421740118044),(1237,10268082216),(1238,85772174950428),(1239,13758939272),(1240,10268532776),(1241,1153060607593390268),(1242,1153060606586618013),(1243,117111746961555),(1244,130857387475110),(1245,130857387475113),(1246,725163659088871452),(1247,47834460618772),(1248,1031448024155627655),(1249,64079746868077093224218708),(1250,139104194699489),(1251,6308741171),(1252,9445872500154973159629),(1253,77380587539267994372153506),(1254,46733808001044),(1255,131407076188334),(1256,14966276206),(1257,1153052360450875589),(1258,391830761445163015),(1259,1153060608667254963),(1260,2150185501824687082370019671310342),(1261,51682885484566),(1262,68725986730013),(1263,74357940935342691024781490),(1264,117111746961556),(1265,716156463458975889),(1266,8389361724),(1267,13154000905),(1268,8389492796),(1269,15905824828),(1270,1008928926440472731),(1271,554661822473859659052858130574),(1272,125909249728676),(1273,74357940935341591244529842),(1274,53332153090118),(1275,45633759518740),(1276,711652310518341665),(1277,274854729019115366590001463342),(1278,423386199231766535),(1279,32039670540121858879045636),(1280,7859069664260307075112),(1281,1139514621721690274),(1282,32040297760945562395926534),(1283,1139531116677685405),(1284,140752992198832),(1285,73753182900152591254454440),(1286,74357461319923098102276127),(1287,981897982155816976),(1288,414377900465627165),(1289,626467481986069718776026947604),(1290,9445868003702574022860),(1291,810733700538114069),(1292,67626139820052),(1293,414377898519330836),(1294,9445868003702573760684),(1295,549697972062271710891632468118),(1296,184665178586136593),(1297,117658348167263),(1298,4612100396326712680473),(1299,4501464972829403914284),(1300,436896998315204629),(1301,563017029805252677),(1302,81919790981188),(1303,16040583290),(1304,9445746397714998100125),(1305,5192923325111779720678613424791652),(1306,563009333223923732),(1307,999917328065093785),(1308,75566055071195379098968221),(1309,382843355278901268),(1310,382835108740366361),(1311,66497856775238581711151237),(1312,1139536614974136489),(1313,864776896871931929),(1314,53332153114694),(1315,436900846605959197),(1316,1031445275242373253),(1317,74356280566222827522080855),(1318,563017029805154349),(1319,1108003719927357575),(1320,8302025743298779676831),(1321,1126004373065261210),(1322,1031448573777313925),(1323,53332488675360),(1324,238708374114467845),(1325,66497856775239681491239059),(1326,68725651243059),(1327,563000534983155732),(1328,7674624745369370738828),(1329,2251609936497483573855380341899308),(1330,963862685744357416),(1331,9224480056518695886995),(1332,14905446628855973773344),(1333,117108659953811),(1334,959354142341644435),(1335,1040437078246555688),(1336,13758922888),(1337,1139527817807241369),(1338,66499000599473590939918484),(1339,1108007568553975958),(1340,83018967040070),(1341,292766963879641105),(1342,1098996520874180756),(1343,562985690770677785),(1344,67076048298015),(1345,563017029335351325),(1346,68725181423645),(1347,562997787881611289),(1348,788222854261104785),(1349,9076811512392852299974),(1350,127008694296791),(1351,292766964148019217),(1352,14430027923),(1353,7822131103828367581207),(1354,33551491928950896100589612),(1355,122060220211335),(1356,1153045214430601376),(1357,1153060607928934560),(1358,9445746393866908729503),(1359,1153045214095073440),(1360,9445746396066401747101),(1361,1135024764445753439),(1362,117111142907997),(1363,8523188491806638858385),(1364,106114952101928),(1365,125358553333801),(1366,62871448287302216013889668),(1367,1153060609606852796),(1368,1108012517093875847),(1369,959382182505652377),(1370,140753462108336),(1371,1067447680156934276),(1372,127008962699430),(1373,549697367230418014353709252753),(1374,7674638256169192398983),(1375,127007552766087),(1376,8301827554674377588872),(1377,9335151509363249086587),(1378,68725315739679),(1379,7382720599),(1380,134155788370125),(1381,1153045214430232671),(1382,1139516821281816738),(1383,1108012517093662791),(1384,1108016365720871110),(1385,127008693616775),(1386,35737349390367),(1387,60478978252825),(1388,9298194926832661831741),(1389,77380587570812985120686244),(1390,68725315715103),(1391,125355601207437),(1392,35737684926493),(1393,810733703222796349),(1394,1153045214564942031),(1395,810732055700734004),(1396,32947139744644019507281964),(1397,135255434215631),(1398,382843355748802580),(1399,14905446628855839596585),(1400,8412584580857035210768),(1401,53332421115933),(1402,53332421550112),(1403,436899197338517535),(1404,382823562593116179),(1405,810735354235617332),(1406,307041168527758110209454997532),(1407,990910129817165981),(1408,139102516822221),(1409,981897982156210240),(1410,7674638256169058181253),(1411,6308716575),(1412,119989023840504593755922457),(1413,968379483134885918),(1414,563003285440167968),(1415,16912310332),(1416,262462633392378466706752110620),(1417,15503999151),(1418,8389484636),(1419,968387732626989206),(1420,68725651243067),(1421,8187682863),(1422,68725986992195),(1423,6308634671),(1424,1098981675319459988),(1425,127008492937429),(1426,140753327480999),(1427,1135025313731870844),(1428,563000535318634528),(1429,68725651284027),(1430,382828510462550021),(1431,262473817100029646078455365636),(1432,981902380337037398),(1433,168797668150216573936684183442075429158916),(1434,125358687567913),(1435,77380587498732848476881044),(1436,633883637721724642420386431135),(1437,876638),(1438,6308765755),(1439,130857387704535),(1440,108864805675144),(1441,67076719501344),(1442,14430126215),(1443,108312969494662),(1444,562985691508899871),(1445,8043748802220791185540),(1446,959381083598143624),(1447,3763487110841554223108),(1448,127008023158934),(1449,9076653866061976035481),(1450,4949472510446778586668704984178836),(1451,12818792542),(1452,9076766462650535428255),(1453,1108007568553697430),(1454,9445795929612170174575),(1455,262472003526792244406432153644),(1456,10268483636),(1457,436900846740561952),(1458,623995532539951397781544075412),(1459,1040449725315408017),(1460,8154420226473410658320),(1461,382838957635182617),(1462,269902968788186869195566759980),(1463,1837529677708247086),(1464,2150168177918171692144604718940204),(1465,50583642480708),(1466,626471413061253001856599474333),(1467,9445602264933595340945),(1468,16040018014),(1469,9335151509363181977757),(1470,127008023117960),(1471,1022438075987951764),(1472,33551602609418087808122896),(1473,53332488609824),(1474,1134993975838253151),(1475,126455112310824),(1476,1040418935164510343),(1477,35738154688537),(1478,14942340134597927993410),(1479,14610298741271156064322),(1480,135255434059942),(1481,12818817134),(1482,9076820523440733208726),(1483,563003286044188704),(1484,563003286043754525),(1485,106115355779234),(1486,8523395679381877997718),(1487,959366236432547868),(1488,7674633752568625479820),(1489,138549807513624),(1490,118211795656837),(1491,114362967720069),(1492,127008492937366),(1493,1108003719927685279),(1494,1026937276561686660),(1495,42041825443638678169279933591151755396),(1496,1026937277233332422),(1497,9002970490152766840979),(1498,923346788416626824),(1499,14899929223),(1500,16980418723),(1501,7674633752569565028492),(1502,963884133066260566),(1503,125356473090088),(1504,4021840609817492029444),(1505,269901155104287026273338302525),(1506,792726454291169289),(1507,7674638256168252850309),(1508,12876304794493026664514),(1509,454914145603756037),(1510,563017030878896181),(1511,1747456585514975276),(1512,6198808639033997697064),(1513,1153045213557817503),(1514,1035950524204638342),(1515,6198795139782940852264),(1516,6198822165229935296552),(1517,9335178535360133865692),(1518,76473081517835373134643368),(1519,1153060609606852828),(1520,50780751195580227617062952),(1521,6198817646232849621032),(1522,1153047412648550576),(1523,756691605327175720),(1524,1108007568553951385),(1525,131404995559591),(1526,50780529785106249844555816),(1527,7785255666367503343748),(1528,1008898681883779112),(1529,9003002020299101733012),(1530,1099004218327867565),(1531,6198813158030546354216),(1532,436896997979987999),(1533,1099008066954502308),(1534,756692158707171368),(1535,6678478045741919027240),(1536,7859128219301800099880),(1537,1099004217925476562),(1538,1035925232349929606),(1539,9445872506202488479932),(1540,140753327890608),(1541,563003285842878496),(1542,140752589668512),(1543,20605184100368234344513846969725632540),(1544,53330676514847),(1545,75566940623003906559590578),(1546,1098999269653364869),(1547,963887431466909782),(1548,436878302859436054),(1549,436895897662758937),(1550,125355601100824),(1551,1139527814250397829),(1552,120960574529669),(1553,633901773380108981306104496285),(1554,1013431976714305681),(1555,2821358725909996504724459662858341454015012884),(1556,9335065933273747423377),(1557,123709958095008),(1558,1071986467646333095),(1559,47834460635158),(1560,1013431976714690720),(1561,1013430876867518624),(1562,130857387729111),(1563,1076486769141743812),(1564,125908377288852),(1565,67103094659984316997820566),(1566,302088502893881115386365616172),(1567,382841706011574301),(1568,114362364010649),(1569,1040449725517054102),(1570,8449559153044570308740),(1571,9445872506201683009693),(1572,15301664835),(1573,9335178530960543547549),(1574,17614096561584327188230061121174118446),(1575,62871263855893024783581320),(1576,127008962683044),(1577,129757741752484),(1578,1139534415078768788),(1579,1108003719927685270),(1580,130857387729065),(1581,436899747228819487),(1582,292768063391268881),(1583,127008023093384),(1584,77379554490089513994952861),(1585,1108007568553951367),(1586,139103590695076),(1587,90713736257556),(1588,1139534415682609309),(1589,6510272579),(1590,454896551270432809),(1591,139102651064525),(1592,13893140616),(1593,118211258417287),(1594,15436906563),(1595,118211392823431),(1596,436900847075713049),(1597,127006747459719),(1598,8412679160296561352741),(1599,8707899145068238733486),(1600,130855843766437),(1601,292768064666312729),(1602,123709487833223),(1603,1013431976714674336),(1604,125908376780947),(1605,9445872510601273245915),(1606,1153051260939149481),(1607,125908847075476),(1608,1031445275242569881),(1609,1098999269652856979),(1610,125909182128261),(1611,1139537714687279268),(1612,1040440926202380420),(1613,125908376821907),(1614,936857587298803845),(1615,8302034753246813479069),(1616,8302034746649542385821),(1617,562985691106394148),(1618,9335183040058936885410),(1619,7563957791726800871560),(1620,140751381332143),(1621,1153051261006373040),(1622,9445872502352050094242),(1623,1099008066954502357),(1624,1107983376009314367),(1625,125908377272518),(1626,125908511531215),(1627,129757741613093),(1628,1153051260871901359),(1629,139103590695108),(1630,436899747228540953),(1631,1139536614907412668),(1632,1108007568822427798),(1633,1099008066820137156),(1634,131407076245681),(1635,436899197473169440),(1636,968378385436033174),(1637,123708212846745),(1638,122060220833951),(1639,122060220833945),(1640,98410317651988),(1641,127008023134361),(1642,9335178535360133562461),(1643,98967322140813),(1644,633901773195470381792869154840),(1645,76473561164703736517214302),(1646,127008962560169),(1647,1139540462862344349),(1648,60479649800254),(1649,563003285440069692),(1650,981897982155882520),(1651,123709689569415),(1652,633901773896676362166604251298),(1653,927826745524093071),(1654,563017029805056045),(1655,122060220711065),(1656,1099002018432434381),(1657,563000534513369133),(1658,626471412876826121556918173864),(1659,1008926177124515936),(1660,8301796027828255506580),(1661,130857723240624),(1662,60479448473622),(1663,184665178586120209),(1664,9335047913926496157736),(1665,125908511531156),(1666,626473226745202411854532853780),(1667,130618134431408136),(1668,68726859505751),(1669,110016861820443817507520556),(1670,140754468847821),(1671,3468379737510098706453),(1672,262474421489161483201370275844),(1673,105181121517887267174752284),(1674,9335047910074916995096),(1675,563003286044024861),(1676,14899929235),(1677,139103590686896),(1678,454892702778335252),(1679,711654505246302225),(1680,7822122094977765023765),(1681,954848886466486293),(1682,549493033964593171),(1683,4612122919273994133535),(1684,120960574496901),(1685,47834258989081),(1686,68723436593188),(1687,67077122302031),(1688,382838957232390169),(1689,130857387212871),(1690,139102516387987),(1691,1107989973079081011),(1692,7748348669620493910163),(1693,2535603288958688493228051057180703),(1694,139625333820366856),(1695,382835107062530056),(1696,9445746396615688069265),(1697,436884902143926289),(1698,436895897461628957),(1699,8191250673024489439367),(1700,118780872914772391302365250),(1701,869283245211238428),(1702,3689691127350883926025),(1703,127004264505479),(1704,1153048512159940783),(1705,4612176961917619044372),(1706,7084112741335347060789),(1707,105561505751093),(1708,454899300049461268),(1709,139103322210464),(1710,4095636590559383044100),(1711,15101116612),(1712,1108012517094375559),(1713,138550612819992),(1714,7181320242),(1715,16912310364),(1716,292763115857453076),(1717,15053097165180512075842),(1718,9445602263832204664977),(1719,1139532212699037724),(1720,125909249466501),(1721,119688268305299409180672066),(1722,126459139489844),(1723,139103590449316),(1724,67101729398244386517729422),(1725,1157564203729944616),(1726,125351036977176),(1727,77380587539282838314983444),(1728,17614096554156082120668584884350394414),(1729,141304223498304),(1730,238715522013962260),(1731,1157564204535513140),(1732,1319609671501783044),(1733,1031448574247477381),(1734,76473007717332334281031812),(1735,15436906664),(1736,981897982156111924),(1737,127005338362001),(1738,1135026966690889852),(1739,1035947774888738918),(1740,140751448440943),(1741,109407246106646),(1742,1099004218327802020),(1743,1099004218327802025),(1744,125907236135081),(1745,5192923329947888922090038879420584),(1746,981897982156013608),(1747,6641539518845151330325),(1748,59243416400319521383055493),(1749,563009333223759925),(1750,67623992074276),(1751,14905446628856040955950),(1752,6198808639032118452264),(1753,563000534983155748),(1754,123708347064473),(1755,810733705034899477),(1756,76473561142188488837832866),(1757,6198795139782940868648),(1758,144128933447737351),(1759,102266461036706),(1760,9445872510600937701564),(1761,5131994375935408803559223275454609),(1762,1013398437381013534),(1763,3136185199805092503558),(1764,9335047910077265846336),(1765,981897982155915292),(1766,123706400776261),(1767,2028451434957260099604201764700166),(1768,1153045214430617759),(1769,454899300049502253),(1770,106115691282594),(1771,32040113311524172215820309),(1772,7305671841799350550630),(1773,633894821650741259777816928425),(1774,1008893737839919200),(1775,15089819494548301324294),(1776,344404141346435120205917341031434668941332),(1777,490925348289396781),(1778,14905532221990992617516),(1779,110621213959702601924067388),(1780,9335065933273747808416),(1781,67074571862063),(1782,67101729398244386517762198),(1783,1153060608197492932),(1784,722987208043732520057752944644),(1785,77378373754336014845100192),(1786,269902967459890680502558244892),(1787,1108012517094187174),(1788,1139534415548121233),(1789,9335065932173363380383),(1790,9445795929614452129967),(1791,1139548160047980764),(1792,77380587539282836839481501),(1793,9076838540034976989246),(1794,67102393472023290916790414),(1795,1013431426018943123),(1796,1153045212618367129),(1797,15369609380),(1798,8265145769249046364316),(1799,9335065932723052249140),(1800,1035945575193837702),(1801,127004733988935),(1802,129757741351045),(1803,129757741392005),(1804,3136216737647807332357),(1805,135805055565988),(1806,2535563671855448907461402672087084),(1807,1071986467646316713),(1808,1040429382202810518),(1809,140753327726768),(1810,68010231796101449700802584),(1811,391848903789715476),(1812,66499000473372251483439244),(1813,5756068766866458976280),(1814,436900846203306001),(1815,5192923329947704414102060522528918),(1816,77380587521246447157895220),(1817,62871780364728738858016904),(1818,722987208486467894123423760388),(1819,1153060608197492941),(1820,123615875086315979421130761),(1821,74356538820639858382471311),(1822,74357461319977529968476322),(1823,8523170472460058615958),(1824,270245116042616837),(1825,2150158270771006118239079124811820),(1826,391859898906026009),(1827,42540427886742130228082355657922281488),(1828,77380587539285585618550941),(1829,436871705521209361),(1830,436871705521192977),(1831,103907405889556),(1832,139627533044989972),(1833,391830211957825556),(1834,2150098844208105591414070947512326),(1835,15503843494),(1836,7084410015749225414812),(1837,626467482465779645785764700180),(1838,454910297111830548),(1839,8301904120267162320926),(1840,1026943867255783465),(1841,66498779238544706290983045),(1842,1139536613564719249),(1843,1040422779897962578),(1844,270245118056177705),(1845,125359358738473),(1846,125359359328352),(1847,1153060607928672425),(1848,16979919011),(1849,98967322034241),(1850,125354526449688),(1851,3579091739246523310141),(1852,68009715161141307633746065),(1853,125356406538292),(1854,77380587606836831250038941),(1855,138001461330070),(1856,9334908288592877183133),(1857,247613700556247612757293187076),(1858,9335151509363718848605),(1859,114362498097287),(1860,123709689569413),(1861,292749920375586836),(1862,67103463518288104782012566),(1863,238718270792957957),(1864,9335065932723455115348),(1865,1026937276964839565),(1866,702645111263600673),(1867,114362498449417),(1868,7674737355143680040982),(1869,6198808653876867432469),(1870,77379554490089513994674333),(1873,810706762503233557),(1874,8486204919017993052181),(1875,1026913083816198276),(1876,126458870956128),(1877,125354929102878),(1878,125355601149982),(1879,126454038077464),(1880,126455112728600),(1881,125354794885148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2659175,get4 s2659175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2659175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196448886df19e9 0x20240fd884b0b6a 0x4ac0998869184e 0x79c06088b51196) (w 0x230414b834e984f 0x3784613816700de 0x232c45a890f0586 0x35b214bc0c10c7a)) (q (w 0x1c4613c80d0e6e 0x4ac72d88b902d6 0x4cc43688cf112e 0x78c26880ca9adb) (w 0x49c29c4de1814a 0x225c72d8c269d3f 0x39fa613c86d119e 0x105438e82e5051a))) (q (q (w 0x213c2dd873705cb 0xfc46b68c2703f6 0x4ac0998e5b10da 0x225c1bf82970dc2) (w 0x249a613ca13119e 0xd3c127825518a2 0x18f40b3806f1182 0xf540b54d6d8586)) (q (w 0x309c43681e7043a 0x22e44678d6d0266 0xf56509837f052e 0x1c7417282491cfd) (w 0x92c124836885cb 0xb9637682e51cb6 0xb3c60386851d55 0xfbc1f5885d159a)))) (q (q (q (w 0x4ac09982e507e2 0x1a1639c85ad0dc2 0x95444a8bdd101d 0x1c403788c1069e) (w 0x16b431e868502ce 0x2182342c2c30e72 0x230639c81331c62 0x59c03888951005)) (q (w 0x1ce42d686851182 0xb941f8885e8d0b 0x305244ac12b0266 0x16b4370871d0da6) (w 0x11c5a748c18e72 0xcf44a985490986 0x23041ca834d0d76 0xfc41728bfd0042))) (q (q (w 0x16b439c88950c7a 0xf6419142e58dc2 0x21042a383c71292 0x7bc0f485e31002) (w 0x5940b382e510be 0x1a1443d88ad112a 0xb9639c85ad0dc2 0x4cc42f80710ff5)) (q (w 0x884119816b02ca 0xa5c1ea82e503ce 0x370214bc37f1426 0x30441585ad0dc2) (w 0x9545ee883085cb 0x20bc060882b06a2 0xa5c41088231426 0xe5439a82e48647))))) (q (q (q (q (w 0xa5c509882f0646 0xa1c7378e3e852f 0x264c0e7896285cb 0x23f460a8c98839f) (w 0xc8e36c86db068e 0xd345a183e11b01 0x1aec35985111292 0x17447338b3d0936)) (q (w 0x372a342c20b07ab 0x16ec44ac5a50b6e 0x284e6e08e571183 0x15ec2dd8007109d) (w 0x309e2bd860697bb 0x7f474582a30805 0x5ac1878bc49933 0x1a144874bc5880e))) (q (q (w 0x1a1606088ef122a 0x2cec733841d07a9 0xa1c1eac20b0ba2 0x319e6338bc49adb) (w 0x1bc473f8a2f0c95 0x38fc33f87210da2 0x7544064d818dda 0x59c090820700ca)) (q (w 0x36040958ddd02ca 0xa1c3428bdd109e 0x389c6b6886d112e 0xe846688c9883ab) (w 0x1bb414381d50d0b 0xefc1998aa683ab 0x225c436884f101a 0x93c5e2820b040e)))) (q (q (q (w 0x1a140ea839506a2 0x75614386ed1c4e 0x399c359851111d5 0x233c10585d10936) (w 0x18f40ea88d5118e 0x292a0eac297050e 0xf6434489b90d9e 0x399c35989490e5a)) (q (w 0x238c359c6ed0ba2 0x75614b828703aa 0x266448783d511bd 0xa1c06081d50dc2) (w 0x1bf444441d5852e 0x8544da871d1bf6 0xa1c509884b0b6a 0x16b42da884a87ab))) (q (q (w 0xc241ea83f891d7 0x1d9c37f8e7f0c96 0x23ac14386ed0e3a 0x319c1ca873507ab) (w 0x1a1406081650256 0x152a509c6ed050e 0x4ac47e84491596 0x30447583d50ece)) (q (w 0x22242f5889887ab 0x1b441268ce89133 0xda471083d91c06 0x26e2525c2870dda) (w 0x112415486150d42 0x254c2a480650b8e 0x21ba350c6bb02ce 0x2c6c18489d918b2)))))) (q (q (q (q (q (w 0x219443983f90802 0xda452583d90712 0x93c350812b026a 0xd341a883390d6a) (w 0x23ac71383d5072a 0x30437682870d0a 0xe2650981e70e6a 0x73c39a887f05c9)) (q (w 0xe2446585ad0e6a 0x389c43042e58182 0x2232172c38905ca 0x1bb471f8369145e) (w 0x5940f386a08713 0x1ad412783890256 0xe541a683510672 0xa1c3768735110a))) (q (q (w 0x30446f85ad1106 0x1a24699854a8713 0x218c0998ad70bc6 0xa1c17288c50712) (w 0x2262172c1d5052e 0x223c39a8c230cfa 0x212c1c4c2151d22 0x1364713868510d2)) (q (w 0x266432588fd11be 0x75417286c30dc2 0xa5c14386ed0182 0x2f6a0eac29706e2) (w 0xb9633e8b010da6 0x20ac2d681e71ab5 0x73c40d43d58182 0x100c1ec83e306d2)))) (q (q (q (w 0x1cd444283950646 0x1b8414386ed103e 0xf54060882b0b5a 0x754412829703aa) (w 0xf561a283688647 0xd32350c2870d65 0x1a84417488d8676 0xdc40ea82970646)) (q (w 0x44452d41d5852e 0xc8e7098cfc852f 0xe7c1a882d3080d 0x284e0438e329133) (w 0x2112517cc511061 0x16b44b14a4b9b8a 0x366c47e4a5b8b8e 0x1b5c29c4aa78a12))) (q (q (w 0x16ec3708e7d1626 0x296c565c897109e 0x296e0ea80f501ce 0x1b543788b790ca1) (w 0x19463788b570da2 0x152a5abc6d30ebd 0x19fc71f812b0646 0x1dac41d86510e32)) (q (w 0x3152191c845107e 0x145c2ff47198da6 0x264c72b898f042a 0xc8c2a085ad12c6) (w 0x3d407385ad050e 0x39c56586e103aa 0xc8e52d81d501ea 0x108252dc22b1851))))) (q (q (q (q (w 0x10fc24a8019003a 0xa3473e443f888a 0xc8e191837e888b 0x21a410a8dfb0711) (w 0x23ac1bf80c10ed6 0xc8c48788df1096 0x1a840ea80f50182 0xe2612484448647)) (q (w 0xc8c1bf44458d66 0x2b2e350837e8647 0x2de622e86d711f9 0xa1c6c083cf1c7d) (w 0x14f45bf8aa6978b 0x2f140958ddd0876 0x243c2dd86e1112e 0x1dac436837f0182))) (q (q (w 0x39c6c18735109e 0x2b2c19181d501ea 0x213c41f8db88647 0x16ec6e04aa78dc2) (w 0xc8c3708aa7078e 0x263a553c1d501ea 0xf1c2dd871d0da6 0x1acc1468acc978b)) (q (w 0x308e41f86e11b82 0x20ec0f382091c8d 0x308c2bd8cbd0c0e 0x2a9c5e285d10182) (w 0x75407a80e70dc2 0x13743244aa78646 0x15d425a888909ae 0x31a43b381b1036e)))) (q (q (q (w 0xf1c475822d134a 0x19644ae44b59096 0xcaa475c0c10e0a 0x181c43481e70412) (w 0x23ac66f857b197a 0x243c2e88371116a 0x2a9c42586ed096a 0x75407a80e70182)) (q (w 0xc8e19187370646 0x2f6c17781cf1c7d 0x21fc1438719110a 0x35720e7c5ad0dda) (w 0x5a42a58cfd00d6 0x12d667a8e7a8657 0x26640ea80e7039e 0x16b4462876b10c2))) (q (q (w 0x73e06083231196 0xc8c0e78acb119d 0x73c5658d86839f 0x14443de41cf8646) (w 0x392c2a38cfd098a 0x12d2262c5d10a96 0xdc44cc88cb0b5a 0x38bc43044b58182)) (q (w 0xcac2bd812b0266 0x3a407981ff0c0e 0x1cdc060899910fe 0x18f42e88371115a) (w 0x1c741c486508657 0xcac42183c70b76 0x1cdc25a88cf0ba2 0xc8c4658999039e))))))) (q (q (q (q (q (q (w 0x25020e7c1d50182 0xc8e420885f183e 0x101c20183dd15dd 0x12d628885468657) (w 0x1b5c55846518bb6 0x212429c8ad30d9a 0x1b8440f81d501ce 0x73c415882f0b5a)) (q (w 0x1d6c08447198182 0x28ba084c16d0e7e 0x370a3adc24f04aa 0x1a43d648858422) (w 0x101c14d84e71b5e 0x181c24d860907c2 0x1fdc1068d430632 0xe2439b8825110a))) (q (q (w 0x207c0b6863d0b76 0x1d6c2e886e1106a 0x30441586a11042 0x1a6359828d04fe) (w 0xe8418086bb0695 0xe2639b8cd88603 0x206407f80ef0601 0x1d6c07381b900d2)) (q (w 0x30441586a11042 0x1ccc4d18b8080d3 0xf8c5fc849b1a86 0x2094034881b13f2) (w 0x75435088210712 0x73c411883502da 0x2392034c7190ba2 0x46c3fa40ef8cb2)))) (q (q (q (w 0x28406340ff821a 0x271c3788d04818f 0x134c00c41cf8e62 0x16b44c941d5894a) (w 0x2b8442f43018e6a 0x12bc29e43899082 0x134e3c18b6e895f 0x1c7c37f867f1671)) (q (w 0x1b7c5fd47198e3a 0x10e46618c388eb7 0x14d2475c6e10cee 0x250637085a50a2e) (w 0x21ea4ccc6531265 0x19dc50549a586fa 0x16ec109871893f3 0x27b40f147198dc2))) (q (q (w 0x27b60518de103b6 0x1ab2298c5310c71 0x10fa171c67f05c6 0x28be5ef8def0dfa) (w 0x3952553c6fd17bd 0x214417a80f50586 0x24cc1ca83c7159a 0x2142565c8fb1136)) (q (w 0x27e47544ae181ea 0x14f40738d7e9673 0x13743564b6f8dc2 0x2f162798de91703) (w 0xee45668b9b1bf9 0xef656683bc8773 0x115404484ef08e5 0x16dc67b4c1f9312))))) (q (q (q (q (w 0x30a65178c238b4a 0x29046df8cb9059d 0x290633b86d10dfe 0x17fc28b81710a71) (w 0x290451741718436 0x319e06c8126945f 0x1092634c4f70c1d 0xf2c1aa4c99892a)) (q (w 0x222437e8bda86ab 0x8f435884f31d22 0x32e636f86770662 0xba38cc3c70e31) (w 0x22ba65ec2bd064e 0xc442024cc386d6 0x5dc28c8bee8623 0x1b43a64cd18a72))) (q (q (w 0x24044ea84810f7a 0x126c57980f502d6 0x363a4eac5d10c12 0x25ae661896b00d2) (w 0xba661cd2919a1 0x1082668c335014a 0x330c29b81410276 0x19644b5413b9a52)) (q (w 0x84c5708e4c8283 0x4cc20a886f15e2 0xdcc4188acb098a 0x15ec1de832507de) (w 0x1b8424d86090c0e 0x174447d889b1266 0x21bc38c8850898b 0x13146be81f303fe)))) (q (q (q (w 0x131647288bb1136 0x2394262836b11a1 0x25f20a0ce6d0282 0xe246088a810b76) (w 0xe2632c86e110be 0x1c4c3228a670fa9 0x1ac43578d29051e 0x1a43768dc10d66)) (q (w 0x101c1878d8f0dc2 0x182427283490742 0x11146c744c58ba2 0x1b842628841088b) (w 0x210408c813a898b 0x79c10582051042 0x21ec1c486e1098a 0x181c10288408713))) (q (q (w 0x17441c4857b0b76 0xe9454743898cb2 0x914262c7bd1336 0xdbc17a88210c8b) (w 0x181c24d857b06aa 0x21041028af30c12 0x31ac43d88ad10fa 0x19642e88b3d1676)) (q (w 0x4ea1c4c1410712 0x21bc42881190b76 0x82c0fc82051062 0x4ee44d86e103ce) (w 0x2bcc20383190f79 0x46466147138742 0xc644074719841e 0x1114428496b880e)))))) (q (q (q (q (q (w 0x126c2bd82450e26 0x24cc37086070c12 0x174409d88bb11f6 0x126c5798644888b) (w 0x19162e88b3d0c12 0x1b5c0a988a91371 0x2c4c7108693051a 0x20c43b5886f1b1e)) (q (w 0xd0444d835506de 0x1744613844511a2 0x5060a083890276 0x39b2188c3e10621) (w 0xf046d141418282 0x1b841c4c997078a 0x13d435844458cee 0x181c1018801066a))) (q (q (w 0x1744222857b1a02 0x19dc4578c471082 0x7fc3f944458282 0x64009801d06e6) (w 0x16942dd83b9112a 0x334442e43b98b6e 0x125410181ed0ffe 0x6c0088017107e)) (q (w 0x16942dd83c50772 0x1ffa1dcc1e70b6e 0x4400b883f0406 0x1ab419a89cb0036) (w 0x2abc378872d0d12 0x16ec2e886770772 0x324176802e8773 0x39641c581da805f)))) (q (q (q (w 0x50c017832f07a2 0x2d7439642ed8692 0x2abc3c786f1059e 0xbb60528cbd05da) (w 0x7b4412880510c6 0x21145818a430406 0x174433b83b91106 0x79c2db85a50b76)) (q (w 0xe2633b838883db 0x181c30284e503d9 0x234a0f6c57b0ba2 0x32b433b83c11416) (w 0x1194738838903da 0x50437084450cae 0x139418786ac83db 0x78a1c5c609080e))) (q (q (w 0x13d43fd87f70286 0x1fda1dcc4d509a2 0xbf419387fb16a6 0x207c5a9885c8783) (w 0xf441e08e010492 0x8341dc82e30d5a 0x1a241c581e70416 0x1cc4608872d07b2)) (q (w 0xd245b7843f0ba2 0x1b2433b89d707f6 0x1bf437f86f10da6 0xb8e4cb839517be) (w 0x1b8456d835b0a79 0x19dc456835b8872 0xb8c4cb8bdf0da6 0xee632b88d28717))))) (q (q (q (q (w 0xb8c4cb86e113f2 0x265c369835b0716 0x2da2171c67717be 0x225441d881905da) (w 0x79c102820d1ade 0x1c302860709ca 0x3043828c5b0ba2 0x16ec2bd83fb0cee)) (q (w 0xba176c2e30b6e 0x280c05484f5064e 0x35bc44a883b16d2 0x7e4102820d1086) (w 0x3043828a5703ce 0xbe2db85bb0af6 0x2941378cbd059d 0x20ec5b4853109ea))) (q (q (w 0x8344218d6f112a 0x295c0f381f9040a 0x2abc3c786d10daa 0x16ec2db82ed005e) (w 0x1c140f682e30af6 0x50433b86e10182 0x7b619382ce805f 0xbc37083491671)) (q (w 0xd6c46742e38282 0x19dc5ef86d305c6 0x24b2171c02f0282 0x308c59c8a030d2a) (w 0x50433b86e105c6 0x3aa2171c02f112e 0xb8c4cb8c2306ee 0xbe0a08677005e)))) (q (q (q (w 0x50640c82030fed 0x1f02171c08508e9 0x182424d88d7048a 0x101c18a83190806) (w 0x35ec01742ed8ba2 0xc5c3de435b8c02 0xe84203840311ae 0x182412287b11356)) (q (w 0x22c42e88af30936 0xdde1ad8205117e 0x19141f08b1f1269 0x22fc458854114ca) (w 0x8c0cf438b840a 0x2082011c0f302d6 0x3ce1ad83770716 0x29b44f6807d17d9))) (q (q (w 0x1f620083d90286 0x1d400c84f50195 0xa5c0c287d50126 0x4640d88a3f036e) (w 0x96c026810880eb 0x73c1a589f5019e 0xffc4e389db1292 0x1c541e6807d115a)) (q (w 0x28c1938075072a 0x83442f8801110a 0x1b8406081e703f2 0xbc53285bb10f6) (w 0x4640ae85410c02 0x1b6c19140759082 0x268c54083d914e6 0x9146078d8f0df2)))))))) (q (q (q (q (q (q (q (w 0x1d424d86070c12 0x22c406087050232 0x21041ad88bb117e 0x1d62a08a6501e6) (w 0x13432987ad0175 0x2b1c4fa854707c2 0x91460785111346 0x82c003849b0c12)) (q (w 0x1c1453280751042 0x22fc45880c10a82 0x1d6079835b1176 0x8445828abd0fa9) (w 0x33e5e4859c80fb 0x1804017873701dd 0x1bc52c40f380ea 0x42632c807480df))) (q (q (w 0x2ea0e7c0a31979 0xf345aa40bb8abe 0x9162dd86e10246 0x96e10283a105d9) (w 0x1d412d836f11a1 0x96e084893301e6 0x151c437812b0e31 0x33c2b085111502)) (q (w 0x3043828b630c0e 0x226c49980f30dc2 0x21442dd85d111f6 0x3cc09d810904b6) (w 0xf84262425b8212 0x1ef418c840507ba 0x82c2e88af30c12 0xc8e2e88b6285db)))) (q (q (q (w 0xdde10582ed85da 0xb3c147826d0fad 0x60c0c083691c42 0x2b7c0da81c9038e) (w 0x91459086ed0682 0x363c0348123079a 0x21bc1bb88510b76 0x1b8412d88310ed6)) (q (w 0x226c49980f300ea 0x101a03ac10911f6 0x126a0e4c3a5062a 0x126a122c5d1040a) (w 0x3cc2e880750276 0x1a2435540758212 0x1cb417d868e81e7 0x151c0268a048213))) (q (q (w 0x10e4171413b8a8a 0xb8e08c853684b7 0x1cdc33b8caf11cd 0xbc1ad86570dc2) (w 0x181a017c0750c02 0x31121adc5c90b02 0x15ec6948c031922 0x2d3a1bbc4390c0e)) (q (w 0x150c74c43c19a22 0xc9c4f643d18892 0x2104102837687ff 0x111601780750dc2) (w 0xdde03a86e106ed 0xddc1028caf10a5 0xbc37084450cae 0x323a1bbc0750cee))))) (q (q (q (q (w 0x1d41bb85bb0232 0x20841c5884086ef 0xbb21c5c377005e 0x20cc4298939048a) (w 0x10e4318861f11fe 0x1b841c58e950cae 0x1d433b8377005e 0x48c1e78274805f)) (q (w 0x1b445bf8c4b0242 0x16ec21c8d770c62 0x1d43708677005e 0xf9c399402f8ba2) (w 0x91639b8c8c80eb 0x2592176c4391881 0x3ac3a643778dae 0x10e4237438b81f2))) (q (q (w 0x2b1c31f89f4888b 0x194c47244658a22 0xddc58044c591ce 0x11c426784630032) (w 0x1b8404482ed1282 0xdd401743778872 0xbc1b884c489ab 0x14442c98ac68a63)) (q (w 0x126c4ea80ce8a87 0x157e2e88b630c0e 0x20142dd8a890011 0x7cc1048a4310c6) (w 0x17442a1855f03ce 0x23a447388c5104a 0x18c4368837111b6 0x19dc5dc843906da)))) (q (q (q (w 0x30438284d50a62 0x14e2004c02f0dc2 0x1a2298c5190226 0x241ba856186da) (w 0x4c2124009805e 0x167607a86848b03 0x2b1c2a183e10175 0x182424d855f1346)) (q (w 0xc8c59d8c6b000e 0x3043828d750ba2 0x2426a81010416 0x265205dc02f06da) (w 0x235c35582d30d12 0x100c3d884e5061e 0xc8c304849b080e 0x31ac10283a106b6))) (q (q (w 0xda21adc5d11676 0x135636c86cb053a 0x1dac43083f515f6 0x393a1adc35b1046) (w 0x1b845bf872101ce 0x2f7440c455f8da2 0x1916300855f0b76 0x44426a8153084d)) (q (w 0x16ec4308b7f07ea 0x191441188430ed6 0x35dc318824f06b6 0x10e41bb8e171b42) (w 0x19dc00486e10a82 0xdb401780bb1772 0x2601786a1005e 0xbe123824d13e1)))))) (q (q (q (q (q (w 0x1dbc39f89030e91 0xcec19e813504be 0x59444c835105ee 0x3d42038403069a) (w 0x39040b540bb8742 0xe8407a80bb06b7 0x19160048ea88177 0x19142d68b5717b5)) (q (w 0x19163708d8f0cee 0xb92342ce5f115d 0x3112172c5ad0dc2 0xdc13a468f8236) (w 0x11d402a846a806f 0x1c560a983688e27 0x191238cc0091311 0x1eb6262874d86e2))) (q (q (w 0x1f064b18bd51b69 0x36d43e0845702e1 0x1cd42d686e112c6 0x1c6408081718602) (w 0x4a38cc6450a82 0x28ca3e0c4ef09f2 0x16b417285011ba2 0x1dac437483f8e6a)) (q (w 0x244c48653107e 0x152a38cc7190f5a 0x22823d6c135089e 0x8ac612483f8a26) (w 0x2ee0fe80ba912b 0x2ee42d68a2f1bfd 0xddc41748a18e6a 0x191400485411142)))) (q (q (q (w 0x32ac61443778e32 0x19dc6c18331048a 0x16ec2af424591c6 0x9a446780bb109e) (w 0x10e43188d77049e 0x243708677048a 0xddc45086230526 0x20ca122c6450e32)) (q (w 0x24a4322854102e2 0x365a0b8c2450012 0x1dac4388dd10bd6 0x16b439a896305ca) (w 0x239c0b880091252 0x1fd20b8c2450e9a 0x294a07fc0ff1926 0x1a6c645424587d6))) (q (q (w 0x11cc4dc8cf70d3e 0x3fc22e8289135e 0x307c0448c231a52 0x39b42b08e6d0dc2) (w 0x1842004c1710012 0x125450140ff83ce 0x145c59b8b1315d6 0x315413c86cd0dae)) (q (w 0x1cd42d683cb05ca 0xa26147871484f3 0x262a172c3590551 0x2124086816f0846) (w 0x39c439a8993100e 0x1a41ba85ad1a52 0x4920b7c00902e2 0x1abc17e89b908ba))))) (q (q (q (q (w 0x14041aa869304f2 0xdb42d68e710e6a 0x260b8800902de 0x5c430f86e112d1) (w 0xe5456140098012 0x5be6c98884824b 0x5c6102820d0ff1 0x245213cc6c91949)) (q (w 0x359c2bd8589099a 0x743e842fd927e 0x153a1bbc0190026 0x355446a43cb8a2a) (w 0x197c1b783730abf 0x4a2b0c93f0cca 0x259428d87d115d6 0x25d40ce861f0dbe))) (q (q (w 0x52c37786591266 0x1edc71d81e28c8b 0x1cd411f821b0db6 0x8fe0a586ef12f2) (w 0xc0c02c86450521 0x1645ad8cc880b3 0x351442a820f03c6 0x21cc48a823f1256)) (q (w 0x171c1ec83e3199e 0x23544748b3b0e5e 0xdbc1b989b106ea 0x1bbc33086650ac2) (w 0x171c39940598296 0x14544c7423f87b2 0x3d448a88550ac3 0x1f42322c0e701fa)))) (q (q (q (w 0x114c2768d19006a 0x2b4234fc921176e 0x1cec63047158d22 0x1d36362854e8e33) (w 0x19043dbc4591271 0x112436d836904fe 0x198c33085510aa6 0x39c0db48498dde)) (q (w 0x2544748165045a 0x21cc3e883e30382 0x2124095815702b2 0x3a8a424c3d91a32) (w 0x704474816506d6 0x4ac0ab887307c6 0x33044248376910b 0x15ec2ca8855110a))) (q (q (w 0x1c346b38977072a 0x1984332865f1306 0x1eda424c93f0dde 0x23a41b888bf0cae) (w 0x19844c147b787c6 0xf2c0ab88730f6e 0x1bbc424891514ee 0x1e843e947b7927e)) (q (w 0xae423e85e707d2 0x59223ec47f056a 0x20d20e1c1c10386 0x1a7c49080590f6e) (w 0x16842d8837688ff 0xa3439a835486ef 0x229439783d906d2 0xd0437786610cca))))))) (q (q (q (q (q (q (w 0x23a41f1872e86ab 0x19940ab887306d6 0x195c49c47b78cc2 0xdb445f87b706aa) (w 0x70459d435586ee 0x55c43981650e5e 0xdde33086650256 0x1ede1fd829306fd)) (q (w 0x1bbc322837716b5 0x1a7c23f835511aa 0x1f4e4908059106a 0x24e432084491315) (w 0xda4150827f050e 0x11f43db88bf0fa6 0x1cbc59d83d90386 0xd5446a864506ee))) (q (q (w 0x1bbc33186610cca 0x248402c88350c02 0x2cea150c69f08fe 0x1f42150c2a10b8e) (w 0x15521aac15102b2 0x31bc2d283551696 0x1bbc45284cd174a 0x14242ac43558a2a)) (q (w 0x195c49c845906be 0x55c17e8355122a 0x176445f8873013a 0x229459d836d0b8e) (w 0x24ac41a89210dde 0x28c566817886ab 0xbf41bf821d03c6 0x393432c88131266)))) (q (q (q (w 0x1cbc1ec88a5117e 0x245407e86610cca 0x55c2e386ef14ee 0x235459d85d910e6) (w 0x2e546324179906a 0x194c32089330892 0x9fc143829d1272 0xbf637786630cc2)) (q (w 0x1af4013850f0015 0xbf46648339069e 0x5940b5893f008a 0xdc4474820b179a) (w 0xf6448186630cbe 0x3f433086650e5e 0x171c3778a77122a 0x2cec2ec887302ae))) (q (q (w 0xd540bc883511aa 0x248402c82a11256 0x5e64fb852880b3 0x592150c57b072a) (w 0x1a5c64042fd81fa 0xd5615e848309f2 0x18421afc66f1799 0x14d21bbc5eb0b3e)) (q (w 0x184223ec5370d1e 0x258a23fc5f11876 0xcf46e746418b42 0x7c43fd46458d76) (w 0x7bc402468f840e 0x1902347c68f10c6 0x1a7e39c86418bd2 0x1ede46580c11199))))) (q (q (q (q (w 0x1f4e48986571169 0x1fee03480c10012 0x204e00480c10fb1 0x6c00880171126) (w 0x215659a88b69093 0xdc438e86df0ff6 0x168426582310816 0x264c39c86fd0d3e)) (q (w 0x363a205c5a10e72 0x195445a44cb86e2 0xdac03489131222 0x32e232ac3710012) (w 0x1fec32a80090e72 0x2aac45a465586d6 0x1fee229854e8d3f 0x1454249812718a9))) (q (q (w 0x22443ae8494910b 0x22142d683c7045a 0x6c449888f091e 0x2a44210475d8e72) (w 0x124c6378b451696 0x21542058515091e 0x19541b5875d0d3e 0xd43ec448f8816)) (q (w 0x13b42298bb71a32 0xda249ce910bda 0x12dc38f8adb078a 0x1ce427b84350d06) (w 0x1a0e2f68ae4806f 0x124c39c80371112 0x19541b5890d0816 0x1b7c1c44037891e)))) (q (q (q (w 0x123c01b87390b5a 0x27e4656403786e2 0x196448f891d0dbe 0x30445b88930cae) (w 0xdc1b583710e72 0x123e2f687fa806f 0x1092207c40f0e3d 0x123c5db8d19006a)) (q (w 0x17b437784ed08a6 0x19560388d3c8927 0x4c2108b4b1abd 0x8f23aec019003a) (w 0x16c454d867d081e 0x39c424987390eba 0xdcc01b83710816 0x2cc40608888806f))) (q (q (w 0x103e35f895e8817 0x155a3a6c6bf0e99 0x17ea3b2ca9f0eca 0x15c62a885550ae2) (w 0x1fee0ac81510841 0x22164bb8e130a89 0x960b4802502c9 0x22861d3839b16bd)) (q (w 0x2296282832f0199 0x2be0ec84df015d 0xfd40ab829f1991 0x5ac0228b2e83b3) (w 0x32a14fcbcb02ca 0x115438a49038466 0x39a2496c6eb0e2b 0x15fc2404949875a)))))) (q (q (q (q (q (w 0x2d0c2e880070936 0x257e10587830de6 0x14a4022802913fd 0x25a60b2816b0a5e) (w 0x7a4bec3130f79 0x16242c787d90c3a 0xe8c608461d8af6 0x56e06c815a931f)) (q (w 0x1f624cac5c712ed 0x18d24cbc153029a 0xd3412786b506be 0x31fa1afc3a306a2) (w 0x243a252c483094a 0x19324d8c0c10012 0x11644eac249049a 0x1eda4ebc8930dd6))) (q (q (w 0x12523dbc8cd0012 0x275c44f49db8b46 0x1d6e33b875a93db 0x27924edc5b313b5) (w 0x128c3e149f795c6 0xe461c885e68f87 0xf8c42e86ed16a5 0x260c124824b07b2)) (q (w 0x5c008801b0fb6 0x204c4eb49ff913e 0x6c34489ff1156 0x27fe44f80170022) (w 0x93412486ed0c95 0x215a4ffc9ff113e 0x18e242bc24d048e 0x93412386df0cee)))) (q (q (q (w 0xdd432b87d4849b 0x5c008801b13fe 0x28162d98c868c73 0x14a231cc639103d) (w 0x28be0788a0b8a1e 0x26921bec37d0c71 0x2a624d2c6390cae 0x2e7c1ae4a338b56)) (q (w 0x16e41714a4390fe 0x29662c48a3494a7 0x290a539c2211539 0x92c1ca83a30752) (w 0x184a125c247002e 0x19bc0bd46138b3e 0x1cf450284949487 0x81c67f4a9d842a))) (q (q (w 0x14442ed89fc9557 0x3d407585990e96 0x27f63e480f901fa 0x1d2a561c1571575) (w 0x14d2565c0ed01f6 0x39c5524ad18dd2 0x2b6e2f48c62954b 0x11ba570c6e917e5)) (q (w 0x141c6a04ae58066 0x46c29d4af18e76 0x4f40a387ea95e7 0x31e03b80c695f7) (w 0x1d7a597c20d14f5 0x311259bc439188a 0x330259ccc390872 0x169c0094b538be6))))) (q (q (q (q (w 0x117c5454b558b72 0x1ba45d94a8b8dd6 0xb7c16b840696af 0x2d7630f88f896b7) (w 0x2d8e07a83af06a1 0x2d5a5b4c1330ca9 0x167c5704b578a32 0x117403b846e95c3)) (q (w 0x1e0c3cc4b6f8a0a 0x4d46de831a96ff 0x1e043bc874b0f0e 0x2e56203840305ee) (w 0x6da5cfc44b0a89 0x101a1f9c1af07e6 0x199a5d9c3a90402 0x199e29585290852))) (q (q (w 0x357a5e4c5e91981 0x10ec5794bdd88b2 0x2fb62d3853895e7 0x14c25f9c5af0c21) (w 0xb4c1a845318dd2 0x3742114c0385aa 0x195c49e4c0f8076 0x2a8c6778459183f)) (q (w 0x308e2e388c30372 0x381c2858a1110b1 0x2bac47a87e1124a 0x187c64a86ed100e) (w 0x196432b8937127a 0x86c0a186110af6 0x22ac2e38c2310ee 0x20da47ac5011186)))) (q (q (q (w 0x11240268d5f1b8e 0x24942858545128a 0x201c64a87e1033a 0x196432b8937127a) (w 0x24942858a0c9423 0x201c30f87e1033a 0x284460f8c950dda 0x24da47ac8c311ea)) (q (w 0x230c47a8a118cb2 0x308e0fa8c5c91eb 0x182a612c6f3128d 0x388a613c5890bfa) (w 0x1e44144c298d02 0x310609f85549877 0x311e241848d0b85 0x2d2e5a584530025))) (q (q (w 0x15a426884a71b21 0x316e2cf8d9098ab 0x65624385b30329 0x20a208ac11502ed) (w 0x155262ec149027e 0x29dc2f98c619696 0x321e0ab851518de 0x13fe04984ff1775)) (q (w 0x3642645c00d024d 0x190454f8e0f1532 0x323616a84029533 0x208c4018b6910c1) (w 0x2da611882330442 0x1a5a648c6571159 0x1052652c6a7064a 0x32943584cab876e))))))))) (q (q (q (q (q (q (q (q (w 0xf0c3498a1c994b 0x1a244bb4a1d876e 0x25dc5678544995f 0x2f9627c8be4959f) (w 0xf5637783eb07a9 0x272e1928acd1395 0x36420d6c1830359 0x2a2c5ee8a8d0866)) (q (w 0x33c462d4a8b8a2a 0x35d437284cd196a 0x1b72545c5151516 0x36406e85530ae6) (w 0x316e33c879081bb 0x2c8c22c8c5508d5 0x13342bd860a9973 0x36442d388430406))) (q (q (w 0x139428284f91006 0x5aa65ec4cd196a 0x21c41188030412 0x32f423a82ed00ca) (w 0x22b421c8d0301ce 0x133465c88d30cae 0x8240b442ed8872 0x22404388231006)) (q (w 0x25d40958b7d00ca 0x7dc3044cb98a2a 0x200c6c885f310c2 0x139428284f909a2) (w 0x39ec59185c71972 0x233a176c2ed1aea 0x1aaa176c2ed1516 0x1bbc2ac4a8b861e)))) (q (q (q (w 0x11a429b4cb982ae 0x28de51b886088d3 0x32f610481f71046 0x182a5f4c6ef17d1) (w 0x139428288030406 0x36442d488430af6 0x13bc70788cf094e 0x55c10981de999f)) (q (w 0x15ec272860a99a3 0xdc44624cd9919e 0x824282880299bf 0x336641188cf19b2) (w 0x2514015804d020d 0x2fa446641078a8a 0x31542bd84e50482 0x16fc2b58cd9119e))) (q (q (w 0x15ae2808ccf094e 0x129c2cf84ed1b21 0x139412045bf8ad6 0x16fc467857b18ab) (w 0x15ae2b582ed119a 0x5ea2dfc67b0f21 0x28da3c8c5270c52 0x38da51bc5c70bb2)) (q (w 0x35d42298d911c1e 0x1cd45ee846b0c82 0x2182667c7b70a02 0x162c2ec8843140e) (w 0x33663db860b0c12 0x15e443081851085 0x182c2e385d90b16 0x17cc4304ce98c12))))) (q (q (q (q (w 0x25d265ec1f7197a 0x2b346564c5d98ba 0xefc5bd4cef8e6e 0x31744118c1b1086) (w 0x256c349803f0852 0x1b7c33b8c3517f6 0x18f428d887f0c46 0x2a3446782ed1196)) (q (w 0x175414f403f8f6e 0x1ee4467858b148e 0x234446a8407061e 0xbb44658a17072a) (w 0xa0c1df884303fa 0x35d422c8e7b0dd6 0x1812523c87f0f6e 0x233c272858b146e))) (q (q (w 0x208c6da808908e6 0x21fc1df8843148e 0x1bac14182ed1196 0x35d43db84591cf6) (w 0x1bf465e8ce88507 0x14143e088030a36 0x2eb446784e50ad6 0x232c6da808908e6)) (q (w 0x1edc22c8e7b05da 0x1bf46744a379aea 0x13e42778d910a36 0xbb446584e50ad6) (w 0x32e43db4a478f6e 0x1c8434c871c98bb 0x20c255846e8d33 0x2cfc4148d910d32)))) (q (q (q (w 0x147428d8b7915d6 0x39ec36986c50dae 0x1edc6ba84590dd6 0x176462e88608e3b) (w 0x2de610586070b8e 0xa1c36886991371 0x2de42bd88fd0d86 0x39ec1058a470e3a)) (q (w 0x28dc411828308b2 0x2ec238ecd750f6e 0x361c2808ccf1122 0xbb4141871d119e) (w 0x337c3db8d7508b2 0x2a9c6c842839cf6 0x2f943588ca90ad6 0x21fc39b89cb19de))) (q (q (w 0x33622b5c2830cee 0x14146c88803041a 0x231427284f909de 0xa0c68d88cf0ad6) (w 0x1c763db82ed1196 0x32e40c6845b175d 0x12342f9815703ca 0x1cca4e5c6ef0a36)) (q (w 0x218251bc5d907c6 0x22b470b8a371396 0x1a5c32b830b0612 0x1b7c246803f11a6) (w 0x15ac4628d1b119e 0x19dc38e86ab0d12 0x259a01fc7b70506 0x3194414829d054e)))))) (q (q (q (q (q (w 0x55c65c86d70a3a 0xa0c3db86771c2e 0xc2c51b88608617 0x13844698657115a) (w 0x2d2c6c884dd125a 0x346c467887f007e 0x1aac344856b118a 0x1edc14186770e3a)) (q (w 0x28dc5ac8860807f 0x187c34b83050612 0x120c4b286cb0db2 0x1c743558689007e) (w 0x19dc36f8d1b119e 0x15ac46287b70506 0x22b432b895a807f 0x19dc3118e17087a))) (q (q (w 0x187c46943058506 0xb8645682e10cae 0x1edc4678d870c81 0x2a5c0a788288617) (w 0x36d426e8557046a 0x21fc5a58d9108e6 0x1a9c54c85b10a02 0xc2c2808e491bfe)) (q (w 0xc142b588cf1b0e 0x36fc37f83210666 0xa0c36f867705c2 0x8d601f87b710fe) (w 0xd140ec8ad510c1 0x36fc4018235041a 0xc3c17083290666 0x19dc2b588c5007e)))) (q (q (q (w 0x1edc43f82830dbe 0xae0158418807f 0x18cc0a78155168d 0x7cc30441d98c62) (w 0x2045f742358bb2 0xb8604a84b68507 0x4243984305886e 0xc2e1088ac28213)) (q (w 0x1112270c4611885 0x342a222c07b08ae 0x15ae37982af0df6 0x45e4218117134d) (w 0x31e238ec5ab1b21 0xe9c1f4495b8bb2 0x25dc17d86fb1336 0x1ec43cf86f30e62))) (q (q (w 0x269e2d38a388f3f 0x38a24e5c0151915 0x2840644a478b4e 0x135626a8630952f) (w 0x2d4238ec59f0e39 0x1f6254cc43b0ff6 0x31a553c147027a 0x1f340ed40c789f6)) (q (w 0x13ee1a2818306d2 0x2b0e41680f51099 0x4b609681310e89 0xf6e1ef83db0e91) (w 0xf7e484800911dd 0x2de6376845d1ac1 0x1d3a4efc51f13bd 0xc241b4474f86ca))))) (q (q (q (q (w 0x2d6376828d016a 0xc2626c8ac90039 0x147c373861f11f2 0x12b4575801c975f) (w 0xd4c5f7c6370c66 0x1b9c30f86ed0a42 0x147c28e85190da6 0xd845d7864a86a7)) (q (w 0xd4e30f86ed06a6 0x1c0447c83090c95 0x187c1a083530dba 0x2fba184c6e70dda) (w 0x1c04184874f06b2 0x1bb41a986dd071e 0xc2637383410c3e 0x187c1468bf5059d))) (q (q (w 0xd4e184801b0dce 0x2d416783591b39 0x6c373834101b2 0xd7205ac61f0612) (w 0x1b9c137863305de 0xd4c05a8e3d05df 0x187c376801b0612 0x187c5bc40b58682)) (q (w 0x1f6417487ea8613 0x35c41b680b50612 0x91c3ad42e98c3e 0xe3e1f1898286a7) (w 0x34245bc8d710fe9 0x266a290c0b50c3e 0x172c2ea83a7184e 0x2e5c1ee83e10e1e)))) (q (q (q (w 0x246c10589830b12 0x248448688e111e6 0xdac3798521105a 0xd4c455452186de) (w 0x358c6eb813686a7 0x23b449785d1127e 0x14841748919124a 0x35c4211413786d6)) (q (w 0x192c3248249051e 0xba605a861f0dda 0x18dc01e8b790841 0xd0430f826f05de) (w 0x4da01ec0b50dce 0xc2421184211abe 0x35c41748689016a 0xa8c61741378c3e))) (q (q (w 0x27541a984491306 0x4dc1248893111e 0xd0437682e90d12 0x18dc52a8420826f) (w 0x1924147842304e6 0x2d4373861f0c96 0xa8e3768137005e 0x108c318869b08d5)) (q (w 0xa8c5bc8d710872 0x1b9c30f8137005e 0x11846b04137816a 0x1a4400942a38dda) (w 0x5ea174c4210886 0x1f843ae87f50c3a 0x19bc242848b0cee 0xba431b863104e6))))))) (q (q (q (q (q (q (w 0xa3401e82cf13e6 0x1bb4326864913aa 0xa8c05a86e70682 0x4dc22c861f026e) (w 0x10608f8040807b 0x20ea05ac6ed0511 0x304416413783e2 0x30445b42899056)) (q (w 0x10fc31842e9916a 0x335c25b42ef8dca 0x208c54388428613 0x272a1a9c8d91196) (w 0x145c29d85350b4e 0x14342c18566887f 0xda41a0837e8887 0x20cc143888488c3))) (q (q (w 0x142c2a289770c7e 0x1b9426a8c528a43 0xb5c20044d58872 0x260c26487308a77) (w 0x14ec33a87df0f12 0x20d415b83a30de6 0xe8c4f485910b06 0x14ee1d186f30e1e)) (q (w 0xbe4264855d13f5 0x2c3c20087310e5e 0x1bcc5e684a30e0a 0x3922b3c3a313ca) (w 0x369428c810d031a 0x187621d84330842 0x1a6e086811b0915 0x1d3e2cf85ab1b49)))) (q (q (q (w 0x8043a78a571171 0x14dc4f1857b1002 0x29b46dd488590be 0x217c4d4884102ee) (w 0xd1c30e48f99402 0x217c442843b0842 0x22e230ec8f91402 0x2d4445b88070d66)) (q (w 0x2d4445b8e570c3a 0xfec31c8821116a 0x23e618c8bb2910b 0x3ab24eaca7b0ffd) (w 0x117414989f396ba 0x2d744b54a57851e 0x117452b8b890cb2 0x1404493496b851e))) (q (q (w 0x117432c8e8716ba 0x4645c48171051e 0x27cc03c81e702ee 0xa3c22e829312d6) (w 0xe8c08b886082e3 0x1e40b8896b8752 0x1b9421c85be82e3 0x227408689908b7f)) (q (w 0x27ce694873d0fae 0x227447c8e79101d 0x27cc2d785ab10a2 0x2043ff49f386ee) (w 0x464536817713c6 0x29b4040882894af 0x25ae1d18ae312d6 0x108c3fa84211abd))))) (q (q (q (q (w 0x5dc106808114f7 0x79c08c8a6d14ae 0x7c10087fe961f 0x2ebe1008eb29713) (w 0x326c5d78659101d 0x2e2604080851712 0x1244102898b19ed 0x1a6c00f8423090a)) (q (w 0x2e240bb810d0236 0x11c234dc1e7161e 0x27924c5c4230842 0x2e266948b0f8af6) (w 0x50c29181b912d6 0x2ece2198a70975f 0x2d943618aeb003a 0x3940bb818d0436))) (q (q (w 0x262c28c810d068e 0x1bb40a18705175e 0x2ebe1fd815d0c72 0xdbc4b5869b080d) (w 0x148c1fd815d0c72 0xbcc18781b90286 0x10cc29b84b30962 0xa4c64d827b00f2)) (q (w 0x29b416081770102 0x62c167870506de 0xd1c710851901ca 0xfec0ae86390286) (w 0x2d9432c89f28583 0x395c27786c306c2 0x5d4160801d15d6 0x394536818d175e)))) (q (q (q (w 0x146464d810d068e 0x50c1b78705002a 0x2e244ea41758dda 0x5c44b5869b02ea) (w 0x50c29181b906de 0x5d61fd815d0c72 0x21410b8a57175d 0x6e40b881750166)) (q (w 0x2ce0a1852306de 0x1b0c36b8b0f0a71 0xe8c30e8a0115d6 0x221445688b7051e) (w 0x2d441b780b306ea 0x50c0dc85230dda 0x2ce1fd815d0c72 0x1c4417b849d1335))) (q (q (w 0x2ca459584070806 0x5d61c18df482e3 0x21fa0c6c0f51a0d 0x85e12583a30dd2) (w 0x1c32125c6e51825 0xb061d3840105ae 0xd864a182fb12ed 0x2bea057c307015d)) (q (w 0x17bc66643078296 0x14e61238c0e8967 0x2592111c223147d 0x87c73c461d8dbe) (w 0x1c462d58c688d37 0x3822442c5b514b5 0x146c56d49658e76 0x275628e8c4092d7)))))) (q (q (q (q (q (w 0x269a4f9c6ef16b1 0x1cdc65649a78a2e 0x29065dc8a40947f 0xef24fcc6df13f1) (w 0x3c0ca43bd8e6e 0x295e1f88cd0832b 0x134a0bac65f02e9 0x84455d44d38cc2)) (q (w 0x29b639a8bc494b7 0x1d721c4c7370711 0x12b4252475d892a 0x11f6372847c894b) (w 0xad662682b512f9 0x5c2256cb3b0f3d 0x4444c84171962a 0x25f6329886e8f3f))) (q (q (w 0x194c49b4abb90e2 0x35346174adb927a 0x142c294849f02ce 0x130c20c4afb937e) (w 0x30bc57d89450006 0x20e407e88d895f7 0x20de41b835e96b3 0x19bc65b4b6581fa)) (q (w 0x10a42928dab1b66 0x24146a445258746 0x20e441a86f30a42 0x14825c4c16d0182) (w 0xdd441c8b890bb6 0xa4c32d87dd0182 0x1af25c4c63d0c46 0x30bc1ec812b1a6e)))) (q (q (q (w 0x2ebe28586f31306 0x4cc6d08e3f10ed 0x26fc61784290256 0x22ac66e8449050e) (w 0x1a245d78b590182 0xa1c3768c590892 0xf45c4815d19ba 0xa4c32d87dd0566)) (q (w 0xace31e86230182 0x20e45ac859d0f8d 0x242446c88ed11ea 0x66a32dc601127e) (w 0x2ebc4828663083e 0x15142f08ac70de6 0x19ec604441f8a16 0x196c71f873b065a))) (q (q (w 0x178420f88ab1546 0x30bc0958545158e 0x188c28580c10a82 0x112401e82b30c7a) (w 0x187c325868916ba 0x2584606441f8dda 0x30430085c70bc6 0x198e1b98b588cb7)) (q (w 0xc2633c83091c15 0x216409984fb10ed 0x20e4038818d1a7e 0x205c37683730822) (w 0x2e6c0958dd50182 0x1ac44a2832d066a 0x14041fd873b0cb6 0x1f7606088d90492))))) (q (q (q (q (w 0xd442f58a39110d 0x93c36086c51b2a 0x15ec31a86310612 0x21dc4df85290852) (w 0x23b447a8a0d16b2 0x2bac280850b0fba 0x230c20f861f0dda 0x30401e88d90566)) (q (w 0x23b447a837e8fbb 0x91247ac0c111b2 0x62638083b70312 0x191420c844d0a89) (w 0xe541a8834d04a6 0x242449f86230726 0x127c380855b0182 0xe4e285852b0a52))) (q (q (w 0x1f847228c951071 0xe4c0c7819110ee 0x375432d818910b2 0x23d41fd873b0cc6) (w 0x236415988c316f2 0x30433c8d95007a 0xb3c1a286ed15d6 0x187c58987dd0cf6)) (q (w 0x30320c4c41f0492 0xaa0c7c73b0462 0xae2938529162a 0x180439d8d4b0c29) (w 0x36dc10a8da68323 0x235459684188727 0x26fc41b88ad1046 0x79c4de8a4b0726)))) (q (q (q (w 0x157a1c9c6230c02 0xe4c308441f8cbe 0xac2bd85950322 0x171c2ed85e10bc6) (w 0x6243798905159e 0x1404285803d0dda 0x626159861f0c46 0xac2bd85950321)) (q (w 0x142c2e385db0bc6 0xe4e21a8c5a8567 0xc0698419137d 0xe1c1c28de68007) (w 0x1af4001877b070b 0x1e2c3d882250fce 0x4ea1c3c7b50f1a 0x26f4308444d9676))) (q (q (w 0x2f0c5b9455f8c02 0x11dc2c18917130a 0xd1c0c344778a16 0x63c2b48992830f) (w 0x17ac74e46458462 0x2054015465b8b46 0x1bcc2ca8663920a 0x142c06088391032)) (q (w 0x239c32b88ae8ef7 0x23d65d188c28fbb 0x258649e89178cae 0x156c31183750ef5) (w 0x2094562881a8ef7 0x28e61138215045a 0x6141a3851f01c9 0x30bc40d84910256)))))))) (q (q (q (q (q (q (w 0x1468885e30086 0x120408280f10a42 0x39c1b688151046 0x20d437989bf120a) (w 0x26940b6855b0a16 0x1dec214843d06ea 0x147e060818912c2 0xf6440d85c71d19)) (q (w 0x208c29d8ac50a42 0x148632b836d12de 0x20c03d814d0921 0x11242f1846f1036) (w 0x14840958c2f128a 0x1dec51c851f1996 0x6244b086230a02 0x2f8a28fc9a50182))) (q (q (w 0xdcc30887dd0bd6 0x15ec2ca8841044e 0x1bcc48288150056 0x140432b851f1042) (w 0x2584285855b0c46 0x157a28fc0c10312 0x14862f1857b0b2a 0x2054226802b0b8e)) (q (w 0x147c41986f3120a 0x140428580c112c2 0x147e2ad81890c46 0x2d940018385067d) (w 0x8943f388e70d7a 0x1ed43c587b10566 0x241440a844d0902 0x142c49c88ff0de6)))) (q (q (q (w 0x156c0c486230a02 0x228437b433f8a3e 0x1a343308789152a 0x219464f8846870b) (w 0x22fc1b688d48abf 0x1ec41c28de48def 0xccc5448c7e870b 0x1dee1b688611006)) (q (w 0x296c5fe82731c29 0x210442f88ad1002 0x2d6c0f3877b10f6 0xe9c54789e90cde) (w 0x2d9437b838505a2 0x1bcc48286570c46 0x171c2858815150e 0x4ac6f646f78bc6))) (q (q (w 0x14ac2148afb1b42 0x6141b688c501fa 0x218c45788451106 0x157c37b88e91496) (w 0x14042e385e30566 0xcfc32b848d0312 0xac2bd851f150e 0x156c3798905102a)) (q (w 0x25da3bdc50b0c46 0x142c3bd85938b26 0xdc4476433f867e 0xa43d2477b8182) (w 0x5ac0978135093e 0x7f474585290a56 0x387a3d2c50b01ee 0xfdc1fa86970cf6))))) (q (q (q (q (w 0x20c21e846e8cf7 0x54c0a684630fc2 0x8540c2867b03be 0x21dc2f587a510b2) (w 0x195c461877b0ed6 0x150419f88ab127a 0x62431185010182 0x150a19fc51f091a)) (q (w 0xdb45ac451f8bb6 0x1f1c2f08b9e8a87 0x1dec3d2851f0a86 0x142c30083751072) (w 0x230c484893f0c46 0x3040c4893d0cae 0x19ee1998a128a3f 0x2ad23bdc3a7151d))) (q (q (w 0x2a3c40147a5995e 0x1bdc1c2867b074e 0x21844638843042a 0x624280876b16ca) (w 0x241440a802b0b2a 0xdb431184770de6 0x19ee285851f0b26 0x29c0c084851605)) (q (w 0x78c0ef8a1f0152 0x3684095802107ea 0x26fc2148afb0832 0x21146e2886301fa) (w 0xcfc33d8883118a 0x241440a802b0b2a 0xdb420f862308ee 0x164c2f185c70de6)))) (q (q (q (w 0x12a053c50b0a3e 0x113c6518c2f0d72 0x1408280f105b6 0x14ec41b8bcd0e56) (w 0x29c4128823070a 0x171c2f1855f0902 0x16542bd85010b26 0x11dc48288150056)) (q (w 0x142c1b6841f0c46 0x234a002c51f0de6 0x1441988e716ca 0x1628f818906da) (w 0x20cc47f8b65070d 0x241431184771272 0x12e28588150de6 0x1fc139808f0081))) (q (q (w 0x200452d8bfd087a 0x22b416883a7151e 0x217c2e38b65070a 0x208445f88b11082) (w 0x12c32b859310f6 0x62400287dd158a 0x241440a802b0b2a 0x142c31184770de6)) (q (w 0x164c22640058a3e 0x241440a80050566 0x140428586f308ee 0x164a002c51f0c46) (w 0x12e28f80418a16 0x1428f85010a41 0x309401540a78b8e 0x5cc03c84630972)))))) (q (q (q (q (w 0x29c29384291abe 0x142c2a084770096 0x1428f81890c46 0x29c3798662800b) (w 0x147c31184770a16 0x164425c813a8097 0x10a421a85271b2e 0x12c2a284491abe)) (q (w 0xcfc311850b08ee 0x62400289390a3e 0x3a5a025c4cb000b 0x11244df81670852) (w 0x21c41340a7985e 0x363c1e8846f040e 0x3fc0b440a98892 0x129474940f180ca))) (q (q (w 0x2aec1998a89019a 0x79c10381f1104e 0x1202066cd8f0a02 0x11c6ef8b4f1332) (w 0x164407880cd02d2 0x10a4293857b0b06 0x29c07d80ed0152 0x251420d84c30b8e)) (q (w 0x14042858523185e 0x1456d804b098a 0x359424040a98182 0x4d409782cd0766) (w 0x197c33282b9179a 0x229a066c2cd0902 0x85410388270666 0x10bc014885102d6)))) (q (w 0x150407d89bf0852 0x12c2628d8f0a02 0x1405481331576 0x11dc3148b7281e3) (w 0x7fc583130a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150183033198975198640224734699539),(2,125909181587541),(3,436899747228819481),(4,16980287575),(5,25994340227052891329839108),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,2213753419977885687813),(18,17593863946245),(21,309515236361441714717917298764),(23,15369674915),(26,13960265861),(27,16980385985),(30,15504023733),(31,16980017204),(32,563006584579088469),(36,151043193563002863555249766407),(37,1035951622306062421),(44,876630),(52,1139537711398584407),(55,238713322386694149),(58,60479448145951),(62,515036255277603405470345863208),(77,436900846606229533),(78,8412530502476195242009),(83,7674237394561676787732),(84,8486515631657012371478),(87,122608365469839),(88,113260906135695),(89,8523355116195885850689),(90,1040435979473903751),(93,30226355516597670351446041),(96,16979255381),(98,53199193144132843315757192),(99,7563885733582201782407),(102,170156139040194493296253285651590548742148),(103,2515281262251981731506388558430236),(104,10404224882845128286229),(110,609140252142318315476731732115),(119,125357210992681),(120,69521536054534245548498949),(121,129756332163183),(127,68725584355413),(128,126459139260440),(131,1906761930002791919634795867602965),(132,1648384540672770126),(138,5903665252851260653701),(139,445706474589445881745035919388),(146,9335151509363248554045),(150,14647012049144898576388),(155,5829873724570430832665),(157,262474119405294048980687765580),(160,5756068777312087449624),(173,7895918115861831000198),(182,548888),(183,626467483461782226927344582801),(184,2535529008627506978150144409042976),(185,15101100168),(186,32945590051500394952376348),(188,414377898989232148),(189,8389492828),(195,986374640124461203),(198,238706724847099912),(199,123709957873817),(200,68010268698597898301194268),(202,68009641239055924328562821),(205,262474119626695511910847709250),(206,127008022667411),(214,56826413324834500674486412),(225,427876601297051668),(228,292758717542432797),(231,62871669679760696973426833),(234,1076480171736342663),(236,73753182891143744476930199),(246,837766849014022289),(267,959356339216719933),(273,8117414155484079988869),(274,218259904036963),(279,1013431976714248337),(282,53331682910233),(286,139103322087600),(287,14966841454),(288,53332488675408),(289,139101979811997),(290,1126006022332702874),(293,75566940564456010818404530),(294,139103590449315),(301,1031441426616098961),(302,10773132750418941878276),(303,10773348923201055662084),(314,810742502202318980),(315,1026919682631073957),(316,1139548709937578146),(317,1026919682362613892),(318,1026919682631049348),(320,1324114368627269638),(321,950348592085876873),(324,1139528367697231896),(328,1035923583082487942),(331,66498779238544706425299091),(335,262473817100029646079260827668),(336,995399427202392084),(337,127008761372807),(342,224307217989731),(345,37388756600530956258664202412394922060),(346,2150158271677774314969489882955825),(347,5704802357),(349,307041168638461097597651427356),(352,563017027993190445),(353,391835709247488007),(356,7382507579),(358,15089828501747556081668),(359,102266259734690),(368,71334740861516989099909253),(369,990909029164490905),(370,6678514081137148731528),(372,1139528367697362984),(374,118211795648564),(375,8707894651365021622478),(382,382835107532316694),(383,125354795393052),(384,139103322153120),(386,8707854109071897763973),(387,84122774044758),(388,69219120677191388044361896),(389,67103315863271821324558481),(392,35737282355232),(401,53332153065504),(405,14905446628855973748768),(411,492749102924242514252317917318),(417,968373436358566035),(425,76170148865942595891290164),(426,126457595928741),(429,2213847997219260760069),(431,8449491560009778503700),(432,8389378095),(443,8302021238599640678559),(445,84116934918184),(446,11342733336),(452,9335151505514958430376),(453,15089733919008555704326),(455,68726859243551),(456,2150173131189928875084353894891550),(457,134155922612429),(475,869298643609600157),(476,126455917215785),(477,851279847053607069),(478,9335151500565344010402),(479,1139514621251829917),(480,2150158273491163044394179269541892),(485,1108007568553976006),(489,15089914069593136472110),(490,968380035307454614),(491,68009604521225754697244822),(493,14352044306644888551455),(495,68175560081475),(502,869299742987010207),(505,5111711971772587458231506138464396),(506,105014904504479),(511,4543789646985221830505886876049544),(517,9335034403677772824780),(519,1153060609405583580),(521,114362498097297),(523,80273342496835),(524,32040223973969267557703684),(527,864790092891242603),(528,887298196832829572),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(534,15436906659),(536,1459221259950268420),(543,73752555629771149290963079),(545,563001636575420442),(546,8449568166842706763911),(547,1026937276964839556),(550,30831076793430702073430092),(552,1468229558850871302),(560,74356022311800298030694550),(561,1035945575865442438),(562,56631359135831),(563,959381083127947397),(564,990909030036832393),(572,124809201172684),(574,69219120699704437305049241),(575,68010194853064910488985750),(576,15053020595190753755202),(578,923326993851793540),(580,73753182891143742128226472),(581,932334193106534532),(583,1108009217821393103),(584,986377388634980484),(585,123709488226466),(586,119860593524899),(589,53332622811168),(598,309513422898871268334912380958),(599,73752592523266994969149581),(601,123709488275615),(602,51683154124822),(608,436900846203305999),(610,126459139588160),(611,4058707082415199346758),(613,15436906689),(614,125908847091925),(617,4095636594410358423596),(618,8707894644216316633238),(624,1040449725516660871),(629,184724061036560),(632,7637672709877039988872),(637,4989982851225372735606097517396112),(639,7563953288127307817105),(658,69215615241799853479993365),(664,120960574726291),(667,120960574849172),(668,896314743211597958),(671,1130537661654278292),(673,9297920205057845534741),(680,122060220711062),(683,123709488226454),(687,68010268698597889845477404),(688,1139528917520195732),(690,52232909922324),(691,4612145421877625995317),(693,13429792690595865133115),(696,74357203016031898994720918),(699,707149264137011284),(704,65894242622850079749456006),(718,9076545717540927807513),(735,127008962683053),(742,436899747496984607),(750,50033617788953),(763,292768063861022745),(764,123160269340830),(766,68725181653069),(777,9445746397715938058400),(782,139103590695117),(784,15436906723),(787,3726688205987186515988),(794,129757741613220),(796,12886237208),(797,131401304367238),(800,1153060607929049303),(802,1153045214363394201),(807,130857387614374),(808,6107619350),(810,184664628830322705),(813,9445746396065931976861),(814,68726724976693),(819,77380587539208613629698068),(820,14905261974123822055442),(821,1139548159779184797),(822,35737349382169),(826,1639370194458083372),(833,1153045214430683343),(834,8301791526421677801502),(835,1135037413527748780),(839,864777999537676313),(843,131407076245678),(844,9335178535360335151292),(845,8301967182756440096913),(847,125358554021972),(848,127004935200855),(857,127004733874263),(871,130857387319462),(893,6308732987),(897,138555311210682),(904,1153045214564884685),(905,13960249479),(906,135255434240207),(907,626465670110148971608518500514),(908,8302034753246813757597),(910,8302030245798761365556),(911,1153060608667254972),(913,436896997308620825),(926,1013430876330262687),(927,1751936540138848260),(928,67102393472023290916814995),(929,98967388323864),(930,1787965337157812228),(931,50583239548948),(932,1751958533056086060),(933,1823994134176776196),(934,134705074331846),(935,8302030245798761267240),(936,19948751844240868136501252),(937,3252489),(938,3318025),(939,68723839295520),(940,3350799),(941,139103724937380),(942,1013429777355882700),(943,125908847075538),(944,3186967),(945,1648378493358686257),(946,9445746393866840514580),(947,1153060608063275196),(949,47833118138393),(950,3318043),(952,3252517),(954,3350821),(955,3285287),(956,1769972931565568044),(957,562985690569318417),(958,1783483730447679532),(959,1819486138784964626),(960,1819512527466643500),(961,1842030525603495980),(964,14352044320389790793794),(965,14499618272979467206722),(966,14794766178158820032578),(967,1153060608197230779),(968,563005484933226578),(971,3350845),(972,15053034108739421585474),(975,990909029768470675),(976,3350847),(977,68726255427661),(978,1153045211477155934),(979,3252549),(980,3318085),(981,3252551),(982,463922444504342535),(984,14942340130748496445506),(985,35737282273297),(986,14610298737421724516418),(987,139102583685172),(988,1139534415011561648),(989,3219821),(990,32039854998555396720312336),(992,14631444613),(993,2211045119104011747347490360803356),(996,3318109),(998,113260906021007),(999,3318111),(1000,80273342496875),(1001,126458065649748),(1002,756685010740740136),(1003,1026900988382969956),(1004,954843394345042004),(1005,864771401797632064),(1008,1134987379439861884),(1013,963850593599782998),(1016,1035908187637710950),(1017,684627416702812184),(1018,1008886589873487968),(1021,968382232652865668),(1022,8389255239),(1023,657604719426961424),(1027,127008693756039),(1033,1139490979067232343),(1034,68725315878991),(1038,15436906537),(1044,810728206269186100),(1054,1108003719121903763),(1055,51682885181459),(1060,16980295843),(1066,125358688239702),(1067,129757741752483),(1069,123314344747336099095494722),(1075,711649014467035166),(1082,563003286043729945),(1084,436899746557763616),(1086,1153060607123431581),(1088,454892702778163205),(1090,1139534415682314385),(1091,1134992872366907445),(1092,981901280825409620),(1093,2150098844208105591415719610859524),(1094,32989308690452),(1096,1153060606586691772),(1098,1013431976714281105),(1100,292763115857379348),(1102,1026940575633997924),(1105,123709353894045),(1106,779210706197250184),(1108,66498779337645340180627590),(1113,2150098844208105591415721020260358),(1120,1139532216055480348),(1124,125908377272456),(1131,1819512527936544812),(1134,125909182619784),(1141,139103590588564),(1144,125909181988997),(1146,138546786926616),(1148,562985690300915729),(1150,127008761233577),(1152,391830761445163027),(1153,68009752068149049088393352),(1154,563017029469773901),(1155,1153052361860325581),(1157,35738154696735),(1163,138546787442712),(1169,563017030409134125),(1174,127008962699471),(1178,436884902143983641),(1181,8302030241949530955840),(1184,139102919499972),(1185,8389378110),(1186,51682885672982),(1187,563017029335531597),(1188,562979093835259945),(1189,262473513614020486333089488900),(1190,1103494072113733764),(1191,382838957232504857),(1192,8302039248048467902494),(1193,51682885394454),(1194,563003285574426644),(1195,117112082702469),(1196,270245118056046617),(1197,53332488216601),(1198,1067469668241670228),(1199,20771337609743961784390298834861129753),(1201,140752589668572),(1202,123708011520153),(1203,7932847631706153353351),(1204,262471096758649569834780794900),(1205,1108009218089869447),(1206,83567179005976),(1207,4295295000),(1208,8338612924540942352408),(1209,8338793068526037368872),(1210,127008023134358),(1211,8389509214),(1212,9076811512392851906713),(1213,7382745171),(1214,125354929610782),(1215,8302039249149591019653),(1216,1098999269653364941),(1217,8389509182),(1218,68726725238869),(1219,122060220391559),(1220,126459139850336),(1221,729663413110751364),(1222,57429843203460139597349006),(1223,563003284097769503),(1224,120960574922900),(1225,140752589652128),(1226,14966300782),(1227,954850542311473236),(1229,262470492037476332793191841836),(1230,968383334177349696),(1231,1139531666433941652),(1232,711654512695975969),(1233,6510305342),(1234,10939588632),(1235,9224371956382870790301),(1236,6198831172421740118044),(1237,10268082216),(1238,85772174950428),(1239,13758939272),(1240,139103254085719),(1241,1153060607593390268),(1242,1153060606586618013),(1243,117111746961555),(1244,130857387475110),(1245,130857387475113),(1246,725163659088871452),(1247,47834460618772),(1248,1031448024155627655),(1249,64079746868077093224218708),(1250,139104194699489),(1251,6308741171),(1252,9445872500154973159629),(1253,810733705035423879),(1254,46733808001044),(1255,131407076188334),(1256,14966276206),(1257,1153052360450875589),(1258,1108003719121936531),(1259,15503482966),(1260,2150185501824687082370019671310342),(1261,1013431426018992285),(1262,68725986730013),(1263,74357940935342691024519315),(1264,117111746961556),(1265,716156463458975889),(1266,8389361724),(1267,13154000905),(1268,8389492796),(1269,15905824828),(1270,10939580502),(1271,554661822473859659052858130574),(1272,125909249728676),(1273,968378385436033183),(1274,53332153090118),(1275,810733703223017537),(1276,9335092958717722132648),(1277,274854729019115366590001463342),(1278,8214613602077204696530230297436181),(1279,105564056264806),(1280,7859069664260307075112),(1281,1139514621721690274),(1282,1013431975707672733),(1283,1139531116677685405),(1284,140752992198832),(1285,50583239294995),(1286,74357461319923098102276127),(1287,981897982155816976),(1288,138553766936617),(1290,9445868003702574022860),(1291,810733700538114069),(1292,67626139820052),(1293,414377898519330836),(1294,5192920850138506127530135626465437),(1295,549697972062271710891632468118),(1296,184665178586136593),(1297,117658348167263),(1298,4612100396326712680473),(1299,4501464972829403914284),(1300,436896998315204629),(1301,563017029805252677),(1302,81919790981188),(1303,50583239565331),(1304,9445746397714998100125),(1305,1153045213960839328),(1306,563009333223923732),(1307,60479649619999),(1309,382843355278901268),(1310,382835108740366361),(1311,1139536612759666850),(1312,9445872514449094074537),(1313,15905824860),(1314,53332153114694),(1315,66196547657539709675143308),(1316,1031445275242373253),(1317,8301899612812734611484),(1318,563017029805154349),(1319,1108003719927357575),(1320,8302025743298779676831),(1321,959379433726386329),(1322,1031448573777313925),(1323,8191322748760469250202),(1324,563009333559468052),(1325,67101729398243836627697809),(1326,68725651243059),(1327,563000534983155732),(1328,7674624745369370738828),(1329,2251609936497483573855380341899308),(1330,963862685744357416),(1331,9224480056518695886995),(1332,14905446628855973773344),(1333,117108659953811),(1334,76473265967258962538922144),(1335,1040437078246555688),(1336,13758922888),(1337,9445746393866908999839),(1338,66499000599473590939918484),(1339,1108007568553975958),(1340,83018967040070),(1341,729663412976517216),(1342,1098996520874180756),(1343,562985690770677785),(1344,67076048298015),(1345,563017029335351325),(1346,68725181423645),(1347,562997787881611289),(1349,130857723101233),(1350,127008694296791),(1351,292766964148019217),(1352,14430027923),(1353,7822131103828367581207),(1354,33551491928950896100589612),(1355,62870636594538024132509831),(1356,1040449725718372514),(1357,1153060607928934560),(1358,68010268698603393847124125),(1359,1153045214095073440),(1360,9445746396066401747101),(1362,117111142457365),(1363,954847243776589908),(1364,106114952101928),(1365,292756517445337105),(1366,62871448287302216013889668),(1367,1153060609606852796),(1368,1108012517093875847),(1369,959382182505652377),(1370,140753462108336),(1371,1067447680156934276),(1372,127008962699430),(1373,126459139309598),(1374,7674638256169192398983),(1375,127007552766087),(1376,8301827554674377588872),(1377,7895909108658213396501),(1378,68725315739679),(1379,7382720599),(1380,134155788370125),(1381,14942245541958624911366),(1382,1139516821281816738),(1383,74357461319943989628690514),(1384,990909030104334517),(1385,127008693616775),(1386,35737349390367),(1387,60478978252825),(1388,9298194926832661831741),(1389,138553902006396),(1390,68725315715103),(1391,125355601207437),(1392,8302021238598835544212),(1393,810733703222796349),(1394,936857587298902149),(1395,810732055700734004),(1396,32947139744644019507281964),(1397,135255434215631),(1398,382843355748802580),(1399,14905446628855839596585),(1400,123709823656081),(1401,1098995421160874117),(1402,53332421550112),(1403,436899197338517535),(1404,382823562593116179),(1406,307041168527758110209454997532),(1407,990910129817165981),(1408,139102516822221),(1409,981897982156210240),(1410,7674638256169058181253),(1411,6308716575),(1412,119989023840504593755922457),(1413,968379483134885918),(1414,563003285440167968),(1415,14832083004),(1416,262462633392378466706752110620),(1417,15503999151),(1418,8389484636),(1419,968387732626989206),(1420,68725651243067),(1421,8187682863),(1422,68725986992195),(1423,6308634671),(1424,1098981675319459988),(1425,127008492937429),(1426,140753327480999),(1427,1135025313731870844),(1428,563000535318634528),(1429,68725651284027),(1430,382828510462550021),(1431,436884902009708561),(1432,981902380337037398),(1433,168797668150216573936684183442075429158916),(1434,125358687567913),(1435,8449599694787065479300),(1436,8449568151446926557316),(1437,876638),(1438,6308765755),(1439,130857387704535),(1440,108864805675144),(1441,67076719501344),(1442,14430126215),(1443,108312969494662),(1444,562985691508899871),(1445,981902929958592674),(1446,959381083598143624),(1447,3763487110841554223108),(1448,127008023158934),(1449,1108005919286091926),(1450,995412629462950021),(1451,117111143178387),(1452,9297969744653746610197),(1453,59927746158624),(1454,127008962560166),(1455,262472003526792244406432153644),(1456,10268483636),(1457,562979092895604761),(1459,1040449725315408017),(1460,68009198607271792415768617),(1461,382838957635182617),(1462,269902968788186869195566759980),(1463,127006747533447),(1464,2150168177918171692144604718940204),(1466,626471413061253001856599474333),(1467,9445602264933595340945),(1468,15503999111),(1469,9335151509363181977757),(1470,127008023117960),(1471,2211045118801780238390740591689772),(1472,9445795937860856701104),(1473,53332488609824),(1474,1134993975838253151),(1475,126455112310824),(1477,35738154688537),(1478,14942340134597927993410),(1479,14610298741271156064322),(1480,135255434059942),(1481,12818817134),(1482,1182057924753260983506807394971399410128404484),(1483,563003286044188704),(1484,563003286043754525),(1485,106115355779234),(1486,8523395679381877997718),(1488,7674633752568625479820),(1490,118211795656837),(1491,114362967720069),(1492,127008492937366),(1493,1108003719927685279),(1494,1026937276561686660),(1496,1026937277233332422),(1497,14295867528),(1498,923346788416626824),(1499,14899929223),(1500,16980418723),(1501,7674633752569565028492),(1502,963884133066260566),(1503,125356473090088),(1504,4021840609817492029444),(1507,7674638256168252850309),(1508,1108009218089869462),(1509,454914145603756037),(1510,563017030878896181),(1511,1747456585514975276),(1512,6198808639033997697064),(1513,1153045213557817503),(1514,1035950524204638342),(1515,6198795139782940852264),(1516,6198822165229935296552),(1517,9335178535360133865692),(1518,127008694264004),(1519,1153060609606852828),(1520,50780751195580227617062952),(1521,6198817646232849621032),(1522,140752857964720),(1523,756691605327175720),(1524,122060220809369),(1525,131404995559591),(1526,9002997513400737833108),(1528,1008898681883779112),(1529,8302034749398522790045),(1531,6198813158030546354216),(1532,436896997979987999),(1533,1099008066954502308),(1534,756692158707171368),(1535,6678478045741919027240),(1536,7859128219301800099880),(1537,29140346839060),(1538,1035925232349929606),(1539,9445872506202488479932),(1540,140753327890608),(1541,563003285842878496),(1542,140752589668512),(1544,53330676514847),(1546,1098999269653364869),(1547,963887431466909782),(1548,436878302859436054),(1549,436895897662758937),(1550,125355601100824),(1551,138553901154345),(1552,120960574529669),(1553,292768063391260689),(1554,68725181661261),(1555,563003285440143392),(1556,140751247114413),(1557,123709958095008),(1558,1071986467646333095),(1559,47834460635158),(1560,1013431976714690720),(1561,1013430876867518624),(1562,130857387729111),(1563,1076486769141743812),(1564,125908377288852),(1565,6641516997551970091060),(1566,302088502893881115386365616172),(1567,382841706011574301),(1570,8449559153044570308740),(1571,1135030266232430748),(1572,15301664835),(1573,9335178530960543547549),(1575,62871263855893024783581320),(1576,127008962683044),(1578,114905475416151),(1579,1108003719927685270),(1583,127008023093384),(1584,74356981655105213906043030),(1585,1108007568553951367),(1586,139103590695076),(1587,6641530511650326749316),(1588,1153045214564942029),(1589,6510272579),(1590,454896551270432809),(1591,139102651064525),(1592,13893140616),(1593,118211258417287),(1594,15436906563),(1595,118211392823431),(1596,436900847075713049),(1597,127006747459719),(1598,8412679160296561352741),(1600,130855843766437),(1601,292768064666312729),(1602,123709487833223),(1603,9335160505017161760927),(1604,125908376780947),(1606,292768063928246304),(1607,125908847075476),(1608,98967321632820),(1609,1098999269652856979),(1610,125909182128261),(1611,1139537714687279268),(1612,65894242622850078675615876),(1613,125908376821907),(1614,936857587298803845),(1616,8302034746649542385821),(1618,9445795941709147390145),(1619,7563957791726800871560),(1620,140751381332143),(1621,633883637795466583818462560413),(1624,1107983376009314367),(1625,125908377272518),(1626,125908511531215),(1627,129757741613093),(1628,999917328870719647),(1629,139103590695108),(1631,1139536614907412668),(1632,1108007568822427798),(1633,604181237950387025266483576980),(1634,131407076245681),(1635,436899197473169440),(1636,968378385436033174),(1637,123708212846745),(1641,127008023134361),(1642,9335178535360133562461),(1645,76473561164703736517214302),(1648,60479649800254),(1649,563003285440069692),(1650,981897982155882520),(1651,123709689569415),(1653,927826745524093071),(1654,563017029805056045),(1655,1139536612759552162),(1656,1099002018432434381),(1657,563000534513369133),(1659,1008926177124515936),(1660,8301796027828255506580),(1661,130857723240624),(1663,184665178586120209),(1664,9335047913926496157736),(1665,125908511531156),(1668,68726859505751),(1670,140754468847821),(1671,3468379737510098706453),(1672,262474421489161483201370275844),(1673,105181121517887267174752284),(1674,9335047910074916995096),(1675,563003286044024861),(1676,14899929235),(1677,139103590686896),(1678,454892702778335252),(1679,711654505246302225),(1680,7822122094977765023765),(1681,954848886466486293),(1682,549493033964593171),(1683,4612122919273994133535),(1684,120960574496901),(1685,47834258989081),(1686,68723436593188),(1687,67077122302031),(1688,382838957232390169),(1690,139102516387987),(1692,7748348669620493910163),(1693,2535603288958688493228051057180703),(1695,382835107062530056),(1698,436895897461628957),(1699,8191250673024489439367),(1701,869283245211238428),(1703,127004264505479),(1704,1153048512159940783),(1705,4612176961917619044372),(1707,105561505751093),(1708,454899300049461268),(1711,15101116612),(1714,7181320242),(1716,292763115857453076),(1717,15053097165180512075842),(1720,125909249466501),(1721,119688268305299409180672066),(1722,126459139489844),(1723,139103590449316),(1724,67101729398244386517729422),(1729,141304223498304),(1730,238715522013962260),(1732,1319609671501783044),(1733,1031448574247477381),(1734,76473007717332334281031812),(1735,15436906664),(1736,981897982156111924),(1738,1135026966690889852),(1739,1035947774888738918),(1740,140751448440943),(1743,1099004218327802025),(1746,981897982156013608),(1748,59243416400319521383055493),(1750,67623992074276),(1751,14905446628856040955950),(1752,6198808639032118452264),(1754,123708347064473),(1755,810733705034899477),(1759,102266461036706),(1763,3136185199805092503558),(1764,9335047910077265846336),(1766,123706400776261),(1769,454899300049502253),(1770,106115691282594),(1771,32040113311524172215820309),(1772,7305671841799350550630),(1773,633894821650741259777816928425),(1774,1008893737839919200),(1775,15089819494548301324294),(1777,490925348289396781),(1779,110621213959702601924067388),(1781,67074571862063),(1784,722987208043732520057752944644),(1785,77378373754336014845100192),(1787,1108012517094187174),(1788,1139534415548121233),(1789,9335065932173363380383),(1794,67102393472023290916790414),(1795,1013431426018943123),(1797,15369609380),(1798,8265145769249046364316),(1800,1035945575193837702),(1804,3136216737647807332357),(1805,135805055565988),(1806,2535563671855448907461402672087084),(1808,1040429382202810518),(1810,68010231796101449700802584),(1813,5756068766866458976280),(1814,436900846203306001),(1818,722987208486467894123423760388),(1820,123615875086315979421130761),(1823,8523170472460058615958),(1825,2150158270771006118239079124811820),(1828,77380587539285585618550941),(1829,436871705521209361),(1830,436871705521192977),(1832,139627533044989972),(1833,391830211957825556),(1835,15503843494),(1838,454910297111830548),(1840,1026943867255783465),(1841,66498779238544706290983045),(1842,1139536613564719249),(1845,125359358738473),(1846,125359359328352),(1848,16979919011),(1849,98967322034241),(1850,125354526449688),(1851,3579091739246523310141),(1853,125356406538292),(1855,138001461330070),(1856,9334908288592877183133),(1857,247613700556247612757293187076),(1858,9335151509363718848605),(1860,123709689569413),(1861,292749920375586836),(1863,238718270792957957),(1866,702645111263600673),(1869,6198808653876867432469),(1871,4949452701291341488487751528628356),(1874,8486204919017993052181),(1875,1026913083816198276),(1876,126458870956128),(1878,125355601149982),(1879,126454038077464),(1880,126455112728600),(1881,125354794885148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2659175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c461288150199 0x3fc63a850b0152 0x1456d804b098a 0x33e44d6404b8182) (w 0x30bc4df812b01ce 0x36d466584490852 0x363c40e804b0202 0x3734080404b800a)) (q (w 0x12c2ca8a870a4e 0x142c0608d8f15b6 0x19cc46b404b800a 0x2a63798567179a) (w 0x2094054836d1045 0x4ec3d885c70e32 0x18f4280850b102a 0x3fc41a816d0096))) (q (q (w 0x20e400288310f46 0x15ec1ba88190182 0x20e441887910b2a 0x1428580c106ea) (w 0xae3c8802a81e3 0x3ab410d86110af6 0x241422685c70bc6 0x142c07f86f3102a)) (q (w 0x12c31e80050a02 0x24dc32c88c28313 0x3c460e81890573 0x2852078c0050182) (w 0xfb42ff418993a6 0x8b450e8719082a 0x1ac42588681090e 0x6442bd8790867f)))) (q (q (q (w 0x11342e385e30566 0x2a1c3798815120a 0x3041b882b901fe 0x18f400285010a16) (w 0x1dfa0c8c0f10096 0x1bcc4f48bcd0736 0xb6c69886688567 0xacc384867505ae)) (q (w 0x8943ef86bd0006 0x24cc6b987890f62 0x1bcc482802b11ca 0xe28580ff102a) (w 0x19a406980d5014d 0x23c0c0842281a7 0x186c0db81b10c92 0x34c6a786bd17fe))) (q (q (w 0xe5420282071002 0x260c6f386890ec6 0x22b4376892311ae 0x1ec410a87e70152) (w 0x22fc42088af0f16 0x157c001865910f6 0x178c756802b0af6 0x2054482844d0b8e)) (q (w 0xae407f8a870de6 0x14280850b0182 0x644078804b0c7a 0x30bc22488fc81ab) (w 0x18944df80fb019a 0x1e8c40a86bd0c36 0x260a066c6f30a16 0x2a446b80d30ec6))))) (q (q (q (q (w 0x3fc3c587b10fce 0x248c3d1850b102a 0xdb420f40a98de6 0x18f437980cd0152) (w 0x10bc4df40a981fe 0x33609a82cd1bbe 0x3f4069c36d1189 0x23a424080cd014e)) (q (w 0x171c2f1855f0152 0x1e443d1844d0af6 0x142c07f8a87102a 0x3c4025863d0a02) (w 0xd4a054c0d50322 0x148c0cb859d06da 0xa1c376815d0182 0x235c2ae89c6844b))) (q (q (w 0x2364168859b147a 0xdb471f874b0f96 0x4ac0978135019a 0x14a4217862b0856) (w 0x22ac28589bf014e 0x1dac43b8909127e 0x150c0608225050e 0x30430080a911da)) (q (w 0x3c40ae804b0a02 0xa053c0d50322 0x644053893711f6 0x12c31e80050182) (w 0x13cc271400381e2 0x35940cd86bc800b 0x12042ed81088097 0x1c3a053cd6b0fde)))) (q (q (q (w 0x10d43ae40a98b12 0x3365ee892d151a 0x35637a855d0e1d 0x2474097c0c11221) (w 0x25c34084b68323 0x237c00188e0812f 0x8961d789588337 0x301a063c093018d)) (q (w 0x44464942b38e6a 0xe162838ba086a7 0xe1e06080091225 0xece2da822b1bf1) (w 0x365a1c3c387123d 0x7d448543d18d06 0x26d41ca83c711ce 0x16d463485ef10e2))) (q (q (w 0xf441c383b31022 0x1cd41c385b50c82 0x12fc25e89768767 0x106e6cf82ce87a3) (w 0x107e1d181f50805 0x101a23bc1591991 0xd1420d44a58746 0xefc625441b8db2)) (q (w 0x230c00488b48963 0x130e2f58612896f 0x2ec208ac0810229 0x3082255c46b0956) (w 0x28145a544e38b5e 0x6142d185788a3f 0x145c2cf875e8a43 0x150e10488168a77)))))) (q (q (q (q (q (w 0x157643b876b1249 0xf022afc0911149 0x5ac52283230052 0x26fc0b28901026a) (w 0x17443038587198e 0x174449f8dd68783 0xf042c9c003125e 0xf06001892f127e)) (q (w 0x2914224850508d5 0x82440b89bf0852 0x164c001892f0782 0xc350892e8783) (w 0xc8c1fe88b28b27 0x161c670844d07c2 0x14a46b486890afa 0x11240268dc70c92))) (q (q (w 0x23645228945141a 0x230c15c861f007a 0x24fc31e86ed0b26 0x24bc2e8850b1212) (w 0xf0448b457d8006 0x23b22bec57d127a 0xf0441c857d06e6 0x15f621a8bb48783)) (q (w 0x1f8413a81131911 0x2dbc2df8c5100fe 0x195c49e82b90872 0xae421c84751186) (w 0x17cc65c41138a0a 0xcd462745938a36 0x21dc0588a3711da 0x365460d88590b26)))) (q (q (q (w 0x1414237857d0852 0x1a244968ab908b2 0x2c6066892f186a 0x1dc03f8a910fc1) (w 0xf0449284590162 0x24f441c81131232 0x1de15c88c30cae 0x2462058c4590825)) (q (w 0x2c449283c104b6 0x24f415c850500ee 0x92a03bc8c30cae 0x36541a287010a2e) (w 0x1bb45898aeb059e 0xe4c2df861f1156 0xf0448c80b18dca 0xae44618657127a))) (q (q (w 0x10d427c846a8227 0x20e45ac8e4c84b7 0x96c6ca851b19a6 0x24bc0588919007a) (w 0x249422c892d019a 0x24f403b88170226 0x1de46182b90cae 0x2cda058c5d106c1)) (q (w 0x2c32089c5af1842 0x110429b425b8416 0x13ec14582ce8573 0x17fc0a983f506d2) (w 0x7b619781ec8883 0x13ee21e808308e9 0x2e5a2bec5d71335 0x176430345bf8416))))) (q (q (q (q (w 0x21419b461383f2 0x2e9a19bc55108b6 0x116c5a5882909f2 0x1544660851d0506) (w 0x20a2312c87f0aa6 0xcc4f846299a32 0x149a331c6d7188a 0x2db2332c5890a16)) (q (w 0x19d44c24669949a 0x2e5a33dc7e50902 0x2d6c4f446818ba2 0x257c2bf84ad0def) (w 0x2c45a186070936 0x1bcc3b5820b0eae 0x1bcc08447018ba2 0x2d0c3d887ed0ba2))) (q (q (w 0x1bcc31e88c711aa 0x1a446c858d0afe 0x1c262e8860702ba 0x1bcc0bd81750e1d) (w 0xa0414d88ac82eb 0x10c1b8877702c2 0xb5416c879d0a96 0x2c441f487fd1052)) (q (w 0xe541c184ad1cc6 0x79c46288c711aa 0x210c4308a6b1286 0xb5c140829a8eff) (w 0x1e743bc877705b6 0x2fea140c3e90f36 0xa6c1278e7b0dca 0x196433a4777915a)))) (q (q (q (w 0x1aca3c3c7870f76 0x1e1c18e877704fe 0x4d40b08281055e 0x27a433787fd0a96) (w 0x16342c488cb0efe 0x250c0ba857b0afe 0x7fc10488030162 0x1c240f9863d0ba2)) (q (w 0x236446a88c70e02 0x1a84456815d00d2 0x5d42bf858d13f6 0x7fc68480b11286) (w 0x23542e887010e12 0x1a446c863d118e 0x8844c9416182ba 0x1d7c73d42818e76))) (q (q (w 0xa1c3678368863b 0x152c284812b063a 0x1ff440a83d90d12 0x2364376894312ee) (w 0x1c742f0815d00d2 0xc7600188cb0972 0x36444f489a715c5 0x235c3d884970ce2)) (q (w 0x171c4308371118a 0x2b5c39782d111a2 0xb3c20d8977158e 0x1b3c6fb86890d22) (w 0x1b5436386d9068a 0x1bb446388d510fe 0x232c143831d0de6 0x57403488d90006))))))) (q (q (q (q (q (q (w 0x10ec28485348837 0x4ac0a688290a92 0x1cbc1ec8369016a 0x23f432584490d12) (w 0xa1c00188cb0dda 0x97424f862e8d9f 0x1dc433880210e16 0x1df45af814d1052)) (q (w 0xf741f08369016a 0x1bb446388d507b2 0x232a12ec6f31246 0x320a384c003182a) (w 0x1dde462884315c6 0x1ddc53587091051 0x1cbc34489bb08ba 0x1b3c36b861b04ba))) (q (q (w 0x218420d82870526 0x23444918a270ed6 0x231400188cb063a 0x1a446c86f30c7a) (w 0x1adc53c461b82ba 0x1cbc1ec825d06d2 0x23f432584490d12 0x248c513861b0d86)) (q (w 0x1bcc376863d11a2 0x23641438293063a 0x218420d815d00d2 0x1b3a12ec8c50ed6) (w 0x218412e86e50c3e 0x232c37988c50ed6 0x57403488d90006 0x264a12ec3710836)))) (q (q (q (w 0x233c456873b16d2 0x186e0488a608837 0x23442e38923144d 0x1bcc10a81130c22) (w 0x2dfc51341138a02 0x27a438783dd07c2 0x2b8c3bb81fd0392 0x1dac43081131086)) (q (w 0x974456841b118a 0x1bcc31e88c711aa 0x232c0ae806911b2 0x44e467831d0006) (w 0x115430f89bb1cf5 0x1c7434886ed15d6 0x233c00188cb0226 0x11644dd411382c2))) (q (q (w 0x72601f88d882c3 0x2e7212ec3e31306 0xfc22c88d9132a 0x1a2412e886102ae) (w 0xdc4462828702c2 0x23420b0c113119a 0x9c45fd425d9572 0x147433c88290912)) (q (w 0x164c65c8d910d8a 0x9c630f82a3125a 0x2c2407b8d7302e9 0x17940e081c307ce) (w 0x171c138886107c6 0x232c46388d512ee 0x23644c188ad05da 0x234412e8647007e))))) (q (q (q (q (w 0x2c243da41758d12 0x44c0ba88cc8387 0x23344688c3502c2 0x58445686590226) (w 0x58606688ce8227 0x232c01f80b311b1 0x2b1443081131046 0x5d6001803f11b2)) (q (w 0x5d412ec3731189 0x44c4118161119a 0x5861498e7b119e 0x23342e8850b159d) (w 0x4545bc8829033a 0x50c1078e7b0c3e 0x2a43098ae310c2 0x208c37686f30b12))) (q (q (w 0x58446582930226 0x44c411825d0392 0x44c1b9882282c3 0x2a04059886082eb) (w 0x23643798175118a 0x58417688cd0f6e 0x1d0a0b0c1131046 0x44e0b088ad0226)) (q (w 0x2d24613857d1a4d 0x32420b0c1f915ee 0x5d608988d306ea 0x38740bd866f19f5) (w 0x2d2458d86890d16 0xfc46c86f31306 0x2b541878b8b05aa 0xf8c0ba882303e2)))) (q (q (q (w 0x44c46988c711aa 0xfc69388d88393 0x189212ec1c9119e 0x1bbc0a5825d0b8e) (w 0x175c3d987bc84bb 0x2bdc693816104b6 0x9744118b29184e 0x235401f88d90b12)) (q (w 0x72446781f9118e 0x233c0fc868082c3 0x23343db80030782 0x1c04467416182c2) (w 0x72646388d50006 0x309c5948b6d02f5 0x82c2c48af51a5e 0x13ec314425b8de6))) (q (q (w 0x233c2f78501190a 0x23540e488cd04b6 0x208c0b08861118e 0x22b43298d7502ea) (w 0xfc46c88d30cae 0x1b1c390403f8226 0x13542bd8a4282c3 0x195c6ba88ad0ebe)) (q (w 0x1edc46c811311a6 0x15ec4fb41c985da 0x1cbc1ec81c884b7 0xbb43db88d90de6) (w 0x18420e4c03f1196 0x208a12dcbf304b6 0x96c10d82150eee 0x21841fd89430b8e)))))) (q (q (q (q (q (w 0x23343db88d9158a 0x248c468425b85da 0x16142cb875f16e2 0x210c57189e50af6) (w 0x236437988c711aa 0x110212ec2ed0f6e 0x10cc06386c7012e 0x11fc414895119e2)) (q (w 0x8546108bf306ee 0x1cac12e85af14d6 0x1a2c280825b07b2 0x2b1443081c90d1a) (w 0x236446688d310fe 0xfc46582ed0f6e 0x45461d40c78226 0x29ac421820f022e))) (q (q (w 0x1c044118ac510c2 0x345c42188d5118e 0x1edc46c88cd0ba2 0x45e01f88cb05da) (w 0x1404678895117e5 0x31c35f8843042a 0x45c4678ac510c2 0xbb446687b711b2)) (q (w 0x30f20e4c03f1196 0xf741f082d716be 0x231c46a877714fe 0x9760cb86f307f6) (w 0x15ec06386bf1301 0x233c0e483a913ca 0xbb43db88d9022e 0x30aa063c03f1196)))) (q (q (q (w 0x208c10d80c712a2 0x15ec2c2859704ba 0x7241d489e513d2 0x45c4678ac510c2) (w 0x2364466811311a6 0xfc46582ed0f6e 0x46c61c8d74818f 0xfc465811315ce)) (q (w 0x2a944f2411b818e 0x138c4218ae31d16 0xbb43db88d90876 0x21840a9814d1052) (w 0x233408d88230ed6 0x4ac01f88cb05da 0x15ec309411b818e 0x2b9c42188611842))) (q (q (w 0x17444118d170286 0x31c08d88cf0e02 0xbb446687b711b2 0xfc46588c711aa) (w 0xea40b8860a818f 0x1404659411b8b1e 0x9468841719aea 0xda41ec825a8393)) (q (w 0x1524224817084b7 0x142428a88cd0256 0x44c01f88cb018e 0x976041837e82e3) (w 0x974414807b06fd 0x232c063851907f6 0x39ca12ec175007e 0xa1412d417582ea))))) (q (q (q (q (w 0x1b344148ce702ea 0x31c28b85190db6 0x5c601f88cb02e2 0x5c4006843b1c21) (w 0x31c28a811304ba 0x233a0b8c03f1196 0x151a0bac171022e 0x14242e981750256)) (q (w 0x232c0638515119a 0x5d60b888cf007e 0x23540a187011045 0x1edc46c88cd118e) (w 0xfc46580c70a2a 0x218408b8171119e 0xfe0b888cf02ea 0x1634302849d0e15))) (q (q (w 0x44e08983b8818f 0x1c8c099883f0391 0x2aa208bc5d303e6 0xfe01f88c50226) (w 0x2af2089c7371be5 0x152a0b8c3350a0a 0x17940e141758266 0x27ea0e0c5df0382)) (q (w 0x81408d41c38afe 0x96e1788ab68393 0x298a12ec6891725 0x2c1c24d860905aa) (w 0x242c51b8b1f1346 0x9c61f181f9080a 0x194c3578691123d 0xb562808dda8547)))) (q (q (q (w 0xbb62d085b11661 0x256a178c49f1455 0x162c48c431d8af6 0x7840d28bba8773) (w 0x272220dc0a30422 0x2409744418e6a 0x11fe1058406825f 0x11c226ac5a714e9)) (q (w 0xae22a3c4591532 0x205409d45498b56 0xf0448c457d8ba2 0x16242944613924a) (w 0x10262048a1c8c4b 0x2f02290c5eb0a41 0x16ac4c844a18942 0xde61bc803e8c53))) (q (q (w 0x11aa323cb4715c9 0x2e0c14f468188ae 0x1b3e1b5803e853f 0x8941d7858f14b9) (w 0x11c08b8b4e8e03 0x1c8c304849b0976 0x940b485d31816 0x17d465c402583e6)) (q (w 0x77c26f81da808f 0x1cfc2518bce822f 0x27946c289e904aa 0x3d41d78b630586) (w 0x2d8c19e8253007e 0xc423a4225844a 0x94e21d84f70a92 0xd225dc4590069)))))))) (q (q (q (q (q (q (q (w 0xf2c2e244df8a9a 0x4a1e5c5ed0d06 0x2a8454f86190b66 0x363a2a4c73b045a) (w 0x140425d854d97ca 0x36dc3378a348b8b 0xdc03b87d31812 0x1714009859f0e76)) (q (w 0x15241b8873b0af6 0x4a03bc5010976 0x1dc4b185e90a9a 0x140425d837306e2) (w 0xf2a03bc73b06d6 0xf2e241848d08a6 0x301430b84df07a9 0x4403b84111736))) (q (q (w 0xf2c25d8371001a 0x1cec37785010a92 0x285c6904077806e 0x1c440443cb807e) (w 0x286c5b1884a87ab 0x2a4a26fc3490796 0xcb461445498006 0xc242bd84de8b8b)) (q (w 0x140439d85c504ee 0x9de21b824f0692 0x382c42a80030d3d 0x2a14426427784ee) (w 0x60c5cd44df921a 0x102419f81b30bfe 0x25451883091b1e 0xdc413b822d0b66)))) (q (q (q (w 0x120c00885010e76 0x1dc3098437090e 0x20b213bc349006e 0x5ca078c82b01e2) (w 0x2022184c4370102 0x152445a88690caa 0x3dc67f433f8006 0x243445b884d1016)) (q (w 0x8cc21bc33f0813 0x3c413b86ce8a93 0x17fa13bc0770612 0xc2638885ab0502) (w 0x1cec241848704ee 0xc40b9427780ee 0x4c2cf87098a6e 0x11546af47118876))) (q (q (w 0x185c20886ae88ab 0x140439d8bd509b2 0x10ec3888455001a 0x25fa22ac501006a) (w 0x1c46110861717a6 0x1c7630b85690c31 0x1c740f3822d0a91 0x140439d864501e2)) (q (w 0x8cc21b80f08a93 0x10de0f38231045a 0x31f4391c0fd1435 0x135c01a4743921a) (w 0x152400984370c2e 0x140439d83710e22 0x2ad43448ad68a93 0xfc07e816a8e23))))) (q (q (q (q (w 0x243445b836b00e2 0x15220f7c86b03de 0x1de03b827708aa 0xc941968997143d) (w 0x15ec3878395082a 0xfc444485f10e32 0x9de39d865b0442 0x19bc196c429196d)) (q (w 0x1d0c0bd852f1436 0x2cc42f887190af6 0xfc13b800301fa 0x184c1b886f306d6) (w 0x140439d865b006e 0x223c001889284ef 0x22d4112884a88ab 0x9dc26f800311de))) (q (q (w 0xfc1b880370c26 0x3c2112c45506d6 0x212a112c22506e6 0x21a213bc84d0006) (w 0xf2c542890d1ca6 0x184c13b836b007e 0x19bc60444df806e 0x171c3d2454982f6)) (q (w 0xcd42a4857b0c2a 0x184c28081ef1016 0x137c1168371006e 0x7be39d837301e2) (w 0xcfc43483350e21 0x8941b881ef0006 0x7be1b980f10e76 0x89659880031111)))) (q (q (q (w 0x10842a4c42308d5 0x140424a8019003a 0x357c21c81888e23 0xdc30b84dd09ae) (w 0x28820c4c5010e76 0x21046a587f90266 0x1a446c744dd83ce 0x115c0454719942a)) (q (w 0x1c6421c88dd08d6 0x574280873b006e 0x62438883710466 0x1c520c4c1ef0e22) (w 0x8c47588c1d0dda 0x115e65987188463 0xdc118861709ae 0x20c2118c5010e76))) (q (q (w 0x30dc41984390ca6 0xcc44b28ab51412 0x1cec38881890462 0x2ab20c4c1ef0a02) (w 0x3a7a118c28f17d6 0x22c361801506d6 0x1c4637684730c9a 0x30740b280f509b9)) (q (w 0x5cc29980e50256 0x22c01f834714ce 0x117432188a90922 0x180434382bf0e22) (w 0x1c740f385171146 0x1bb44b185750ae6 0xdc401b8a150462 0x19142cf8af10a76)))))) (q (q (q (q (q (w 0x3022118c5010e76 0x140438e82310822 0xaf434342318e76 0x28541188697194a) (w 0x1234280873b006e 0x6260f781890a76 0x8c629d837110a9 0x28241518c17186d)) (q (w 0x140439d8331156a 0x115c32b8bbc8547 0x140439d82a3116e 0x6241188b31006e) (w 0x15220c4c07703de 0x7be0ac81510ff6 0x6400e842108d5 0x124c0f78bc91696))) (q (q (w 0x195c4f642318dde 0x14041b8823110f6 0x2f245a542a38a82 0x104637781511522) (w 0x5644b585570031 0xa8c0c444578dde 0x196443d418980ee 0xdc41238e0b1136)) (q (w 0x9d47058d8e8547 0xdac26ec73b0b8a 0x14c664453386e2 0x2df454886db0842) (w 0x14cc22c897517ba 0x140439d85c51baa 0x54424240538546 0x14e151805302b2)))) (q (q (q (w 0xa8e48f80031225 0x10de21b8a3109bd 0x18a407885ff06e2 0x1cec09e814d01b2) (w 0xa8a26fc4870906 0x17c0288ad3169a 0x17e28084df090a 0x121c241873b0611)) (q (w 0x22dc32a880a89bf 0x240a19fc33f10d6 0xdc419f4533866a 0x15c02880f10a66) (w 0x4ac280814702a6 0xcfc19a854c828f 0x3c41b8863d0e76 0x51c242813d029a))) (q (q (w 0x115426f812b00be 0x17fc21b405f89be 0xdc424384830e76 0x3c42ff818e827b) (w 0x4f62438483027a 0x1f344bb83351b31 0x62c0ef81db0b8e 0xa3414782cf090a)) (q (w 0x140439d85c51c7e 0xfc401b86130906 0x17c22a813d0442 0xc241b8836b09ba) (w 0x624241848700a6 0xd42029c73b00ee 0x17e1d689e905b6 0x21c203bca2912a9))))) (q (q (q (q (w 0x217c7568657007a 0x15ac1f4413d807e 0x16242c7884a828f 0x288c63c886a8313) (w 0x31840c5c91b105a 0xfc4004837306c6 0x15ec1f58b9b1852 0x1bf436986c90e3e)) (q (w 0x1cdc6ea867f0e36 0x17ec2778b80831f 0xcfe5a585588613 0x26c44348a2318f1) (w 0xcfc144818b0182 0xc241f8837306c6 0x1b2436986fd031e 0x2e6c61483f10e36))) (q (q (w 0x19fc38f857b07d6 0x21a20c5c7371baa 0x21ba0c7c82b12b6 0x286c4ad885f04aa) (w 0x63c184cc1d01fa 0xfc40298e6d06e6 0x1b3c2bd83ef19de 0x1c7c029818b0dc2)) (q (w 0xdc439b8dd50cfe 0x63e1b88e708317 0xfbc0c78acd0315 0x33e24d80ce8317) (w 0x321a1b5c9b11235 0x3a0408943eb8dde 0x28fc26543ef8426 0x1a7459f8854886f)))) (q (q (q (w 0x17ea22ac34900d2 0xd942ac85750396 0x105442a84590c9a 0x1d9c3628aeb08aa) (w 0x1cdc1b883bd0e3e 0xd2403486ed147e 0xc2473641cb86e6 0x28fc2e083ef0d3e)) (q (w 0x15bc2bd837306e2 0x3840c943098cfa 0x15bc5a885bb07d6 0x20240c6884a8327) (w 0x25ec29443bd9056 0x1941de8db7082b 0x170427c889108de 0x171c2fd8b7707de))) (q (q (w 0x193434483650ab2 0x1b0c3628aeb167e 0x11640c983090e36 0xdcc37687370692) (w 0x72c42a856f0af6 0x1a41b88a3f048a 0x20b20c9c34906e6 0x15bc0f281570812)) (q (w 0x79c2e08e0d046e 0xbcc009827a8397 0x2b40e581a90b52 0x1b0c370850516f2) (w 0x171438f871b0d62 0x44c1678a090cfe 0xdcc03481931736 0x1cdc1b88a3f0692))))))) (q (q (q (q (q (q (w 0x369432c889c815b 0x1bf413c8aeb0b8a 0x10dc37680ad0da2 0x62c1b886cf00a6) (w 0x2aa056ca3f0e6e 0xda40e680570a0a 0x282436c830d0d5e 0x1bb45898693051a)) (q (w 0xb1c19281131b1e 0x1cdc1b88a3f015a 0x1a442a40ab8316 0xa344dc837308b2) (w 0x2472056c3490d26 0x2b46c74113825e 0x2b636780ab159a 0xef417483d50511))) (q (q (w 0x632097c0090182 0x22dc405884d00e2 0xd42097c12f105a 0x93c75883490796) (w 0x10f40098d770b4a 0x4bc23b8151084e 0x1b64282836906e6 0x122459286b10d96)) (q (w 0x27e45f28ca90712 0xd2405686df0cee 0xe540c587370d9e 0x2b3419283c7078a) (w 0x2ae0c783710156 0x2b63bc879b07d1 0xcaa097c39716d5 0x25520c5c3111b5e)))) (q (q (q (w 0x1ad45e6418f81fa 0x5560aa84e08327 0x1e0a0d4c04313b1 0x64c1a641cb874e) (w 0x73601a81ee8327 0x2e6204ec09d007d 0x168c00942378406 0x389430c42458b66)) (q (w 0x16f444442798e3a 0x117c4dc427b8b52 0x47c4e142898d22 0x1346e3428d9096) (w 0x7be0f78974809b 0xb1e06089550781 0x12d206ac0d50235 0x2d5415c411b8b92))) (q (q (w 0x75423942b98026 0x2c5a179c4711372 0x145c5f64309828a 0xcae5588abe861b) (w 0x108a1dec61f0c39 0xd21e2c2451c0e 0x339c2c043c79d12 0x11c21e5c4f709da)) (q (w 0x32621eac45d1562 0x36c446143ef8026 0x14402e82f2886f 0xbce21b88ae80bb) (w 0x115646f80c111c1 0x181222fc01907dd 0x36c21044838baa 0x12d629a8c150af2))))) (q (q (q (q (w 0x132e1d68de30e19 0x137643785ef1239 0x308226fc5af06a5 0x126c54a44e18b76) (w 0x14ce0f68bc689ef 0x118a1c6c38d0e05 0x60408b45499a8e 0x45403c8da50faa)) (q (w 0x153608c817713c2 0x9641f81330049 0x15422b5c3fb12dd 0x230a2b9c87b039a) (w 0x17645cb85758156 0x162c43c89688af3 0x16064208e9b1836 0x15ce22984ef0ae5))) (q (q (w 0x160641088bf0b01 0x32d42e0cb231b1d 0x17266eb82c68b8b 0x194c3cd87df028d) (w 0x15fc4fd878b0f12 0x2c468486070936 0x381403e41479286 0x8244008335014a)) (q (w 0x51c42f884103ce 0x250c1ec802510ea 0x22dc53285c9096e 0x22fc45888210ae6) (w 0x12e402988b907f6 0x112401a457389de 0x17ee0958bd90a96 0x152c08d863f13f5)))) (q (q (q (w 0x15ce1b985728237 0x1bcc48280ff0055 0x142c461802b8b12 0xe2446145ff8182) (w 0x22d4303857b0b12 0x27546c786bf196a 0x7dc03c87d5033a 0x104c400803508e6)) (q (w 0x171c27780531172 0x15cc2fa885f09ae 0x14540e68c5683ef 0x7cc2bc86ef116a) (w 0x17d442f81f71042 0x13bc02988b910f6 0x1f20e6c57309ae 0x200408b83350302))) (q (q (w 0x21040f382090256 0x21d40a3811b07b2 0x342405880c71286 0x22c42e484b70de6) (w 0x13bc25c83fb117e 0x15cc2fc81b90b8e 0x14c45c81cd116e 0x200411b88408237)) (q (w 0x17ec1ec80850a9a 0x22d425b894308e6 0x46c41085ff0432 0x135c0e688b70bf2) (w 0x14c45c85730b8e 0x46e27784b9091a 0xc220a3c9430ae9 0x53c3ea41b988a6)))))) (q (q (q (q (q (w 0x7365d289870aa2 0x363c0f7c4bb03dd 0x21ec2b5823509ca 0x133428a80531172) (w 0x15aa0fbc8b50af6 0x7dc02988b912b6 0x941b9882083ef 0x22fc0fb88b7096e)) (q (w 0x7de02988b90bb2 0x6ec1e884431335 0x181406382df07ce 0x5ec4a1870f0c0e) (w 0x176458385890de6 0x22c40fb85750377 0x7de02988b9117e 0x8661218a071b49))) (q (q (w 0x110c312819901a1 0x1e044cd876d0a1a 0x31c30386fb05be 0x230c2c4817b0152) (w 0x22c40a387270156 0x14c45c81f7117e 0x230a068c68d0d16 0x1b3c0a3c0ab13ba)) (q (w 0x36920ccc0531172 0xe740c2899b092e 0x22fc45886cf14ae 0x16240bd80a905be) (w 0x66442082191186 0x3442e385cb0e4a 0x217c08d868b0d1a 0x34602988b903ee)))) (q (q (q (w 0x14ba11bc12b12e9 0x3f439182438c5a 0x5ec3678cd31042 0x46c10c88c30b12) (w 0x14c45c81f710be 0x192436b8c351176 0x22f437584590d12 0x66442040d181a2)) (q (w 0xfec1bd40d181a2 0x51e02988b9028e 0x7fc20a85d50b01 0x162c0a388211d36) (w 0x34402988b91082 0x1e4c39183b0828f 0xbc45b6878d0c5a 0x3f4297419985be))) (q (q (w 0x2f840ef41998332 0x20840a28115130e 0xe0c1ec86cf0332 0x260c2e385d50b96) (w 0x1bcc0bd89770152 0x84c10c88c30b12 0x22c40688147032e 0x217c08d83fb117e)) (q (w 0x34602988b903ee 0x142c46187fd0055 0x34445b82e9148a 0xae02988b90a46) (w 0x2c406386fb1335 0x22fc45888b714ca 0x1bcc385870f05be 0x12b42e385c081a3))))) (q (q (q (q (w 0x22fc4588b6d0c46 0xac45a82df03ee 0xec6338a76828f 0x169c5008c010d96) (w 0x133468186310c6a 0x22ec4c386e50872 0x31c3388da50b8e 0x46c0688147092e)) (q (w 0xac45a81f710be 0x22e4385866f0e1e 0x2102068c6f300a6 0x824101882114a6) (w 0x10cc3bc87bf09d6 0x181c30286fb05f6 0x172c4d18da512ee 0x22d408d88bf0ab6))) (q (q (w 0x1c2c38782df0056 0x51e37980531172 0x51c06883d10905 0x1f2068c0531172) (w 0x20841048801066a 0x22e427c843305c6 0x22d40fb885f00a6 0x5c4400407d8056)) (q (w 0x48441087d50412 0x1f46d284d50232 0x46c02988b9052e 0x217c109802b116a) (w 0x1034354414783ee 0xedc38683250cde 0x25dc3448147072a 0x1bcc43d85d51686)))) (q (q (q (w 0x3442c788410af6 0x1f520a3c0531172 0x1b1c03c818501ca 0x330c0bb8da50d8a) (w 0xb8c08c8bd90866 0x3920bbc87b1a52 0x39608883530d8e 0x135452383c30131)) (q (w 0x22da0ccc4870426 0x59403682cd168a 0x8240cc80e702d6 0x3943ea81711002) (w 0x51c2408517030a 0x22fc2c688b10afe 0x210410981771042 0x15ec02988b90b1e))) (q (q (w 0x217c01588b501a2 0x27ba036c11b03ee 0x194236805b08b6 0x1f5407383ed02d6) (w 0x1e7c4f0809700fa 0x1b46d284f90866 0x84c0bb882110f6 0x14c45c858f1082)) (q (w 0xac45a80d10af6 0x2ff408d81f710be 0x210461081f710be 0x22e4068857b0b1e) (w 0x16e01588b500a6 0x1bf42f989870969 0x1454637899f1b4a 0x12dc68086e1116e))))))))) (q (q (q (q (q (q (q (q (w 0x1b645a887b1186 0x7dc42f802b00b6 0x2a341e3405b8236 0x1adc3138a3c80fb) (w 0x22d2068c0fd0d72 0x9c2072c5d50b02 0x1bdc46b411b8bb2 0x962e98024828f)) (q (w 0x11f44d7845d1b1d 0x14dc500811d00f2 0x48c01f411d8866 0x1c1417983a30247) (w 0x2a6c6d24199915e 0x13f422041df953e 0x80e2928ce283ef 0x2c5a10cc3a314bd))) (q (q (w 0x21ec5a98da51696 0xa5e2fa8da484e3 0xbdc44c8e430699 0x181a166c403080e) (w 0x2448a42df8afe 0x3d444c42e3927e 0xb4c6d6430983fa 0xe7c5ad8407179a)) (q (w 0xdee1e4803e864b 0xfa136c26d007d 0xd7401f426184c2 0x49e1a4812686bb) (w 0xfa094c3490251 0x47c01f4383929a 0x43e087803e823f 0xfa1acc359007d)))) (q (q (q (w 0x1ba401f43898dc6 0xf0e373803e8763 0xfa1abc357007d 0xdb401f426784ce) (w 0xdbe1b7803e86db 0xfa1a0c341007d 0x9bc01f426984d2 0x9ce139803e84df)) (q (w 0x9d21bfc34906fd 0xd2413e42758692 0xf261e6803e84fb 0xfa1ddc3bb007d) (w 0x280c01f43cd9566 0xd0e1a1803e87db 0xfa206cb21007d 0x2efc01f441392ae))) (q (q (w 0x110657f803e882b 0x3112221cbff007d 0x21f401f447d8692 0x121e335803e8907) (w 0xfa256c3491b6d 0xd2424444b58e2e 0x13561a48d8c8913 0x1a2275cd71007d)) (q (w 0xd2463340698692 0x14c6298803e8a4b 0xfa1f9c34907e5 0x2b8401f454d95a2) (w 0x15ce5ab803e8ad7 0x10fa2bac34916b1 0xd244e5443f8692 0xf601e803e8af3))))) (q (q (q (q (w 0xfa2e0c3490cc5 0xd2459c428d851a 0x7360e6803e8693 0x220201fc2e5007d) (w 0x28f2172c42f139a 0x9c217c52b0d76 0x7ec20440298052 0x13241c841fb9016)) (q (w 0x1726379872f1286 0x17e60828e1906a1 0x17ee0a9814d0fd5 0x3a3a2ffc0f71ca1) (w 0x304435460581f2 0xe6c0e5461d90d2 0x3a607489008397 0x2dc3a2813502c5))) (q (q (w 0x158c0bf408d811a 0x1db4046819f0342 0xd343c0877d067a 0x7f41d48a7f0ef6) (w 0x444242408d81ea 0x267441e40b79842 0x23944418253090a 0x18a45a286ef099a)) (q (w 0x10ec38441638a2a 0x6862598aba833f 0x221c0d08b8b0201 0x18a40b189b7021a) (w 0x2a44208845918de 0x14c266801b0a62 0x94c2168484821b 0x14545a2810d099a)))) (q (q (q (w 0x58c2198bdc82c7 0x1f5c32987f082c7 0x14545a284cd033e 0x2a343ae410d821a) (w 0x1bbc2478163021a 0x194c3eb410d8a2a 0x67e3798d3a82c7 0x68639d83311811)) (q (w 0x123a129c01b0821 0x16ac3ae85150dde 0x4a086c10d0b3e 0xcc7058e1b1792) (w 0x2d2a208c8f1087a 0x1c3a247c5a10b62 0x29ca298c6f3075e 0x1f4a2b1c5010e76))) (q (q (w 0x126c3da46278526 0x190e07c815f0e8a 0x238a1e0c0c10781 0x12ec2728501046a) (w 0x54458588250fb6 0x272322c14b02b2 0x167c5814655807a 0x21c65346638b56)) (q (w 0x1a3c0f48333108a 0x2df2335c86303ce 0x237c07e816b00ca 0x2c0c33584fd021a) (w 0x34c2f785ed0bd2 0x19ae06688e481a7 0x34e06988af0cb2 0x34c22c86450aa1)))))) (q (q (q (q (q (w 0x19c625186748c8b 0x18d2348cb431335 0x1f0423a469784d2 0x8641d182028d3b) (w 0x7ac43542038b12 0x197412a86708d3f 0x30e2157c2af1a5a 0x173c06a46718232)) (q (w 0x22e417988410c0e 0xa0c46440d5916e 0x170a2e7cc9b005e 0x163c52f46a9894e) (w 0x133c22f46b1875e 0x1b9431884710952 0xa0c28b86d70872 0x12a62e78c9b005e))) (q (q (w 0x11d423580790845 0x79c2a489a0899f 0xdd42a4cea90c16 0x11c42b4856f08b6) (w 0x19c403c801918f6 0x1d7c25384e50af6 0x133c27785050a02 0xbc64d86e515e6)) (q (w 0x13522e7c4390952 0x109c23885c30112 0x14042e784230922 0x1d7c57984cf094e) (w 0x326c25483cd0ce2 0xf3621c86e5005e 0x170c23c867705dd 0x2494380882c85df)))) (q (q (q (w 0x82430544a9909a 0x20e2267c8190ff2 0x20ba26ac817031a 0x636427880d031a) (w 0xf3438081410c15 0x133c03283cd09aa 0x13bc17785a5031a 0x139425385010a0a)) (q (w 0x10e4238846b00ca 0x92a0a0c57b079a 0x15b461c85390dda 0x31441c985c30a2e) (w 0x15040048c4708c6 0x63630081410dca 0x12a42b48d19024d 0x30e433b85c30076))) (q (q (w 0x1b3470d86311592 0xf3421c86e50d96 0xd5413a424b8c02 0x14945a985c306e2) (w 0x20ec33786350076 0x18042bd895b02f6 0x340c073835f108a 0x230442c83cd1032)) (q (w 0x5aa254c439196a 0x1ac2267c60b13ce 0x250417744d581ce 0x14e665a843918de) (w 0x20e4267c1ff099d 0x39c25484d50a72 0xf3421c8d0308b2 0x20b2254c6010af6))))) (q (q (q (q (w 0x12a4561884d099e 0xf3421c818d0496 0xdaa0c6c1410af6 0x93c5b1424b8b5a) (w 0x311c2318c510953 0xf34497884f105e 0x133e0c6824b0282 0x18340ee868f02d5)) (q (w 0x1364357873b09ab 0x21c15284d709b6 0x149413a80db003a 0xcc17580e7024e) (w 0x1b3470d86311872 0xf3421c86e50d96 0x1942d5853b0a02 0x1cec16a42a591ba))) (q (q (w 0x30e4018808a85ab 0xb5430b85c10466 0x14041e6843917aa 0x108a119c73b11ba) (w 0x31445758033003a 0x9d2019c02f0c3e 0x5aa16acc81054e 0x21c26a861703ce)) (q (w 0x1aba175c0650a02 0x322061c6170186 0x22c06186a30c1a 0xb5431a825b05d6) (w 0x322406d80d901ce 0x2f541e6802f0846 0x8cc21c8501186e 0xa94019846309b6)))) (q (q (q (w 0x133c46e853b0b56 0x170461c40338282 0xc621c80830062 0x206407383af14bd) (w 0x108c0198c891072 0x92c26788dd0062 0x5042bd83cd005e 0x12a47054033831a)) (q (w 0x108c68c85690b86 0x14e4497802f0062 0x5041e6882f109e 0x30e0c68033021a) (w 0x1a9475483650551 0xec70d863514ee 0x1aa42b48d190922 0x116429c80c308ea))) (q (q (w 0x6340198d03021a 0xce0a08439005e 0x1ec56488dd0b85 0x30e447583490dae) (w 0xcc0068579087e 0xce1e684390dca 0x1b5c28c8d8b024d 0x1b9401985350a6e)) (q (w 0x62019c3cd0872 0x1094564807b18e2 0xd4c36b851708fa 0x1b9401785351492) (w 0x111201dc0330872 0x117c23e842509de 0x30e21c802f0a32 0x32600c84ef0d01))))))) (q (q (q (q (q (q (w 0x27c428282a70115 0x108c213847108d6 0xbc0618c390222 0x16e42d380c9079a) (w 0x22e21c80330076 0x169c04580310d39 0xc621c80330076 0x117c06484eb0915)) (q (w 0x278461c830d0dae 0x15cc372802f0246 0xbba019c4390062 0x1094235854d0a02) (w 0xbc21184850916 0xcc21c80310ae6 0x32427c87128077 0x13ac36b84128117))) (q (q (w 0x10e4045803a8187 0x152201dc0310186 0x14ec246803309ca 0x1c4c282856f0af6) (w 0x12443658c630c3e 0x15a42b9802f0186 0x145c21c80310a9a 0x1a9401f408b8076)) (q (w 0x154030808b0d2e 0xbc06184910e26 0xec28b8c390ae6 0x203201fc4390062) (w 0x79c0ee8d1f1342 0xcc1e68eb102d6 0x14142b780e70a76 0x1c4c2a685690c3e)))) (q (q (q (w 0x1ec03285171872 0xfc238804f00a2 0xbc061803b0922 0xce21c80310ae6) (w 0x30e4019835913e1 0xce018803b0a2e 0x117a01dc5431071 0x2a2a01fc5190a2e)) (q (w 0x354461404f8d12 0x22bc42082051162 0x230c2c780519172 0x200202ac601032e) (w 0x21ec168877b14b6 0x22e1e084b680c3 0x854061c50117e5 0x25dc2e3876b10be))) (q (q (w 0x342445c8003116a 0x2d6c5bf40c98116 0x10dc0fe870f13d2 0x1c1445888bf1082) (w 0x3241ee83e10de6 0x32604589770bc2 0x22d406ac0331b1d 0x18fc2a2850b01b7)) (q (w 0x32631e80c90e56 0x174445c800301b5 0x22c31e80c91286 0x36e0a384028193) (w 0x217c2f882151861 0x22c45786f31502 0x16c2d7810d116e 0x165c2c287b08283))))) (q (q (q (q (w 0x22fc0f3870f01b6 0x51e04586f31162 0x51c30885f117c5 0x13cc02d88af05e6) (w 0x43445b80090116 0x51e0a088410972 0x2402d82f313c9 0x50408688b70116)) (q (w 0x48a0a0c1470af6 0x1f5407381990352 0xcc27186291176 0x32842e3836114d6) (w 0x22c445f8da509fa 0x1bcc540885f0282 0x22bc08688b70116 0x17ac061414780b6))) (q (q (w 0x2a0442f8215028e 0x22c379805b115e 0x22a0a3c10d116e 0x63608688b7158a) (w 0x1d5c5ca817f0045 0x36c203876d062e 0x87c410880101d2 0x22fc2ad83770436)) (q (w 0x217c420808b1162 0x22dc00482f3031a 0x16c4578147021a 0x14241a6854c8047) (w 0x16143d888150d76 0x39c379870f01b6 0x369424b86290866 0x22c45888bf0046)))) (q (q (q (w 0xbcc42081410e9e 0x51c08688b70012 0x8e280805b115e 0xddc410811d1b49) (w 0x5043a781e703fa 0x51c0c6885f1082 0x8c280805b115e 0x29c3d083e88047)) (q (w 0x1c06481c2814f 0x22fc3fe805b115e 0x31c0588d091162 0x1bcc01188b90ba2) (w 0xc8c4fd40db8116 0x22c445f820b0192 0x174406380b11a12 0x22ba074c08b0de6))) (q (q (w 0x1444074811d80b6 0x8c45c80db13ea 0x36c4d5882081b7 0x248c64788ba81d3) (w 0x15ec06388bf16e2 0x1bcc1d189e50afe 0x8c45c80b101d2 0x5da0a0c8b10116)) (q (w 0x27942bd81410972 0x83c532811d0746 0x8c45c808b0a82 0x2084420811901d2) (w 0x139c18d40db81b6 0xf6c17b87851336 0x100c24d82df1692 0x7e45fc8325094a)))))) (q (q (q (q (q (w 0x217c08e85d30746 0x22c45888bf01b6 0x277407480231172 0x8c45c808b01d2) (w 0x3565a880d48117 0x15fc16b87570d21 0x82c6f584070b1a 0x1bcc1d189e5179a)) (q (w 0x3a62e582de81b7 0x8c45c80db0239 0xa5a08cc8bf1162 0x176458341418be6) (w 0x20840a580d4828f 0x35608c808b116e 0x16e4220411986de 0x7320bbc08b116e))) (q (q (w 0x21ec0bb81411696 0x5de06a808b116e 0x22dc0bb85a70881 0x217a06ac0d50116) (w 0x22fc06a81778236 0x22bc01188b91162 0x12f468b40d580b6 0x1c3c37a860b0392)) (q (w 0x35442082f30b1e 0x208402d88af0416 0x8c45c88b10232 0x5042e240d58e0a) (w 0x230c68085151602 0x5dc04588b701aa 0x8c45c88b1117e 0x46a08cc05b115e)))) (q (q (q (w 0x8c45c88b1117e 0x1f52011c05b115e 0x1b44c384531522 0x3054011885f0282) (w 0x230c3708b010232 0x22c45b851501aa 0xe5c44640238a46 0x184468c83ca80db)) (q (w 0x2f2410d85ef12f2 0xf8c377814b10be 0x21ec00188b71286 0x1cc2045c023116a) (w 0x22e405485891cee 0x8c45a86f30116 0x336c57a84f68117 0x3561ca839f07fa))) (q (q (w 0x3ce18784e501e5 0x1ad41a582d31295 0x182420380f30e5a 0x502079cb3d117e) (w 0xf3c1df8a5b09fe 0xf0445b88c310f6 0xa4208cc023116a 0x2f844c64141949e)) (q (w 0x39fc0a080a30516 0x46439082230da6 0x17e4079820d1002 0xf84377836f01aa) (w 0x217c0a288c307b2 0x26c4d48841167a 0x46c31e83c1116e 0x22fc4588023116a))))) (q (q (q (q (w 0x83408c880081ab 0x1bc439083950806 0x21044d480d50e62 0x46c42f81450136) (w 0x230c41088b1117e 0x8c45a83c1116e 0x79c485885e81ab 0xe5436981df12f2)) (q (w 0x32fc5ed8641081e 0x19dc06a88b90e6a 0xf0446188b70dbe 0x8c45a88210116) (w 0x32445b408b8c46 0xf5c28485548193 0x19ec1798497128e 0x22fc70e878313ca))) (q (q (w 0x8c45a83fb1162 0x2f4206ac8c30de6 0x17bc06a8a4d00c2 0xf841ec88c30de6) (w 0x8c45a86ef07ba 0x1861f1885f02ae 0x1a2c03085bf1171 0x22d4461894312ee)) (q (w 0x22c06486230046 0xb446168b7480c3 0x1b7c43d8689152a 0x126c57a8b3d0cee) (w 0x1824272809b1082 0x217c0ab84610416 0x22c401188b50236 0x32437783d9117e)))) (q (q (q (w 0x184045815d07f6 0xe544a783c881ab 0x3ce3968cdb0d6a 0x2a5406a8c8d1269) (w 0x2bd424d884101e6 0x1b7c458820b0136 0x22c0308b3d0cee 0x258a06ac023116a)) (q (w 0xe545c5885f0bde 0x35445c8735197e 0x47404580c900c2 0x22e0a2827080c3) (w 0xe541e480fd0599 0x110c139840c8193 0x35622b8d190faa 0x476047811f036d))) (q (q (w 0x22d208fc7350c29 0x18920a0c0230b7e 0x5041018665020e 0x142c00188b900aa) (w 0x22d445b82e90782 0xd202ac8af0046 0x75419541078f82 0x2a4408387d507aa)) (q (w 0x116461a86eb0c3e 0x22f402d8055020f 0x164c0bb414180c2 0x116406688b90282) (w 0x22f402d88af00aa 0x15645888bf00c2 0x22e422c859317cd 0x18602a8107019a)))))))) (q (q (q (q (q (w 0x41e07e8d530e45 0x18cc214824f085d 0x199a0a0c0fd0c62 0x5de0818c3f0d76) (w 0x5fe2ef85e50901 0xcda0c6c73512c5 0x20844008841028a 0x21ec105820d040a)) (q (w 0xc5c18588008333 0x22ba0d4c87b05a2 0x3520e1c8c3071e 0xe8c24083c3092e) (w 0x22fc1ca81cb05e6 0x242c46188af1162 0x18440f381c30d1a 0x179445c818d0a02))) (q (q (w 0x1542e385d90bbe 0x16c4578061117a 0x21041798a8280c3 0x230c52886f3042a) (w 0x8c45a818d0a02 0x309c334817a81ab 0x1cba0e1c6f30b12 0xcfa027c405009e)) (q (w 0x1b4436986fd1592 0x84408c41c98dbe 0x13a404588010b02 0xe5420382b5092e) (w 0x1bbc0ab81c90e42 0x19dc36f887b07ba 0x17540cc81c31186 0x217c06a88b90b96)))) (q (q (q (w 0x22bc02a85c700c2 0x8c45a862300b6 0x13a08cc8bf1162 0x139408c8403024a) (w 0x70c46186770dbe 0x22e42e585d50332 0x171c030885f01aa 0x188c02d88af00aa)) (q (w 0x22fc4588023116a 0x1b440ec81c8809f 0x46633b86df0d92 0x208424486d717d1) (w 0x1c8406483cf0792 0x161c2c588410232 0x1b7c33b804f0c16 0x17540cc81c31186))) (q (q (w 0x217c06a88b90b96 0x22fc02d88af00c2 0x8c45a88b110f6 0x13e02a85c70c46) (w 0x2fc2030c02301c9 0x13c45b80550006 0x1562027c023116a 0x156377851d02a2)) (q (w 0x106206ac6b519e5 0x149c294849901f6 0x1bbc0ab855281cb 0x171c2ea80e50a12) (w 0x182c57a8607116e 0x22fc08d885f000e 0x13c2bd86231162 0x1e01188b50416))))) (q (q (q (q (w 0x230c4f283a306dd 0x15ec37782710b7a 0x2ba2072c143009e 0x27941d3817b0bfa) (w 0xf040588241167a 0x217c07288b714ca 0x22d445888bf0236 0x13c2bd86230046)) (q (w 0xdba072c0071042 0x208407288411a8a 0x1e01188b5000e 0x22ba072ca2d06b9) (w 0x22d4003802b8056 0xc45a40078046 0x1c45c81198046 0x9142d98230824b))) (q (q (w 0x14044f2849305e6 0x13c2bd887b00b6 0x49445b80071172 0x1a1454f41518e0a) (w 0x49445b83fb0e72 0x22e42d885a11b4a 0x22ba0ccc04f000e 0x17fc0cc816503fa)) (q (w 0x3a6c6d285570256 0x16d42d885a11082 0x8c45a81511186 0x22e409288b7009e) (w 0x36920a8c821000e 0x22e402785b30b46 0x2c3c0274199800e 0x32720e1c2f31186)))) (q (q (q (w 0x155c09f87d5087a 0x123c6d281c989da 0x13c43d85b10b42 0x1c45c81511382) (w 0x70a0e6c125116e 0x7220e1c1cd00b6 0x16cc2d181991696 0x22dc0a889c10386)) (q (w 0x13c00388b9024a 0x13b4255400790f6 0x16cc2d18da51696 0x13e003802310f6) (w 0x6546d285e91855 0x30cc0a2813f0faa 0x13e5fb8227009e 0x1f540ce80071b1d))) (q (w 0x13e113804f022a 0x3422d80791759 0x13e0038023009e 0x22c4ba8283135d) (w 0x22bc08d885f028a 0x1bac22c819d00b6 0x22e4458887b117e 0x13e0038d8f009e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15100207189),(2,8781663611061588770958),(3,15369306152),(4,16980287575),(5,25994340227052891329839108),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,14295564328),(18,4612163453320041848857),(20,3136185197056112009221),(21,92364681510952),(23,15369674915),(24,15369674805),(25,1876181),(26,13960265861),(27,16980385985),(29,9297843639466133823521),(30,15504023604),(31,117112150016204),(32,563006584579088469),(35,968389382498730143),(36,151043193563002863555249766407),(37,2474706541639984282934696663859250),(38,3136266277243238670357),(39,968366289398734888),(40,623989487541801324828531851304),(41,1843393),(42,122060220711059),(44,876630),(45,12953387048),(46,1040451373978804359),(47,68723033874452),(48,50780640492565898767695904),(52,1139537709519003701),(54,35738087759892),(55,238713322386694149),(58,60479448145951),(59,563003285574426649),(62,1040455223410737285),(70,1393940869088431678399028477996857713590738961),(75,8117504253867792375965),(77,436900846606229533),(78,8412152194057900466201),(83,144296672996186943321700034458082062221342),(84,563017030140862524),(85,2072769),(86,32038895686787773401235486),(87,122608365469839),(88,68725987008559),(89,8523355116195885850689),(90,1040435979473903751),(91,66498779315106999467942022),(93,30226355516597670351446041),(96,16979255381),(97,1013431976244543645),(98,53199193144132843315757192),(99,563017030140936269),(100,2821301547171765632434507378565033824333594649),(102,127008962781399),(103,168797668231356120405593561662920270807068),(104,454917993894682649),(105,69823768121998931426541593),(106,563017579560869933),(109,37782843009586240235675673),(110,609140252142318315476731732115),(114,604171565252566992884712636468),(116,68725987041312),(119,125357210992681),(120,1013427578130858008),(121,5132053815797784514613979803983897),(127,68725584355413),(128,126459139260440),(131,4612176957519572533273),(132,1648384540672770126),(134,15101255893),(135,86321663205428),(137,139103523487844),(139,7637807818416556556438),(140,123706333126696),(141,477434891244937247),(142,66497856775238581174181940),(143,9335065933273747816608),(145,117108525670452),(147,5756068780064155664437),(148,7822104116319625445429),(150,14647012049144898576388),(151,382841706414252057),(155,5829873724570430832665),(157,262474119405294048980687765580),(158,92369580359710),(160,73753182891143735751909401),(163,6510043167),(170,1040449725516734599),(173,7895918115861831000198),(176,9335178530961013309619),(177,1026900988382969959),(182,548888),(183,626467483461782226927344582801),(184,869282699684225159),(185,15101100168),(186,423386198426509337),(187,77380587539208612488847389),(188,414377898989232148),(189,8389492828),(191,15053020597939398524959),(195,986374640124461203),(196,954848891298914397),(197,14905446628855503986720),(198,139103322226908),(199,4612122915425703338009),(200,1139536064413335652),(201,4612172442925298786324),(205,1013427578131185728),(206,127008022667411),(207,309516142465402516294041174047),(208,129757473153193),(212,4503227297008314743165240297758760),(214,56826413324834500674486412),(220,118211392823449),(221,4612163453319907917855),(224,2150170652287019156372926058717209),(229,15089999660526313381934),(231,62871669679760696973426833),(246,102266460979345),(247,1040449725517136034),(251,139103322226893),(253,529902416081390982481972535321),(257,8449171789044414685237),(267,959356339216719933),(268,563000535318700052),(274,8302016735550037934284),(279,1013431976714248337),(280,8302003221452083708036),(282,53331682910233),(283,127008023134231),(286,139103322087600),(287,14966841454),(289,4021845122214286106644),(290,1013431426018943109),(294,139103590449315),(297,123709488201875),(302,16040583293),(303,10773348923201055662084),(304,95119098552372),(307,92919806599220),(308,125905424130100),(310,95118829854772),(311,125905692565556),(313,125905155432500),(314,774711505958502453),(315,1013427578130890780),(316,633893309866241387797308178456),(317,9335047913376740253780),(318,1026915284114505781),(320,123709823656095),(324,127008023109798),(326,7822090597270244720668),(335,262473817284528615862038634516),(336,995399427202392084),(337,1035951623716372582),(342,224307217989731),(343,13429792686745225437225),(345,1139540463198052540),(346,2150158271677774314969489882955825),(347,5704802357),(348,8043739796118229385349),(349,307041168638461097597651427356),(352,563017027993190445),(353,391835709247488007),(355,53332153114644),(356,7382507579),(358,17614096554156082120668584334258864148),(359,102266259734690),(368,71334740861516989099909253),(369,68176902283348),(370,454910295165534213),(374,9335065932723589333078),(376,68727664648261),(382,382835107532316694),(383,125354795393052),(384,139103322153120),(386,8707854109071897763973),(387,84122774044758),(388,292763115857354777),(392,35737282355232),(398,121502544683033),(401,53332153065504),(406,129757740572709),(415,609133602755144512689226924182),(416,1466420),(417,968361341596360756),(426,126457595928741),(427,16443220020),(428,11074183220),(429,2213847997219260760069),(431,8449491560009778503700),(432,8389378095),(437,139103255052384),(438,1384500),(439,1253428),(443,8302021238599640678559),(444,12953264180),(445,103915459944500),(446,11342733336),(447,105564391800885),(449,1103494072113332276),(450,8301823051074750234764),(451,139103657705574),(452,16980549684),(453,15089733919008555704326),(454,138555311210685),(456,2150173131189928875084353894891550),(457,134155922612429),(472,16443416628),(473,1139537164662710374),(475,869298643609600157),(476,9298113844446847803421),(477,851275997957562420),(478,139103724937421),(479,1139514621251829917),(480,8322211925),(481,16443547700),(482,68010231742054406217244806),(483,123709689479301),(484,139100905775156),(486,15369674905),(488,8389271631),(489,15089914069593136472110),(495,68175560081475),(501,1139528917520236703),(502,1139514621251829812),(503,8043730788922128744582),(505,5111711971772292256281481385705525),(506,105014904504479),(511,4543789646985221830505886876049544),(516,529902416081390982481972559897),(517,9335034403677772824780),(518,1098981674178478132),(520,8449622213886458642565),(522,125351036878888),(523,80273342496835),(524,32040223973969267557703684),(525,549708248595942827329437540497),(527,4611978786491584471057),(528,887298196832829572),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(534,15436906659),(536,1459221259950268420),(545,6198813155830515793960),(547,1026937276964839556),(550,30831076793430702073430092),(552,1468229558850871302),(554,1139528367697559616),(562,56631359135831),(563,959381083127947397),(564,990909030036832393),(571,968378385436033159),(572,124809201172684),(575,436884902009765913),(576,15053020595190753755202),(577,1153060607123234868),(578,923326993851793540),(579,1139548159778988084),(581,932334193106534532),(584,986377388634980484),(585,123709488226466),(586,119860593524899),(589,53332622811168),(592,490947339595644932),(598,702645110458195989),(599,73752592523266994969149581),(600,76473782525628771802038429),(601,123709488275615),(602,626465670110148971607713136692),(605,127008023117957),(608,436900846203305999),(609,9445746396066267529375),(610,126459139588160),(611,4058707082415199346758),(613,563017027187785773),(614,125908847091925),(617,4095636594410358423596),(622,8412728730129971986462),(623,1099002018432000147),(624,139102516387973),(625,123709353599109),(632,7637672709877039988872),(637,125908041408645),(655,557140121105158535093331165341),(656,9224385467181551575197),(658,5756068781163868618805),(664,68725651185693),(665,62871005538427247334113413),(667,120960574849172),(671,1130537661654278292),(675,1040449725718085768),(680,122060220711062),(683,123709488226454),(686,9298122870339611926553),(687,779210707002597512),(688,1139528917520195732),(689,123709488111775),(690,52232909922324),(691,4612145421877625995317),(693,8302021238598835273780),(696,74357203016031898994720918),(698,9297843628468399939605),(699,707149264137011284),(702,309517050119137546082376630348),(718,9076545717540927807513),(740,2535563672762327775647406762737694),(742,436899747496984607),(750,50033617788953),(763,292768063861022745),(764,46733271146501),(765,963857741566214230),(770,238718270792998917),(777,138552828133500),(781,7674624745370176069774),(782,1139528367697281054),(784,15436906723),(786,563003285440184340),(787,126458064961577),(788,123709353992340),(794,129757741613220),(796,12886237208),(797,131401304367238),(800,1153060607929049303),(801,1182071540700742911100902374766373612128714758),(802,8523409190180356620313),(803,7674737338108901113989),(807,130857387614374),(808,6107619350),(810,8522832658500157775897),(813,9445746396065931976861),(814,68726724976693),(817,8302030245798761463872),(818,563003285574426692),(821,8523409190180356915264),(822,35737349382169),(826,1639370194458083372),(833,1153045214430683343),(835,1135037413527748780),(844,9335178535360335151292),(845,8301967182756440096913),(847,7895918079572174970909),(848,127004935200855),(857,127004733874263),(871,1581108),(896,563003283292266521),(911,1153060608667254972),(913,414377898519330841),(926,1013430876330262687),(927,1751936540138848260),(928,67102393472023290916814995),(930,1787965337157812228),(931,50583239548948),(932,1751958533056086060),(933,1823994134176776196),(934,134705074331846),(936,19948751844240868136501252),(937,3252489),(938,3318025),(939,68723839295520),(940,3350799),(941,139103724937380),(942,1013429777355882700),(944,3186967),(945,1648378493358686257),(946,9445746393866840514580),(949,47833118138393),(952,3252517),(954,3350821),(957,562985690569318417),(958,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(967,1153060608197230779),(971,3350845),(972,15053034108739421585474),(977,68726255427661),(979,3252549),(980,3318085),(981,3252551),(982,463922444504342535),(984,14942340130748496445506),(985,35737282273297),(986,14610298737421724516418),(988,1139534415011561648),(990,32039854998555396720312336),(992,14631444613),(993,2211045119104011747347490360803356),(996,3318109),(998,113260906021007),(999,3318111),(1000,80273342496875),(1002,756685010740740136),(1003,1026900988382969956),(1004,954843394345042004),(1005,864771401797632064),(1008,1134987379439861884),(1013,963850593599782998),(1016,1035908187637710950),(1017,684627416702812184),(1018,1008886589873487968),(1022,8389255239),(1023,657604719426961424),(1027,127008693756039),(1033,1139490979067232343),(1034,68725315878991),(1038,15436906537),(1055,51682885181459),(1060,16980295843),(1066,125358688239702),(1067,129757741752483),(1069,123314344747336099095494722),(1075,711649014467035166),(1090,1139534415682314385),(1093,2150098844208105591415719610859524),(1094,32989308690452),(1098,1013431976714281105),(1100,292763115857379348),(1105,123709353894045),(1113,2150098844208105591415721020260358),(1120,1139532216055480348),(1131,1819512527936544812),(1144,125909181988997),(1146,138546786926616),(1148,562985690300915729),(1154,563017029469773901),(1155,1153052361860325581),(1157,35738154696735),(1169,563017030409134125),(1174,127008962699471),(1178,436884902143983641),(1181,8302030241949530955840),(1185,8389378110),(1186,51682885672982),(1187,563017029335531597),(1188,562979093835259945),(1189,262473513614020486333089488900),(1193,51682885394454),(1197,53332488216601),(1198,1067469668241670228),(1201,140752589668572),(1203,7932847631706153353351),(1206,83567179005976),(1208,8338612924540942352408),(1209,8338793068526037368872),(1210,127008023134358),(1211,8389509214),(1214,125354929610782),(1217,8389509182),(1220,126459139850336),(1221,729663413110751364),(1223,563003284097769503),(1229,262470492037476332793191841836),(1231,1139531666433941652),(1234,10939588632),(1240,139103254085719),(1241,1153060607593390268),(1242,1153060606586618013),(1244,130857387475110),(1246,725163659088871452),(1247,47834460618772),(1250,139104194699489),(1251,6308741171),(1255,131407076188334),(1256,14966276206),(1258,1108003719121936531),(1259,15503482966),(1260,2150185501824687082370019671310342),(1261,1013431426018992285),(1262,68725986730013),(1263,74357940935342691024519315),(1265,716156463458975889),(1266,8389361724),(1268,8389492796),(1269,15905824828),(1273,968378385436033183),(1274,53332153090118),(1277,274854729019115366590001463342),(1278,8214613602077204696530230297436181),(1279,105564056264806),(1282,1013431975707672733),(1283,1139531116677685405),(1285,50583239294995),(1287,981897982155816976),(1288,138553766936617),(1292,67626139820052),(1295,549697972062271710891632468118),(1298,4612100396326712680473),(1299,4501464972829403914284),(1302,81919790981188),(1303,50583239565331),(1305,1153045213960839328),(1306,563009333223923732),(1309,382843355278901268),(1310,382835108740366361),(1312,9445872514449094074537),(1313,15905824860),(1314,53332153114694),(1317,8301899612812734611484),(1320,8302025743298779676831),(1322,1031448573777313925),(1323,8191322748760469250202),(1324,563009333559468052),(1325,67101729398243836627697809),(1327,563000534983155732),(1332,14905446628855973773344),(1333,117108659953811),(1334,76473265967258962538922144),(1335,1040437078246555688),(1336,13758922888),(1341,729663412976517216),(1342,1098996520874180756),(1343,562985690770677785),(1346,68725181423645),(1347,562997787881611289),(1350,127008694296791),(1351,292766964148019217),(1352,14430027923),(1354,33551491928950896100589612),(1355,62870636594538024132509831),(1356,1040449725718372514),(1357,1153060607928934560),(1358,68010268698603393847124125),(1359,1153045214095073440),(1363,954847243776589908),(1365,292756517445337105),(1367,1153060609606852796),(1372,127008962699430),(1376,8301827554674377588872),(1377,7895909108658213396501),(1378,68725315739679),(1380,134155788370125),(1381,14942245541958624911366),(1385,127008693616775),(1386,35737349390367),(1387,60478978252825),(1388,9298194926832661831741),(1389,138553902006396),(1390,68725315715103),(1391,125355601207437),(1396,32947139744644019507281964),(1397,135255434215631),(1398,382843355748802580),(1399,14905446628855839596585),(1402,53332421550112),(1403,436899197338517535),(1404,382823562593116179),(1406,307041168527758110209454997532),(1410,7674638256169058181253),(1412,119989023840504593755922457),(1413,968379483134885918),(1414,563003285440167968),(1418,8389484636),(1420,68725651243067),(1422,68725986992195),(1425,127008492937429),(1427,1135025313731870844),(1428,563000535318634528),(1429,68725651284027),(1430,382828510462550021),(1431,436884902009708561),(1432,981902380337037398),(1433,168797668150216573936684183442075429158916),(1434,125358687567913),(1437,876638),(1438,6308765755),(1440,108864805675144),(1441,67076719501344),(1442,14430126215),(1443,108312969494662),(1444,562985691508899871),(1445,981902929958592674),(1448,127008023158934),(1449,1108005919286091926),(1450,995412629462950021),(1453,59927746158624),(1454,127008962560166),(1455,262472003526792244406432153644),(1456,10268483636),(1457,562979092895604761),(1459,1040449725315408017),(1461,382838957635182617),(1462,269902968788186869195566759980),(1464,2150168177918171692144604718940204),(1466,626471413061253001856599474333),(1468,15503999111),(1469,9335151509363181977757),(1470,127008023117960),(1474,1134993975838253151),(1475,126455112310824),(1477,35738154688537),(1478,14942340134597927993410),(1479,14610298741271156064322),(1480,135255434059942),(1483,563003286044188704),(1492,127008492937366),(1493,1108003719927685279),(1494,1026937276561686660),(1496,1026937277233332422),(1497,14295867528),(1499,14899929223),(1500,16980418723),(1507,7674638256168252850309),(1508,1108009218089869462),(1509,454914145603756037),(1510,563017030878896181),(1515,6198795139782940852264),(1518,127008694264004),(1519,1153060609606852828),(1529,8302034749398522790045),(1537,29140346839060),(1542,140752589668512),(1544,53330676514847),(1546,1098999269653364869),(1548,436878302859436054),(1550,125355601100824),(1551,138553901154345),(1552,120960574529669),(1553,292768063391260689),(1555,563003285440143392),(1557,123709958095008),(1562,130857387729111),(1567,382841706011574301),(1572,15301664835),(1578,114905475416151),(1579,1108003719927685270),(1583,127008023093384),(1586,139103590695076),(1589,6510272579),(1590,454896551270432809),(1591,139102651064525),(1593,118211258417287),(1595,118211392823431),(1602,123709487833223),(1607,125908847075476),(1610,125909182128261),(1611,1139537714687279268),(1616,8302034746649542385821),(1619,7563957791726800871560),(1621,633883637795466583818462560413),(1624,1107983376009314367),(1628,999917328870719647),(1629,139103590695108),(1631,1139536614907412668),(1634,131407076245681),(1636,968378385436033174),(1641,127008023134361),(1642,9335178535360133562461),(1650,981897982155882520),(1653,927826745524093071),(1654,563017029805056045),(1659,1008926177124515936),(1665,125908511531156),(1668,68726859505751),(1670,140754468847821),(1671,3468379737510098706453),(1673,105181121517887267174752284),(1674,9335047910074916995096),(1676,14899929235),(1677,139103590686896),(1678,454892702778335252),(1681,954848886466486293),(1682,549493033964593171),(1685,47834258989081),(1687,67077122302031),(1690,139102516387987),(1692,7748348669620493910163),(1695,382835107062530056),(1698,436895897461628957),(1701,869283245211238428),(1703,127004264505479),(1704,1153048512159940783),(1707,105561505751093),(1708,454899300049461268),(1711,15101116612),(1716,292763115857453076),(1724,67101729398244386517729422),(1729,141304223498304),(1730,238715522013962260),(1732,1319609671501783044),(1735,15436906664),(1738,1135026966690889852),(1739,1035947774888738918),(1746,981897982156013608),(1748,59243416400319521383055493),(1751,14905446628856040955950),(1759,102266461036706),(1764,9335047910077265846336),(1769,454899300049502253),(1772,7305671841799350550630),(1774,1008893737839919200),(1781,67074571862063),(1784,722987208043732520057752944644),(1789,9335065932173363380383),(1795,1013431426018943123),(1797,15369609380),(1808,1040429382202810518),(1813,5756068766866458976280),(1814,436900846203306001),(1818,722987208486467894123423760388),(1820,123615875086315979421130761),(1823,8523170472460058615958),(1828,77380587539285585618550941),(1829,436871705521209361),(1830,436871705521192977),(1835,15503843494),(1838,454910297111830548),(1840,1026943867255783465),(1842,1139536613564719249),(1845,125359358738473),(1846,125359359328352),(1850,125354526449688),(1857,247613700556247612757293187076),(1858,9335151509363718848605),(1866,702645111263600673),(1869,6198808653876867432469),(1874,8486204919017993052181),(1875,1026913083816198276),(1876,126458870956128),(1879,126454038077464),(1880,126455112728600),(1881,125354794885148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2659175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c4ea8bd71759 0xad449a408b800e 0x2cac5c6811591ae 0x2bd430587a31652) (w 0x49610586070baa 0x1d1402186470fa9 0x139445888bf171e 0x149c35b862e827f)) (q (w 0x93c09f842b093a 0xf241c48b4b081a 0x49446185a90b7a 0x39c07e80ed0686) (w 0x2f2c14f86070c16 0x22c443d88bf0af6 0x22bc10580071176 0x208401188b500b6))) (q (q (w 0x11645c34151809e 0x84440084e9027e 0xd0c2068adf036e 0x3f407683c90712) (w 0x181c30588c301ce 0x22fc0928bcb053e 0x82c00388bb1162 0x20840a8805b115e)) (q (w 0x3b601188b5009e 0x11fc0b480490769 0x216c15a80670f2e 0x84440084e71666) (w 0x3ec2068adf036e 0x1c45888bf01ce 0x2084457820b032e 0x230c1c483c90b0e)))) (q (q (q (w 0x12601188b50b12 0x194c1678e211179 0xed416880678682 0x2e442d847f0f2e) (w 0x8440c1880109ce 0x103456f81b7036a 0x22ec458887b117e 0x180c59e8197000e)) (q (w 0xe241e488af1042 0x8c45a85891186 0xd0405a8b868173 0x22fc15a893507b2) (w 0x161c00388bb1162 0x3ca092c023116a 0x12e425f8da50cfa 0x110c0928023116a))) (q (q (w 0x5940b5812b0172 0x82c57a83890092 0x180c59e85891186 0x22bc01188b51042) (w 0x2e63d881148093 0x1ccc039875511ad 0x11405c84bf09ce 0xbf40b58d5905ca)) (q (w 0x180c59e804901fa 0x1c45d88b1117e 0x2084457820b15ea 0x12601188b50b0e) (w 0x235c1e983131269 0xb94166804500e6 0x3f417e816b1ab2 0x1d8a039c20b15ea))))) (q (q (q (q (w 0x100c1da82c90ca6 0x22ec45f88d7126a 0x1e541058197000e 0xb7405e40b98fda) (w 0x296c0d4880108fe 0x2e416882ab013e 0x5940b5812b008a 0x1cc3ac85c710f6)) (q (w 0x2e3442d8b8f0ea6 0x281c02486090baa 0x82c0a885891186 0x16c45780ed0b0e) (w 0x1c45d804f1042 0x22fc4588023116a 0x60c033409f90be 0x6dc0da826d038e))) (q (q (w 0x10340218adf0faa 0x27c07380fb1666 0x1d4c03983430712 0x2e345c7885b0192) (w 0x281c02486090baa 0x3b42c485871186 0x22c443d88bf15ea 0x22bc10580071176)) (q (w 0x208401188b500b6 0x46c42f8151009e 0x16c45788b1117e 0x26d41ca8b8a8093) (w 0x17a42f6885f1b4a 0x16d40c687350bde 0x16c457804f1042 0x5fa033c0491172)))) (q (q (q (w 0x1e8c20187310396 0x1bcc56a898305f2 0x22c445f83e303e2 0x8c45a80071176) (w 0x16c457804f1042 0x1542027c0671186 0x29442d1851f02ae 0x13c42f85ef042a)) (q (w 0x12445c850110f6 0x13e08282e48093 0x19e39a83c90e3d 0x1ce0248119116d) (w 0x194c07f87a30af9 0xf0428580731172 0x22ec45f8049116e 0x12601188b5000e))) (q (q (w 0x15041fd800300a1 0x22d41e085950182 0xac02488410046 0x30fa028c023116a) (w 0x363a039c52d0d76 0x7f40b5806516fa 0x8c45a88211d36 0x22dc0248841000e)) (q (w 0x16c457850100a2 0x116425d808a80b7 0x22dc0038d8f0dd6 0x140402d800780a2) (w 0x184272800680a3 0x22d42c5809b0c16 0x12442082050046 0x22d401580511172)))))) (q (q (q (q (q (w 0x16c44d940078046 0x348c256882a8047 0x1bc3a5818a8057 0x1461b68c1c8093) (w 0xcc080405b807a 0x1a2c2f084c680c3 0x248c46b408b87a2 0x16c1b68eb0813f)) (q (w 0x16e02d80608173 0x56414583f71991 0xcc1b88c1c817b 0x20d40b681ba8193) (w 0x2ac41c80c91056 0x20ba064c3f11036 0x7ba064c0c900a6 0x19644b886d70a02))) (q (q (w 0xc416863d103e 0xe8c02840ed905e 0x188c37980ed0152 0x188c08080c9104a) (w 0x18f42b3803c80a3 0x308c3fb40ed82da 0x55c03f80071036 0x1fcc20888f109f6)) (q (w 0x124c2808d19176e 0x20b439885c7103e 0x3ce41886f30006 0x9bc1788a2d0819) (w 0xfd434683c315d2 0xe541d1839b074e 0x2a40bd881b1306 0x3cc41785890376)))) (q (q (q (w 0x14441880ed1066 0xf6441a881f02da 0x14637980c9104a 0x20ac030c63d00c1) (w 0x16a079c05101db 0x14441580f30ace 0x32441283d902da 0x16e1b6800680a3)) (q (w 0x3260c483b910b1 0x30640480c11015 0x2cc2039c10300e5 0x1a244358dfb120e) (w 0x1bf4398872d07c6 0x238439a8bdf0de2 0x17c434f40f3806e 0x3cc2da82ed109a))) (q (q (w 0x4562e3803711c2 0x1ab40bb869507d9 0x21342798407061e 0x238444985b505da) (w 0xe5439a8677006e 0xc3c56a886a8233 0xdc4708a6d1bf6 0x171c07941258cee)) (q (w 0x49459884fd023e 0x243408c8bdf0dfa 0x47a079c0330e6a 0x45607984fd022a) (w 0x7b443581f51015 0x4545988a6d1bf6 0x224c5ef86fd0dfe 0x19dc01b88e10e6a))))) (q (q (q (q (w 0x40c0bc411581e6 0x21ac40581cf07da 0x213427981eb0402 0x15ec2da85b105da) (w 0x3cc180890d022a 0xe5401b88e11126 0x10240bc84b481e7 0x86c10f882d01ee)) (q (w 0x15ec0f383951126 0x24340d5884d05da 0x242c43541038b5a 0xe5401b88e10206) (w 0x242a081c0f303ce 0x238407981e7072a 0x8f45984115806e 0x20b42048a411b7e))) (q (q (w 0x21ac10d821f042a 0x1bf437f8033022a 0x3cc0f3810317be 0x20b2079c7351126) (w 0x40e42681fb06de 0x5dc08181ed1a35 0x1e3c01b88e11126 0xbb452085b5109a)) (q (w 0x243439a8aaf197e 0x3ce33b80f30566 0x40e079837510a9 0x2baa08ac7c108d9) (w 0x1a08cc5710dae 0x269444f411f84d2 0x4fe4eb898a824b 0x4fa0a8c6650781)))) (q (q (q (w 0x193a09fc541033a 0x196400341778d26 0xf7418a878282ff 0xc441e98403080e) (w 0x63626484d28313 0x100c18482f71115 0x5ac0b28407008a 0x206a0cac0f50742)) (q (w 0x20620ccc1fd03d6 0x202209bc199026e 0xa320ccc80b0006 0x6a60a985fb0006) (w 0x6ae14680030fd5 0x6d63fb820b1019 0x70e103820d105d 0x71e0518503178d))) (q (q (w 0x195c429803d1d65 0x7260fe836d000e 0x2e20e5c03d1839 0x2e20e4c36f0392) (w 0x17bc65c40b986de 0x102c00e80190846 0x1bf433e84830026 0x19c39a8dfb0da6)) (q (w 0x7242da81e7090e 0x224c2f7888480cf 0x4400b88130ffe 0x81c0e480670036) (w 0xfbc2a940678172 0x32142ab8a0516a6 0x1bbc0ab83430bde 0x6c20e6c1e70392))))))) (q (q (q (q (q (q (w 0x76a087c181021e 0x48c0d581a90142 0x43c08e81970362 0x6ac0d18a968143) (w 0x620d1c1970246 0x14f20d4c1530d36 0x109400187d90762 0x24c0d487eb0842)) (q (w 0x60c0f681a3036e 0x47428380a1030a 0x68c0d940a1821e 0xfd4048832f036e) (w 0x141c08e810f0142 0x10941b386dc8143 0x11e41c681db003a 0x17ac0d280930032))) (q (q (w 0x28c1c281c70be2 0xeec1fa83270836 0x141c1a0835706f6 0x7841b181dc8127) (w 0x6a429984228147 0x28c1fa81810306 0x89405280050c36 0x260c4a186890b8e)) (q (w 0x184c379870f07fa 0x15ec2d185b30b5e 0x19c28380930142 0x160e681e70392) (w 0x283a033c5f10185 0x6bc04a80390ad6 0x16bc0a98ceb0ffe 0x12ba01cca6b0246)))) (q (q (q (w 0x283c1b481af0d9a 0x30c2f580af03ae 0x16bc1a087cd0072 0xeea01cc1230762) (w 0x24e0d881db07ee 0x24c0c28629141d 0x72409185af03ce 0x1ffa049c0b9040e)) (q (w 0xe4049815309c6 0x140cc8a6b00ce 0x2e410381c903ce 0x17ac24a4005839a) (w 0x223c091862917e6 0x17c444a40398006 0x141c44785af0072 0x5c44987ff0006))) (q (q (w 0x734002801b0022 0x2e410381c903ce 0x39b401e8ea8800b 0xdb405c820b000a) (w 0x7c40e58eb0800b 0xdbc002836d027a 0xe62b285e6800b 0x8a033c36d0279)) (q (w 0x16ec13d40238e6a 0x17a42f684948127 0x2864eb842c812b 0x2be21080a38a82) (w 0x18cc35389cf0e99 0x183c2bd817b0cde 0x19bc1c186328173 0x67a087c17b144a))))) (q (q (q (q (w 0x219c3ff83e30ef6 0x79c10a88950eae 0x16542c88611003e 0x1cec441810f0af6) (w 0x10d43f080950172 0x1fc43ec80af1772 0x275c0868501024a 0xb145a38417084e)) (q (w 0x1082057c5410842 0x6840bf402f805e 0xdc01787d70d0e 0x2e62198421057e) (w 0x1ffc00f808d06d9 0x79c10f82150eae 0x2bc3f584170fa2 0x217405c88830c72))) (q (q (w 0x1cf424a408d8842 0x15ec6f5808d06ee 0x3a9c3b589e510ba 0x18e405787eb0de6) (w 0x2e444182170a02 0x22aa046c4330842 0x2bc3f5808d0012 0x27ac42b408d8842)) (q (w 0x220c40987e1042e 0x2e405787eb0842 0xc3ec408d811a 0x23605787eb011a) (w 0x2dc2057c0a10841 0x1a05ccb4301d2 0x10b432c80e98d42 0x1fd421087d7015e)))) (q (q (q (w 0xbe01780af811a 0x195c44f815113ad 0x14bc07e83c2821f 0xdf40bd866f0c66) (w 0x1f642c4810f000e 0x1fd42108429005e 0x2bc63287e1011a 0x32c2017c427168e)) (q (w 0x28c424408d8dde 0x28e3f0802f049a 0x39c07a88c10a79 0x32ec0b140af8dc2) (w 0x43e3f08427005e 0x108c0878dd902fd 0x109c0178cbb0fae 0xf7a051c7e10146))) (q (q (w 0xf04171410f8782 0x4f60ab85fa823b 0x6d20b1ca870781 0x8740b8417f8386) (w 0x60e0a68d3882e3 0xae20c7c18f0781 0x276c1e2419f8242 0x68e48283c08343)) (q (w 0x1ee20d2c65f15d1 0x37c06e41a9821a 0x37e07f83c081bb 0x2db207fc66113f5) (w 0xe8c0c941ab8cbe 0x6c63798dea8327 0xf02045c44b0115 0x3ec014407780ee)))))) (q (q (q (q (q (w 0x3ee19480068053 0x1a0dac263000d 0xcc400341b784c2 0x71e1b880068387) (w 0x1a0e4c333000d 0xc7c00341cb8642 0x21e0438006839b 0x1a044c089000d)) (q (w 0x99c003407b80f6 0x7561ba8006839f 0x1a0ebc287000d 0x9ac00341d984ca) (w 0x20e041800683bb 0x1a0efc29d000d 0xa1400341e1854e 0x1e154800683d7))) (q (q (w 0xdfa0f6c29304e9 0x15fc2e641ef8526 0xf0c08f863683f3 0x1c8c1b987f283f7) (w 0x290c31a4201849e 0x7ec10187db0402 0x28c2c48427005e 0x80401987d88403)) (q (w 0x274465c420194f6 0x1bac32486890de6 0x109c10086570fe2 0x219c21284230146) (w 0x1f640dd8cf68403 0x1f4410080331abe 0x108c051802f082e 0x8062458491090a)))) (q (q (q (w 0x11c2102c1d70c99 0x39c0b542178112 0x4ac0b4421b94fa 0x1f6410d86bf0aaa) (w 0x1094211802f161a 0x21c5a0421b8146 0x194272821a8447 0x1ffc104847108d6)) (q (w 0x33dc10b87f30446 0x1214211802f1abe 0x237a10dc48b0922 0x27fa111c8e5079a) (w 0x89e0ae89a506e6 0x85a119c2030fb5 0x85e01782270846 0x90632c80330fad))) (q (q (w 0x86c1124217842e 0x290c318424b8fea 0x80411287f50b12 0x122c5b087d70786) (w 0xde431c84850922 0x574213802f0146 0x28a126c2170fb2 0x93410b87d90466)) (q (w 0x492119c7d706e6 0x1fac10082491572 0x1f5c11987f50006 0x196410b87d902ba) (w 0x22462a846e824b 0x28c2c48423005e 0x494113821b0fd6 0x812119c2170fb2))))) (q (q (q (q (w 0x8cc12542058dda 0x89c24284910916 0x802092c217024a 0x1f5c3f8854113ae) (w 0x258a10bc6570cb2 0x15ec1af87db0e76 0x28d42c487f5012a 0x4943f980fd0cde)) (q (w 0x91c31a86790146 0x86a04ac02f0402 0x85c100c5410142 0xcc0504095812a) (w 0x2543ec85410436 0x14c40514095842e 0x49c00f85370af6 0x286092802f1146))) (q (q (w 0x14dc07a857b0431 0xbc0518127003e 0x2843ed81250fe6 0x27643d68a26842f) (w 0x6c440a8b5f034a 0x1c1c25186bb0676 0x64c1a6835105b6 0x16bc29b80e70432)) (q (w 0x2843ed83a3042e 0x1fcc01787d1082e 0x2543f580a3024a 0x81c3bd8a688143) (w 0x86e02f80ac842f 0x36c3ed8241038d 0x1fd405187d1082e 0x28609287f30142)))) (q (q (q (w 0x1fcc001818f0fe9 0x1f6404a87eb024a 0x7ec10040958142 0xfe42f78a9c8143) (w 0x92416282cb1992 0x2541a084230342 0x1bbc5e4855700a6 0x5ac07b801f1abe)) (q (w 0x4343ec81690256 0x7e09287f3005e 0x7c032802f02e5 0x28e04a86ce803f) (w 0x1fc432b808708e9 0x1ffc283802f17ba 0x7c09287f3040e 0x28200fc0a30fb6))) (q (q (w 0xbe04a8427005e 0xbc32a86570fe1 0x7c3fa80950a82 0x1fd2017c1250fe6) (w 0x4943f9800300ee 0x16a050c02f0fd6 0x2843ec80950482 0x7241158ac08143)) (q (w 0x9c1a740a3811e 0x1a092c0f902ce 0x6860e4818f83ae 0x182c2bd83f30191) (w 0x3262728501125e 0x3242ac81d30471 0x365404c817f0a36 0x13bc282850109f2)))))))) (q (q (q (q (q (q (q (w 0x75409488ed08e6 0x1c0ec811f038e 0x26601986130dde 0x75443b85f71071) (w 0xd1423b83d907ea 0x72c07d88ed059e 0x259c04c830f0386 0x184c32b815900f6)) (q (w 0x22ac5ae8033127a 0x2eb204cc00d002a 0x3622e807b001a 0x24bc2e381d10185) (w 0x2b5c359873310ee 0x2d441b4892507b2 0x1b644dc868900ae 0x15e22e86ed0c9a))) (q (q (w 0x30e0a981590ab9 0x15c064c59d10b1 0x23b441c80c300c6 0x1bb40e381d500b6) (w 0x340eb845d00f6 0x3649b8adb0cb2 0x15e0f5828f183d 0xcc04c845b0c25)) (q (w 0x5aa006c057001a 0x16c49785750076 0x20e40178e0b04a6 0x224041808703c2) (w 0xcc309891900ca 0x329c05182308077 0x216449781c90a0a 0x81c2ce820b102e)))) (q (q (q (w 0x15e0f386ef1156 0x10c2031c6bb1d05 0x282c04cc52b093e 0x1dcc39f87a90a1e) (w 0x1140318e350ede 0x15c0b581650052 0x3f40e388ed1212 0xec0ea883900b6)) (q (w 0x184c55c893d0cae 0xee31180331232 0x216202bc27d00b5 0x1acc2ce892f09c6) (w 0x20e447680c38dda 0x47e0e781c703aa 0x1dac43b8a6b0191 0x1bb40e380c991da))) (q (q (w 0x15c47a81b7124a 0x196456d811f0142 0x15e492803b126e 0x16c41c80c90141) (w 0x1c0448083038e 0x2b6c37689370cb2 0x15e02b89250076 0x249437680c900b5)) (q (w 0x30c02d40898386 0x75441c80890fc2 0x249402b81c311da 0xec49b865915b6) (w 0x11c40418b2680af 0x15c22c8a9916a2 0x24dc32c8adb1156 0x14045be40578076))))) (q (q (q (q (w 0x27cc11f8cb88113 0x224497811b10ee 0x24fc48481c711da 0x1b5c32786d90d12) (w 0x184c37684590c9a 0x20c548802e8187 0x15c30984590186 0xec49b8adb0cb2)) (q (w 0xe841ad8194805f 0x34017403b81ea 0x7f401d400d83ae 0x2b2c505874a805f) (w 0x24342f788688077 0x20e4004882a80af 0x150403483868187 0x167c2d58ce48193))) (q (q (w 0x4a61f18566823f 0x54e075833d069d 0x1fd42b480d90a6d 0x13bc03d808319ee) (w 0x366235847109f2 0x243a0accb551841 0x65607380fd1a06 0x6de30f81dd14a9)) (q (w 0x29c20e7c35503d9 0x195c0ea41d1886a 0x75401e8e6a83a7 0x6920eec1d31252) (w 0x287a0f0c62305a2 0x213c4de844d0b8e 0x142c5428583102a 0x225c0f083cd121e)))) (q (q (q (w 0x2f3425181b107ba 0x388437983a30e1e 0x159c094886d0286 0x23dc0ee837311c6) (w 0x24a42a0836b125e 0x25240d241e183a6 0x196449381e10672 0xf7438781b10946)) (q (w 0x238c1d18567179a 0x23dc0ea81dd06e6 0x15041b5892f0de6 0xe7444641dd83a6) (w 0x7ae0eb8b5c83c3 0x7ee1f0868d1305 0x2622100c5d10f59 0x187c65d42278066))) (q (q (w 0x1e0da80068463 0x6d62d885a10eb9 0x252119c03711bd 0x256009801d0032) (w 0x28211cc22d1955 0x4e00e80190026 0x246a00cc4c30be2 0x294009401d83ba)) (q (w 0x4400b801e83bb 0xdc41c401f8036 0x1d443d9877c847f 0x4b657c8131025a) (w 0x161c0168d891c69 0x64a120c5290a56 0x36a2123c1e1034a 0x168c28f4249887a)))))) (q (q (q (q (q (w 0x21c44a822b08e6 0x39200fc01f0a06 0x18d431984290db2 0x7cc41c40e58786) (w 0x38e40b5422b90ee 0x1914412424b82ca 0x90672e8240849b 0x2962129c14d06d1)) (q (w 0xcb4297425b81fa 0x1fc1244261869e 0x10c4295407f84e6 0x24a401e89268493) (w 0x2962131c6570cb2 0x692121c5890486 0x996387870d0b22 0x7162eb84c10389))) (q (q (w 0x2c62133cb090ef9 0xe9c2034269873a 0xc140f6426b862a 0x9c62d2801284db) (w 0x28213ac14f0141 0x4600d8011002e 0x5a407581310c85 0x149200bc1f302d6)) (q (w 0x20c2538469016e 0x2d44238846b00ba 0x6e008843308b2 0x84465381dd0195) (w 0x17427a801280bb 0x50205bc1c9194e 0x32e36f86770c3e 0x23619c808d138d)))) (q (q (q (w 0x29430d85f51af1 0x44108815709ea 0x2a5403a899a814b 0x252463681a480eb) (w 0xd3415d834e81d7 0x2de10880b68263 0x27ca0b0c6d502c1 0x5a60eb82050db2)) (q (w 0x1334009862101b9 0x14940938c5718de 0x25c13640dd8a2a 0xe4c5bd8012824f) (w 0x49c70541dd8cee 0xecc4944127886a 0x9ee2808a5084db 0x7dc32086830025))) (q (q (w 0x73406241f78e6a 0x305454c80dc818b 0x1b8428a899f0a6a 0x20aa06ec0110dde) (w 0x20c00341cd9c56 0xe741d6877c800f 0x123422981148507 0x4560ac80830876)) (q (w 0x282142c7471a39 0x29ac5a28bab02b2 0x4a0acc5150dde 0x1814250428796a6) (w 0x14a4297870b0d76 0xa2e07e8a1901fa 0xa362ab8bc90025 0xefa147c011059d))))) (q (q (q (q (w 0x441db42918022 0xa5e008848a8527 0x2dd214ec0111695 0x441fa429f8022) (w 0xa9e0088a1e854b 0x3922154c0111c7d 0x4424942b38022 0x5be008816e856b)) (q (w 0x12c215cc0111531 0x441f542bb8022 0xb16008833e857f 0x151a11cc0110471) (w 0xa740d440118022 0x8f639a8641047a 0x73a03ec45900f9 0x73e0e88e0b0102))) (q (q (w 0x1bac0a5811919a5 0x6b4147411988b2 0xa5a062c0c50522 0xd8405641ad98ee) (w 0xa5e2ed85dd1286 0x192a165c6c10a7d 0x8e2166c61f03ae 0x1c3211cc73b1aa2)) (q (w 0xb3e37989e50f86 0x282169c1d70551 0xffa16ac4e314d6 0x165403942d787ee) (w 0x20e41e6893680e7 0x33e067860685b7 0x282134c57f04d1 0x4a03dc08300f6)))) (q (q (q (w 0x534050408386ee 0xb76019891c829b 0x4a16fc1b11165 0x263c41c42e38cb6) (w 0xcc41842e59036 0xb3637682cc85d3 0x2132175c3871279 0x239a176c8590012)) (q (w 0xdc470424d849a 0xbce15b88ee85df 0xd42119c2331231 0x249217bcb6b1296) (w 0x27f43f142ef85de 0xabe32e82af0946 0xbaa17cc5e90025 0x3fa180c54101d2))) (q (q (w 0x250c2bf83d105f6 0x256c11a80c712ee 0x27a2182c6f30bb2 0x422185c3ad0ce6) (w 0x239a186c7e9171e 0x97411c431b838e 0x250a11cc73b0d5e 0x250a0dec1bd037e)) (q (w 0x7840568983031a 0x3424495418d80be 0x6dc6ee41bf8cc2 0xb4449182a9124e) (w 0x21b448788d703ae 0x159c06d89fd1252 0x279425183fb1aae 0x6de3798bcd0746))))))) (q (q (q (q (q (q (w 0x260a12ecc6b11ed 0xe218fc68d07ce 0x260c4a187cf0d16 0x24ba01cc0ad0f02) (w 0x16dc13843219362 0x204461a880e84e3 0x7a409c43259016 0x4013816b02ce)) (q (w 0xd441a6825f067a 0xdc49b400181ea 0x9b44294027924e 0xbbc48d4037927a) (w 0x7a6119890e8273 0x153c239851d00f5 0x1164375850101a6 0x2474044892681a7))) (q (q (w 0x21c192426d859a 0x13a4305426d84da 0xbbe05588e0859b 0x2da192c1c71615) (w 0x158c43840b7810e 0x238a193c8e71252 0x2e347164329838e 0x267a195cdaf1336)) (q (w 0xcb630380e70af6 0x1b0c1e780930d31 0xb4c144864f0da2 0x21a40eb820502ae) (w 0x2de2049c4591096 0x1c15d80a10da2 0x75c15e80fb0cfe 0x1f0433e82e0800f)))) (q (q (q (w 0x10ec0578517007e 0x34343498290815f 0x23ba07dc7350046 0x2a4415b807b0022) (w 0xaee47f88f308b2 0x45469a81ad0025 0x90208aca0718de 0x2c19e815301ae)) (q (w 0xbf40b580450052 0x45448981ad81fa 0x214c105811b10e2 0x24f418d802f006e) (w 0xcb40b242418576 0xaf40f98324857b 0x2d44591812b0b8e 0xc9605588de85c3))) (q (q (w 0xa44ad8a2f0015 0x30640b580450b16 0x1a620ffc0f503fe 0x1b443618dc90522) (w 0x25cc4dc828902ee 0x7fc055884514de 0x116415d82e1064a 0x17cc00d801282ef)) (q (w 0x23b200dcb230bea 0x9040bb8289838e 0x4ac2e382bc82ef 0x244215ecb511646) (w 0xaf443b41eb83d6 0x82c0d642bd8036 0x6b40498918835b 0xbc105811b057a))))) (q (q (q (q (w 0x24e12082bb02ee 0xca40d481c301a5 0x8dc69f417788b2 0x2df429580650a12) (w 0x357c28080fd0852 0x5dc497810d03d2 0xae406c417788b2 0x11645a8810d1646)) (q (w 0xad407d801281b3 0x243c42581a9951a 0x249c0d48850846f 0x54c06b8e5c8353) (w 0x5ac022812d0016 0x13c09780fd02ca 0x5fc50380b6809f 0x111a096c86d109e))) (q (q (w 0x357c39a8a9b078e 0x79c0f8812d151a 0x8dc06581a9009e 0x3406c84590576) (w 0x9040498177005e 0x2382049c0590576 0x36604980cb838e 0x4ac09e80af02c9)) (q (w 0x29ac5c880070552 0x75c376890d0b76 0xbc43581ad109a 0xaec06c820b0236) (w 0x24c492891f1242 0x2be03d8ad2800f 0x1b8427184df0142 0x3ec171886a81b3)))) (q (q (q (w 0x7c439a85011722 0x1bb4079891d009e 0x213406c890d03ae 0x247c49082bb005e) (w 0x249400381391236 0x2bc16a40078126 0x1dac176887714d6 0xc041908289005e)) (q (w 0xbac309810f023a 0x1c064804f8a82 0x244c2b08852800f 0x24e07380fd01ea) (w 0xe7c184847f006d 0x24f40498c030636 0x59c0328010806f 0x29f2008cb510256))) (q (q (w 0x1b8400880e70572 0x325c01388e48127 0x7ac0ff8aed0852 0xeac1a8824f04b2) (w 0x3260e38844815f 0x218a06cc2a513e5 0x1b6406c80fb838e 0x116416881d7040a)) (q (w 0x1a240988732827b 0x4ac0eb89b9011a 0x4f40f985d902ca 0x116405782b10556) (w 0x2362a082bb006e 0x2340e380d311c5 0x3f4192408d806e 0x1e9c3e2408d811a)))))) (q (q (q (q (q (w 0x127c21885650b36 0x5e457686890e5a 0x7ac13686b504ae 0x35641a683510416) (w 0xaec01780371132 0xe7c54782b10a82 0x374c19c80d8815f 0x3f40f581d710d2)) (q (w 0x2341cf8b8b015e 0xdc22c82d10126 0x1c01b800d000e 0x23c09080c4801b) (w 0xde1088a6b0142 0x10a448e824f192d 0x3f45768d5906a2 0x21c6a78037121a))) (q (q (w 0x2e2c426880b10d6 0xac4168802f151e 0xaec03480cb073e 0x34175800700d2) (w 0x1c0278924800f 0x2ac0f74007801a 0x181c1248d12801b 0x1be439486090936)) (q (w 0xa5415689350d7a 0xcf40a980d71a3a 0x5940b580450092 0x1ea40c4806f005e) (w 0xde105818b0f92 0x12636f892d03b9 0x13e0f8831104cd 0x2392006c00d000d)))) (q (q (q (w 0x306442c406f8156 0x24bc2f980a1033e 0x5545d5812b029e 0x14545a8810d1646) (w 0x1394233408d8dd6 0x21dc7258235102e 0x2340958b27125e 0x23622c8b51021a)) (q (w 0x1c8c49b824f1c15 0xa4c0d9857b050a 0x3884009805d017e 0x6041a385f303b6) (w 0x353c5b380a100aa 0x246407e845907e2 0x14145828b27011a 0x712047c229066a))) (q (q (w 0x1df43da817d07ce 0x51c57b849b0ed2 0x2e141158af91612 0x216440b808f10ee) (w 0x24fc48481ff1c9a 0x1504046891901fa 0x14c497409391da 0x23b4003893d0126)) (q (w 0x2e143964093801a 0x205c61a808f0d12 0x24bc32c8e4d126e 0x21641a780530d6a) (w 0x23b40498d8504a2 0x24f4046891901fa 0x282047c00d000e 0x21dc54884bb1a9e))))) (q (q (q (q (w 0x24bc40b804f0a06 0x4bc01b8aab1ad2 0x23448c80fd011e 0x242449f893d08b2) (w 0x284201bc007001a 0xdc00386130066 0xc7441d4007801a 0x218a006c2bf01ba)) (q (w 0x194c03740378156 0x9c2046c0070066 0x306406e812b18ae 0x23e3778515032e) (w 0xda02eca0700b9 0x14140e4805d03e6 0xde1048805010e 0x9840a083951d09))) (q (q (w 0x18c36f8677069a 0xa40228653098a 0x211401b82fd02d6 0xc9407e81ff0156) (w 0x1c04682f30c7a 0x24192403785de 0x16201bc0370782 0x195c01b405d823a)) (q (w 0x2d140504037800e 0x23c00684e11a6a 0xa74023400d8a2a 0x319470586d70026) (w 0x154c2fa8012808f 0x36436c86db1592 0x281c02381d903be 0x21a436f86ef02ae)))) (q (q (q (w 0x194c0d689111096 0x34179802f0236 0x1c01b805d0a82 0x2432982dc801b) (w 0xbcc0d6890c811b 0xc8c23280ce811f 0x46c04783c10ba2 0x82c04682f3005e)) (q (w 0x1740068007006e 0x3432b8006801b 0x18f40868226801b 0x18c6f88a3c806f) (w 0xa845ef406381fa 0x19dc0a086d1155e 0x194c0378d830dbe 0x35c04c406f81fa))) (q (q (w 0x1dcc39f87a90076 0x18e07e80630ede 0xde01b806f03d1 0x4e400180090465) (w 0x249a01bc03706d6 0x174017406f832a 0x176003800d006e 0xaca046c227121d)) (q (w 0x244411e808f8396 0x1cd402e810d1096 0x194c006863d011a 0x114031405d800e) (w 0x3f40b2816b0052 0x1d940da861880c7 0x7c409687350a02 0x164017806303ce))))))))) (q (q (q (q (q (q (q (q (w 0xdc2a0805d01fa 0x1760038653001a 0x9dc39a808f1a35 0x44c07980090176) (w 0xdc329805d06d6 0x23ba01bc007001a 0x23dc02ec8f3021a 0xda047c10f056e)) (q (w 0x1c006808f0cae 0x18f40198ada801b 0xde0068919000e 0xa22047cb050141) (w 0x46c0d64093801a 0x3449f89090126 0x1c32b803700ee 0x3034519801880ef))) (q (q (w 0x24bc02988ec8033 0x205c2f7801e8127 0x18c0f8820710ee 0x24c01788590ca6) (w 0x184c497893f1212 0x1dc01b86570a46 0x23a003c00d000e 0x3610e833502e2)) (q (w 0x21aa01bc01b0195 0x4618d80370022 0x128203bc1c711bd 0x41c2978243005a) (w 0x4403b858904b6 0x3ea016c00700be 0x3f418d8077006e 0xaec182802d006f)))) (q (q (q (w 0x78410d402d800e 0x1ff46878322811f 0x9a405340938ba2 0x31c047809301fe) (w 0x17440588d091286 0xb463581bf004a 0xb600386f30c02 0x355c06d8c6b0575)) (q (w 0xb6003802d07f6 0x32a006c5050019 0xcc17f897d02b2 0x266003802d0e02) (w 0x1aaa03acc4900e9 0x27a4472866f0386 0xcc03a83ad0616 0x16344bb84e50d12))) (q (q (w 0x176411a814703f2 0x16404c81f312b6 0x1c01686f31a5e 0x26607e807680eb) (w 0x14bc28682f10355 0x162412d81070486 0x26402f80770c4a 0xbcc00386f31a5e)) (q (w 0x23ca03ac02d00ea 0x211c179886502b2 0x355c380898f01b6 0x1d6003807507f6) (w 0x1204141857f13c9 0x23c07c838b0e8a 0x9441f8943018e 0x6fc05885d101b6))))) (q (q (q (q (w 0x1bcc1008c6b1a5e 0x254c09240258c02 0x26606a8cec811f 0x1c016802500e9) (w 0x2c19e8d24805b 0x1dc031802901a2 0x5940b580450022 0x2e00386f30576)) (q (w 0x1f943b087750001 0x247a000c6750fbe 0x14c4704011864e 0xca203ac91b008b) (w 0xbec4bb85c71856 0x128c2bd85850b92 0xebc4f489e5031a 0x70c11c40a78576))) (q (q (w 0x324194850101a6 0x79c0088075014e 0x2e01680070016 0x4646f856310d1) (w 0x21b448d801b121d 0x148400940a79252 0x18a439e82cb007e 0xdc005403f8b5e)) (q (w 0xbcc25988648017 0x194c000403791ee 0xebc4f289e90b2e 0x434008400180be) (w 0x24ea057c3290023 0x184439d8845056a 0x79c1948501181a 0x25dc2e3865300c6)))) (q (q (q (w 0x405780390d1a 0x1d402f81e1006e 0x1d4008808c8003 0x2c31e800101fa) (w 0x1e62000c02d000e 0x20144f289e90496 0x79c525821f075e 0x66c72b86630c22)) (q (w 0x239c46d886314de 0x1784194850100a6 0x15040c683610b8e 0x292c01f88448017) (w 0xca403b805310c6 0x2c07380fd01ea 0x2e000802d000e 0x18f401980530989))) (q (q (w 0xde02988de8023 0x2c19480030022 0x2482000c02d0002 0x62005c8e90ac6) (w 0x2c00189150e76 0x23a449588730442 0x2382000c02d0002 0xb419481c7049a)) (q (w 0x59c0de816a8017 0x238408688de8023 0x194c12f401980a6 0xa40b984291476) (w 0x1dc400880fd00ca 0x17c18f81e10efa 0x2c194801901fa 0x164000802d000e)))))) (q (q (q (q (q (w 0x1d2c22781088017 0x1e0c3c087fd0fde 0x5d404784cb0023 0x144c1f283e71676) (w 0x2b742f186bb083a 0x2c09986f31a56 0x1142000c0070002 0x14443288545026a)) (q (w 0xfa005c47b0bb6 0x27f404f4019842a 0x219443780298ace 0x2b1437983fb1aae) (w 0xe8c4f289e90946 0x211c01488508073 0x355c64780390032 0x128c2bd86f307f6))) (q (q (w 0x39c1d189e513d2 0x28c0a682d28053 0x202416880871a9e 0x159c4fe821711ae) (w 0xbcc425891310d2 0x2b141fd8d570052 0xe8c4f289e90946 0x2c2cc40398006)) (q (w 0x17c3c187af0f96 0x355c001803900da 0x27a425181b107f6 0x6da01cc3a313ca) (w 0x289a01fcac501fa 0xd345af86bb102a 0x159c1ee803f00be 0x1bcc1fd8d5711ee)))) (q (q (q (w 0x27944f484a30362 0x1940c7403f8746 0xc3c47f824f02d6 0x29fc0178b6303fa) (w 0x355c01f803901ea 0x1c016800107f6 0x25f400c82fe8073 0xfe073857b191e)) (q (w 0x156c10b80b71011 0x212c43482cf13fa 0xfec6ab803f05e6 0x27a4251808b158a) (w 0x3d400183a313ca 0x17c32981a480c7 0x27a425181fb00da 0x2032032c3a313ca))) (q (q (w 0x27f42ad8217016e 0x213c47b886d059e 0x19407e80f500c6 0x27944f4808b0946) (w 0xfec6ab83a3158a 0x1c000802d0072 0x18e1d18b8a8073 0x434561801910d5)) (q (w 0x2814146406581ce 0x21a4377821502ae 0x15e425890d00ae 0x3f403180f500ca) (w 0x19600380010072 0x1bc0318653014d 0x1c07e80651236 0x19601c8001005a))))) (q (q (q (q (w 0x1ec2808bb30105 0x6410a81110e7a 0x434426886b0b5e 0x18b40d882f680db) (w 0x1640c98aed06a2 0x1be1d185f900be 0x1bc031806d00ad 0x1b402c802e80db)) (q (w 0x19401c806f00ba 0x21b2036c0070002 0xbc4278b8b02b2 0x24ac47b891b121e) (w 0xe8c016806f00da 0x19401c80070002 0x43432c82dc8003 0x174017402d8002))) (q (q (w 0x91a01cca8500b2 0x17c1a881b104aa 0xe8c07e82190b22 0x174031805680bb) (w 0x19ac47340398072 0x14c02bc6570cb2 0x1c0008039008a 0x55c5a8402d805a)) (q (w 0x2cd432c881d10de 0xcc73540398066 0x1ef40388016808b 0xcc32c88fb002f) (w 0x256c2c6857f0bb2 0x164022823507a2 0x10d404b40398072 0x12e40c2801309f2)))) (q (q (q (w 0x171c1c88a57054e 0x2b417a82fb12ee 0x15ec2c185910b92 0x1740ab80590516) (w 0x352c07e81e100be 0x19644938659150a 0x17454288e3109e 0xbcc48d886d121e)) (q (w 0x17c145405d8072 0x18ea031c0fd0b12 0x171c0f18055001a 0x30d45bc868912ee) (w 0x84c0ab84590c3e 0x2444313800d87e2 0x2434434884b11be 0x36c380865900c6))) (q (q (w 0xe402e805905e6 0x15601680070002 0x1a2454a8c351251 0x260c0e0897680bb) (w 0xa2c2c1859100ba 0x196402f81e1124e 0xbcc48d890f01fa 0x5a02ec03900b2)) (q (w 0x8d42c6857f07a2 0x17400bc95b0bb2 0xe4179805900aa 0xb6003802d0002) (w 0x239201cc3a305bd 0x176019805580a6 0xa2031c05f048d 0xbc2518063007e))))))) (q (q (q (q (q (q (w 0xe8c4f28bcd0362 0x1804379865900ba 0x196401988fa8053 0xa02014c029007f) (w 0x21cc6ab8b150af6 0x252400840298052 0xf941f38b3b02ea 0x178c04789530a26)) (q (w 0xa40998d2b15ba 0xe2008c6f3007e 0xb3a014c2c300be 0x57c35d8651102a) (w 0x27f4157818b01d6 0x6c401784a30052 0xdc1d189e5179a 0x245417986010de6))) (q (q (w 0x400380110006 0x1d040504011805a 0x171c01080b51bba 0x4ec20c89290672) (w 0x352c32b88150096 0x142c4df81a3109e 0x249c019890f02c6 0x1bcc43688e307e2)) (q (w 0xa402f81e1052e 0x940c64021837e 0xa432c80210162 0x1144874021837e) (w 0x1eac005402981fa 0x24c063830d01fe 0x2c468485d1004a 0x6fc01080290de6)))) (q (q (q (w 0xcc73084d28017 0xf9c48789490ffa 0x254c2a5850b07ca 0x2b742f1801715ae) (w 0x6fc00581331a56 0x1c016801104ba 0x382c14640018002 0x93c41881570dde)) (q (w 0xac03983510c56 0x2094086882b1032 0x9d2003c0010ac6 0x168c14e8551006a) (w 0x1c10a8ca104f6 0x1e28085ef190a 0x2e00081cd13c9 0x11640448a9100f5))) (q (q (w 0x4632980011066 0x7c0e885ed05f1 0x107c3fb4017810e 0xf8c0088831002e) (w 0x434003800b1036 0x2a7c13c40078002 0x2094008c73b045a 0x1404086800b000e)) (q (w 0x4440c40078002 0x1c1d183af104a 0x402003c0010a02 0x20ac005c0330036) (w 0x1bcc38282e50152 0x1e0008007105e 0x25b2005c0010015 0x25b2003c001000e))))) (q (q (q (q (w 0x441680070746 0x7dc15a81b4800f 0x100200bc5ef0023 0x4412881b07c6) (w 0x1a0c01180128037 0x1cd432085b50522 0xe8400b801a8027 0xc3c0e580131032)) (q (w 0x20e411f823d104a 0x162c0bc40138002 0x2064005882b0056 0x44178c111036) (w 0x5e22c81688017 0x77c1a5833913e5 0x404311804704be 0xf743a4876f002e))) (q (q (w 0xc5c189840307b2 0x1fdc0bf85f9080e 0x454503882b016e 0x20d4608881b0016) (w 0x1c009882f1072 0x2092005c001105a 0x20e400580178156 0x5a005c001000e)) (q (w 0x20e400588190742 0x1a6200dc001000e 0x193c36886c31a2a 0x11640eb82051cae) (w 0x860008100803f 0x2b2416285f51a29 0x27cc36c86db02c2 0x11c0ec82a503be)))) (q (q (q (w 0x7c01086df0cee 0x450381570dde 0x20e400d800b072a 0x2e000882d000e) (w 0x20bc41a816d0235 0x206c00b80010026 0x20b400388390016 0xd1c12940078002)) (q (w 0x2b4c21d80a08017 0x2a009c07b02e6 0x4c37681d700a2 0x1a441c854101e2) (w 0x44178001000e 0x21c13e81a08017 0x4dc0d787f70122 0x56c07081e703ea))) (q (q (w 0xf8c1d18403023e 0xd1c4128e5706d2 0x14c37681d700a2 0x3c00a800b1036) (w 0x20bc07880330026 0x1c03488390a82 0x2e00380e90002 0x1504417806101e1)) (q (w 0x2c41980070002 0x1041e0400f8002 0x2c41985d101da 0x1e003800f0002) (w 0x3aba005c3c10185 0x1c32c8831019a 0x1964003400f8002 0x5615a8cc48027)))))) (q (q (q (q (q (w 0x3e000800f105d 0x5e0008e75000d 0x3c4003865905d1 0x3e000882f001e) (w 0x39c0528d1502dd 0x459783510fee 0x1a00dc00f000e 0x34419401f8cae)) (q (w 0x2064412881b003e 0x5b44ee82030376 0x5c019882b106a 0x36000882d001e) (w 0x93c02483950035 0x46c40d8a07008e 0x351440c816d106a 0x400780331056))) (q (q (w 0x5c05588251d5e 0x3441c882d000e 0x251c226400d8002 0x17443798657102a) (w 0xba441580df0a16 0x4006800b0026 0x754000c00f000e 0x740818924800f)) (q (w 0xb1c02689448017 0x40ae816d0376 0x6e4143400d8ba2 0x34522400f828a) (w 0x4e1cf832a801b 0x46a00bc0790001 0x6e49488711272 0x11cc26885710dd6)))) (q (q (q (w 0x5740b6845b0aa2 0x40a480070cae 0x5b400d401f802e 0x67400dc00102ba) (w 0x195c00080810142 0x6740504021800e 0x1f409f40238102 0x195c00d40258046)) (q (w 0x13442b8401b800e 0x6c22c8ba908e6 0x31ca00dc01f0042 0x73c40e4017802e) (w 0xa3400b8025003f 0x40a586ef000e 0x1c00f80008043 0x7c0118c5e803f))) (q (q (w 0x8400d800f002e 0x5e000814b0dde 0x195c47381190001 0x6e00b800700ae) (w 0x3c4ba86c51591 0x187c375801b028a 0x195c00b88e511ce 0xdcc00380010cb2)) (q (w 0x201c012400f8002 0x6e1e6886e802f 0x2e007800b0001 0xb3200fc3cd0225) (w 0xc441cb80130b0e 0x5b41068b2f15ea 0x400e800702ba 0x69c2784013801e))))) (q (q (q (q (w 0x102c152829f022e 0xb5c1488b7b0abe 0x1b7c0078e65010a 0x410781430cee) (w 0x46c30e80130182 0x74490815d02da 0x4e00785230002 0x1964007801f0001)) (q (w 0xf3448e401f800e 0x1c32c800f0002 0x2b14059801a8043 0x8429183730446) (w 0x57432c801f05b6 0x1c018881d0002 0x19e427c81268037 0x4c6a2884c803f))) (q (q (w 0x18040558455121a 0x1c82009c00f0036 0xb9c1a386fd13be 0x10f40f68b470816) (w 0x2574118875b15d6 0xef436f86590782 0x2de4376801b0c26 0x195c00782eb0c3e)) (q (w 0x4c0054021800e 0x6c00786130042 0x80c1b988e08017 0x6c0058001121a) (w 0x2cf40754013801e 0xdcc11183a3179a 0x192422489f50d76 0x187c37680c70d12)))) (q (q (q (w 0x1bcc2e880b11a12 0x195c32c80011226 0x4c00d80070016 0x414250817a8043) (w 0x162416381510132 0x1c32c80130042 0x5b409440138016 0x2c029819b02ba)) (q (w 0x6c0008013003a 0x860038657001e 0x61c36283931661 0x1bb4575810b0306) (w 0x2de464a80a1060e 0x4c00e82a30c3e 0x1c32b801b0002 0x86007802110d6))) (q (q (w 0x24340108a8504ed 0x4009801d0016 0x892010c01b001e 0x15dc7038187003e) (w 0x28455386ed15d6 0x2de40108003192a 0x4c00e82a30c3e 0x195c007801b0002)) (q (w 0x23e40cc401f800e 0x14c0cd801f04ee 0x7400d800b000e 0x7e000800f0026) (w 0x17ac117857b14bd 0x278c0e880e7012a 0x2b14434801f010a 0xc64a8aeb154e)))))))) (q (q (q (q (q (q (w 0x187c37683a30042 0x7415180530336 0x195c000800b0026 0x2e007801b000e) (w 0x184c001800d0039 0x24444998113123a 0x3c32c801b0016 0x6aa000c001000e)) (q (w 0x41b74007893a 0x165c5ad81a48017 0x3e000805a801b 0x392009c0010d9d) (w 0x6e00083c319aa 0xe541e48e950805 0x19dc63286d10036 0x172c003401b8002))) (q (q (w 0x1e5a186070c16 0x48a00ec00100fd 0x41ac401f8002 0x8e00083c28043) (w 0x9ba012c0010681 0x413940298002 0xb600083428057 0x272017c00115f9)) (q (w 0x420a40318002 0xe6000803c806f 0x1201ec00100cd 0x413140058002) (w 0x168c14e80348003 0x321413d8a050142 0x85401685ef0a02 0xb045a4804e806b)))) (q (q (q (w 0xfe37983e303e2 0x244c020c657001d 0x20ca019c0390066 0x11601c80410016) (w 0x11e49789090235 0x17640a3809b005d 0x33dc27a86aa8093 0x1a2c3da404b892e)) (q (w 0x177c5bd804b1252 0xb2459e884f0d12 0x2c2402786770732 0x11c02488f7101a) (w 0x308c1ca830f062a 0x8c1f1890b0cda 0xe4188854100b2 0x8e00780050066))) (q (q (w 0x141407181830475 0x1aac0f281e30142 0x1a242e380bd0606 0xe041648b3d051e) (w 0x9406c815707f6 0x143c1244047854a 0x2b2c01d874b0b0e 0x11c017403b8f52)) (q (w 0xac0b5802101ee 0xc3c18a82990052 0x16449a84030036 0x1401983110a82) (w 0x6e33b815d001e 0x10c00e802d0141 0x5ac01d80e71d4a 0xc6414c8aef1022))))) (q (q (q (q (w 0x5742a080590c46 0x14019800f165a 0x5aa00ec03911fe 0xbc01d80f700d6) (w 0x150402c862311ae 0x14019800f165a 0x39946cb402187ba 0x281c0388811014a)) (q (w 0xe9416c88530536 0x9fc00e84070042 0x6c1ec83dd13e6 0x3c0028311004a) (w 0xe449e892911fe 0x114011803d0082 0x3c01c8c1e8037 0x271400a8d1a803b))) (q (q (w 0x5600d801d0072 0x1bcc2c4800702f5 0x40074007963a 0x309c5c68b968037) (w 0xc443c0801b163a 0x164002826b0eae 0x7600780330a82 0x2b6401a8b0910e1)) (q (w 0x188c132865711fe 0x1df400e86f30e0a 0x1d5c01c826b0622 0x3c0028033008a) (w 0x5600a854100b2 0x5401c8657123d 0x1c0004015801e 0x3c002862304d6)))) (q (q (q (w 0xc00a80330782 0x239a000c0150066 0x400780390cae 0xc400740018026) (w 0x5632c800e800f 0x1c000800b1062 0x2842003c01b0002 0x24003401d8002)) (q (w 0x642004c00f003a 0x150400486130cb2 0x260008007001e 0x31c058826b0171) (w 0x1400ec5d10de6 0x3bc0b68007037e 0x860008009001e 0x1c12e81bf0039))) (q (q (w 0x3c01080ef0416 0x1e00980010012 0x260008113126d 0x6a007c001006d) (w 0xc3c3364007800e 0x1c00884dd047a 0x2c4188001123a 0x1c300802711ca)) (q (w 0x22008c001126e 0x20c2004c0110a82 0x24c2008c00103a6 0x1c4188011002e) (w 0x1a008c001123a 0x114c1224013821a 0x328413d80a11762 0x32142808215005a)))))) (q (q (w 0x13741d488510002 0xc4401f826510de 0x4c488800f04d6 0x24cc47d80050eae) (w 0x1c48e80110de6 0x1c02a80010012 0x2c418400f8002 0x7c00c400b8002)) (q (w 0x279400689e88023 0x2400287570752 0x1600483a90362 0x21bc002801110a1) (w 0x1c00189110ed6 0x154000800f0016 0xa8001000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h27 h28 h44 h52 h58 h59 h60 h63 h64 h91 h92 h100 h108 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2659175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3900,(R u1 Z3 1),(R u1 Z3 1)⟩,Z791,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435⟩,⟨⟨(R u100 Z182 100),Z3987,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z962 u27 27),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨⟨Z477,Z4090,Z477,Z477⟩,(R u85 Z1159 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z3150 121)⟩,⟨Z645,Z1447,Z2333,Z3524⟩⟩,⟨⟨⟨Z35,Z3922,Z35,Z35⟩,Z813,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨Z331,Z4005,Z331,Z331⟩,(R u92 Z1023 92),(R u37 Z1911 37),(R u120 Z2895 120)⟩,⟨⟨Z503,Z4127,Z503,Z503⟩,(R u120 Z1215 120),Z2112,Z3209⟩,⟨(R Z697 u142 142),Z1512,Z2358,Z3612⟩⟩,⟨⟨⟨Z87,Z3943,Z87,Z87⟩,(R u21 (R u1 Z842 1) 21),Z1756,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z385,Z4029,Z385,Z385⟩,(R u85 Z1062 85),(R u37 Z1962 37),(R u121 Z2931 121)⟩,⟨⟨Z543,Z4159,Z543,Z543⟩,(R u121 (R u91 Z1265 91) 121),Z2170,Z3318⟩,⟨Z734,Z1539,Z2377,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,Z920,Z1811,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R u121 Z2978 121)⟩,⟨Z570,(R u92 (R u91 Z1372 91) 92),(R u37 Z2284 37),Z3422⟩,⟨Z774,(R u63 Z1562 63),(R u63 Z2399 63),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3907,(R u1 Z15 1),(R u1 Z15 1)⟩,Z795,(R u92 Z1643 92),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u100 Z187 100),Z3991,(R u100 Z187 100),(R u100 Z187 100)⟩,Z972,(R u101 Z1892 101),Z2806⟩,⟨⟨Z481,Z4099,Z481,Z481⟩,(R u85 Z1170 85),Z2064,Z3178⟩,⟨Z654,(R u85 Z1475 85),Z2341,Z3559⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,Z817,Z1712,(R u52 Z2553 52)⟩,⟨⟨Z346,Z4013,Z346,Z346⟩,(R Z1038 u116 116),(R u101 Z1934 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z509,Z4134,Z509,Z509⟩,(R u120 Z1221 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u63 Z3227 63)⟩,⟨Z712,Z1516,Z2365,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3948,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 (R u65 Z868 65) 85),Z1765,(R Z2641 u116 116)⟩,⟨⟨Z403,Z4037,Z403,Z403⟩,(R u85 Z1068 85),(R u37 Z1972 37),(R u121 Z2935 121)⟩,⟨Z547,Z1288,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3323⟩,⟨Z753,Z1543,Z2383,Z3747⟩⟩,⟨⟨⟨Z147,Z3970,Z147,Z147⟩,Z924,(R u100 Z1857 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z460,Z4073,Z460,Z460⟩,(R u85 Z1108 85),Z2026,(R u121 Z2982 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 Z1393 91),(R u101 Z2304 101),Z3445⟩,⟨Z778,(R Z1574 u27 27),Z2409,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z805,(R u92 Z1649 92),(R Z2483 u108 108)⟩,⟨⟨Z287,Z3997,Z287,Z287⟩,Z985,(R u101 Z1898 101),(R u120 Z2838 120)⟩,⟨⟨Z492,Z4116,Z492,Z492⟩,Z1187,(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z663,(R u85 Z1493 85),Z2346,Z3601⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3932,(R u65 Z63 65),(R u65 Z63 65)⟩,Z822,(R Z1735 u36 36),(R Z2588 u116 116)⟩,⟨⟨(R Z352 u69 69),Z4020,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1048 21),(R u101 Z1939 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z517,Z4141,Z517,Z517⟩,(R u120 Z1226 120),Z2161,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z720,Z1521,Z2369,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3953,(R u65 Z116 65),(R u65 Z116 65)⟩,Z894,(R Z1788 u36 36),Z2646⟩,⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1076,(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨(R u91 Z554 91),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2218 u108 108),Z3351⟩,⟨Z758,Z1547,(R u63 Z2388 63),Z3756⟩⟩,⟨⟨⟨Z158,Z3974,Z158,Z158⟩,Z928,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2770⟩,⟨⟨Z469,Z4082,Z469,Z469⟩,(R u85 Z1112 85),(R u100 Z2044 100),Z3105⟩,⟨(R u92 Z603 92),(R u92 (R u91 Z1425 91) 92),(R u101 Z2313 101),Z3491⟩,⟨Z783,(R u91 Z1585 91),Z2417,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3918,(R u65 Z27 65),(R u65 Z27 65)⟩,Z809,(R u37 (R u1 Z1666 1) 37),(R Z2487 u108 108)⟩,⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u52 Z1008 52),(R u37 Z1906 37),(R u120 Z2887 120)⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,Z1199,(R u121 Z2100 121),Z3205⟩,⟨Z674,Z1503,Z2351,Z3606⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3938,(R u65 Z68 65),(R u65 Z68 65)⟩,Z828,(R u100 Z1752 100),Z2592⟩,⟨⟨Z372,Z4025,Z372,Z372⟩,(R u21 Z1057 21),Z1958,(R u57 Z2927 57)⟩,⟨⟨(R Z538 u27 27),Z4148,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1235,(R Z2166 u108 108),Z3306⟩,⟨Z724,Z1530,Z2373,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,Z901,(R u100 Z1799 100),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1081 21),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨(R u91 Z558 91),(R u92 Z1328 92),Z2222,Z3390⟩,⟨Z770,Z1553,(R u63 Z2392 63),Z3773⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3981,(R u100 Z176 100),(R u100 Z176 100)⟩,Z932,(R u37 Z1876 37),(R u120 Z2791 120)⟩,⟨⟨Z473,Z4086,Z473,Z473⟩,(R u21 Z1133 21),(R u120 (R u100 Z2049 100) 120),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z618,(R u92 Z1432 92),Z2325,Z3517⟩,⟨Z787,(R Z1603 u127 127),(R Z2431 u127 127),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,Z792,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2437⟩,⟨⟨(R u100 Z183 100),Z3988,(R u100 Z183 100),(R u100 Z183 100)⟩,Z969,(R u101 Z1889 101),Z2796⟩,⟨⟨Z478,Z4091,Z478,Z478⟩,(R u85 Z1167 85),(R u100 Z2055 100),(R Z3155 u127 127)⟩,⟨Z647,(R u21 Z1449 21),Z2335,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3923,(R u1 Z36 1),(R u1 Z36 1)⟩,Z814,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,(R u92 Z1026 92),(R u37 Z1913 37),(R u120 Z2900 120)⟩,⟨⟨Z504,Z4128,Z504,Z504⟩,Z1216,Z2117,Z3210⟩,⟨Z702,Z1513,Z2359,Z3613⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,(R u21 (R u1 Z847 1) 21),Z1757,Z2632⟩,⟨⟨Z396,Z4032,Z396,Z396⟩,(R u85 Z1064 85),(R u37 Z1969 37),(R u121 Z2932 121)⟩,⟨(R u91 Z544 91),(R u121 Z1271 121),Z2188,Z3319⟩,⟨Z743,Z1540,Z2379,Z3742⟩⟩,⟨⟨⟨Z139,Z3966,Z139,Z139⟩,Z921,Z1817,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z450 65),Z4070,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1104 85),Z2009,(R u121 Z2979 121)⟩,⟨(R (R Z586 u28 28) u140 140),(R u92 (R u91 Z1373 91) 92),(R u37 Z2285 37),Z3424⟩,⟨Z775,(R u63 Z1563 63),(R u63 Z2401 63),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z796,(R u92 Z1644 92),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z188,Z3992,Z188,Z188⟩,(R u91 Z979 91),(R u101 Z1894 101),(R u63 Z2823 63)⟩,⟨⟨Z486,Z4100,Z486,Z486⟩,(R u85 Z1171 85),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z656,(R u85 Z1481 85),Z2342,Z3560⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3929,(R u1 Z44 1),(R u1 Z44 1)⟩,Z818,Z1729,(R u52 Z2557 52)⟩,⟨⟨(R Z348 u69 69),Z4014,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,Z1222,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u63 Z3231 63)⟩,⟨Z713,Z1517,Z2366,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R u65 Z873 65) 85),Z1782,(R Z2642 u116 116)⟩,⟨⟨Z404,Z4039,Z404,Z404⟩,(R u85 Z1069 85),(R u37 Z1974 37),(R u121 Z2936 121)⟩,⟨(R u91 Z548 91),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3325⟩,⟨Z754,Z1544,(R u63 Z2385 63),Z3749⟩⟩,⟨⟨⟨Z149,Z3971,Z149,Z149⟩,Z925,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z462,Z4074,Z462,Z462⟩,(R u85 Z1109 85),(R (R Z2034 u36 36) u56 56),(R u121 Z3039 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u92 (R u91 Z1421 91) 92),(R u101 Z2307 101),Z3446⟩,⟨Z780,(R u91 Z1580 91),Z2412,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,Z806,(R u92 Z1650 92),(R Z2484 u108 108)⟩,⟨⟨Z288,Z3998,Z288,Z288⟩,Z989,(R u101 Z1901 101),(R u120 Z2839 120)⟩,⟨⟨Z495,Z4117,Z495,Z495⟩,Z1190,(R u57 Z2080 57),Z3193⟩,⟨(R Z666 u69 69),Z1496,Z2347,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,Z823,(R u100 Z1749 100),(R Z2589 u116 116)⟩,⟨⟨Z353,Z4021,Z353,Z353⟩,(R u21 Z1049 21),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z519,Z4142,Z519,Z519⟩,(R u120 Z1227 120),Z2163,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z721,Z1524,Z2370,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,Z897,(R u100 Z1796 100),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u1 Z414 1),Z4043,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1077 21),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨(R u91 Z555 91),(R u92 Z1325 92),(R Z2219 u108 108),Z3353⟩,⟨Z759,Z1548,Z2389,Z3757⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3975,(R Z164 u36 36),(R Z164 u36 36)⟩,Z929,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2771⟩,⟨⟨Z470,Z4083,Z470,Z470⟩,Z1128,(R u120 Z2045 120),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u92 Z605 92),(R u92 (R u91 Z1426 91) 92),(R u101 Z2316 101),Z3495⟩,⟨Z784,Z1587,Z2421,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z810,(R u37 (R u1 Z1672 1) 37),Z2488⟩,⟨⟨(R Z298 u69 69),Z4002,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1907 37),(R u120 Z2888 120)⟩,⟨⟨Z500,Z4124,Z500,Z500⟩,(R Z1205 u56 56),(R u121 Z2102 121),Z3206⟩,⟨Z683,Z1504,Z2353,Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3940,(R u65 Z69 65),(R u65 Z69 65)⟩,Z829,(R u100 Z1753 100),(R Z2593 u116 116)⟩,⟨⟨(R Z374 u136 136),Z4026,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨Z539,Z4149,Z539,Z539⟩,(R u57 Z1242 57),(R Z2167 u108 108),(R u120 Z3310 120)⟩,⟨Z727,Z1532,Z2374,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3961,(R u65 Z127 65),(R u65 Z127 65)⟩,Z903,(R u100 Z1800 100),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1083 21),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨Z560,Z1331,Z2276,Z3412⟩,⟨Z771,Z1556,(R u63 Z2394 63),Z3774⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3982,(R u100 Z177 100),(R u100 Z177 100)⟩,Z933,(R u37 Z1879 37),(R u120 Z2792 120)⟩,⟨⟨Z474,Z4087,Z474,Z474⟩,(R u21 Z1144 21),(R u100 Z2050 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z639 u5 5),(R u92 Z1434 92),Z2329,Z3519⟩,⟨Z788,Z1606,(R Z2432 u127 127),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3903,(R u1 Z6 1),(R u1 Z6 1)⟩,Z793,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u100 Z185 100),Z3989,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u91 Z970 91),(R u101 Z1890 101),Z2797⟩,⟨⟨Z479,Z4092,Z479,Z479⟩,(R u85 Z1168 85),(R u120 (R u100 Z2056 100) 120),Z3158⟩,⟨Z648,(R u21 Z1452 21),Z2339,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3925,(R u1 Z37 1),(R u1 Z37 1)⟩,Z815,(R u101 (R u65 Z1703 65) 101),(R u52 Z2544 52)⟩,⟨⟨Z335,Z4007,Z335,Z335⟩,Z1027,(R u101 Z1932 101),(R u120 Z2901 120)⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,(R u120 Z1217 120),Z2135,(R u63 Z3225 63)⟩,⟨Z705,Z1514,Z2361,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3946,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R u1 Z849 1) 21),Z1758,Z2633⟩,⟨⟨Z400,Z4035,Z400,Z400⟩,(R u85 Z1065 85),(R u37 Z1970 37),(R u121 Z2933 121)⟩,⟨Z545,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3321⟩,⟨(R Z748 u143 143),Z1541,Z2380,Z3745⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,Z922,(R u100 Z1845 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z455,Z4071,Z455,Z455⟩,(R u85 Z1106 85),Z2011,(R u121 Z2980 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u92 (R u91 Z1375 91) 92),(R u37 Z2287 37),Z3427⟩,⟨Z776,(R u63 Z1569 63),(R u63 Z2402 63),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z797,(R u92 Z1645 92),Z2477⟩,⟨⟨Z258,Z3995,Z258,Z258⟩,(R u91 Z980 91),(R u101 Z1895 101),(R u63 Z2824 63)⟩,⟨⟨Z489,Z4114,Z489,Z489⟩,Z1180,(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z657,(R u85 Z1482 85),Z2343,Z3561⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,Z819,Z1730,Z2560⟩,⟨⟨(R Z349 u69 69),Z4017,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1045 21),(R u101 Z1937 101),(R u120 Z2909 120)⟩,⟨⟨Z513,Z4136,Z513,Z513⟩,(R u120 Z1223 120),(R (R Z2142 u58 58) u170 170),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z718,Z1518,Z2367,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R u65 Z875 65) 85),Z1783,(R Z2644 u116 116)⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,(R u85 Z1073 85),(R Z1983 u167 167),(R u121 Z2937 121)⟩,⟨(R u91 Z550 91),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2214,Z3327⟩,⟨Z755,Z1545,Z2386,Z3752⟩⟩,⟨⟨⟨Z152,Z3972,Z152,Z152⟩,Z926,(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z463,Z4077,Z463,Z463⟩,(R u85 Z1110 85),(R u100 Z2042 100),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u92 Z599 92),(R u92 (R u91 Z1422 91) 92),(R u101 Z2310 101),Z3447⟩,⟨Z781,Z1582,Z2413,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z807,Z1656,Z2485⟩,⟨⟨Z291,Z3999,Z291,Z291⟩,Z1001,(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120)⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,Z1193,(R u121 Z2093 121),Z3199⟩,⟨(R Z670 u69 69),Z1500,Z2348,Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3934,(R u65 Z65 65),(R u65 Z65 65)⟩,Z824,(R u100 Z1750 100),(R Z2590 u116 116)⟩,⟨⟨Z363,Z4023,Z363,Z363⟩,(R u21 Z1052 21),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨Z521,Z4143,Z521,Z521⟩,(R u120 Z1228 120),(R Z2164 u108 108),(R u120 Z3304 120)⟩,⟨Z722,Z1525,Z2371,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,Z898,(R u100 Z1797 100),(R u52 Z2651 52)⟩,⟨⟨(R u1 Z420 1),Z4044,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1078 21),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨Z556,(R u92 Z1326 92),(R Z2220 u108 108),Z3357⟩,⟨Z761,Z1549,(R u63 Z2390 63),Z3767⟩⟩,⟨⟨⟨Z172,Z3976,Z172,Z172⟩,Z930,(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2776 u56 56)⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,Z1129,(R u120 Z2047 120),(R u57 Z3111 57)⟩,⟨(R u92 Z608 92),(R u92 (R u91 Z1428 91) 92),(R u101 Z2317 101),Z3496⟩,⟨Z785,(R u91 Z1591 91),Z2426,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z811,(R u37 (R u1 Z1677 1) 37),Z2511⟩,⟨⟨(R Z323 u5 5),Z4003,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1017 92),(R u37 Z1908 37),(R u120 Z2889 120)⟩,⟨⟨Z501,Z4125,Z501,Z501⟩,(R Z1206 u56 56),(R u121 Z2106 121),Z3207⟩,⟨Z690,Z1507,Z2354,Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3941,(R u65 Z70 65),(R u65 Z70 65)⟩,Z830,(R u100 Z1754 100),Z2594⟩,⟨⟨(R Z377 u136 136),Z4027,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u91 Z541 91),Z4152,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u57 Z1245 57),Z2168,(R (R Z3313 u124 124) u127 127)⟩,⟨Z730,Z1533,Z2375,Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3962,(R u65 Z128 65),(R u65 Z128 65)⟩,Z904,(R u100 Z1801 100),Z2700⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1084 21),(R u101 Z1998 101),(R u121 Z2945 121)⟩,⟨Z565,Z1339,(R u37 Z2278 37),Z3415⟩,⟨Z772,(R u63 Z1557 63),Z2395,Z3794⟩⟩,⟨⟨⟨Z178,Z3983,Z178,Z178⟩,Z934,(R u37 Z1880 37),(R u120 Z2793 120)⟩,⟨⟨Z475,Z4088,Z475,Z475⟩,(R u85 Z1156 85),(R u120 Z2051 120),(R u121 Z3137 121)⟩,⟨(R Z643 u5 5),(R u92 Z1437 92),Z2330,Z3521⟩,⟨Z789,Z1609,(R Z2433 u127 127),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3905,(R u1 Z10 1),(R u1 Z10 1)⟩,Z794,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u100 Z186 100),Z3990,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u91 Z971 91),(R u101 Z1891 101),Z2804⟩,⟨⟨Z480,Z4093,Z480,Z480⟩,(R u85 Z1169 85),(R u120 Z2057 120),Z3166⟩,⟨Z651,(R u21 Z1458 21),Z2340,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,Z816,(R u101 (R u65 Z1704 65) 101),Z2551⟩,⟨⟨Z343,Z4008,Z343,Z343⟩,(R u92 Z1029 92),(R u101 Z1933 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z506,Z4133,Z506,Z506⟩,(R u120 Z1218 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 Z3226 63)⟩,⟨Z706,Z1515,Z2362,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3947,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R u65 Z862 65) 85),Z1763,Z2639⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,(R u85 Z1066 85),(R u37 Z1971 37),(R u121 Z2934 121)⟩,⟨(R u91 Z546 91),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3322⟩,⟨Z751,Z1542,Z2382,Z3746⟩⟩,⟨⟨⟨Z146,Z3968,Z146,Z146⟩,Z923,(R u100 Z1848 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,(R u85 Z1107 85),Z2020,(R u121 Z2981 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u92 (R u91 Z1377 91) 92),(R Z2299 u173 173),Z3430⟩,⟨Z777,(R u63 Z1573 63),Z2404,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z804,Z1646,(R Z2482 u108 108)⟩,⟨⟨Z284,Z3996,Z284,Z284⟩,(R u91 Z982 91),(R u101 Z1896 101),(R Z2829 u56 56)⟩,⟨⟨Z491,Z4115,Z491,Z491⟩,Z1182,(R u57 Z2074 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z660,(R u85 Z1490 85),Z2345,Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3931,(R u65 Z62 65),(R u65 Z62 65)⟩,Z821,Z1732,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z350 u69 69),Z4019,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,(R u120 Z1224 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z719,Z1519,Z2368,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3952,(R u65 Z115 65),(R u65 Z115 65)⟩,Z883,Z1785,(R Z2645 u116 116)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨Z551,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2217 u108 108),Z3328⟩,⟨Z757,Z1546,Z2387,Z3755⟩⟩,⟨⟨⟨Z155,Z3973,Z155,Z155⟩,Z927,(R (R u100 Z1867 100) u116 116),Z2753⟩,⟨⟨Z465,Z4081,Z465,Z465⟩,(R u85 Z1111 85),(R u120 (R u100 Z2043 100) 120),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z602,(R u92 (R u91 Z1423 91) 92),(R u101 Z2311 101),Z3488⟩,⟨Z782,(R u91 Z1584 91),Z2415,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,Z808,Z1659,(R Z2486 u108 108)⟩,⟨⟨Z293,Z4000,Z293,Z293⟩,(R u52 Z1005 52),Z1905,(R Z2858 u127 127)⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,Z1196,(R u121 Z2096 121),Z3204⟩,⟨Z671,Z1501,Z2349,Z3604⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,Z825,(R u100 Z1751 100),(R Z2591 u116 116)⟩,⟨⟨Z365,Z4024,Z365,Z365⟩,(R u21 Z1053 21),Z1957,(R u57 Z2926 57)⟩,⟨⟨(R Z533 u27 27),Z4146,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1229,(R Z2165 u108 108),(R u120 Z3305 120)⟩,⟨Z723,Z1529,Z2372,Z3666⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3956,(R u65 Z125 65),(R u65 Z125 65)⟩,Z900,(R u100 Z1798 100),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u1 Z421 1),Z4045,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨(R u91 Z557 91),(R u92 Z1327 92),(R Z2221 u108 108),Z3384⟩,⟨Z765,Z1552,Z2391,Z3769⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3979,(R u100 Z174 100),(R u100 Z174 100)⟩,Z931,(R u37 Z1875 37),(R u120 Z2790 120)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,(R u21 Z1131 21),(R u100 Z2048 100),(R u57 Z3112 57)⟩,⟨(R Z613 u108 108),(R u92 Z1431 92),(R u101 Z2320 101),Z3503⟩,⟨Z786,(R u91 Z1596 91),(R Z2429 u127 127),Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3921,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z812,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121)⟩,⟨⟨(R Z326 u5 5),Z4004,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u92 Z1020 92),(R u37 Z1910 37),(R u120 Z2893 120)⟩,⟨⟨Z502,Z4126,Z502,Z502⟩,Z1214,(R u121 Z2109 121),Z3208⟩,⟨(R Z692 u142 142),Z1511,Z2356,Z3611⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3942,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z836 1) 21),Z1755,(R u52 Z2600 52)⟩,⟨⟨Z380,Z4028,Z380,Z380⟩,(R u85 Z1061 85),(R u37 Z1961 37),(R u121 Z2930 121)⟩,⟨⟨Z542,Z4158,Z542,Z542⟩,(R Z1256 u27 27),(R Z2169 u108 108),Z3317⟩,⟨Z731,Z1536,Z2376,Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3963,(R u65 Z129 65),(R u65 Z129 65)⟩,Z906,Z1808,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z441 65),Z4068,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1085 21),(R u101 Z1999 101),(R u121 Z2977 121)⟩,⟨Z566,(R u92 (R u91 Z1369 91) 92),(R u37 Z2281 37),Z3420⟩,⟨Z773,Z1561,(R u63 Z2398 63),Z3810⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3984,(R u100 Z180 100),(R u100 Z180 100)⟩,Z936,(R u37 Z1885 37),(R u120 Z2794 120)⟩,⟨⟨Z476,Z4089,Z476,Z476⟩,(R u85 Z1157 85),(R u120 Z2053 120),(R u121 Z3138 121)⟩,⟨(R Z644 u5 5),(R (R u92 Z1446 92) u124 124),Z2332,Z3522⟩,⟨Z790,Z1614,(R Z2434 u127 127),Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
