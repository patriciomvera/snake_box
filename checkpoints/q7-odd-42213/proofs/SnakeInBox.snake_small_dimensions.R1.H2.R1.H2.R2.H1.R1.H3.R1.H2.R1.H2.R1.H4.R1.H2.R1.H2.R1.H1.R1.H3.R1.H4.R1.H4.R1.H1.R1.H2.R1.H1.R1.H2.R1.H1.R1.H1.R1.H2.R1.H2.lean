import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (lf 101716168335497) (lf 1035941177416278150) (lf 15101305049)) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695639569) (lf 16040730831) (lf 68727060930605)) (node (lf 5838659591) (lf 9076653868811560468630) (lf 414377900465750036) (lf 2023635)) (node (lf 123705863938193) (lf 140200551833775) (lf 53332555702301) (lf 138554573062336))) (node (node (node (lf 10000343173) (lf 3342685) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 128107668906181) (lf 59380406698020)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320616) (lf 62127843418185) (lf 1135039063399170220)) (node (lf 119859250954395) (lf 12819325083) (lf 47834259308566) (lf 8523849851)) (node (lf 99517413531813) (lf 46734412161093) (lf 123709890928797) (lf 3293455))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 3288719375) (lf 1679437) (lf 60480052543558)) (node (node (lf 14161191059) (lf 138551887888456) (lf 14161191059) (lf 14161191059)) (lf 837769598330101906) (lf 123709085556937) (lf 140203907735759)) (node (lf 720662262378037388) (lf 8389140509) (lf 119311441764553) (lf 8389615725)) (node (lf 56628003282983) (lf 117111478853765) (lf 69825498701903) (lf 3162407))) (node (node (node (lf 9740061023700435124228) (lf 1835104) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040583343) (lf 15906480269) (lf 132506789404873)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 34638307581975) (lf 5839151123) (lf 508967238280806448)) (node (lf 6375858191) (lf 69823350956079) (lf 14832853147) (lf 140204578824383)) (node (lf 127005875364007) (lf 56630687948871) (lf 140202699579599) (lf 3326259)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 44535120453701) (lf 8302034753247350751392)) (node (node (lf 9961593105863934074886) (lf 116559507521576) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91882494649641645491191824) (lf 13893165199) (lf 13429734148748914294828)) (node (lf 118209782145159) (lf 106115288703145) (lf 121510330671253) (lf 2056371)) (node (lf 123156108116112) (lf 4362592305) (lf 68725718556701) (lf 3227907))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (lf 368677) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 62128917192777) (lf 62129856897071)) (node (lf 1946378261) (lf 1126004372998078618) (lf 122610110881943) (lf 8523833403)) (node (lf 125906229469349) (lf 46734143692805) (lf 121510330736797) (lf 3277077))) (node (node (node (lf 13355786375) (lf 1179664) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 6241755205) (lf 131407277777063)) (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (lf 29140480991253) (lf 132506252353737) (lf 131407143362735)) (node (lf 990878240020267148) (lf 8388976669) (lf 123159866687688) (lf 16980599005)) (node (lf 56628540203047) (lf 125907840311429) (lf 6376087639) (lf 3326247))) (node (node (node (lf 110512261111943) (lf 2064508) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622121) (lf 6376005711) (lf 132506789388457)) (node (node (lf 117108525670533) (lf 138553766936676) (lf 117108525670533) (lf 117108525670533)) (lf 34088551759894) (lf 14295916691) (lf 16175177937)) (node (lf 1318945) (lf 8523341883) (lf 9224371956933029675162) (lf 17114833121)) (node (lf 1035923583082487942) (lf 12027736550504854511622) (lf 1843297) (lf 3277117)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (lf 385069) (lf 43985364631620) (lf 15504023779)) (node (node (lf 26939175854089) (lf 100067638165556) (lf 26939175854089) (lf 26939175854089)) (lf 132503030849681) (lf 8781650092566125265038) (lf 132507057823949)) (node (lf 1946378259) (lf 516155) (lf 990909030104334484) (lf 1126035161941164210)) (node (lf 29139809902597) (lf 35738289045536) (lf 105181121517887267174711324) (lf 3326211))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 647245) (lf 1044961022799544484)) (node (node (lf 3422724115) (lf 126456722931776) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 101553310987325458780586000) (lf 69826438291503)) (node (lf 2214830093) (lf 3959857181) (lf 135804653068439) (lf 16980599003)) (node (lf 125905692565637) (lf 55531042021381) (lf 9298167940976811278492) (lf 3244321))) (node (node (node (lf 11208417415) (lf 1277980) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 3984911095072614285324) (lf 9076870068535266394278)) (node (node (lf 46731190509587) (lf 139652204838996) (lf 46731190509587) (lf 46731190509587)) (lf 101167217918116) (lf 8855446076609906966672) (lf 1144046262788145326)) (node (lf 2214780943) (lf 1564735) (lf 6241869907) (lf 69827176546398)) (node (lf 10847144912193109417990) (lf 1026937276964839556) (lf 8523604055) (lf 3260715))) (node (node (node (lf 110512261177481) (lf 105563585773596) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446959) (lf 7449731143) (lf 1080992019110461608)) (node (node (lf 954848892909928580) (lf 139653412798566) (lf 954848892909928580) (lf 954848892909928580)) (lf 135802505339063) (lf 981902380739747986) (lf 1007699)) (node (lf 6509830161) (lf 8523341871) (lf 53332555816989) (lf 17114603713)) (node (lf 26940786663433) (lf 127008023060679) (lf 53332622934096) (lf 3178821)))) (node (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 2951695233922430500872) (lf 109963377180726) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132503030833297) (lf 44535523123217) (lf 139104127590573)) (node (lf 120407060603027) (lf 4228341811) (lf 47834326425623) (lf 16577781975)) (node (lf 55528894275589) (lf 12953526449) (lf 121510733455517) (lf 3227913))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (lf 1062946280693858444) (lf 1695949) (lf 61029808365639)) (node (node (lf 3025491222364862709779) (lf 116561655005256) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148170899) (lf 132505178595529) (lf 13503584176538181550126)) (node (lf 6241361941) (lf 4362510365) (lf 9076770979996205891734) (lf 16846119099)) (node (lf 1026919682631049348) (lf 117111747322053) (lf 6510338139) (lf 3227941))) (node (node (node (lf 1122313) (lf 1572928) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 14832738501) (lf 9076870067985174806694)) (node (node (lf 46732801187861) (lf 139652339056726) (lf 46732801187861) (lf 46732801187861)) (lf 101167217803412) (lf 5839167571) (lf 62129856716849)) (node (lf 6375858209) (lf 35738356211759) (lf 8255168603) (lf 17114816703)) (node (lf 100616656707719) (lf 43435608825863) (lf 123710025162959) (lf 3211569))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 7449731087) (lf 68727060930661)) (node (lf 3691175955) (lf 9076653869361651925158) (lf 51132995510293) (lf 679987)) (node (lf 53330676293661) (lf 106115691372719) (lf 53332555767885) (lf 16175079617)) (node (lf 26391030841352) (lf 118211393151111) (lf 53332622835744) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (lf 101716168319113) (lf 1035945575462789254) (lf 123709890961569)) (node (node (lf 1140973575) (lf 100066832859176) (lf 1140973575) (lf 1140973575)) (lf 62126769446929) (lf 14027448463) (lf 62129722466349)) (node (lf 5838921751) (lf 106115288719541) (lf 50583239688212) (lf 2023603)) (node (lf 123708011454621) (lf 864796144299327662) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 119310502109321) (lf 55531914428452)) (node (node (lf 7674638247921714299016) (lf 138550679928886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855234388183685070992) (lf 44535388905489) (lf 1957999)) (node (lf 119859250946194) (lf 16845889723) (lf 51682885550102) (lf 8389615707)) (node (lf 95119098552453) (lf 55530505183301) (lf 123709890863261) (lf 3326223))) (node (node (node (lf 9597689991) (lf 3277179) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 5436448837) (lf 60480052543526)) (node (node (lf 10403111059) (lf 139651399532616) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 132505178579145) (lf 140203907735727)) (node (lf 8117288054694580748428) (lf 3557138461) (lf 123709622509769) (lf 8389615709)) (node (lf 30239321546759) (lf 125907571875973) (lf 6510338127) (lf 3211559))) (node (node (node (lf 9740205138888510980100) (lf 1867876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452239) (lf 8707854109071898083468) (lf 132506789404841)) (node (node (lf 117108525670547) (lf 139653010145376) (lf 117108525670547) (lf 117108525670547)) (lf 34088551858214) (lf 6107586579) (lf 62129789599792)) (node (lf 279240770828025870) (lf 8523358271) (lf 16846151899) (lf 140203773386943)) (node (lf 127005338427527) (lf 56630687883271) (lf 1144037465621479638) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 40136939708425) (lf 1859683)) (node (node (lf 113809185431687) (lf 117659019165736) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783081) (lf 16040845519) (lf 13429788193594314162220)) (node (lf 100065692762246) (lf 105565532897448) (lf 990910679573217476) (lf 1859795)) (node (lf 1351717) (lf 4362592289) (lf 68725718491165) (lf 3252619))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 8560262138234951729288) (lf 130307497435301)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 53331750363153) (lf 69826572574799)) (node (lf 51129237069845) (lf 4362559541) (lf 119311441649815) (lf 8255135803)) (node (lf 125905424130181) (lf 55530236715013) (lf 139103053717661) (lf 3293461))) (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 4228243471) (lf 7315497029) (lf 128108608413863)) (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557072917) (lf 123709085524113) (lf 1144046262788341966)) (node (lf 990879889489035404) (lf 11658630516849915559964) (lf 123159866671304) (lf 139105000063196)) (node (lf 56628540137479) (lf 125908377182341) (lf 8523604059) (lf 3162411))) (node (node (node (lf 92918464454789) (lf 2080894) (lf 92918464454789) (lf 92918464454789)) (lf 26941189333009) (lf 7449747535) (lf 128108474212521)) (node (node (lf 117110136348821) (lf 139653278580836) (lf 117110136348821) (lf 117110136348821)) (lf 279253416822489110) (lf 14698602707) (lf 16175145137)) (node (lf 4362346525) (lf 4228309039) (lf 1810525) (lf 17114833089)) (node (lf 1384489) (lf 118211393167559) (lf 53332690051153) (lf 3326269)))) (node (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 40136872591368) (lf 15436906723)) (node (node (lf 44533509398543) (lf 105565196386356) (lf 44533509398543) (lf 44533509398543)) (lf 106114751766697) (lf 1712209) (lf 132507057823917)) (node (lf 6107144219) (lf 483379) (lf 990910679573102740) (lf 17114783975)) (node (lf 55528894308389) (lf 12953575609) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 745549) (lf 1062975421309026468)) (node (node (lf 5570207763) (lf 131954281152576) (lf 5570207763) (lf 5570207763)) (lf 11289668611578937106450) (lf 101553901283135817486237712) (lf 13503584177088541540430)) (node (lf 6241394717) (lf 8389091381) (lf 9076798002144061571270) (lf 16980598971)) (node (lf 125906229436549) (lf 11953868503918762827780) (lf 1826911) (lf 3326241))) (node (node (node (lf 13355901063) (lf 1376296) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 14027432133) (lf 8781695141208057757862)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 101167217918100) (lf 8855446076609906933904) (lf 1974385)) (node (lf 4228128791) (lf 35738356244535) (lf 8255152219) (lf 69827176546366)) (node (lf 100617059377319) (lf 1630279) (lf 8523604047) (lf 3309867))) (node (node (node (lf 900812293645844612) (lf 109961632350236) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737416605737) (lf 5302181903) (lf 1080992019110232232)) (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107859607) (lf 1744981) (lf 1007667)) (node (lf 6510092321) (lf 96114251527134608856891438) (lf 68725718605909) (lf 16980517089)) (node (lf 26940786647049) (lf 118210990497927) (lf 436900847076114464) (lf 3227973)))) (node (node (node (node (lf 4630683653) (lf 3244381) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 119310502125765) (lf 55531981545509)) (node (node (lf 2951695242168969052172) (lf 117659958689846) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751733905) (lf 62128917192783) (lf 130307497500845)) (node (lf 120409073885339) (lf 4228341787) (lf 52232641372183) (lf 16577781943)) (node (lf 10773132750418941878276) (lf 12953526433) (lf 139103053766813) (lf 3326217))) (node (node (node (lf 4764852231) (lf 3342703) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 1794253) (lf 61029808365607)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 114912858284177) (lf 140203907735783)) (node (lf 88521223397525) (lf 8389140533) (lf 9076798002144061472918) (lf 1144052860663316666)) (node (lf 1368103) (lf 125907840344261) (lf 53332690001999) (lf 3260709))) (node (node (node (lf 40134925950983) (lf 1638472) (lf 40134925950983) (lf 40134925950983)) (lf 11745419407) (lf 15906480325) (lf 132506789404901)) (node (node (lf 46732801122309) (lf 125359358771296) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 6107603027) (lf 62129722499121)) (node (lf 4228079639) (lf 4362592311) (lf 8255135771) (lf 17114718431)) (node (lf 127005875314855) (lf 56630687899719) (lf 140202833862871) (lf 3244337))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 4058707078566841466894) (lf 62129722662989)) (node (lf 5838659603) (lf 9076653869361651925142) (lf 50583239802948) (lf 67076786634802)) (node (lf 53330676293649) (lf 140200686117047) (lf 68725987057749) (lf 139654890127584)) (node (lf 26391030824968) (lf 127007486173319) (lf 53332488618016) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (lf 6789194545579406164104) (lf 1035945575865442438) (lf 15101272273)) (node (node (lf 3154255887) (lf 105564391079976) (lf 3154255887) (lf 3154255887)) (lf 91880723694654925561987088) (lf 14966972615) (lf 68726792429645)) (node (lf 47832446984199) (lf 101717107974313) (lf 119311307530389) (lf 2056419)) (node (lf 123708011454609) (lf 1144019871287689390) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (lf 401453) (lf 8560262142083443769540) (lf 59380406452260)) (node (node (lf 7674638256168252850316) (lf 139650191573046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 62128917192781) (lf 69826572574823)) (node (lf 1286173) (lf 12550824091) (lf 423386199232135190) (lf 8389615675)) (node (lf 125905692598437) (lf 42336097181701) (lf 139103322218653) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3309947) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 6241787981) (lf 56631426072614)) (node (node (lf 14161207443) (lf 117661971955796) (lf 14161207443) (lf 14161207443)) (lf 3557187621) (lf 114912724066449) (lf 140203773452495)) (node (lf 990879889489084564) (lf 8389042221) (lf 123709622493385) (lf 8389501021)) (node (lf 56628540153895) (lf 125908377247941) (lf 8523620447) (lf 3227943))) (node (node (node (lf 92918464454791) (lf 1884262) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 1695823) (lf 128108608430249)) (node (node (lf 117110136283283) (lf 126459138850916) (lf 117110136283283) (lf 117110136283283)) (lf 34088551858198) (lf 14430150867) (lf 62129655382064)) (node (lf 423355958903881742) (lf 4228341815) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 127005875298439) (lf 12027664488512367419398) (lf 1144037465621479630) (lf 3195197)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 44535120453641) (lf 6913040483)) (node (node (lf 113811198713999) (lf 138549740404776) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 14966972559) (lf 13429788191944442740780)) (node (lf 117657878806662) (lf 105565532881064) (lf 990910679573217428) (lf 1859763)) (node (lf 29140078370853) (lf 35738356162593) (lf 105180088500219139439820828) (lf 3260675))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (lf 892973) (lf 8560262142083443769480) (lf 1062977070778040516)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 62127843385361) (lf 69826572574767)) (node (lf 2214830101) (lf 4362559517) (lf 118211661586583) (lf 13946306041455445753914)) (node (lf 99517413499013) (lf 55531042086981) (lf 139103053652125) (lf 3326229))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 5167947789) (lf 131407143297191)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 29140413874196) (lf 132505178546321) (lf 1144046262788341934)) (node (lf 2214813719) (lf 11658900736126495326236) (lf 1794139) (lf 2089087)) (node (lf 10846928735012546469894) (lf 954875284611965060) (lf 69825364418639) (lf 3195179))) (node (node (node (lf 110510650499205) (lf 92369446043676) (lf 110510650499205) (lf 110510650499205)) (lf 62125695688745) (lf 5436465167) (lf 132506789159081)) (node (node (lf 117110136283269) (lf 131956831289446) (lf 117110136283269) (lf 117110136283269)) (lf 105015777091751) (lf 14430134419) (lf 8892402629997261095088)) (node (lf 6509830173) (lf 69823216672815) (lf 53332555817045) (lf 17114734817)) (node (lf 26940786663461) (lf 127007486189767) (lf 53332690051105) (lf 3244351)))) (node (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (lf 483375) (lf 43985364631560) (lf 1876069)) (node (node (lf 26940249612297) (lf 138550545711156) (lf 26940249612297) (lf 26940249612297)) (lf 97318390276241) (lf 53331750412361) (lf 139104396091565)) (node (lf 10404369013426366930962) (lf 483355) (lf 1761367) (lf 17114783959)) (node (lf 55528088969221) (lf 12953575601) (lf 123709890977949) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3211631) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 745551) (lf 1062977070777794724)) (node (node (lf 3422740499) (lf 138551351017536) (lf 3422740499) (lf 3422740499)) (lf 12282405043) (lf 101553901350691461298487312) (lf 13503521126143398363182)) (node (lf 1946329101) (lf 8389091357) (lf 8191327264458147414166) (lf 17114816731)) (node (lf 810742502202318980) (lf 11953940561512800755716) (lf 53332690034775) (lf 3178789))) (node (node (node (lf 13356032135) (lf 1474612) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 14832771277) (lf 9076843046387410583718)) (node (node (lf 29139004465157) (lf 126458199326806) (lf 29139004465157) (lf 29139004465157)) (lf 828761849185206420) (lf 8855446076609772716176) (lf 62129856946257)) (node (lf 6375612439) (lf 4362592315) (lf 6241869851) (lf 69827176415294)) (node (lf 96218610196615) (lf 47834058006599) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 9887797121271134789636) (lf 116558702215196) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26941055115281) (lf 7449862223) (lf 1080992018976014504)) (node (node (lf 954862087519248516) (lf 139654083887216) (lf 954862087519248516) (lf 954862087519248516)) (lf 105015642742935) (lf 51132995625029) (lf 811091)) (node (lf 35736342732817) (lf 106115691405495) (lf 51133398294557) (lf 16980517057)) (node (lf 26391030841380) (lf 127007083520135) (lf 53332622934048) (lf 3260741)))) (node (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 114910844559501) (lf 125356540198966) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607913) (lf 53331750412305) (lf 1135039063399366860)) (node (lf 102265051635858) (lf 8254906427) (lf 51682885648454) (lf 16577650871)) (node (lf 10773348923201055662084) (lf 869299194036617376) (lf 123709890928845) (lf 3244301))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 1794255) (lf 56631493189671)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 132506252353743) (lf 132507192058063)) (node (lf 121506572230797) (lf 4362444829) (lf 9076798001593970114710) (lf 2072701)) (node (lf 30239724216359) (lf 112713432342661) (lf 69825498701911) (lf 3309861))) (node (node (node (lf 40134925950981) (lf 1736788) (lf 40134925950981) (lf 40134925950981)) (lf 16040452263) (lf 13758931085) (lf 128108608659657)) (node (node (lf 10182836931262867980292) (lf 126458870415456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34638307680279) (lf 5704933395) (lf 62129789829200)) (node (lf 6375530511) (lf 69823350956087) (lf 4501428942933745877018) (lf 17114718399)) (node (lf 127004935774343) (lf 47833655336967) (lf 140202833862863) (lf 3227955))) (node (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (lf 35737416572945) (lf 14027448519) (lf 62129722662957)) (node (lf 47832446984211) (lf 9076626847213796245654) (lf 50583239802900) (lf 2056439)) (node (lf 10625756967207516209168) (lf 140200686117039) (lf 53332555767837) (lf 139654890127552)) (node (lf 101716168335525) (lf 127008023044231) (lf 15101321433) (lf 3211591))))) (node (node (node (node (node (lf 141838207991812) (lf 3195211) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034123428) (lf 1646665) (lf 15101272225)) (node (node (lf 3154239495) (lf 109962437656616) (lf 3154239495) (lf 3154239495)) (lf 91882494582086001678942224) (lf 16040714439) (lf 68726792429613)) (node (lf 118209782145171) (lf 106115288719529) (lf 117112149942421) (lf 2056403)) (node (lf 105563922071696) (lf 1581121) (lf 51132995575837) (lf 3195139))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 7969930299079227113608) (lf 130307766132901)) (node (node (lf 7674638256168252850312) (lf 109964048269376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 53331750395921) (lf 62129856897103)) (node (lf 2214830107) (lf 16845856923) (lf 122610110881991) (lf 8523833435)) (node (lf 99517145063557) (lf 55531042054213) (lf 139103053717709) (lf 3227925))) (node (node (node (lf 11208302727) (lf 3342715) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 7315529805) (lf 60480052314150)) (node (node (lf 12013756563) (lf 123159530176596) (lf 12013756563) (lf 12013756563)) (lf 3557187605) (lf 123709085556881) (lf 140203773452463)) (node (lf 990879889489084556) (lf 8389042205) (lf 123159866687700) (lf 68727664902236)) (node (lf 56627600613383) (lf 117111747289221) (lf 69825364451415) (lf 3309863))) (node (node (node (lf 110510650499207) (lf 1966192) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 5436465223) (lf 132506789388489)) (node (node (lf 99516339626117) (lf 131956697071716) (lf 99516339626117) (lf 99516339626117)) (lf 30239925518358) (lf 14698586323) (lf 16175177961)) (node (lf 423372451980984334) (lf 69823216705591) (lf 16846119067) (lf 17114833137)) (node (lf 819750800968704134) (lf 12027736546106405347334) (lf 1144037465621446862) (lf 3244349)))) (node (node (node (node (lf 9798992004) (lf 3342667) (lf 9798992004) (lf 9798992004)) (lf 8560118009301034107016) (lf 44535120437257) (lf 194620404039779)) (node (node (lf 113261375774854) (lf 139649252048936) (lf 113261375774854) (lf 113261375774854)) (lf 106114751783057) (lf 16040714383) (lf 139104396091621)) (node (lf 1269787) (lf 1531963) (lf 972894631594852500) (lf 1728691)) (node (lf 55528357437477) (lf 4362477601) (lf 105181121531399715726917660) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 8560262142083443753096) (lf 1062977070778040484)) (node (node (lf 1812111379) (lf 125357211287616) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 62128917192721) (lf 69826438291535)) (node (lf 51129505521685) (lf 8389140539) (lf 122609976533143) (lf 17114833147)) (node (lf 125906229502117) (lf 46734412128261) (lf 8265136760400524181660) (lf 3244315))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (lf 4058562945784431820814) (lf 7315628109) (lf 9076870068535266394310)) (node (node (lf 29139004465171) (lf 138552693194836) (lf 29139004465171) (lf 29139004465171)) (lf 101716973625493) (lf 132506252353681) (lf 1080995317645164718)) (node (lf 4228128795) (lf 11658900732827557789724) (lf 6376104027) (lf 69826438225983)) (node (lf 10847144907794660253702) (lf 1026932878649892996) (lf 6376054863) (lf 3244331))) (node (node (node (lf 110512261111941) (lf 100066027552796) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622097) (lf 6375989319) (lf 1080992019110461640)) (node (node (lf 810733704834072708) (lf 138553901154406) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015777091735) (lf 14698569875) (lf 1007715)) (node (lf 4362346513) (lf 8523341879) (lf 68725987057755) (lf 17114734785)) (node (lf 22542605918217) (lf 113812943986823) (lf 53332555735073) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (lf 163831125229612) (lf 43985364615176) (lf 59930162520133)) (node (node (lf 44533509529617) (lf 105565330604086) (lf 44533509529617) (lf 44533509529617)) (lf 106114751766673) (lf 62127843434569) (lf 139104127590605)) (node (lf 102814874558611) (lf 1007675) (lf 52232641470487) (lf 17114783927)) (node (lf 55528894341157) (lf 12953575585) (lf 139103053766869) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 181425459019852) (lf 1892455)) (node (node (lf 5570224147) (lf 139650862661696) (lf 5570224147) (lf 5570224147)) (lf 12550840499) (lf 123709085573321) (lf 13503584177088541343790)) (node (lf 51129237020685) (lf 4362510381) (lf 9076798002144061571222) (lf 17114816699)) (node (lf 1026915284316102788) (lf 11953940565911115702276) (lf 69825498701915) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 1490998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 15906513101) (lf 9076870068535266164902)) (node (node (lf 46731190509573) (lf 138552827412566) (lf 46731190509573) (lf 46731190509573)) (lf 99517749035156) (lf 1728595) (lf 62129856946225)) (node (lf 6375612431) (lf 69823350956091) (lf 6376087635) (lf 69826371108926)) (node (lf 127005338443943) (lf 56630151028807) (lf 140202833862875) (lf 3178801))) (node (node (node (lf 86321394720901) (lf 117658213859356) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672361) (lf 6375989263) (lf 1941613)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 7010591510958326464662) (lf 51132995624981) (lf 811059)) (node (lf 53328528777233) (lf 140200686117051) (lf 68725718605853) (lf 16980385985)) (node (lf 22542538801160) (lf 127008023109831) (lf 436900847076114464) (lf 3293509)))) (node (node (node (node (lf 9463472261) (lf 3293533) (lf 9463472261) (lf 9463472261)) (lf 12483674284) (lf 119310502125705) (lf 59380406698052)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030800529) (lf 53331750395977) (lf 1080994217999302828)) (node (lf 119857237680274) (lf 8254873627) (lf 51682885648406) (lf 2056315)) (node (lf 10773348927599370608644) (lf 1613893) (lf 139103322218709) (lf 3244303))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 14631420108) (lf 61029808136231)) (node (node (lf 12013707411) (lf 131954818023496) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 123709085573265) (lf 132507192058031)) (node (lf 121506572181645) (lf 8389140525) (lf 123709622509781) (lf 68727732019293)) (node (lf 25841275035655) (lf 125908377215173) (lf 6510338135) (lf 3326245))) (node (node (node (lf 40134926016521) (lf 1753174) (lf 40134926016521) (lf 40134926016521)) (lf 12819226767) (lf 15906611405) (lf 128108608659625)) (node (node (lf 10182981046450943836164) (lf 131956428636256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 30239992635415) (lf 6107619411) (lf 62129789829168)) (node (lf 6375858199) (lf 4362592303) (lf 16846135515) (lf 140204578824415)) (node (lf 100617059360903) (lf 56629748359175) (lf 140202699612375) (lf 3309875))) (node (node (node (lf 112711552835717) (lf 138548935098396) (lf 112711552835717) (lf 112711552835717)) (lf 62126769446953) (lf 14966989007) (lf 68727060930637)) (node (lf 3691175943) (lf 9076653869361651826838) (lf 46734747664404) (lf 2023651)) (node (lf 106113677893777) (lf 140200551866551) (lf 68725987057741) (lf 139654084690112)) (node (lf 97318121824393) (lf 963883583378350214) (lf 123709890961617) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147247cc3db0a39 0xbfa47dc3e10b76 0xb6217bc2f70e06 0xbea0d6c0e7035a) (w 0x69c16c42ff856a 0x1c843aa48fd81ce 0x147a480c36f11ff 0x1bc427d490389b2)) (q (w 0xdf410f49058e8e 0x1bc43aa437786ee 0x1c542f0853286fb 0x191437b82e6920f) (w 0x242e1ed85229213 0xb8a486c5c51201 0x67410b836d037a 0x1e143c587b50f9e))) (q (q (w 0x243e00387830f12 0x2446381870d0ca1 0x1a7a489c6a50ea5 0x116c16b81a90342) (w 0x28a48ac70f0a0e 0x22e21f80810116 0x245e09d80bd0239 0x1d5448cc6f305c9)) (q (w 0x247637c851e9237 0x40c48fc2a705c9 0x248e26c84fc9243 0xb4a492c7150a6d) (w 0x14ea493c2d70406 0xfac29ac5350e02 0xf04287453b8bb2 0x1902495c0ed1253)))) (q (q (q (w 0x2104403492d8c1a 0x24c63b5886a925f 0x24d642c893390d2 0x218a49bc6f50c45) (w 0xc1c42c49398cd6 0x195249dc85710a6 0x24f61f8871903b6 0x214a49fc3f10ca9)) (q (w 0x219442f885b127a 0x216c429866510ae 0xfc429c493d90ca 0x250e39087509283) (w 0x1d424a2c2a70599 0x252628e89478de2 0x252e429830910b1 0x1d4a4a6c3b90a15))) (q (q (w 0xfcc29a494f8e42 0x254e1ae875492a3 0xca24a8c5db12a1 0x1c0c16949558e66) (w 0x54009894492af 0x92c12382e292b3 0x256e1dc85128497 0x25762b586770e95)) (q (w 0x20324afc71f0ea9 0x85c21b87d31046 0x258e0ec82fc92c3 0x3944b2c2b905a5) (w 0x11cc23c894892cf 0x25261f9800e88f3 0x1f524b4c1a105b1 0x14323eac2170f26))))) (q (q (q (q (w 0x1c5c17d496b89ca 0x25be26c84fe92db 0x188a4b8c2bd05f5 0x16ac28649738dee) (w 0x10ac229842c92eb 0x25e6117821e92ef 0xee42d480e30a25 0x25f615e800e92f7)) (q (w 0x25fe0ed871b0cad 0x87a4c0c1d305ed 0x19e4431498386fe 0x261e3068622930b) (w 0xbf24c4c7270ea9 0x13fa4c5c7010e1e 0x1f4c10b498d8df2 0x263e35287568fa7))) (q (q (w 0x46627781190ad1 0x264630686a50c81 0xbf24c9c37d0a3d 0xad416949958e3a) (w 0x19b414e820c932f 0x266e2af87109333 0x27a4cec5a912b5 0x1c1c3b2499f80ee)) (q (w 0x268e1ae82e29343 0x218c4d2c3bf0c61 0x1c424d3c18b0326 0x24bc41a49a98e72) (w 0x26ae35a892f886e 0xe424d6c18b03e9 0x26c60b989af86c6 0x1e224d9c05f1091)))) (q (q (q (w 0x1c3e789b5907a 0x18c411a86a0936f 0x26d440449b98c5a 0x17c24dac437000e) (w 0xf2c4dc49bb8afe 0x26fe41e8808937b 0x18b24e0c5bd0a39 0x1a5c31749c38d2e)) (q (w 0xafc3998710938b 0x272615382e2938f 0x32a3c8c7930f21 0x1bd430f47938572) (w 0x1c424e6c4fb1397 0x3844b249cf8576 0x2746070899692cb 0x87a4e9c19303e9))) (q (q (w 0x39c4cb49d58576 0x2766390874693af 0x1c424edc35d1391 0x36427e49dd8e62) (w 0x64c31149df8afa 0x227433c88a093c3 0x279626c851c93c7 0x17e24f3c737043d)) (q (w 0xe9c27d49e9895e 0x27b624985fa93d7 0x1e263c58789000d 0x1e2e16686f909f9) (w 0x20ea4d4c4eb1351 0x112c3a349ef8faa 0x27ce133839093e3 0x27d60f089d505f5)))))) (q (q (q (q (q (w 0xb424fbc0cd0a05 0x75c10f49f9856a 0x27f6254841493f7 0x27e24dbc9b7042d) (w 0x12a420849ff835e 0x1f3e3e782169403 0x1d92501c6f705c5 0x1bc43a34a0586a2)) (q (w 0x1bbc30f4a0789fa 0x202640484369413 0xb5a505c3a70821 0x9fc4e94a0d8e12) (w 0x28464c682cc941f 0xb02509c02300e5 0x1e411c40c7818e 0x285634c862e8583))) (q (q (w 0x1d5250bc39f09fd 0x15e427d4a198de6 0x1e143c180069437 0x1e162be85f48f07) (w 0xca250ec0f70a45 0xd6c1744a1f8576 0x1ad41ab89ee9443 0x288e3a88755049a)) (q (w 0x18c2512c2a705cd 0x1be42904a278796 0x28ae33c87469453 0x1c42516c3cb0a25) (w 0x2212517c4e9057a 0x2722442c89703b6 0x5b42fa4a3186b6 0x28d627285369467)))) (q (q (q (w 0xc9e19383250e21 0x1cdc0f3837f0ec9 0xe7c2894a37843a 0x28ee33b86de9473) (w 0x143a51ec023085d 0xd8c3aa4a3f89ca 0x1bdc3104a418ba2 0x96c0474a43859a)) (q (w 0x291637a864084b7 0x1a943a84a478a42 0x292e2c484fc9493 0x29361ba8379043d) (w 0x293e00580090219 0x14ca528c6c7043d 0x17542994a538bb2 0x13b429c4a5589d6))) (q (q (w 0x296638e810714af 0x190a52dc1830295 0x6dc1684a5d8c1a 0xbf252fc21b056e) (w 0xb62530c05300aa 0x121c3684a638316 0x299e119814a94cb 0x29a635786b112c1)) (q (w 0x1942535c6f50c89 0x1a9452e4a6d8c22 0x29c62e8890094df 0x1962539c6ef0c81) (w 0x29de3518a7587a6 0x105a53cc6790c49 0xbe253dc05f095a 0x1a8c3204a7d83c2))))) (q (q (q (q (w 0x2a06535852094ff 0x23fa541c6a30ea1 0xdec17c4a858ba2 0x14fc51a4a878e2e) (w 0x8401182d8946b 0x2a2e351864e9513 0x1472546c0cd14c5 0x248a535c3db14d6)) (q (w 0x1440f34a8f8b12 0x148217ac25905ea 0x94c4bc4a9187b6 0x25e6024865484a7) (w 0x240a549c6a51285 0x1c341684a958ba2 0x2a663898654952f 0x1a54dc70d05a9))) (q (q (w 0x175429a47918f22 0x2a7e2ed8534953b 0x1b92550c05f082d 0x79417e4aa3895a) (w 0xe061c08982954b 0xbe24c1c1b305a9 0x96417e4aa784ba 0x1ccc10f82b505fe)) (q (w 0x1c6c53e4aa98dfa 0x2aae38d82fe94fb 0x2492556c3f50859 0xd4417b49258bb6) (w 0x2ac63ab8aaf8376 0x1d92559c6a50dbd 0x9f44274ab58d46 0xa40a5484f84fe)))) (q (q (q (w 0x2ae63068644956f 0x2aee33b871f0e95 0x219a55ec7211481 0xbfa55fc8490502) (w 0x6da560c37b0e2e 0x13404f4ac3877e 0x12b44244ac5808e 0x2b262cf850c958f)) (q (w 0x2b2e34883bb0c59 0x292a545c3d31515 0x18443274acd81b2 0x10dc4df87f2959f) (w 0x19fc568c3b5137f 0x8cc0db4ad38cf2 0x13412d4ad58052 0x14ee2a1853a84b7))) (q (q (w 0x2b02063c325018d 0x150c4a843258606 0x28860818a2092a3 0x11e24fac71b13e9) (w 0x160c51944798b9a 0x1e3e3c780069583 0x1a3c3c787000d 0x1f2c10b40078f1a)) (q (w 0x1f2e3e682168f1b 0xaca10bc7d1042d 0x1f7c15947cd8fba 0xace3f082b28fa3) (w 0x10da3eec805086d 0x202c21b47df900e 0x201640684368fc3 0x183a21bc80f086d))))))) (q (q (q (q (q (q (w 0x20b430748079052 0x2036413860e9017 0x183a407c82b0c1d 0x210c396460f904a) (w 0x209e423872c904b 0x1f02396c8450e59 0x20fc3fd47c1907e 0x1e3641f878c8ff7)) (q (w 0x183a3eec83f0fb9 0x21043db460f907e 0x1f9642087e48f6f 0x1f2a3c3c8410f0d) (w 0x21043ef47cb9082 0x2036420880c8fbf 0x1e9a3ccc83d0f31 0x20f43dc47a7907a))) (q (q (w 0x1f1641e87c48f73 0x1ffa3f9c83d0fe5 0x20f43e647ff907a 0x201e41e88068f9b) (w 0x1fd23ddc8370f75 0x20dc00347f5906e 0x85e41b8216800f 0x1e823f0c8370fc1)) (q (w 0x208c3d547a19046 0x1fde41187f68f57 0x2052400c8231001 0x208c40f48159046) (w 0x1e3e411878e903f 0x1e8a402c8231009 0x1fbc3df47a38fde 0x1f263f787c88f7f)))) (q (q (q (w 0x1eb23cdc7ef0f35 0x1fbc3f547ad8fde 0x1ece3f787b28fd7 0xbda159c7ef0565) (w 0x2404547ef93ea 0x208e0c98a428117 0x1892414c35b1241 0x177421f482b8326)) (q (w 0x13a41e0800e8bbb 0x20b62cf850d0a26 0x20de19c833b10fd 0x132433383bf085d) (w 0x13241e1842e907b 0x40c172483f8cce 0x1952421c35b1083 0x211e0ed88458e36))) (q (q (w 0x29722eec5d70bb9 0x24824fac6a51562 0x1c241694a4386de 0x25b61c0896c9563) (w 0x2b5e264866d0859 0x148c27083dd0f11 0x17244024ad98a3e 0xa0c1c84adb8b9e)) (q (w 0x2b7e0d382d495bb 0x2b864c581d9001d 0x1442571c35b1131 0xb41684ae5873e) (w 0x297e52f82b715cf 0x52a574c7f10765 0x2bb616c8aeb95aa 0x2bbe31086ef0e8d))))) (q (q (q (q (w 0x2bc626e84db1369 0x17ea579c4a9082d 0x62c3114af5894a 0x13ec06686f505b2) (w 0x8d434f4af78a06 0x7040e389b695f3 0x2bf635186de95f7 0x62c57fc1bb03e9)) (q (w 0xadc52f82d29603 0xa5c147821e94bf 0x2c161a8839c9607 0x183435281c50c85) (w 0x2c262db8988960f 0x2c2e24d84a5086d 0x3a586c7270ab9 0x19ec36e4b0f81c2))) (q (q (w 0x2c4e38385389623 0x1b9258ac1c514b9 0x17d24aec5fb12ba 0x2c662b88b178b72) (w 0x1a3258dc8390d71 0x13f258ec8051062 0xabc1724b1f89b6 0x2c8e2b68b169643)) (q (w 0x15b427d4b259616 0x2ca62db85f4964f 0x7440fa4b2b8ada 0x27e2597c61b165b) (w 0x1be41724b318606 0x2cd602c81fa9667 0xd3c10bc2170fd1 0x2cde2bc8af4869f)))) (q (q (q (w 0x202594c5711651 0xd6c1c84b3988ba 0x2cf62d987549677 0x1d5a59fc1c50c89) (w 0x109a5a0c36f0b8a 0x3ac2864b4387de 0xfac4834b458b56 0x2d1e2d3894c920f)) (q (w 0x1d425a4c18f0c41 0x1bcc1714b4b9576 0x2d3e0e182e6969b 0x2d4603b806d0151) (w 0x1d525a9c30305f5 0x1ca42e28b5586d2 0x2d6635286dc96af 0x187a5adc123028d))) (q (q (w 0x1f8c1a54b5d8cf2 0x2d8618b8b5f8f1a 0x2d8e1ce837b0ef5 0x2d9633c857b15dd) (w 0x17e2592cb250bf5 0x2da65858b678b86 0x1d1a5b5c7231615 0xac1e74b6196c2)) (q (w 0x3ac0a5851108ba 0x2dbe2a0850c96db 0xe425b8c2ad0df5 0x1c543b24b7386be) (w 0x1aa40e0864296eb 0x8fc121875296ef 0x8fc121875696f3 0xb5c15a830a96f7)))))) (q (q (q (q (q (w 0x2d345bc4b7d85b2 0x1f5a5a6c23f047a 0x2e061448b7f8f1a 0x20425c1c01b0c49) (w 0x2e1e2598b858fba 0x2e2638c83f10a65 0xb4a5c5c2270d15 0x14da5c6c2b50606)) (q (w 0x19125c7c4e50a82 0x41c0074b918dee 0xba25cac1091727 0x1bea5cbc23f047a) (w 0x8fc1714b998626 0x2e7630686fa9737 0x2e7e34283ad1399 0x1a142218a090e8d))) (q (q (w 0x2e8e01f86449743 0x2e96121823d14b9 0x2bc25d3c60d0c41 0x2ea627e8503075a) (w 0x2eae23784750c81 0xeca5d1c03d1745 0x111c5c54bad8886 0x2ec61a882e2975f)) (q (w 0x59a5d9c60d0c3d 0x6545c14bb5822a 0x2ede24a88089707 0x2ee6224844f0c49) (w 0x20ca5b7c4e516dd 0x1ca43aa4bbb8faa 0x22ca5dfc357177b 0x23d25e0c7670ed6)))) (q (q (q (w 0x2f065e088b70eea 0x23cc45a876f11ed 0x113c30f4bc19782 0x2f161f8864e9787) (w 0x14425e3c60d1745 0x1a1c3124bc989ca 0x17e423587509797 0x186437d4bcd8b82)) (q (w 0xad45a946198e7e 0x2f3e24a841496a7 0x18925e8c031001d 0x9045da4bd38e8a) (w 0x2f5600c81f6976b 0x2f5e3b286bb0f01 0x2f6627285411281 0x2d4a5edc5c511fd))) (q (q (w 0x3b40074bdd8e3a 0x1394075851097bf 0x2bae5758b7c97c3 0x14d25f1c3510ea9) (w 0x57c2fa4be58b66 0x110c22389cc97cf 0x2f961e98be497d3 0x1ca43a94beb81ee)) (q (w 0x143c22c85b097db 0x110c223890497df 0x2014418868897e3 0x2fd641d86b497e7) (w 0x14f25fbc7ff1011 0x26da5fcc76505ea 0x15ec2fa4bfb867e 0x9a413987d297fb))))) (q (q (q (q (w 0x30061b0839097ff 0x300e35f81e10ca1 0x14e2602c7050ec9 0x301e38e83f30212) (w 0x1572604cbbf12c1 0x136c27d4c0b8252 0x303e399874a981b 0x304617286f312a5)) (q (w 0x1ad2609c0eb1719 0x13945c44c159072 0xfc42164b898a82 0x143c22c83ce982f) (w 0x11ac5c34c198a1a 0x14cc029810a9837 0x307e2c185f4983b 0x30862e085b71009))) (q (q (w 0x1d5a593c4db164d 0x19e43724c238d46 0x309e2b585f4984b 0x17ea614c4870ec9) (w 0x12ac2fc44a7894e 0x30b61e9853c9857 0x1c2c32a4c2f81ee 0x19e44e64c318a7a)) (q (w 0xfac21f49cd8af6 0xb5c56a81409867 0x30de072800e986b 0x1d1a61cc4e51255) (w 0xf442154c3b8e46 0x3945ef4c3d92ee 0x30461ae8c1097bf 0x30fe03384cd0859)))) (q (q (q (w 0x310621680250849 0x143a621c3d10849 0x2b9c1694c4581ca 0x311e022842695cf) (w 0x312629a80f705d1 0x1b41de84c5084d 0x31362af873a9897 0x313e1f981090a69)) (q (w 0x52a628c4ed001d 0x3ac1694c5380f6 0x2b5438782d698ab 0x316624086d098af) (w 0x1254208846f0bf1 0x2dce1378b7298b7 0x187a62ecba50721 0x2d9a62fc3a30d0a))) (q (q (w 0x2eac2fc4c61892a 0x318e02083e49757 0x21ea632c34110f9 0x7241714c678682) (w 0x72c1734c6986b2 0x11ac233864098d7 0xf4c2084bab9756 0x31761af8c5c98db)) (q (w 0x14ca637c6bb0dd9 0x8ac0cd4c718bbe 0x31d62c9843e98e7 0x31e62858c778b3a) (w 0x14c242852f07fd 0x31f6061812298f7 0x1d663ac83230e75 0x20263fc105039d)))))))) (q (q (q (q (q (q (q (w 0x320605280a7003e 0x23e2641c1790f09 0x3dc17b4c858de2 0x32262428404990f) (w 0x2bda645c59f0a25 0x1c6c5524c8d874e 0x323e1d38412954b 0x187a4bcc04712f1)) (q (w 0x17145604c918cee 0x325625485f89927 0x325e29b84850801 0x326635383d70c81) (w 0x326e1b185c5131d 0x104264ec1031205 0xf045614c9f87b6 0x1e0c3f883b49587))) (q (q (w 0x328e0b885f49943 0x32962e2816d0bf1 0x5b4653c5c51929 0x32ae48882f89953) (w 0x32b634981af0c5d 0x17e2657c4a90be1 0x32ce0b98cb18b7e 0x10da65ac6110c5d)) (q (w 0x2a9a65bc4950f5a 0x139429c4aa784c2 0x2b0e56185129973 0x1d4265dc05103d1) (w 0x11e423d4cbd8d56 0x32fe35583d508f3 0x10a2660c4e50a15 0xefc28549ed93da)))) (q (q (q (w 0x15145614cc38a8a 0x25ae29f896a9587 0x33164fc837504a5 0x32e2663c0e71305) (w 0xe9c2814cc98212 0x2c3e0738b0e9997 0x33362b785b50be9 0x333e2a7855709f9)) (q (w 0x1432668c6110e21 0x2f42669c50b005e 0x335616c82d30572 0x33660758cd78a22) (w 0x27a266dc2a70df5 0x16fc5194cdd82e2 0x30c0854cdf8b06 0x3a41e0851299c3))) (q (q (w 0x33961ad891e99c7 0x1b14673c3ed0c9d 0xc5c5b84ce98e26 0x1f603e814a99d7) (w 0x33b62ec84b70c11 0x26ba677c7191789 0x1c6429c4cf182de 0x33d611a81b499e7)) (q (w 0x14424a0c7191281 0xefc2874cf78c56 0x33ee2d5874a99f3 0x14e2621cc411885) (w 0x143a67ec537090a 0x143267fc50d08b2 0x5cc2fa4bef97de 0x340e13e83909a03))))) (q (q (q (q (w 0x14da682c72112a5 0x1a7a683c53300a6 0x5cc1c84d0988b6 0x18ba686c35b1a17) (w 0x16f46824d0f8d1e 0x13942a08b469a23 0x345625c842e9a27 0x2cea68bc1750721)) (q (w 0x182268cc16f0506 0x1a944a74d1b8982 0x144a68fc36f1a3b 0x13a42864d21877e) (w 0x34962748cf89a47 0x3a693c6110c61 0xfc432b4d299a0e 0xd741724d2b8e32))) (q (q (w 0x1b8a697c2a71a5b 0x341a698c283095a 0x9fc3714d3389d6 0x199c1df84249a6b) (w 0x109a69bc3eb0972 0x10042994d3988fe 0x34f60ee820a9a77 0x330269fc57b09f5)) (q (w 0xd441804cc1877e 0x350e27585369a83 0x18b26a2c70b0c59 0x33d6385863119ea) (w 0x1b926a3c5bf0a39 0xc026a4c74b0cee 0x167c2854d4b8e3a 0x353e0ed82fc9a9b)))) (q (q (q (w 0xb526a8c43b0bc9 0x1f140e84d53856a 0x12d440a87c69aab 0x356618282d29aaf) (w 0x356e18281a91aa5 0xb9a6aec06d084d 0xff46284d5f923a 0x314638c85350a6e)) (q (w 0x50e2d1807b0285 0xb426b0c2570da1 0xbe26b1c1a9056e 0x13642904d658e36) (w 0x35a6389864e9acf 0x35ae227854f086d 0x273a5ecc71917b1 0x1c4c32b49cf8e36))) (q (q (w 0xdb44b04d6d8d76 0xc40da4d6f86ce 0x191412481cc9ae3 0x18444234d738c82) (w 0x303e607821e9aeb 0x35de06980db0f21 0x35e627480e50f25 0x35ee25b84c1087d)) (q (w 0x8126bec91d05c9 0x81200fc029003e 0x31c26bfc02d0042 0x17e2638c71509d6) (w 0x18ca6c0c4ab02e2 0x197c6ba4d838d36 0x25362ce894c9aeb 0x1ee40828b4f0339)))))) (q (q (q (q (q (w 0x36163e987cf0f1e 0x361e131848f0d9d 0x41417380410a41 0x362e23383e69b13) (w 0x264a6c6c8050e59 0x2b7a6c7c5d106c6 0x4244b14d9181da 0x30e62a08c3892c7)) (q (w 0x364e0d380210415 0x147a6cac67915dd 0x29b26cbc7650b66 0x15f45194a6d83c2) (w 0x366e2e28a329b33 0x251c28f4d9d8afa 0x367e0d78a14928f 0x33e248dc36f1235))) (q (q (w 0x25726d0c4e50a82 0x368e14184af02f6 0x10425e2c6111789 0x116c1e64da58896) (w 0x1d94383853c9b4f 0x1c842de87509b53 0x36b620485f09b57 0x14426d7c6a30db9)) (q (w 0x115c3164db1877e 0x118411b869e88af 0xed43fa87e89b67 0x1c9c37d47e9869a) (w 0x36de22285909b6b 0x2f3423386f11381 0x29b638d8a6c9b73 0x1c342918a77128d)))) (q (q (q (w 0x1c6c17b82f901ee 0x14fc5644dbb8b7a 0x3344a24dbd89ca 0x6042658b509b7f) (w 0x2ebe36d8bae9b83 0x20f2660c5411981 0x150c676483d8a8a 0x332638e8cc899db)) (q (w 0x50a4b1c71d12c5 0x150469b41438302 0x20b62a2882c9a6f 0x2dca5cfc585173d) (w 0x1c545fc4b7382de 0x32fe2e68cbe97f3 0x134a5ebc71317ad 0x3d2269c4d50872))) (q (q (w 0x179a079c0f30016 0x195a07ac5e3087a 0x2fa226ac6530dfe 0x11145d045e3888a) (w 0x194e2c28bf08bcf 0x295a32bc497197d 0x64c4a24a578176 0x2fa60d08b309743)) (q (w 0x2fc62b68579086d 0x216a4f0c60d13c1 0x36cc0a549b39366 0x2b45d189b6997f) (w 0x7d4166823f0622 0x71415389c905ce 0x371611281f49b87 0x7d26e1c1c51b86))))) (q (q (q (q (w 0x4c1664dc7974a 0x370e0fb82a71b86 0xb743c8880b0df5 0x23fc1ee83db01fa) (w 0xb326e4c51d0a3e 0x7141734dcb8332 0x373e30987109b9b 0x3746188831305c5)) (q (w 0x8fc501ca030c85 0x18a41e74dd38486 0x2b926eaccff0062 0x2b9628e841109ae) (w 0x375e39787170e21 0x17ea6ecc6f509f9 0x19ec30f4ddb8ad6 0x14326eec6f50746))) (q (q (w 0x106e5ef85110836 0x377e38a84eb0a79 0x378621b857309f5 0xb9a6f1c7911942) (w 0x13ea6f2c0fd055e 0x2fea6f3c58513e2 0x2fee27e84fb0036 0x3726f4c2490d71)) (q (w 0x10526f5c7830f4a 0x27961ea89e508d2 0x12d26f6c223033d 0x17ea6f7c27704ea) (w 0x37c62c184ab02ee 0x23662e285bf11b1 0x147a6f9c5bf1929 0x17d26fac6210dea)))) (q (q (q (w 0xdbc4c94df791b2 0x37e608185d11327 0x37ee352836f0ead 0x212e0b681711095) (w 0x29463898a510cb1 0x37aa6fec57b0be1 0x2bc26ffc0fd020a 0x19fc27e85030752)) (q (w 0x16943a54e018e8a 0x1c542ed853c9c07 0x8f412486e29c0b 0x32f63788cbc9c0f) (w 0x2c72704c53f1a99 0x382e36e86e3044e 0x14d26acc2b51ab1 0x14d2706c05100aa))) (q (q (w 0x2582707c0450092 0x188c310844b0cfa 0x1c641f88a549c23 0x35761e08d5c9c27) (w 0x385639385c70ea1 0xf9a70bc9190ea5 0x17344b04e199006 0x12fc21f4e1b8b8e)) (q (w 0x387e38585109c3b 0x38862fc84450be9 0x187a711c49512c1 0x73a712c9610746) (w 0x2072713c78f0f8e 0x38ae6db8e298fc2 0x25825e2c65d1789 0x59a13ccb8704f2))))))) (q (q (q (q (q (q (w 0x197c3284e2d8112 0x10da717c61103b6 0x112c3454e319aee 0x64c30689e10c42) (w 0x1c240e982fc9c67 0x38d63a58c0f0dfa 0xb401481230291 0x8bc37640298016)) (q (w 0x1e0c3ca4149846a 0x38de3c787bc845f 0x1e243e987af1769 0x1f140e64bb58f1e) (w 0x17343ab41cd8f9e 0x38ee25486e29c73 0x1bec5d485531b19 0x20942de87569753))) (q (q (w 0x119c4da48258df6 0x16b42cd843e9b1b 0x38fe15c800e9c7b 0x190a720c2d11512) (w 0x390e0e282e70dee 0x215a519ca3310a1 0x39161a8837b1242 0x13b438e81070a6d)) (q (w 0x15ec3a588689c8f 0x64c1664e498ad6 0x393622a84269c97 0xee467f8cd30042) (w 0x19e431988629c9f 0x216a728c70d0cee 0x52a563c867158e 0x20642c64237846e)))) (q (q (q (w 0x6c431a4e538fba 0x1d4423486dc9cab 0xb2c3124e578d56 0x147272cc3a709fe) (w 0x202a72dc5cd07aa 0x39761ed83dd1aee 0x195272fc30513f1 0x2b46f54e6187fa)) (q (w 0x16ec2da88089cc7 0x399e12186b49ccb 0xbdc4b681d313a9 0x39a61c0876493ab) (w 0x353a735c3a11369 0x15ec6804d4f8e36 0x39be01084269cdb 0x3642738c3c10a26))) (q (q (w 0x6ec3284d91860a 0x38be38d8e2e9ce7 0xffa73ac57b09f9 0x196c3284e778092) (w 0x194402a864e9cf3 0x20243ff83e69cf7 0x18ee31d82e29cfb 0x7e273fc1c505c5)) (q (w 0xa9c73f4e81838a 0x3a0e0b885fa9cff 0x1d4c47f85cb14d1 0x3a1e2e285f09d0b) (w 0xba2744c68112c1 0x32ec17d4e8b86de 0x153c4b04cbb85f2 0x38663c88e189d1b))))) (q (q (q (q (w 0x287618083d31439 0x18b2747c71b0cb2 0x1bea6b8c62f1ae2 0x16cc4804e9189c2) (w 0x3a5607e851e9d27 0x148a74bc16b135d 0x40c6084e998206 0xbc05e800e9823)) (q (w 0x3a7650c82e29d37 0x382274fc15505d1 0x13946694e0989ca 0x5cc64a4ea18b3e) (w 0x10dc07d87909d47 0x3a9e15a82f89d4b 0x1882754c51b05d1 0x2582755c229045a))) (q (q (w 0xcdc3ea4ead849a 0xaac57d4eaf8656 0x2e444d14eb18552 0xcfc4b04b91838a) (w 0xe9c4f04eb3865e 0x3ade0c881fa9d6b 0x2a02117c22f00c5 0x1f3a540c3e3020a)) (q (w 0x3aee0cd8eb98f72 0x3af639185730e8d 0x7d275fc70305a1 0xd446434ec195f6) (w 0x2e447548e9c990f 0x7a25c8c1c506ba 0x1ada0ffc04703fe 0x1542004ea993de)))) (q (q (q (w 0x3b1635489609d87 0x3b1e33c8193174d 0x17c2764c56f14d1 0x3b362548ecb8b7a) (w 0x3b3e33e867b12c1 0x3232768c53f0a69 0x31cc30f4c8d8af6 0x1abc3a84c738c46)) (q (w 0x15cc6064ed38b82 0x7da76bc3a71dab 0x2e1425a4ed98c7e 0x3b6e31f81f8970b) (w 0x3b760ca83b10c45 0x3b7e0e383e31571 0x127c1d18bc30bf5 0x3b8e1ab8bec9dc3))) (q (q (w 0x3b962338cbd0a39 0x1bea773c311129d 0x16143a34ee9855e 0x258419a8e529dd7) (w 0x3bbe26586089ddb 0x1f3c778c1c30f11 0x3bd60e28d5e9de7 0x3bde391854f0e8d)) (q (w 0xbfa77cc6ad0f9d 0x8944b04efb860a 0x3bfe00987889dfb 0x3c0630683a716b9) (w 0x3c0e37182270db9 0x17ea782c7990f9d 0x1f2c3e14f078af2 0x3c2e22286e49e13)))))) (q (q (q (q (q (w 0x19fc3a384450db9 0x11a423784109e1b 0x3c2678481ce9e1f 0x1f4a788cf0d12c1) (w 0x244a789c36106ae 0x304278ac6a514e6 0x13646f34c118ba2 0x3c6623884369e2f)) (q (w 0x190a516c0e91459 0x1a945248f1b8dde 0x3c7e23589609e3b 0x2582790c1c51bc9) (w 0x70c6f54f238ade 0x40c48e88429e4b 0x15fc2534f278b7e 0x3ca60818d5e894f))) (q (q (w 0x190a795c1cb1501 0x2582796c245049a 0x1b9224ecb73093a 0x18346e14f2f845a) (w 0xe9c49b4dc38326 0x3cc60bd8d02926f 0x1b8a799c0db0f11 0x1040fc4f3588e2)) (q (w 0x1f7a79bc3e70072 0x3cdc42887fd0aea 0x345a79cc4d90a3a 0x12c443588510e9e) (w 0x3ce466787dd1022 0x9fc36f86e508d6 0x136427e84ff0892 0x3ce62338f349a2f)))) (q (q (q (w 0x3cee23a84690dc5 0x23fc3ab86ad069d 0x386a79ec86b177e 0x163c4a7832f0d5a) (w 0x3cec3ee881910d6 0x13fc2248f3d199e 0x3cf613f84d909fa 0x398a79fc33d1e25)) (q (w 0x240c28e8f41807e 0x19f470d4f4389b2 0x1d3c37186df0bc6 0x359a1abc35706c2) (w 0x1ffc06e8f37015a 0x178e21b88090f5a 0x4c7a2c19503f5 0x1bec3568b2e9e8f))) (q (q (w 0x1f2405a87271c2a 0x1ff440187870fbe 0x3cd2597c03f1e6e 0x2cbe28e8b2f1dca) (w 0x3cdc3fe80fb0f0d 0x240c28e8f39007e 0x3b9626c84ff0762 0x21ac1ab833f1e79)) (q (w 0x3cec3ee88190b1e 0x333c27f844904fe 0x1ae21abc4d909fa 0x12c41ab874d16e6) (w 0x163c33c86df0dca 0x201440888191072 0x3b946678f3b0fba 0x13fc27e844904fe))))) (q (q (q (q (w 0x740fd435789b2 0x3cdc6c58f349dcb 0x147401f87911006 0xe4279ac4d91206) (w 0xd46b34f39825a 0x359e0e383e303f2 0x2b443fb8f131c71 0x2f0c27d4f3d876a)) (q (w 0x11c435b4bc3875a 0x2e9c0f68a5d1572 0x2e94419883b1716 0x1fe41da8de09e93) (w 0x3d2e2a986fa9bc3 0x29740fa818f14d1 0x3d3e23889429e9b 0x1bea7a8c5cd0a3a))) (q (q (w 0x20742c74f538562 0x10d42c747e18fc2 0x119c2b688089eab 0x17e428e8e210bea) (w 0x3b5c1f34f5789b2 0x1f427acc803086e 0x8f40e843198632 0x1f727adc1f703f6)) (q (w 0x1040fb4f5d88de 0x67c10987d09ebf 0x1d2c38f87509ec3 0x238c3b988f49ec7) (w 0x7e410881d09ecb 0x3d9e7ad8ded033e 0x10dc7b4c7c91eb5 0x3db622185fa9ed7)))) (q (q (q (w 0x3d9a396c72d0df5 0x1e1c3c787c30f7a 0x3a046f681f69edf 0x1e3c70c87bd038a) (w 0x3d967b288f69ee3 0x3dce0fb8ded03f1 0x1b94136822516c1 0x5c2058ca096c3)) (q (w 0x3dde14186e49eeb 0x3cfe5ff8f3f0721 0x85c1a64f79977e 0x3dee31f8756842f) (w 0x3df64a1847112c1 0x10da7bfc78f0fa1 0x171c2e687211e2e 0x1f0c3208f5a9f03))) (q (q (w 0x8f44b087cb08ea 0x3c627c1c1f703f6 0x3c4c3aa87570aa6 0x9347be4f198f1e) (w 0xd327bec94311fe 0x290442c4f858422 0x1dcc4334f878aa6 0x3f41f08b2f1f13)) (q (w 0x207c3c187dd17fe 0xfc224858f1032 0x207e43488610a3a 0x2cbe40281331ef1) (w 0x19dc3b98d1710cd 0xe9c27e856b1ec6 0x21843a684d909fe 0x494597847107c2))))))))) (q (q (q (q (q (q (q (q (w 0x13f42248869103e 0xe9c1d889030a3a 0x207e5df84d909fe 0x207c597c33f1ef9) (w 0x112428e8859177e 0x207e26c84fd09fe 0x1ffc05a8b9d07cd 0x11c421b88090f22)) (q (w 0x345e01f89430e42 0x136427e8f87103d 0x3e1e3b48868903f 0x15cc7c5c86110d6) (w 0x3e3e64e88569f1b 0x219a7c8c03f1d49 0xe9c1ab8f938eda 0xf8443084d909fe))) (q (q (w 0x1da44348a8f1f22 0x240c42c886110d6 0x3e341d8851d0892 0x136427e84ff103e) (w 0x1984264842486af 0x3e3615687d2903f 0x21847c8c77710d1 0x21ac1928f8e9f2b)) (q (w 0x15cc68b88551f1f 0x240c07b83571f2a 0xec427e84490a3a 0xd5e26c84ff074e) (w 0x38541f386390df5 0x18a68bc4350aa6 0xf847bc8f6702ea 0x206c68b8ad10b1e)))) (q (q (q (w 0x1f043fd87bf0f36 0x1fc43fc87f70fe6 0x112465083b5016a 0x29020bac51d007e) (w 0x1f147b3481b8aa6 0x345e3ee88090f6a 0xf5420583db1036 0x147401f844902ea)) (q (w 0x154c4f2880882eb 0x254c3c48f751942 0xfc224817501fa 0x5d648184d90a3a) (w 0x740fd827f1f11 0x21844348175002e 0x5d42b98b2e82eb 0x136428e8449177e))) (q (q (w 0x328240dcf8b02eb 0x2cbe01f89e581f6 0x1f243c880fd1ecd 0x102c1ed84370f7e) (w 0x2cbe01f8b2f07aa 0x740fd827f1f25 0x206c2b98b2f002e 0x1474481817510d6)) (q (w 0x136427e84ff0892 0x37247b3417590c2 0x1c84568840b07b6 0x206e21b87c90f7e) (w 0x5c00e8ed91cf9 0x250c238881b0752 0x11243bb88690ae6 0x240c26c851d007e))))) (q (q (q (q (w 0x21840ba88591f1e 0x13fc48180f710aa 0x3dca0bac4d909fa 0x3d9a16fc6fb05be) (w 0x183c40587b50f92 0x2cbe61184d49037 0x206c37d85531a2d 0xb7a40dcf6f016a)) (q (w 0xb7e40587bd0aa6 0x7dc31e8f691015 0x345e19789609847 0x740fb4dc98ae6) (w 0x3dd41ed81c51942 0xea41ea89b49db3 0x3e3e14084b09ed3 0x3e5e13b868d0db9))) (q (q (w 0x3da43c8878f05bd 0x3b647ba84d90752 0xb7e224803f01fa 0x2a627ccc0fb0f05) (w 0x5d254cc65d0c22 0x1e4478c417586ae 0x1ba4373842486af 0x1b9e2f48e490efe)) (q (w 0x39f45ff863f1e99 0x1c7c3a88471100a 0xf4c3a68bbf0dce 0x1ba642c885b0ada) (w 0x109473e86370ce1 0x9fc372849308ce 0x1d9c72488670cee 0x216c374886b0e5e)))) (q (q (q (w 0x13cc2a3886910b2 0x147401f83d30a2a 0x15b42f4890309b2 0x38e2374c6150af6) (w 0x119c23885f9071a 0xe365df826912c2 0x3c661f081c112c1 0xe326aacd550f9d)) (q (w 0x119c659438d84e6 0x3e6e18b86fa9e9b 0x11241cf83a70dd1 0x102c16f881a8dd3) (w 0x136447c83a907aa 0x26c216fc03f0892 0x21642b68449071a 0x39f402c8eda871b))) (q (q (w 0x1b7c2498467084e 0x219c33b827f0dca 0x21ac39787671c92 0x21a442c885b071a) (w 0xe7c28a84f30a8e 0x17a401f83d30892 0x147416f857b0ada 0x38e21c6c90309b2)) (q (w 0x7423881f705c2 0x3b647ba8ca11cfa 0x3b9240dc03f01fa 0x9fc2594e49802e) (w 0x7465981fb04fa 0x1f745688811002e 0x23b276dc56d0892 0x2a6647388bf1532)))))) (q (q (q (q (q (w 0x39f21c6c6e90719 0x219c7b189f508e2 0x275c0db8775046a 0x1ba630a83031662) (w 0x1bbc33b8b490fa5 0x1d447b1836706da 0x1e3c5f884711c72 0x1ba442b80fd0f22)) (q (w 0x3dc42a886910a2 0x15ec2b6803f0ad6 0x240c26c851d0afa 0x11241d883a71266) (w 0xbda374c38d0af6 0x5c0fb81bb149a 0x2cc44ff818b13ca 0x215443188570606))) (q (q (w 0x147401f881b01ee 0xe3437482df1266 0x112426c851d1206 0x13fc0ba857b0ada) (w 0x263a0bac4d909fa 0x195216fcf1d155e 0x2f8c17d438d83ca 0xbea374c6fd0e3e)) (q (w 0x161c4da481b949a 0x1b8a4f2c0d70aea 0x2f524fac4711f2e 0x640fd4aaf8026) (w 0x27bc7334b498026 0x3d0c5a4827f04e6 0x3a74238824913ca 0x2b45c8835d0eae)))) (q (q (q (w 0x240c26c851d007e 0xd8c7bd4b91977e 0x9cc3e787c51eb6 0x645a481f704d2) (w 0x398a5eac03f0026 0x2e445ea8e398272 0xfc0ba8859177e 0x2e4648184d90a3a)) (q (w 0x21845eacf9310d5 0xf545c284169dcb 0x2d2413f8ee49ef7 0x26c0314f979e86) (w 0xd540e88bff03f2 0xf541f0816706be 0x1f0c4f2846708e6 0x4ac3c3878f0f2e))) (q (q (w 0x3e5c06b812f026e 0x136428e803f015a 0x19846b6412b9206 0x216464e812a826f) (w 0x219a5c8c1751722 0x9fc4358f978ece 0x1ddc4304f9d90d2 0x18fc1708f6a9f3f)) (q (w 0x15cc4a188ff08e2 0x7dc01f88690b0a 0x5d47a180130032 0x240c26c851d0586) (w 0x3dae1618b911f3e 0x3e8623384710db9 0x2e447b585891f29 0x5ac7bc4b918586))))) (q (q (q (q (w 0x398c056878f10b2 0xfc5c884fb0036 0x5d448184d90a3a 0x2e3442b4b918586) (w 0x3de613587ce9ed7 0x5d40668c9d1ed5 0x26225c8cb910586 0xe847b98f6905c2)) (q (w 0xfc3c787bd074e 0x3e8e48184d90a3a 0x28627d2c0fb06ad 0x7416681fb0712) (w 0xcdc7d28fa7802e 0x147401f84ff0892 0x3e9642a890309b2 0xcdc0fa82490f9d))) (q (q (w 0x2ffc1b187570596 0x36c06987890f1e 0x3ea47d284fc9f53 0x240c26c851d007e) (w 0xd5a7d2cbbf10aa 0x13fc19b84491f4e 0x2e447d2885886af 0x2d563948b549f4b)) (q (w 0x3e9e1128b7b0f9d 0x1d542388727086d 0x3aac7ba4fa98eae 0x63416681fb0dee) (w 0x3e9c7d483710f9e 0x13f427f844916aa 0x147401f87910f12 0x3ea27d3c90309b2)))) (q (q (q (w 0x3eae13483890faa 0x1d5c39384710fc1 0x7440fc4fad8eaa 0x1f141da840b07b6) (w 0xd8478987cf0fee 0x2efc19c8fab1f5a 0x3da41b389889f57 0x64c0c68ca1121e)) (q (w 0xfc15380fd128a 0x13fc22489030a3a 0xd327d7c4d909fa 0x36d27d8c625045a) (w 0xe9c1d08f691cba 0x7ea6dac0d309b2 0xe9c7b74baf975e 0x102c7d14fb38036))) (q (q (w 0x21527d1c4d90a3a 0x8b43454b919722 0x6447d74fb59046 0x3ec7d34faf928a) (w 0x1ab43ab4fb79206 0x102c1ed8f5a9f73 0x3ef604d822e9f77 0x243a5dec3671779)) (q (w 0x3e92487c2a7031a 0xaac7d34fa58eee 0x13fc0c983b1059a 0x64c4874fbf89b2) (w 0x3e967d28860921f 0x147401f8fab1169 0x13f427f84491206 0xccc7be4fab89b2))))))) (q (q (q (q (q (q (w 0x64c0c68fab0ae6 0x13fc224851d0322 0x3df27d5c4d909fa 0xd5c45a8573068a) (w 0x3eac16682ab0552 0x1124481851d007e 0x3df626c84fd09fe 0x3c644a185750699)) (q (w 0x1f143f18f5b0c7e 0x8f411287cf0f1a 0xb340fb81fb0552 0x147401f8191002e) (w 0x13f427f84491206 0xe1c7db8fab89b2 0x15cc2ae4f7d9efa 0x379c0ad84711012))) (q (q (w 0x21a439088ff1286 0x3df406d80d30f12 0x240c26c851d007e 0xd141b687ce9efb) (w 0x32747be4fb791fe 0x21525c8cfa51722 0x11c44024f7d9ed6 0x1bcc50c87510632)) (q (w 0x3c643e28f5a8633 0x17e27d2c1f70f9e 0x2e1c3ab8fc182a6 0x3f0e47d88f90c7e) (w 0x3f067d484671f81 0x3d6c3e187c90fbe 0x3e9413b82751f86 0x2c9c5bd857916aa)))) (q (q (q (w 0x645a481f709f6 0x36647a180130036 0x240c26c851d007e 0x362c58384b29f87) (w 0x3e8c23384431942 0x205c27d85f102ee 0x1e442be87851006 0x136428e803f1cc6)) (q (w 0x2c1e7e18903015a 0x201413b88391ccd 0x3ea423887290faa 0x7142bc87570eaa) (w 0x13ec5938b7b05c2 0x6c00c8b4903ee 0x5d47e18b070026 0x2e4426c851d1206))) (q (q (w 0x23ec47c8ad0960f 0x3c4c12487569f47 0x102c5bd834d03f2 0x39f440289610fd6) (w 0x15ec2bc856d17e2 0x3cf43f44fc396aa 0x2d547e1847107aa 0xfc0c8818d1f46)) (q (w 0x13fc4ef89030a3a 0x15ec7df85790ada 0x3e9a3f4c4d909fa 0xb3415583571f56) (w 0x147401f84fd0fd2 0x2fc21abc90309b2 0x3ea23f4c5791f82 0x17d42f881530886))))) (q (q (q (q (w 0xd5c6bb87e909f6 0x240c26c851d007e 0xb846e2834c86af 0x3b3470c4dc586ba) (w 0x6f423886b50af2 0x39fc4e487571f52 0x2ef44878fb71b8a 0x35dc3c4883b0fce)) (q (w 0xd5c07e8faf01b6 0x147401f8b0713be 0xd5e5c8890309b2 0x9b40fc82490dc1) (w 0x1aec3088d688dc3 0xb1437d490f8cb6 0xf6c7b4880f0aa6 0x6440c9878f1942))) (q (q (w 0x2c1e01f844909b2 0x2dcc7dd822f03f5 0x1e3c3e787c317fe 0x2e4601f87890f0e) (w 0x1e8421a85551c59 0x9f41c4838f1f4a 0x7dc0fd823d17fe 0xb341548b91002e)) (q (w 0xfc2248337160e 0x1f3c3708bc08713 0x15cc37d868d0552 0x3da4204880f0aa6) (w 0x3dd4650883307b6 0x6343c887890f1e 0x112426c81910326 0x7d478c8f348dc3)))) (q (q (q (w 0x1f3c1a6826d0aea 0x208c75587450d16 0x1f9c3e18fbb1942 0x1e443c487871066) (w 0xfc27e84ff0892 0x1bdc48184d90a3a 0xd323d0c2cd0552 0x3e943f185750ae6)) (q (w 0x7ec112823d0f1a 0xaa43d0801703ee 0x11241c486e1059a 0x147401f84fd09fe) (w 0xed22bac90309b2 0x20743ee87f507aa 0x1b86224858f1032 0xf6c3d0c805101d))) (q (q (w 0xf843074b0787aa 0x2c1c1da8ad10fe2 0x112437087430df6 0x2c1c402872c8dc3) (w 0x3ec2ba472d87aa 0x15d61ab81751206 0x1bec1958553104d 0x3cf638b83009b8b)) (q (w 0x3e9e13b826d0f9d 0x20227d5c44f0d19 0x3de27d7c5850ae6 0x199c31a4f7984ea) (w 0x5f47164fb78d1e 0x8f411781f69f7f 0x3f063c487cf1ef2 0x85418b8b9d03a1)))))) (q (q (q (q (q (w 0x3f0e1178f5a973b 0x3f161aa835f0f9d 0x214123822f03f1 0xcb409487cf02ce) (w 0x3f1e3c48fc502d6 0x3eca7e4c32510a9 0x215a7d9c3db0816 0x3f2e42c8855064a)) (q (w 0x35dc26c82c71b89 0x10c47aa4dc59cba 0xcac5ff8ec09eab 0x3d5470c878f066e) (w 0x3646e282cb1d83 0xfc06d8d771042 0x283a6e2c33b015a 0x1a2c3e7840d1c0e))) (q (q (w 0xcec19b832b1d82 0x20ac4f08bb91eb6 0x36427c8dc50326 0x35dc41988210f12) (w 0xfc06d87870f86 0xcac5c84dc5815a 0x2b406d82cb066e 0x2e4626c8dc509f6)) (q (w 0x111420b805f1f7d 0xc7c2c78215063a 0x37164108553104e 0x3b06122824702cd) (w 0x7d4120823f02cd 0xdcc7164fcd9d82 0x155408a43739f9a 0x3d6c02f817d06e6)))) (q (q (q (w 0x371437d82a90592 0xf541ed8e5d1f5e 0x1fb46bb84d90a3a 0x1e243d887af0f3e) (w 0x36406d87870f86 0x5f40b3437389f2 0x9067bc8241047e 0x21412781530135)) (q (w 0x7e2042c1f9045e 0x54404c47ed9f7a 0x3f040fa409982fa 0xc440b34dc595f6) (w 0x7d404a80911ef2 0x1bec611863d045e 0x163c2a98555058e 0x38b67aa8e190f12))) (q (q (w 0x89437d863d03e9 0x59a7dec34d104e 0x7d4048c0950122 0x1bec611863d045e) (w 0x308e18b8311062a 0x38b421982c71f7a 0x20847aa8e190596 0xfc05687890fce)) (q (w 0x26604c8ec09c5b 0x1e243d8808503de 0x8fc0be8bb4810b 0x4543e780851ef2) (w 0xb2403a86fb0e4a 0x1ec43d7879d031a 0x2192042c0ad0f12 0x2a6442d86671ada))))) (q (q (q (q (w 0x3de40fa8f350376 0x21ac431878907a6 0x1e1c3e18f5b045e 0x240c26c851d007e) (w 0xf8440780850666 0x15cc7d7846708e2 0x35dc1b98e2d0b0a 0x2b406d878f0f12)) (q (w 0x136428e8b91007e 0x7e2042c0d91206 0x1cac3e782410132 0xb2403a86fb0ab6) (w 0xe847dd8f69031a 0x136420584091cba 0x1e243d8879d01b2 0xfc06d87870f86))) (q (q (w 0xd147de4075815a 0x308c3c487e71b8a 0x10cc70c82cb058e 0x13ec03a8ca10862) (w 0xfc06d8d77010a 0x136428e8b91015a 0x3efa03ac0d91206 0x17c2aa82150622)) (q (w 0x3d6c5dc858f1f62 0xf6c1d389eb1f5e 0x1ec43cf84d907aa 0x3d52042c1930fce) (w 0x20ac4f08e190e8a 0x208406d80d909f2 0x3e140e840999aee 0x3d6c1178f7903ea)))) (q (q (q (w 0x2e4404281930fce 0x35dc41087870f86 0x1d406c80db0f12 0x2b428e803f06ae) (w 0x90626c85751206 0x64c5d3822d1b89 0x1e1c3e18b91010a 0x36c3c48d771042)) (q (w 0xfc1ab807501b2 0x15d448180ad0a3a 0x1d0437d437389b2 0x9045778617058e) (w 0x26427d819306e6 0x1e1c3e18b91010a 0x36c3c48d771042 0xfc1ab807501b2))) (q (q (w 0x15d448180ad0a3a 0x244117409989b2 0xc4418a89d303ee 0x21404c82a9173a) (w 0x1f0c5c880750326 0x35dc3c487871042 0x2b41ab80d901b6 0x136428e803f0aea)) (q (w 0x11146ab40759206 0x105c7ad827d04fe 0x3d0c00980191692 0xf6c7d984fb13ca) (w 0x2ffa042c4d907aa 0x1e3c7e38091865a 0xfc0568f43067a 0x26648184d90a3a)))))))) (q (q (q (q (q (q (q (w 0x26400d812b09f5 0x15d40568357010a 0x240c26c851d007e 0x1b74144408580ea) (w 0x3dc7e5886a8133 0x21403a83571206 0x3da44078f4a80eb 0x13f427f81930892)) (q (w 0xf6c26c82a7128a 0x7d40de87ce810b 0x906125824e8257 0x13f427f84491941) (w 0x154c18b8826862b 0x36c0c8894486e7 0x2e8404283148867 0x216219878f09b2))) (q (q (w 0x3de218ac23f0f9d 0x3dc40e2822f1ba2 0x1e2465084311c32 0x13643918c0a8ab7) (w 0x1bcc3a345758b12 0x1d23a0c2e30e57 0x36b427d4075993a 0xaac7cd872c8f3b)) (q (w 0x13fc26c8b071ed2 0x15b42bc8bf11aee 0xfc3ce83d509b2 0x1e7e26c89030a3a) (w 0x14743cf857b0f39 0x183c412479d89b2 0x1fc43fa832b0716 0x119c23883b50bf2)))) (q (q (q (w 0x3b6c00182ab11f6 0x240c26c851d0712 0xe2627c85790ada 0xe2401f80fd0109) (w 0x1e7426c851d1206 0x3dd475b408589f2 0x3e8c40743899942 0x1fac1a683170df6)) (q (w 0xb343fc87f7031a 0xc5e00182ab076a 0x7dc154823d1f49 0x6442198225059a) (w 0xc5c6508f750712 0xfc4ef84f9010a 0x1e7448184d90a3a 0x3d5a042c5790ada))) (q (q (w 0x2b406d878902e6 0x240c26c851d007e 0xc5e26c808509fe 0x4540fa8fcd03a1) (w 0x59a08ac2a90592 0x1bec413831f063a 0x8544124115822a 0x7e40fd81d10592)) (q (w 0x4540a98171045e 0x1f0c3c487af000e 0x203c08180ad0f0e 0x1e3c47d847108e6) (w 0x45628e803f015a 0xaa41648f791f85 0xb263c387c30f12 0x59c7d581710131))))) (q (q (q (q (w 0xc7c18e8213042a 0x20cc16486fb104e 0x1e3c40787890fb6 0xdcc37d4099815a) (w 0x4544078099054e 0x23ec233847108e6 0x35dc3c7831717e2 0x21427f80ad01b6)) (q (w 0x147401f89df0ada 0x2163ce890309b2 0x36c65084430be1 0x21427e84fb015a) (w 0x240c26c851d007e 0x2161ab80750f3a 0x35dc23384431bc1 0x13f427d85f101b6))) (q (q (w 0xfc3ce80850af6 0xd5c26c89030a3a 0x1d9c54c408580ea 0x647ce81fa8133) (w 0x15ec1ab8f430026 0x2140ba80750afa 0xd5c03a857b126a 0x5b422185f2822b)) (q (w 0x6c0568fb31942 0x5dc1174167807e 0x10c42218f710be6 0x3d0c0b38dad1942) (w 0x13ec28e801b007e 0x1d426c8903015a 0x21608a808502ea 0x13ec28e801b1e81)))) (q (q (q (w 0x366408ac4d91206 0x362c7038fb482cf 0x3f04401883313a6 0x1e443c78dc50fa6) (w 0xe9c11682ab0552 0xb342bc857b0762 0x64c27e84ff1046 0x8bc0818f5a8427)) (q (w 0x8b434586e30502 0x2784233847107aa 0x15e427c8bf11056 0x1e1c3e18d771066) (w 0xfc10980db01a6 0x64c26c851d1206 0x7ec7a48f5a8593 0x2e9c1168e32862f))) (q (q (w 0x8bc0b885f31b16 0x20cc4018193062e 0xc5e01f87870f86 0xc5a09bc13710c9) (w 0x34c6bb83570206 0x240c01f821301b6 0x13ec1d689eb0a3a 0x21426c80750592)) (q (w 0x8bc5d78ba6862f 0xc5c2f884af1b16 0x36c0c982c913d6 0x35dc419880301a6) (w 0xfc03a80850426 0xb2648184d90a3a 0x1a1c6c583331b89 0x15ec57789eb0be2)))))) (q (q (q (q (q (w 0x35dc06988030592 0x147401f821301b6 0x1d426c81931206 0x40c0e84213810a) (w 0xfc5c5882f0f82 0x9fc49a42c9847a 0x2e0c0fb860d0592 0x4c00c8f471dba)) (q (w 0xd5c2bc857d1e86 0x84c0ba808500ea 0xb2626c851d1206 0x13ec1d88d991e85) (w 0x5d404280750592 0x3632164c4d90426 0x4542f883b10aea 0xb242bd8b9f09f6))) (q (q (w 0x240c056851d007e 0x5d4042807509b2 0x1d9c46f40758426 0x16fc43480858ed2) (w 0x1dcc2df88e282eb 0x5d60ba88f711ea 0x84e1d083dd1ed1 0x10dc29081011aed)) (q (w 0x34c26c83a10426 0x1d2164c5cf0b92 0xe47af417582ea 0x35dc18bc1010a42) (w 0x13642e785c9086e 0x1d218fc3ad063b 0x5d60ba83578ba2 0x1b942f583390fc1)))) (q (q (q (w 0x333c19b8449163a 0x9fc79d84fd09fe 0xe2622586e486e7 0xb2456884738886) (w 0x15d62e480db1e76 0x17ce3f0844f1e15 0x13642e4857509f6 0x17ca2bac0d91e76)) (q (w 0x10da2f9cf3b0a9e 0xc5a1c4cb0b0712 0x1a2e6bb860f8596 0xdcc13f8f3b0712) (w 0x2fc21c4c5b509b2 0x3cec1c484fb0d16 0x15d426c837304fe 0x1d426c827f06e6))) (q (q (w 0x404290417582ea 0xe263bb88e286e7 0x15d63b587691159 0xe262ba8389116d) (w 0x5d403a85bf10d2 0x15d602d841482eb 0x5d603a85d102e9 0xec46b582ab0f21)) (q (w 0x13f427f8823059a 0x1a2e26c85cf0326 0x13640c98317063e 0x153c732858e863f) (w 0x208418f84fb1772 0x36c0698d770f12 0x64c18b868b01b2 0x5d603a84d902ea))))) (q (q (q (q (w 0x386218fc0fd0a41 0xb2429082e7038a 0xa9c26c81030b9e 0x10da2c7c4fb01a6) (w 0x1e7615587910b9e 0xed432381ef0829 0x93a3cfc7f91016 0x191a3d7c1f303de)) (q (w 0x173c75247b18382 0x2b343ce86e10a42 0x333c27e85850af6 0x12d23cec4d909fe) (w 0x10540fc826d04d6 0xf7402d8813037e 0x9ae56887df12c2 0x203a3e0c2c5062d))) (q (q (w 0x105432383b50fee 0x11a423a8035007a 0x1b8413586fb0a42 0x6343e083330e86) (w 0x15ec566879d062e 0x13fc66784fd0b0a 0x3e947c1426b89b2 0x1bdc1548345047a)) (q (w 0x5c16681f703f6 0x161413580010322 0x136427e84ff199e 0x1e762c2831c84d7) (w 0x1c4c30886bb1cf1 0x91c0aa809a8f83 0xf9c0fa80630a42 0x1f4c6e28fc11eb6)))) (q (q (q (w 0x1e3c1658333068a 0x1e1c3e187830f2a 0xed42188443089a 0x35dc3fc88030592) (w 0x9ac26c80d301b6 0x5d413584d90c1e 0x16c209424780ea 0xb2c3ce42c987ba)) (q (w 0x1d4135824709f6 0x1a2a123c4d902ea 0x64c5cf8317063a 0x5d403a84d9048e) (w 0x11d43c8879e848f 0x148475280fd08d2 0x16143a186e10df6 0x13fc4a28ccf0af6))) (q (q (w 0x36242198acd09fa 0x191a135c4d9054e 0x173c7d7431d838a 0x34c345c7890c1f) (w 0x13641538d8904d6 0x1d4135858f0866 0xa9c6c4843302ea 0x2722135c24709b2)) (q (w 0x1f4c0de89d3047e 0x34c19983450f1e 0x36241358193128a 0x5d412382a70866) (w 0x102c7b3417589b2 0x2d4123c5211522 0x24d2135c3b50f22 0xc4c3e8440b8ba2))))))) (q (q (q (q (q (q (w 0x1f1c3f8826b0006 0x20143ee84370f7a 0x13f427f8449199e 0x3d822c7c5cf09b2) (w 0x11a42ba479d8f7a 0x1fdc40283b508de 0x1400083170f3a 0x13fc66784490b1e)) (q (w 0x5d403a84d909fa 0x44407d80b88aeb 0x5c04881fa8173 0x1f8405c8791003a) (w 0x173c2248805086e 0x13fc03a8ccf0aea 0xdca048c4d909fa 0x1fdc3de411187ba))) (q (q (w 0xf420a8f73076a 0x11bc2348521006a 0xf429043738002 0x1ef41ee805b1ee6) (w 0x41b9880515a2 0xdcc048840a86e7 0x13fc66784fd0892 0x16fc26c807502ea)) (q (w 0xf8c79b409180ea 0xb240808ded0a42 0x34406b89e5062e 0x1f7c3f087bd0ffa) (w 0xb2627c84d9100a 0x17ca1f1c0851ec9 0xf8c13f82c90b0e 0x26d21f1c54f0b9e)))) (q (q (q (w 0x102e2e485cf06e6 0x2b43de87c7048d 0x102c56d837315a2 0x91e2e485cf0036) (w 0x216434808510d5 0x21413f8473048d 0x136443483e309f6 0x2792042c8690712)) (q (w 0x1744042438981a2 0x16fc048817500ea 0x3da473e408580ea 0x210c29081c5055e) (w 0x136408185cf1442 0x102c15780b88123 0x28840e180908173 0x13f427f8449199e))) (q (q (w 0x3b641f3409189b2 0x2e43fe80030752 0x14841b987e10fbe 0x112466781030b9e) (w 0xe26c84fd09fe 0x2c8205cc65b0c59 0x5c0fb43e381fa 0x11ce6f28791003a)) (q (w 0x9fc5a48f391bd5 0x6c1098e188aeb 0x163e00984168b0f 0x11147b28deb0132) (w 0x161c27d82c90712 0x6ec0e181c50aea 0xf4c1ad8a2107c6 0x24d426c81030a42))))) (q (q (q (q (w 0xc2e885cf0b92 0xb263e088f28133 0x3dca04cc09910d1 0x15d60e183898072) (w 0x4140e183890a41 0x6d21c4c7b70f0e 0x9fc372479d8d32 0x1f4604c80848f3f)) (q (w 0x2e23edc07502ea 0x88c5c040b98c22 0xab43dc8b971ef2 0x362418b85751e6e) (w 0xe243fe85870426 0x3e9a3f3c01b09b2 0x15d479b82ad0f72 0x161c10987fd1b12))) (q (q (w 0xe2600d84d90712 0x15d60f5873d0fb5 0x1fd66f28aaf01b9 0x7ac03a85bf0ae9) (w 0x5e47b684368aeb 0x1fde00d8deb0f22 0x84411282291659 0x200c3f287c90696)) (q (w 0x398c29083e70ffa 0x2086115819e8fcb 0x20960f585bf00e9 0x148401e80351ee5) (w 0x4a40968162904f 0x238e18188568253 0x8fc09448fb85b2 0x1eac06e83350f1a)))) (q (q (q (w 0x7e43da87bd0446 0xe401d80411ee6 0x1418b81010a42 0x8bc7bc809a8077) (w 0x398c7b78789066a 0x26e056815502ba 0x203437d87250fc9 0xf9c06880b10ffa)) (q (w 0xec04d85210b0e 0x91c22183a1089a 0x136400d85cf0b92 0x7ac0ba808500ea) (w 0x1eec23788268077 0x3743d287a90fba 0x21aa04dc0050002 0x9b4372415d8eda))) (q (q (w 0x3b942c3c6dd0d72 0x1bec73e873f081a 0x398c7b380b10a42 0x1f9640288391bd6) (w 0x1f9400980191eb5 0x3ebc3dc87c5100e 0x161404d85d10b9e 0xec27d85890a9e)) (q (w 0x1d40ba84d9010a 0x1b8a01dc82503d6 0x1f0445987e584ee 0x203645788b71162) (w 0x236c46e87c111bd 0x1f94413c86b0ee2 0x6f41b287d3101a 0xf8c2048de90376)))))) (q (q (q (q (q (w 0x102c56888391bca 0x173c2e8801b15b6 0x1d40ba88250b92 0xec081852103d6) (w 0x6ec41347e589b2 0x173c2e887e71bca 0x148403a88590b92 0x209426c803b0206)) (q (w 0xe223f3c1eb02ea 0x17242e78b6101a2 0x112c22181030a42 0x1d441280990fca) (w 0x7ac0ba803b09f2 0x1b7a1c4c7e709b2 0x1cfc3e985871bde 0x2c41f186fb06ca))) (q (q (w 0x1c945b847e59072 0x2d246f784168fcf 0x209c42c480d8026 0x1f4c40680dd0fca) (w 0x70c0de8e7d0fce 0x20443fa8de90376 0x1f743d388071072 0x16242c28faf15b6)) (q (w 0x17442e780990a42 0x153c41281750206 0x136401d838909f6 0x37b201dc1eb00ea) (w 0x1ea418b8d670f76 0x5d426c80dd1bd6 0x1dbc433409983d6 0x21621c4c85910d6)))) (q (q (q (w 0x5d43d4c8551ed6 0x1fb23ddc0cd03d6 0x11340ac81610ab6 0xba454885210886) (w 0x1d426c81030816 0x2a040f58175155e 0x162427d81c51bca 0x37945408aaf1bd6)) (q (w 0x5d426c87bb038a 0x20943e8803b03d6 0xee0f5817500ea 0x39f20b0c57b1245) (w 0x13641b982131db2 0x11360f5817500ea 0x21842adc77110d5 0x1eee01d816110b2))) (q (q (w 0x1eec04285bf0005 0xec0f5817500ea 0xe0f580750ba2 0x1fda01dcf210131) (w 0x2661f182e90386 0x398a3ddc3410005 0x1e7c77247d18202 0x1d412384430896)) (q (w 0xc27d882502ea 0x203a123c4d903d6 0x67c37d81f50c7a 0xcbc19f874317fe) (w 0x11bc7d788050f72 0x37ac73180b10a42 0x153c001817509b2 0x67e2c281eb00ea))))) (q (q (q (q (w 0x9a413985cf1b91 0x67c406cb490fcb 0x91c2a785850136 0x7ac0ba807509b2) (w 0x3c9204dc7bb0006 0x6c1ad8a2107c6 0xc0ba84d909f6 0x91e3dd809b03d6)) (q (w 0xc0cf81c31441 0x203412387bb0136 0x7ac03a82470b0a 0x26e0f583570006) (w 0x1fcc13586e10a41 0x10dc3de87c701f6 0x173c56d840b1012 0x333c27f817506e6))) (q (q (w 0x1614547816100ea 0x7ac26c809b09fa 0x5c3f281fa833f 0x13f42c284ff003a) (w 0x7ac03a80030136 0x26c048819f09b2 0x2460f5800300ea 0x110c06883730fed)) (q (w 0x15f42fd84fd09f6 0x16ec0ba84d902f2 0x2443ed80750b6a 0x1cb204dc00303d6) (w 0x16f4568844d0162 0x37fc04c83530a42 0x13f427d809b0036 0x1d42da85bb09b2)))) (q (q (q (w 0x24404281750fb6 0x35a204cc00303d6 0x2304479865d0d76 0x110c1d0844b0f3e) (w 0x23bc1e986110132 0x6c6ff803b0a42 0x5d426c84fd09f6 0x16f447b88e9010a)) (q (w 0x7ac03a80030fb6 0xe04d80910aea 0x37a44778e0b0591 0x23dc47481bb038a) (w 0x11ca01dc8051072 0xec3fa84ff06e6 0x17ac2bc8bf10f5a 0x16f42da809b0006))) (q (q (w 0x24404287db0b76 0x5d403a84d90aea 0xd4290400383d6 0x298c577403583f2) (w 0x8fc79b403b8cf2 0x3b7c08081290a42 0x25843ff8789010e 0x3dfc37d40859012)) (q (w 0x3bdc30e8617062e 0x63c04240878ab2 0xcd44048789062e 0x1d40ba80870b9e) (w 0x2e7c06b80d103d6 0x136427d800313d6 0x85866a 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,54981420556329),(3,220453289377796),(15,6789194545579405975685),(20,8117549279416625111173),(26,26297162157924637863100423),(29,55617266090229096805867612),(58,756656420283916329),(62,8117490718327281188997),(66,309512818325312509679153422357),(69,4422080338314117699579800034803847),(92,1085497268072390852),(99,100067639189659),(121,116560313417877),(122,139653010940118),(136,47834259333127),(138,28413151353713248478396437),(140,9224371956933029240979),(149,119685796211885209341468708),(155,9408924955616275120230),(161,8301958157414907936913),(164,8892402627796626940069),(174,16175079550),(176,563003285574426644),(179,29319919527919615060901909),(186,756652571858739241),(214,828761848849604741),(230,17531416839961858464342022),(255,1035925232752582793),(265,27204041057644087159070738),(267,4575080792545045086236),(279,2656412220204165152772),(283,8744747577974843482260),(288,33247747683392912806502438),(293,30239925592079),(297,105015844151461),(301,13825794191),(316,18611017558423014092934938014148599854),(345,15089697890763104739346),(352,8707655931444088512657),(367,55617339886213690410459230),(378,105014636109975),(379,855785096552431766),(383,9076653869361651949718),(394,1783460090947706924),(395,391858250309730311),(396,2576098779594782961546606078746642),(398,495452588557656105),(399,391858252256043027),(402,1148524020133961878),(403,1108009767241474203),(423,4575053767648745979932),(443,140200686117036),(446,69825297276990),(448,140200551833772),(452,8456634432),(454,74357498236005667501957255),(497,47832917008403),(525,66498779337646440900370566),(537,382836208453361669),(539,224306412503116),(555,8560320698774741164228),(572,38387453479846891496267846),(590,240187571441019951737509085201),(595,563003284902903825),(617,1080987069898621072),(618,1071984270166769830),(666,999917878962077846),(669,1013428127551529110),(685,15101075582),(707,906210194089666827543739220009),(711,360328106927628293),(750,140202833862860),(753,9318076589950828299747797665677641274830341971972),(755,68726255394893),(761,37480869804611960045961244),(775,14610384308564430348373),(780,37782953708079925550268453),(797,4095641109555126394930),(809,68725181653069),(811,572019280922140745),(837,309513725241047173775690350596),(883,42208060003422844681815239124746739797),(884,75866884406893704238850142),(917,68726725247027),(928,4612172457768839995430),(940,138555311210687),(961,213856219611140),(962,436900846605959197),(963,216055242866692),(964,218254266122244),(965,414377898519330836),(966,213858904293420),(967,222652312633348),(968,224851335888900),(969,7748447747163028619411),(972,3252489),(973,3350793),(974,76473302878739515617616004),(975,508966136890007593),(976,3763586205431351590988),(977,3350799),(979,3252501),(980,81368155865140),(981,3318037),(982,3350805),(983,33247747647359167246745609),(984,495452588557590569),(985,3350817),(987,3219749),(988,3252517),(991,3350821),(992,1148550411634647206),(994,3252519),(996,3350823),(997,216057927548972),(998,14646976032994075500562),(999,217707194990636),(1000,3209967671400791711748),(1001,222105241501740),(1002,224854020571180),(1006,213861052039244),(1007,216060075294796),(1008,37480242601799905253621788),(1011,563003834994483255),(1012,1010197459030734808591603654679),(1013,3350845),(1014,108902321440319556095613549205903391113220),(1015,8523251547150365327510),(1017,3252549),(1021,3187015),(1023,3252551),(1024,3318087),(1026,222657145061452),(1027,218259904036963),(1028,217709342736460),(1029,224307217989731),(1031,222108194734179),(1034,3318097),(1037,74356059178275094828253334),(1039,72846304040972138493558980),(1040,10773389486384832880644),(1041,486444288650321940),(1042,53332153114665),(1044,47833118335029),(1045,486444289657053225),(1046,9335065928324669931654),(1051,138548934615093),(1054,8892362091552025682056),(1055,72846230253995843654844549),(1056,47832917008434),(1057,47833118335026),(1058,8560329705973257527462),(1059,8560329705973257527465),(1061,85771571437601),(1063,1080943079768596521),(1090,8523260544995784310824),(1132,139652338819167),(1137,106115288703030),(1148,463922444504809545),(1149,869294244891885622),(1150,828761848581169285),(1151,69827377741886),(1152,69827377741879),(1153,51682885672982),(1154,563009333223923780),(1155,9408812373322977894601),(1156,463909248217432086),(1157,463922444504735766),(1158,69827377766455),(1159,1148550411634647238),(1160,1071984270166614182),(1161,572024230469492798),(1162,72544293892951421138411689),(1163,102265387180181),(1164,67624126308374),(1165,69825297047574),(1166,51682885394454),(1167,34088551882774),(1168,47832917008437),(1169,50583374045204),(1170,9408852906269715611798),(1171,815249400431542409),(1172,7969952822025367224453),(1173,7969952822025367494789),(1174,60480052568134),(1175,201766424133708),(1176,16980123774),(1177,12953043068),(1178,8456732736),(1179,454910297179234340),(1180,128106594902116),(1181,101709120978984),(1182,8338387735762541396008),(1183,74357498236005668642955430),(1184,8523368657784919367830),(1185,69827377872990),(1186,30240126828564),(1187,572017632124526614),(1188,968384434159108228),(1189,101716972797992),(1190,8302007727800893153481),(1191,69827377872958),(1192,9408852905719019782279),(1193,572024229194113079),(1194,1139515171880190106),(1195,135802035544212),(1196,30240126607365),(1197,8117540287063462060180),(1198,76473781971622239651889184),(1199,137997232881726),(1200,3320765255823988736044),(1201,7932928714643804070023),(1202,101167217746067),(1203,117110337872019),(1204,828761848849703060),(1205,1013430876867567764),(1206,9408668240540568223894),(1207,47834460618772),(1208,9076653869361651695763),(1209,55529901023268),(1210,9335025395928627650708),(1211,8560262140434176327816),(1212,9076843046387410083975),(1213,7969952819276588228755),(1214,100617327526020),(1215,8781695141206178586793),(1216,7010591510958125162646),(1217,8449437547608159715461),(1218,125352715100269),(1219,56631627382820),(1220,69825297342526),(1221,950360688727212182),(1222,46733808001044),(1223,572019281996005438),(1224,572019281996062790),(1225,572008835561480214),(1226,7932928714643804045462),(1227,101167352160404),(1228,72845197092194933510815880),(1229,9076816019291618558130),(1230,7969952819276588228756),(1231,53198639728292136364343429),(1232,9408947493956988068030),(1233,571992890495352870),(1234,8560320698775009566884),(1235,70126036425347033955901477),(1236,9076816018191838306482),(1237,33854018585810625662386222),(1238,90712930852902),(1239,69823350833184),(1240,69825498456112),(1241,109960826789897),(1242,3320765255821304053764),(1243,2140029502323630850052),(1244,76171182117838041390874820),(1245,563003286044147789),(1246,623994323909329235074650570885),(1247,178676679950412),(1248,572010484829143110),(1249,9335097462319832735940),(1250,9335097462319832735908),(1251,9335160511064274591891),(1252,34088551882790),(1253,59380406575172),(1254,4612194980717128228932),(1255,9224412492627606724791),(1256,828762948898103443),(1257,454892702644117542),(1258,77076031591943567811354774),(1259,828762948898103429),(1260,69827377856604),(1261,571992890495377446),(1262,9335160511064878760114),(1263,436895898602479645),(1264,463926291520200745),(1265,8855464076159572877366),(1267,140204578291884),(1268,508960090515308561),(1269,454914145604223049),(1270,574464934056645516158470684704),(1271,201764276387884),(1272,563017029805252677),(1273,97311141642272),(1274,7383104139014794921884396546482217),(1275,81919790981188),(1276,101167352160420),(1277,1040433780048076967),(1278,508960089106333704),(1279,1031425482020004013),(1280,508960089106333764),(1281,495452588020785190),(1282,9408965512754617892927),(1283,563009333223923732),(1284,67627213692996),(1285,454910296977907782),(1286,138000857333908),(1287,4169419059958408093734),(1288,382843355278901268),(1289,900812295524917382),(1290,9335097462319832473764),(1291,108307600261140),(1292,69825297104947),(1293,436895898602676292),(1294,609126650398519927660924878935),(1295,1126004372998119578),(1296,47833118335014),(1297,314473646348514927369418973228),(1298,30240126844950),(1299,8560320698775009263749),(1300,47833453846550),(1301,563017031214735452),(1302,8449599696438547423365),(1303,9224480046622218576019),(1304,35737819324454),(1305,85768417296476),(1306,9076811516241478590614),(1307,631423777755100320911433457798),(1308,990910679572709445),(1309,130299712094256),(1310,70125667467947571225600133),(1311,972895731307806868),(1312,69827176357953),(1313,69824827285557),(1314,60480052420678),(1315,495452589698629654),(1316,572024230469492830),(1317,562996688168656916),(1318,106115691372716),(1319,14362534021),(1320,77077544414117043620905126),(1321,74357239914028594649227462),(1322,9076811514592278274246),(1323,9076770979995400183955),(1324,972895730301067411),(1325,8302025731200729120908),(1326,60480052568102),(1327,1026923531727184040),(1328,9076694401758298259591),(1330,1144046262788087982),(1331,8117346605888185802900),(1332,38387490413869084560539692),(1333,463922444504735782),(1334,8781695141208258961583),(1335,572019281996062758),(1336,69827377684535),(1337,67627347927110),(1338,9076870067985174544455),(1339,9076838540034976899143),(1340,563012082606833700),(1341,508946894631018513),(1342,8523251547150365376687),(1343,131398552535110),(1345,131400163344478),(1346,69827377684542),(1347,9408708773487305965734),(1348,101167217582213),(1349,9076843046387409870919),(1350,101167216762901),(1352,463918595878494230),(1353,572025879736934494),(1354,69824827531286),(1355,124806919266468),(1357,1022418282630906004),(1358,8302021240249378193558),(1359,9408852906269715513494),(1360,360328106927792145),(1361,508966136420106257),(1362,8523224525002509566087),(1363,9076874545743393079471),(1364,76473819184913246393303190),(1365,8523251547150365401238),(1366,70126220906302428157116551),(1367,22542538678277),(1368,138001058799764),(1369,572019282331623472),(1370,9408965512753543889007),(1371,8117310574342186369157),(1372,56631627399206),(1373,139102985871469),(1374,69827377684545),(1375,131951059410985),(1376,68725987065885),(1377,557139516457718221803860828308),(1378,6494006103054195196039),(1379,131954818285649),(1380,9335065929974743187604),(1381,8892375604550803497161),(1383,9076870068535266418886),(1384,30226466255621554296102916),(1385,309519165997544756919897989124),(1386,125355601207437),(1387,72846082639502610793832584),(1388,14647138180724011745284),(1389,222657480679500),(1390,508942496181780497),(1391,6789217068525546537093),(1392,63777626210742464689619076),(1393,900819985864597567),(1394,544757998046121431976292982854),(1395,101167217918085),(1396,14315051745353585434628),(1397,564567155918577178165346803860),(1398,564567155623429272985993978004),(1399,563009333827960868),(1400,3136320334185749331972),(1401,508960089106317320),(1402,508960090381459488),(1403,6789217026189180969028),(1404,1080994217999302821),(1405,31131979875570177766735876),(1406,131399223705648),(1407,91812442480676),(1408,91820294275113),(1409,106115355779217),(1410,869295894964731967),(1411,30226798351064124178899015),(1412,69825498669118),(1413,1837530776884428881),(1414,4685896383670841393178),(1415,99516339626118),(1416,508967237811044429),(1417,9261373529272213880982),(1418,495452590638030889),(1419,53332488708128),(1420,53332421115933),(1421,14905536726140107472942),(1422,37480722248671019093557292),(1423,50583642480660),(1425,53332421550112),(1426,15053052124237375643680),(1427,53332421550148),(1428,572010485097168925),(1429,572010485097603104),(1431,70126220825214540153864254),(1432,106115154485412),(1433,45633893752854),(1434,75319768064036),(1435,508960089911697440),(1436,887303695062114436),(1437,35737819283488),(1438,122604070322238),(1439,463924642386993193),(1440,69826371133495),(1441,65289669037080275546341511),(1442,9335025395928627847325),(1443,9335025395928628043977),(1444,26391030702085),(1445,9335043363041425858654),(1446,69822679752751),(1447,247725470047715335),(1448,62871559003799854209179781),(1449,9076667383459068944534),(1450,8523595835),(1451,8523620411),(1452,572019282331623504),(1453,66498963696978244131766412),(1454,563012082607079492),(1455,2361444478803599786012),(1457,623994323614019177216954728608),(1458,4612194980717128228900),(1459,53331683303456),(1460,15053052124237241376800),(1461,15053106181727964635217),(1462,564567156693471051243937071261),(1463,990910129817329812),(1465,4362461201),(1466,9408965508355497582782),(1467,508963389318750249),(1468,69827176046639),(1469,69825296998447),(1470,864790645533081748),(1471,167679415926828),(1472,33852284393686771224117264),(1473,486444287844851717),(1474,33853465129440271045066768),(1475,33853243727977340482420752),(1476,1040453574143418569),(1478,106115154485396),(1479,9076798001594171465878),(1481,968374535333134468),(1482,118209782145156),(1483,30239858483222),(1484,67076786634811),(1485,247725470584791078),(1486,727939271502280641183897411590),(1487,68726255427661),(1488,454893802491289620),(1489,56631425687559),(1490,56631627227183),(1491,59380540940324),(1492,11510708177673530382704159784512483238466725920772),(1493,463924644199129120),(1494,11953868506667541897220),(1496,105007051849766),(1497,59380540940356),(1499,14610258205025279508553),(1500,55531578957860),(1501,200664764760108),(1502,69825297080375),(1503,69825297129531),(1504,69277554966592),(1505,454917444139106381),(1506,9076870067985376272585),(1507,56631627014151),(1508,990910129817288852),(1509,563005483322286116),(1510,572024229395554336),(1511,436892599463755784),(1512,108312969494662),(1513,563005485000196132),(1514,15100526704),(1515,631425591586592153365460287678),(1516,1040449725718405270),(1517,69827377766462),(1518,7932969250889076744342),(1519,117110136283270),(1520,8117535783463230546077),(1521,105011884277854),(1522,972895727079120967),(1523,436899745617936407),(1524,869295345544569001),(1525,972895723387936791),(1526,69826370846779),(1527,623989487689483388551901184148),(1528,1837521980522930254),(1529,33853944789827131569438764),(1530,15053047628335000698926),(1531,179776191578188),(1532,5172633490890096238072543470485671),(1533,2535529007116386538568810882023430),(1534,563003286044188704),(1535,1819489987478298665),(1536,571992890025566240),(1537,74357830281905344559374511),(1538,9408947493957323702462),(1539,7969961829224622252167),(1540,314465183056012789434441646124),(1542,50583642480708),(1543,1139540462862188716),(1544,69824827367479),(1545,959372835784401053),(1546,14905473675745324285998),(1547,70126220906306276918108296),(1548,68916741670855888258367620),(1549,33854018531762482197364752),(1550,609133602681357536392912232594),(1551,563003286043754525),(1552,1824027674583752780),(1554,563012082606932016),(1555,121502545199136),(1556,77078245480477032680317118),(1557,436900845800652817),(1558,9076798001593969721415),(1559,9076798001593969074199),(1560,609136625549340423124380074134),(1561,981902929958609095),(1562,564555368375268550273622294676),(1563,959366236432547972),(1564,968391031363379333),(1565,68726725247067),(1566,574473094970082794893887996036),(1567,72846340893919642727358599),(1568,8560262142083443769477),(1569,574473094970082798742581878982),(1570,7969952822025031950483),(1571,65289669010057028514799751),(1572,67103352950434537419497510),(1573,7969916788280344584325),(1574,1144052860663341242),(1575,8191327264457543311495),(1576,8523395679932774531204),(1577,8117490718327281189009),(1578,959367887847833757),(1579,8412665656650008526989),(1580,1144046262788169902),(1581,436892599463739424),(1582,463926291318824992),(1583,563005485335814217),(1584,53331616145440),(1585,12027664488512367419431),(1586,1035913684591624257),(1587,1026906485336866881),(1588,463906499438460975),(1589,463901001544548359),(1590,109406776270916),(1591,77077913394053208803508400),(1592,1148538315999994054),(1593,88255311515560969450618884),(1594,1013431426489106636),(1595,123709890928846),(1596,8302007727800893161668),(1597,122608969900183),(1598,119859250946199),(1599,727939573918184966781059522583),(1600,515044718053547161499015979150),(1601,436900846606229533),(1602,553999385324347465),(1603,828762947890700311),(1604,1035950524204638342),(1605,9335065929974743072916),(1606,55617265986633110162939977),(1607,454910296508121096),(1608,130298906689604),(1609,69827377766429),(1610,508960090515644448),(1611,4990042280206309504225034221305990),(1612,508963389319012425),(1613,572019281996030017),(1614,51682885673015),(1615,463918595744276548),(1616,30225949719762040749342724),(1617,53332622934033),(1618,69825498578973),(1619,572019281593180192),(1620,572019281593180189),(1621,609138438975003851867372839078),(1622,8892375604550803300525),(1623,508960090515800137),(1624,53332153073696),(1625,53332153073729),(1626,1062977070912282788),(1627,10219933115482406223945),(1628,9076770979996407218326),(1629,609136019573626447386241253544),(1630,572019281391935567),(1631,72544293960510360868069524),(1632,1031445275377049801),(1633,8449622216635707965641),(1634,7121303501148066848945),(1635,8449437547608159789189),(1636,7969961830873688367239),(1637,454914145604149268),(1638,563003285842878496),(1639,52232909922324),(1640,9224480049372071608498),(1641,990910679573217413),(1642,887310293809660038),(1643,66498779337637093843304582),(1644,66498779337637093843378310),(1645,549493036112338997),(1646,62128917299217),(1647,68725987008541),(1648,100065961238662),(1649,8117540287063193264261),(1650,35737819324438),(1651,74357719601440902302261449),(1652,9408884439714182586569),(1653,53881573171255),(1654,8302025743298712903840),(1655,8781695141208057897161),(1656,69823350833169),(1657,8523368657784919343254),(1658,70126147096801536703266948),(1659,71637304411861567680061588),(1660,8449581680390569533588),(1661,1139548160517644445),(1662,9076770979996205965462),(1663,972894631594926228),(1664,53332622934081),(1665,292768063391268881),(1666,572025878461554743),(1667,9076798002144061571207),(1668,1080994217999245484),(1669,53330676531248),(1670,53330676473904),(1671,9335137996365948010660),(1672,4686035998007800373303),(1673,1139528917520589001),(1674,72846340893922941463986312),(1675,37782252628212986168066092),(1676,62126769496081),(1677,68010268698602297154412704),(1678,572025879736934462),(1679,572025879736934455),(1680,8449599696438547783828),(1681,990910679572709523),(1682,8449581680389965119635),(1683,1044962122512498852),(1684,74357129233564152391417988),(1685,8781695141207319584934),(1686,571992890495352854),(1687,571992890495377430),(1688,508967235931873297),(1689,9076798003793396162695),(1690,508967236401635369),(1691,8892362086054467592393),(1692,67405584369311056089612424),(1693,4990042282019735149658621567631494),(1694,70126220762165797121491079),(1695,563003285440184388),(1696,9076622340864584368191),(1697,9076798003793396162710),(1698,1062977070777917636),(1699,53332153090118),(1700,9335178522157738754096),(1701,7932955736241568268438),(1702,9335065929974743187652),(1703,8523224525002509721750),(1704,1144037465621381325),(1705,828762948898160788),(1706,30829748465705265861550086),(1708,100617462030484),(1709,1031424932129874068),(1710,65289853509024612403519621),(1711,423386197419933718),(1712,1144046262788145329),(1713,1031427131354554537),(1714,8523251547150365376678),(1716,9408911461862038323398),(1717,1837528577726980174),(1718,9408924972660920205478),(1719,38386715538020300621275180),(1720,71335183677961894102401192),(1721,88859848212345678522023942),(1722,1040457421293019305),(1723,1842018980395655174),(1724,959366236768223379),(1725,123709689569481),(1726,423386197889835030),(1727,6789194545579406041221),(1728,53332622778385),(1729,8449626711987856973988),(1730,16617114660564635238629881849370001412),(1731,131957436235919),(1732,391858251249369095),(1733,12027736547755672788998),(1735,69824827367446),(1736,7859137233649826865285),(1737,70124486754712069675851909),(1738,563012082607030308),(1739,631424986976139899957829845014),(1740,53332622876701),(1741,69825498677277),(1742,69825498619933),(1743,9335097462319832539309),(1744,1031442526463664276),(1745,9335178463332792803345),(1746,490936345016475718),(1747,1067469673342738564),(1748,631423777755100336306609701014),(1749,572025879535558743),(1751,131399223705680),(1752,8449599694789079015572),(1753,131957302001805),(1754,21103259213192929372145870189560504326),(1755,105181121517887267174752284),(1756,4685909891720273322016),(1757,571985728915503451014106456151),(1758,1139534415213011092),(1759,81917307691044),(1760,8301940153461960220805),(1761,3800484172986658922534),(1763,3800484168587807080484),(1765,454892702778163205),(1766,463901001544704022),(1767,9224480048822248685746),(1768,3959873574),(1769,463901001477644326),(1770,576945348160505239364827390100),(1771,9408979012556504359090),(1772,54432000286740),(1773,121502545084448),(1774,508962288800735305),(1775,9408839397120100843670),(1777,20771215885574268217015515326938398724),(1778,47832447107091),(1779,563017029335531597),(1780,13503584176538181550119),(1781,1918587496001439842308),(1784,563003284634443793),(1785,508960090045882400),(1786,3984951635166512840726),(1787,1144031959606591520),(1788,8523538487),(1789,572019281996005431),(1790,563003286044188752),(1791,26296165952668867930267652),(1792,309519165997522238921827844102),(1793,1139548160517742749),(1794,9408852905719624155286),(1795,62127776063527),(1796,1139534415213011140),(1797,307043285955912527111399260236),(1798,999917878961823879),(1799,999917878961578119),(1800,279804977871408416812245041188),(1801,8523409192380991725769),(1802,69826371084375),(1803,572017629976780822),(1804,30830486416546749686530052),(1805,38386900045993434027507756),(1806,1013429776953213073),(1807,1022438075987951764),(1808,53332622811168),(1809,240187571441019956135555612716),(1810,2190750330704319398414422263578668),(1811,30829305680793252013326340),(1812,191870819483724),(1813,307037240588872628475169177628),(1815,1071983720276615337),(1816,27203967239144242988359686),(1818,626468994619155837600761454742),(1819,161079661477892),(1820,3431328597536392921092),(1821,508967237542551600),(1822,139103053660317),(1823,99517815898244),(1824,828761848245461126),(1825,495452587550908438),(1826,1148524020670062645),(1827,999917878961954963),(1828,37936372719621),(1829,454892702778335252),(1830,66801121450496542247518344),(1831,65289853518034010883276933),(1832,7231929911395786563693),(1833,29017651170518961356374044),(1834,8707908163811694452869),(1835,572024230469533775),(1836,3984951630218375274549),(1837,572004986935435337),(1839,100617462030500),(1840,74357498236005668642668679),(1842,1783478785128718412),(1843,13503521126143398363185),(1844,77078245480485829779841196),(1845,222854899623056136557652131844),(1846,563003286044188737),(1847,65289669010057028514783365),(1848,66498890031625530464845957),(1849,9076870068535266394151),(1850,563003285440184340),(1851,963883583378350217),(1853,9076870068535266394247),(1854,30830929165428868883472390),(1855,463904850171043881),(1856,463901001410486280),(1857,53332488618001),(1858,314474553411819013518439956524),(1859,69825498677328),(1860,309519165997544756920166334510),(1861,69822679662614),(1862,28715419661567709145317420),(1863,4827785482278566801817606686490711),(1864,549493036447842323),(1865,122604070346807),(1866,423386199232012307),(1867,69823350833181),(1868,51682885550135),(1869,108312298430598),(1870,572008833883758630),(1871,427876053151957025),(1872,9335065929974877429893),(1873,508960090515644481),(1875,9076653869361651949734),(1876,38085295888475773427105836),(1877,6778798125),(1878,33551012259561783922475052),(1879,224854490390574),(1880,31131795439656287464644612),(1881,4612091385279905538094),(1882,3800484189480675614761),(1884,161082346160172),(1885,17531343052985563626119172),(1886,68726725238869),(1887,135802035544228),(1888,423364206113587226),(1889,1035941177416278183),(1890,279808000370424894123485380652),(1891,4612194981816908029993),(1892,2576175538225075449395465706487852),(1893,572010485164728400),(1894,4685981954812607651913),(1895,34156176249234388490338350),(1896,8302034750498370273430),(1897,572024229798355023),(1898,68725584339012),(1899,563005484866117705),(1902,454917444138770437),(1903,463926292795170823),(1904,3726683708984293662752),(1905,69826370871355),(1907,69827377872955),(1908,549493036112338963),(1909,563017030879060045),(1910,2535538913054847694324837827067948),(1911,68010268698602296885641361),(1912,14646962515047495122948),(1913,143617668984422448746939432964),(1914,3800452665381587591190),(1915,68726725271643),(1916,14610393325660497461292),(1917,9076653868811761819798),(1918,3320765255823988760622),(1919,1787940598146211846),(1920,4612194981816908292169),(1921,62129789599789),(1922,145689183371308),(1923,436895898468458528),(1924,30829748429675369062522886),(1926,563017031214809165),(1927,52232104517700),(1928,2535603291982257528956823393386540),(1929,1819524072808636460),(1930,572019281995808830),(1931,563017029469773901),(1932,2089311044680134223620899460161575),(1933,67627347927078),(1934,572019281996005414),(1935,33551012273072582468943916),(1937,309514329703916443748513726508),(1939,53332152950839),(1940,51682885427238),(1941,56630687752199),(1942,56631426015279),(1943,62127776071725),(1944,436884902143926289),(1945,14647097629632178044934),(1947,98531217785703672605704233),(1949,62128782958640),(1950,9408695262138332397718),(1951,122106193546838133239447581),(1954,454889953395015685),(1958,436896997912928321),(1959,572025878461669447),(1960,572025877991931983),(1961,549493036112371731),(1962,12839492374438441771036),(1963,14610258207224705490976),(1964,8275532634131037903363990971015174),(1965,88859811120683203371794438),(1966,1751952487889862727),(1969,9335115471763895337054),(1977,88255274414892394825711620),(1979,508966136890007569),(1981,18611139275166276793192966460316712968),(1982,106112804634676),(1984,15053115190025522962517),(1987,17114603644),(1988,16980385904),(1989,8456732768),(1990,1819484489450373164),(1991,6815169430293048153002001983479849),(1992,15101075580),(1993,17114603632),(1994,12953026656),(1995,17114833008),(1996,1751948085346484228),(1999,16980123744),(2000,62129655373895),(2003,1783487578738401321),(2004,15053115172981817532478),(2005,13429788191944442880044),(2006,2576173057811192995662985037332508),(2007,1783494178157273166),(2011,9335137994714801275044),(2012,572019281391763503),(2016,1460477107318442163061161361195012),(2018,217707664891948),(2020,1148524020133707828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x371a043ceab0695 0x1c9404340919e32 0x2c473e860d0df6 0x1fac29080dd000a) (w 0x202421b87d10f4e 0x1bec0588dea8133 0x3bdc30e8617062e 0x173c04c409b8ab2)) (q (w 0x7ac03a81750136 0xec44f58b9f010a 0x248c00184d909f6 0x5f40448162810b) (w 0x24c04b81628113 0x224550805f03f2 0xd2c10a8311173a 0x1e8c3e487eb0f66))) (q (q (w 0x14842378f591cfa 0x136400280ad015e 0x1bdc2c280750a9e 0x18940c7861f0c1a) (w 0x15ec2c484f90e8a 0xc0f58175010a 0x1e942e787dc8113 0x1d145c1808901ba)) (q (w 0x16242c280750a9e 0x2140f581750006 0x924122894e8113 0x1c845bc81f50127) (w 0x7e420686e4812f 0x3b743068f5a8133 0x37400080130032 0xac404887d2815f)))) (q (q (q (w 0x188439f86870df6 0x85404340918c1a 0x1c945cc41298c1a 0x2440c7812912c2) (w 0x1fac2908e7d0c1a 0x153c21b880501f6 0x161403a85cf000a 0x136404484ff074e)) (q (w 0x7ac0ba80850b12 0x1dbc42c41298006 0xe247c7858682c7 0x40430e85211e6e) (w 0x20e44088edf062e 0x20143ee87ff0f12 0xe9c1d884d91012 0x153c09485cf0006))) (q (q (w 0x22427f858500ea 0x7ac042857b09b2 0x1bec15880868253 0x3b9c3e940878c1a) (w 0x7d414082251cce 0x25c7ad81d100c6 0x148405a86fb0c36 0x1c8400280871cfa)) (q (w 0xaca043c8051072 0xc5c30d86fb0626 0x1e6c3f580870f22 0x17343908f810f92) (w 0x13fc1d883a70252 0x153c2c485850112 0x5d403a84d9010a 0x18a042c00303d6))))) (q (q (q (q (w 0x29740fc824d1e62 0x178c3ea80050382 0x1e9c5ff833f01ba 0x27ac19783b10f32) (w 0x5847328437100a 0x16ec2da857b1a7e 0x2e7c0ba807509b2 0x7e2043c1eb0006)) (q (w 0x1e645ff8b7300c6 0x3c64404880512c2 0x148423780899cfa 0xd204bc005015a) (w 0x1e345ff846f037e 0x37ac3d287ab0fba 0xcfc04d809701ba 0x27ac27d832f0762))) (q (q (w 0x5d403a84d91246 0xd60f58003173e 0x2440c7832f0111 0x201407d85211cfa) (w 0x13642e780050a9e 0xd40f58b9f00ea 0xc1d383b1010a 0x3cdc1978bfe8113)) (q (w 0x1e240808edf0a42 0x173c40488050ffe 0x13641d883a70112 0xd42a78003173e) (w 0x2260f58075010a 0x183404886190c3d 0x1ebc04c86b28123 0x37a436f409783de)))) (q (q (q (w 0x55c04b81f91ef6 0x2ffc1af8b730722 0x63c30c832f12c2 0x20e40488e7d17a6) (w 0x2c4290846f100a 0x2462a78005015a 0x183c3d387c5015d 0x136404484ff0122)) (q (w 0x21c0018b9f02ea 0x7ac03a8085006a 0xd040f580750ba2 0x172473e4035810a) (w 0x2e7c0028de5038a 0x1364001803513d6 0x2160f5807508de 0xba40c7831503f1))) (q (q (w 0x70c18b8039055a 0x3746f587a71b12 0xec46ff8521010a 0x5d426c84fd09f6) (w 0x216001803503d6 0x2f2a043c36512c1 0x39f41d38087031e 0x14840de81c508de)) (q (w 0x1407e8de507c6 0xc01a8b9f09b2 0x160f580750a9e 0x1d426c83170d15) (w 0xec4042800503d6 0x1a2c03a40898006 0xec4042800503d6 0xdac04340918006)))))) (q (q (q (q (q (w 0x70c29082e908de 0x2240c78091020a 0xc01a8b9f09b2 0x7ac03a80850a9e) (w 0x2e7c04388408113 0x6f42e78003006a 0x1a1c37b8deb155e 0x5d43128623062e)) (q (w 0x140f580750a9e 0x136404484ff010a 0x1e92048c003006a 0x37fc06e85211eba) (w 0x22427f80910032 0x1364042854f000a 0x2e7c0f5817500ea 0x4aa002c003006a))) (q (q (w 0xcd41a487891f82 0x3bdc4044085862e 0x1e2403a8b9f0c3a 0x292c06880d7010a) (w 0x142c489eb09f6 0xd400184d903d6 0x1fb411f87408113 0x11a423b812d026a)) (q (w 0x1e243e781bd0112 0x186c3f3818f00ea 0x34406b80850c3a 0x13ec0f589eb1496) (w 0xd4002858909b2 0x1cac6c440898006 0x35c042861d0112 0x292c4f584fb01a2)))) (q (q (q (w 0xd426c80050b12 0x8dc34f40038006 0x52c3b3874b08c2 0xd63b4886a800b) (w 0xe41280031f15 0xa042c6a51a69 0xe0f580750ba2 0x214a002c72f0009)) (q (w 0x1cd421f40758006 0x21643b888608113 0x25e3318d6c8123 0x21ac04cc5bf0121) (w 0x694349862e8137 0x1a4c31a40af8cd2 0x236206bc669034a 0x2e8c6b941298a2a))) (q (q (w 0x34606887908257 0x215209ac30500e9 0x5d643481578676 0xf8c06e834110d1) (w 0x10dc3d6885706b6 0xb0c27d801b0b9e 0x172449184d90136 0x3c5c379884282fb)) (q (w 0xb5c3868630833f 0x226444181a90cd6 0xeb41d0819f113a 0x33404d800302fa) (w 0x136427d839f1246 0x67e32f8d2682fb 0x55c0bec17d10d1 0xcdc3e941578136))))) (q (q (q (q (w 0x20a444a41bf8656 0x26c0be81571146 0x218c01d8f9282af 0x1d46ad886110d6) (w 0x4d449180cd0b7e 0x5d404d415782ae 0x218204dc86902ae 0xf7429041578ed2)) (q (w 0x214406c885482eb 0x1e403d869e82fb 0x5d20f7c14b0e96 0x12bc4244175820a) (w 0x16fc0ab42158bf6 0xbe204dc86b0136 0x6841c0800f03b2 0xad44e889d71cbe))) (q (q (w 0x1dc442c41578e2e 0x9243a286de847f 0xcfc1568961172e 0x2f5411f88431442) (w 0x173c42b810310c2 0x21a404d854f0b0a 0x1cf42df8f8a848f 0x67a123c5bf048e)) (q (w 0x62c4c3419f8352 0xac62df886084d7 0x3eba159c9ff15d9 0x60c42c42c98f72) (w 0x27cc10243158562 0xbe41a883810342 0x1c5c08681d9008a 0x76417e8357856a)))) (q (q (q (w 0x3840738315001e 0x4d438b80751ab2 0x5a428a8247056a 0xdce4b48380862b) (w 0x76408680c30289 0x1c5c1b98efb05f2 0x5bc4244389856a 0x81414a83570817)) (q (w 0xbe402283810342 0x39c00781d905fa 0xc5404c838901c2 0x4d415a851510a2) (w 0x91c2c480750e2e 0x16fc7c5809b0ad6 0xcac5d4409990aa 0xec430687890556))) (q (q (w 0xd7c4b0409b89fe 0x91e5d2896081c3 0xac418ac33b047d 0x2661588f870132) (w 0x21a4158c76b10b1 0xe260d48e5e86af 0x225a04cc09910d5 0x582226c1350612)) (q (w 0x59e680893502ce 0x113444883071125 0x215c0ab8850889b 0x1d442a8857026a) (w 0x55e04c81670afa 0xdec4ea82930739 0x215c0b480f71276 0x1d40018bfd1206))))))) (q (q (q (q (q (q (w 0x11863b5886882cf 0x59e04c885902ce 0x39f4212809b1271 0x25bc1cf840910b6) (w 0x124c2338bf11aee 0x14542a385f91eae 0x14741e985e909e6 0x5cc2bc856d09b2)) (q (w 0x147401f80751a02 0x59c736890309b2 0x26464e809902ae 0x55e0bd89e88137) (w 0x215407b832510b1 0x327404c890310ae 0x45449141678132 0x3e1c04c81670682))) (q (q (w 0x214208ac09b10c2 0x7641b98167961e 0x1c5c15a82ff05fa 0x3dc03a858910ae) (w 0x4544308f871206 0x45642a809b0132 0x215a192c7230ab9 0x327408a8855026a)) (q (w 0x26c43040998132 0x11ce19587d2822b 0x452048c09b0121 0x264048833b1f0e) (w 0x2665b981be8123 0x2202048c09110d5 0x1aa4371409b8afa 0x11de15a8d4e822b)))) (q (q (q (w 0xd642acc2710721 0x178e2e880908aeb 0x16f40668c9d0f51 0x19dc310460f8122) (w 0x2fa471a860d0316 0x21a443288631662 0x3dc42b838908ee 0x5842de88591206)) (q (w 0x136430784fd0ad6 0x215403a844d0122 0x58604885bd193a 0x1ea2226c70d05f1) (w 0x40c54a460f819a 0x39f2307c0910c1e 0x185e10986fb0c72 0x11c401f80fb0632))) (q (q (w 0x186626c851d0ea2 0x186407e82dd0c2d 0x14743a8803f08e2 0x240c2c2857309fe) (w 0x136439088ff1246 0x5847ca42dd8122 0x21642f1860f05ba 0xb7658386fa82c3)) (q (w 0x1f82307c3a91cd5 0x1f240e74617888a 0x13fc250858e8c33 0x20ec1d783e70d6a) (w 0x1f243ef87871002 0x9240e787c30f8e 0x3a7439384710c7e 0xd744a980fd0eae))))) (q (q (q (q (w 0x136428e803f0006 0x219207ec0911206 0x3edc308886716b2 0x218c0d4866b0c62) (w 0x10dc1d684430896 0x6c307879110b6 0x35d443143af873e 0x1ab43a9458f90ca)) (q (w 0x1c842b982dc8c3b 0x4d423b42dd89b2 0xf6c312c85710ca 0x136428e890301ee) (w 0x2f0a345c5e300ea 0x4d44cb46b38c1a 0x136427f80cd10ae 0x2b427c8bfa8dc3))) (q (q (w 0x1bec05a83188e5b 0x248c2b98e7d0c72 0x3c5c1b084710e5a 0x2efc39088ff1286) (w 0x240c26c851d007e 0xeba18cc09102c2 0x21a4312872707c2 0x1d405680911482)) (q (w 0x136428e803f01ee 0x1b8418c81611206 0x3e221d7c5e30d16 0x21844348625131e) (w 0x240c07b807506c6 0x5842f1868b0632 0x1ba218cc6e10122 0x216c15a86e7026a)))) (q (q (q (w 0x3dc1c3874d10ae 0x136428e83d31206 0x13cc28a85e90a8e 0xe7c1d789230632) (w 0x5842f1868b0dc2 0x5842f180fd0122 0x2a411981b881fb 0x215209ac20916a2)) (q (w 0x132c09a40fd81fa 0xaac16e413580e2 0x1b7a0b0c3a70426 0x1e247d742138d5a) (w 0x13fc27d80d301b6 0xc663bc886685bb 0xcec549885910c2 0x15ec0b087ff07ce))) (q (q (w 0x1c8478b85731f5e 0xfc4a1847105ba 0x26da0b0c4d90a3a 0xd145aa80d301b6) (w 0xfc126816109fa 0x23fc481851d1286 0x178c07e809109b2 0x22c43bb88ee82c3)) (q (w 0xcdc358847285bb 0x184222841707ce 0xd8c04c87571f52 0x1ff440c88591eaa) (w 0x1e3c3c887770f2e 0xfc43487870f06 0x147406980d901b6 0xc26c890309fe)))))) (q (q (q (q (q (w 0x5842f180fd0122 0x1ddc42c43af8bd2 0x1fa22a3c86908e7 0x34c06d803f0f22) (w 0x136448184ff0a3a 0x18962f180fd0122 0xebe31283af10c1 0x112419c83631f59)) (q (w 0x147407e80910bd2 0x5842a385e309b2 0x29744324625875e 0x1d5a31cc1bb03b6) (w 0x201419b8f1314d2 0x163a345c3e10892 0x136428e83d307b6 0x3d3473e458f874e))) (q (q (w 0x2efc430856d0d16 0x136428e803f0892 0x1dd4433468b9206 0x1a2c42c88690dc3) (w 0x1894048858f02c2 0x1b9e07e85e3075e 0x5a41a882670739 0x11c42fc87570dc6)) (q (w 0xc1c16f8e7d08ce 0x21842b686e710b2 0xfc07b84490d16 0x163c48184d90a3a) (w 0x178c1d7862501fa 0x15721d7c8570122 0x183c7d486f302b6 0x13ec1d08e5b1b6a)))) (q (q (q (w 0x147401f8d7701a6 0x10a20adc4d909fa 0x132c03888630cd6 0x2647d48849075a) (w 0xf4c1cf854706c6 0x362c16f84b28133 0x24ec0b884670886 0x218468085f50be2)) (q (w 0x205c0ad885b0132 0xfc6bb878f1006 0x34c06d84fb0a3a 0xc481892301ee) (w 0xebc0b085e30122 0x1d442b84d901fa 0x1d622284108007 0xc07e8a430121))) (q (q (w 0x24653286508007 0x26626083bd084d 0x3f6126822d16bd 0x2ad20adc4490fc1) (w 0x182c32a41618b66 0xef60d28a14875f 0x3402260c6bf0ca1 0x75410644d98b7e)) (q (w 0x111c208458f851a 0x18963528a728bc7 0x87a345c699043d 0x199469e46bf942a) (w 0x358c54b86be8dcf 0x1afe105820f04a2 0x28aa396c17f0739 0x6a435f473f9412))))) (q (q (q (q (w 0x1d065bc82128d7f 0x18c4317802f1b4d 0x1b9e03486e68f33 0x87a3d1c23b043d) (w 0xb4c16c82b70342 0x1ebe0e486428f57 0x19fc74447b38d52 0x16542d1843e8f77)) (q (w 0x1f463778e108f7b 0x389a3edc6a31c15 0x11ac36f47e59c0e 0x9c410947e98dca) (w 0x1fb657e86508427 0xffa3fac6a309a9 0x298400747f78d8a 0x16142b98960901b))) (q (q (w 0x209658585f09023 0x39da413cbbb0d11 0x65c4b04841890e 0x1fd61e987f49107) (w 0x10da448c4af0dc5 0xcdc0ce48938942 0x1edc3cb4895859a 0x13fc0ad84fc8f6f)) (q (w 0x236e1b1898e82b7 0x1f8246ec229042d 0x3dc16f49038942 0x1f147d349238a3e) (w 0x283249ccf5b03f6 0x1aac3e8496995aa 0x2d543ab87550d5a 0x18b43ce86308fa3)))) (q (q (q (w 0xf0c0d986308f3b 0x26de363865092df 0x13544e8c6a31681 0x246048865493ab) (w 0x76c5f48a4d1ac9 0x29324ebc309056a 0x27ec4db49e597d2 0x270a4dbc713043e)) (q (w 0x1af467349c38776 0x1cc42cd874a93d3 0x1fd60dd87f48b37 0x32d24f9c731087d) (w 0x95415049fb8cb6 0x6fa12ac0a90142 0x6040534a098f1e 0x292e02d89fc942b))) (q (q (w 0x6fa531c4a10821 0x1b1c5364a8184e2 0x2a563538ec4951f 0x16b4262807b08c5) (w 0x13c2231c6970776 0x273c19480c90aca 0x16c0fc40c98576 0x15960158b3889e3)) (q (w 0x384a0ffc25103fd 0x177c6ef4a998a86 0x2b3615a8d90956b 0x3a82576c7191789) (w 0xc1423b4afd8a7e 0x2c1e38d8c0288ef 0x39a24f4c66113d1 0x1c646184b218e2e)))))))) (q (q (q (q (q (q (q (w 0x2ce62e28cdc965b 0x374a1b9c30506e5 0x1c243744b618392 0x4d60c081348dd3) (w 0x1a7a5b8caf11bc5 0xf3c21184210b1e 0xadc10f850d08b6 0x335c0048235036e)) (q (w 0x1d2c38785110c56 0xb642d582d30e12 0xc0c662458f81d6 0x2e2e1d384fe8c57) (w 0x26d6250805d1369 0x1d2a5c8c5d111b5 0x8b436f4b978e0a 0x10444da84129733))) (q (q (w 0x2e764f786b8936b 0x2142545ca8b0ead 0x25a47014ba982f2 0x1dcc2d28cbf0296) (w 0x2ebe767861e92d3 0xf325dac9e9087d 0x1d5a20cc41908a6 0x1c3417d4bbb86c6)) (q (w 0x2a2c28e4bc58dfe 0x3a545c3630ba2 0xd443ab4bcb87ea 0x135438686a30602) (w 0x147c1e980f70caa 0x2fa62de871b1382 0x351a5fdc167132d 0x3dc6974bfd87a6)))) (q (q (q (w 0x362c2a8851c9807 0x7422a8c801100a 0x169c21f41d1806e 0x13a44ba4c0b8b2e) (w 0x16f44984c2381c6 0x1e740168ab69863 0x16ac32e83bf134a 0xb42894c9d8c22)) (q (w 0x1ba265ac3cb144e 0x1e4458546e98b7a 0x126c70c89c109be 0x218a662c5bd0bf2) (w 0x1a543a54cd78326 0x9a42358c088d2b 0xd441c88b090eae 0x15ac3bf86950fde))) (q (q (w 0x1ba42fa85f91c42 0xcdc2f4886b0b7a 0x208c431469590b2 0x33ec3f786770d32) (w 0xce41c8885106a2 0x1cbc3b3886704fe 0xc42e88530d2a 0x1a5642c817310b2)) (q (w 0x137c1be84711d59 0x388428f8523128e 0x2582374c5bd177e 0x1a8c1268d9709be) (w 0x129424d86770dbe 0x21441a8895d19f6 0x9fc19c83910656 0x21ac397876710ce))))) (q (q (q (q (w 0x217438d88530dd2 0x1a5407b81730006 0x215442c830d066e 0x1ba60f0821e8d2b) (w 0x337633b86d51ec5 0x1be415583171989 0x269c3ce82cd0022 0x218c30883bf0cba)) (q (w 0x325442d8cdd1046 0x1dac435877510ce 0x21742fa85f90ad6 0x18dc42986951862) (w 0x214218bc8550006 0x21742d5879d82da 0x9343c649a78006 0xd3450c8f630fc6))) (q (q (w 0xb3433b867d16aa 0x1f8e39e81931046 0xdf43ab8a771381 0x308c00781e502a6) (w 0x184464e8549145a 0x145409287e310c6 0x217438d88530bd2 0x215461883870006)) (q (w 0x269c3ce886b02d2 0xc5c3ba876b10ce 0x216a18bc8570d2a 0x193c3e7865d15b2) (w 0xdf45aa86a3049a 0x18443b5886b128e 0x6340c8819310c6 0x148c48e83d3059a)))) (q (q (q (w 0x1a5461883170a3e 0x215442988570e36 0x1a561348c00862f 0x3c4c3f1ca810721) (w 0x29de0c88f5a934f 0x2a0603b80e90295 0x30060df81910f1d 0x339e308865d1349)) (q (w 0x340634b83c50c65 0x1d5c16686ad1801 0x54c52085d10de6 0x9fc4d7810101f6) (w 0x1da43b9886b10ce 0xc5c430885510a6 0x363c4354c0190b2 0x21646008d278ed2))) (q (q (w 0xc5c7cf831710c2 0x211c6698bca862f 0x3006386870f057a 0x34f611a82310411) (w 0x34fe30881ab144d 0x1a8c26a89111439 0x1bc41be875106a2 0x287638d85bd17d2)) (q (w 0x2fa6196833d0fa5 0x19ec1d184a108a1 0x171c26f8b0c88a3 0xcc41a187d2961b) (w 0x372c1d589729a8f 0x377440441998332 0x195c28f8ad909be 0x5c31149738b7a)))))) (q (q (q (q (q (w 0x269c10881be9a9f 0x355e0b58850934f 0x34fc66184e9001d 0xf045e54d638cca) (w 0x1c4611842f085a 0x5ac42488510996 0x216c2a2866502de 0x35d41fa8d629797)) (q (w 0x349e69388589ac7 0x6fc43181990f1d 0x1d5c35186ad1c5e 0x40407d815302aa) (w 0xc42e8bcb10ce 0x1a8c71788629797 0x17443c787570332 0x269c08080fb06c6))) (q (q (w 0x66642b8bcb10ce 0xce4133813510a1 0xd4456e88490722 0x15146b18c010602) (w 0x2f2c0cc885b0cca 0x215c0ed871b10ce 0x21742cf8855062e 0x4d63b980f70006)) (q (w 0xd20ccc2bb0601 0x4d642c8d27026a 0x216c4318dcb12e5 0x199432f891d10ce) (w 0x76c50e85bd0cc6 0x2f2e1c78d4892e7 0x300643084a91965 0x36da693ca2f001d)))) (q (q (q (w 0x137c3ee83391032 0x147c2fa8e210936 0x219c0b985bf1966 0x1cf44b9886b0ece) (w 0x25ce430800310ae 0x15ac1c5895f1795 0x216c76684a9192a 0x16f4331866510ce)) (q (w 0x219a6a4c1db143a 0x300643587671802 0x15440df835f0ab1 0x32cc2fa8e210936) (w 0x30040b981010b7e 0x3524435876710ce 0x216409a886112e6 0x215442b83170c6e))) (q (q (w 0x19643868d64826b 0xdf41e986a306a2 0x1c6c28f8523128e 0x76c2acc5d1037f) (w 0x25ce3b5886b060e 0xdf43518a750a39 0xd4438685d10eae 0x25cc07b82f705fa)) (q (w 0x4d4183876b10d6 0xc5c42b81db0e36 0xc5e3fa8946826b 0x21623fac0e3001d) (w 0x25ce42a81351052 0x1dac4358a4310a9 0x148a09ac973026a 0x25ce08282e70082))))) (q (q (q (q (w 0x3a3a600c5451a41 0x1c14384871f1506 0x6fa541c71f17c6 0xf1421f41bf81ee) (w 0x34860ed8a1c97c7 0xd447d44d498cc6 0x359e3f883b69ac7 0x2a0a690c6651a41)) (q (w 0x32fc0f78c0f03c2 0x5fc0a58c9d00f2 0x64c0c68d8483df 0x93451d4a83854e) (w 0x33ec69e869e9477 0x1cbc2888db10772 0x25d421186650b56 0xc02607c5ab0a22))) (q (q (w 0x19441fa875d021a 0x1c3c38584e9108e 0x1c4c0ed8665181e 0x303e26f851e908f) (w 0x37e3c187a501bd 0x218c3d2cd7510a5 0x6400987d11272 0x40428e83d301be)) (q (w 0x363c3788727015a 0x18dc520833906c6 0x290c42b85d116aa 0x1a0c77c493990aa) (w 0x3e9c25086e50dc6 0x40456c46839012 0x24e42394c9d8f12 0x1dcc4338003026a)))) (q (q (q (w 0x37a69ec86b10c2 0x147c57980ad0026 0x144c1ee84d7073e 0x15ac0978ae50a1a) (w 0x12a464a85491d9a 0x21740668515080e 0x7da097c5bd0bd2 0x10401c8db119ae)) (q (w 0x2b9628f852309ae 0x62c0c98ce710c5 0x35d62708e9499af 0x4d406685ab03dd) (w 0x2b920f7c00310ba 0x17d4662856b0202 0x214406a80cf02da 0x24e4424885903de))) (q (q (w 0x18dc69088531672 0xc42e8135019a 0x216c43385bd10aa 0x21ac69e8867025e) (w 0x215a097c003026a 0x21ac09781ef9486 0x358c180412f90aa 0x3d6c0dd849f0f92)) (q (w 0x640098aaf082e 0x147c07b80ad01be 0x135c1cf89c10222 0x16ac4ba85130e1e) (w 0xc42e80cd10a2 0x2eda088c2db0b7a 0x327471085f91652 0x44406a80cf02da))))))) (q (q (q (q (q (q (w 0x18dc28a84070a92 0x33e38d85bd0bd2 0x3cc43ab8b091835 0x5cc1b18cb31c42) (w 0x214c067877510b2 0x16f442a81351a92 0x34f409781ef0da6 0x2722067c85510d6)) (q (w 0x33a06ac36d037a 0x32cc42c41118ed2 0x44443084a90ed6 0x1454423412f819e) (w 0x211e19c885083df 0x3343b5885903de 0x7be42d800310ba 0x147c29085bb07cd))) (q (q (w 0x1e5427080ad0ff6 0x7ec01b8063045e 0x368c13f8b4903ea 0x7bc4298cd70f2b) (w 0x18dc433812f10b6 0x218442a872f026a 0x33c3b588590222 0x33c3b3800310ba)) (q (w 0x1dac42188588223 0x21540888857054e 0x3dc6c74111819e 0x4d607b8558825f) (w 0xfec32c848f00ad 0x7be13f8e9680af 0xfee2298481087d 0x2fd2229c105169d)))) (q (q (q (w 0x351467c45598faa 0x1fee34783bf0cce 0x24e62cb84e70a15 0x25ce4b9836b1e11) (w 0xbe24bac2a71b99 0x3bd2572c7010e1e 0x7145354b498206 0x2d3e08f832894d7)) (q (w 0xe0a5dbc4e70e21 0x27021c1c2190436 0x8f45c04bf58df2 0x33161cf882a9837) (w 0x188a4c9c1031325 0x215a1d5c1950756 0x2ec0774d219bf2 0x213c4d981fa9a7b))) (q (q (w 0x210c37c8a90909f 0x7146e14d458206 0x16062c085fa9ac7 0x201479f4d85893e) (w 0x36262fc8db91652 0x21426c6c11110c9 0x264a6c8c85501d6 0x18345d54d978b7a)) (q (w 0x2e9c0f68a5c9b4f 0x36b60b5887883db 0x87a6dac16d1101 0x7440fa42918522) (w 0x1a940f64db783f6 0x6545d64dc39566 0x270437a86210c3e 0x20243f987ff1e6e))))) (q (q (q (q (w 0x388464a8b290db2 0x2eb66e185bd0bf2 0x1b7a6e2ce151009 0xdc1174dc7849a) (w 0x292437889229b93 0x32166428a489b9b 0x374e25782810dc9 0x3c726efc1e51ac9)) (q (w 0x1a947214de1838a 0x248c28c89469bc7 0x33ea491c6a51322 0x52c65f8ad5141a) (w 0x28362c780eb0736 0x28ee5f48a3b0e95 0x122c0c4a50b01 0x3272002c5ab01d6))) (q (q (w 0x52a56ccad901f6 0x164262bcb6d18ae 0x1dd442c45919c52 0x9b413b8960993b) (w 0x2eb43a886df0e52 0x2ca42b58db919ba 0xc71085f50bf2 0x2164433893102da)) (q (w 0xac44354bad90c6 0x2eb466ec5bd197f 0x37961f0892c975b 0x36e42fc4de98d4e) (w 0x37be64e88669bdb 0x370a506c5ab1419 0x33c43286a51696 0x1dac42885ab141a)))) (q (q (q (w 0x214c5d689311bde 0x140884a0d993a 0x218c5068858800b 0x2efc6c44a0d8b7e) (w 0x36260bc8e21175b 0xc39e859109b1 0x18345114def941a 0x112430f818f0dde)) (q (w 0x1e52511c44f1772 0x283c0c988230c7e 0x2c6a3cac27f0dbe 0xd3c0c78ba70aa2) (w 0x19dc36f824d0f2a 0x147428f874b007e 0x38ac1c884df0622 0xc39e856b0bde))) (q (q (w 0x1e7a2a8c4a904fe 0x362443547958cf6 0x214c28a876711b2 0x201451d4a0f941a) (w 0x219c13f849b0722 0x17d42fc856b0ae2 0x1cbc2df81791c42 0xe1c2f48a0f0efe)) (q (w 0x37bc507c853141a 0x1d9c520886a9477 0x28ec50685f50aa6 0x21ac1c58b089483) (w 0x1d9c5068a3b1482 0x17e46dc886a8717 0x29061c587671477 0x2bae2d580eb15d5)))))) (q (q (q (q (q (w 0x33c43286af1bc9 0x5a4435885115d6 0x28341c3838b1482 0x20aa1c5c767141e) (w 0x17c442a84470886 0x21ac4288a2315d6 0xe2c2188e2102d2 0x283c4298a0d070e)) (q (w 0x1d9c09487670da6 0x17e21c5c8670253 0xe2c0b985f50aa2 0x1cbc3a68853141e) (w 0x28341c381290efe 0x14432438b8bd2 0x37a42fc816910a2 0xe1c3bf88670936))) (q (q (w 0x12943ca40058bd2 0x2834002838b10ce 0x16fc0948a0f10a6 0x5e42de8bac800b) (w 0x1600288628253 0xe2e3a8824d0d69 0x1f4c13b822d1565 0x3c7452481c10e52)) (q (w 0x15c42fc849b100a 0xfc73e45518bea 0x215a35ac51d0a3e 0x62c55581f505c2) (w 0x36c46738111059e 0x148c07b885b10ca 0x1d441a886d91e6e 0x1ff437884d706fa)))) (q (q (q (w 0x32fc2a887df0d6a 0x15ac2b884a90936 0x33742fa85f910ce 0x17e425488668aa3) (w 0x10a2506cc9d0f2b 0x339c32e818b166a 0x216c4328a0f877e 0x28344338a490db2)) (q (w 0x1c9c70a851d07a6 0x32fc6f68e2b09be 0x1cf42fa85f90926 0x214c64e85510006) (w 0x38822a8c5bf000a 0x19ca2a8c5510b7e 0x62c31986350c22 0x1b940fd839f0cee))) (q (q (w 0x101c140805f1542 0x263c0a98946941b 0x304c06788650d4a 0x24c44c9885110ae) (w 0x15440b686e10ed6 0x216428a876b11b2 0x1bd409585228aa3 0x17d2095c8f907b6)) (q (w 0x371a2b8c5b50ae2 0xcf419687d5163a 0x9fc585849b0722 0x21aa498ce210bf2) (w 0x219c3b388530252 0x4a62df85511c42 0x15c439e893110a5 0x1430a81290b7e))))) (q (q (q (q (w 0x79426a41298aa2 0x28ec2c845718cb6 0x24c671080030e7a 0x1a8c42b8571001d) (w 0x254c6118a2d10ca 0x21ac42888f91c2a 0x14542a484df10b6 0xf4c2a9856b0bd2)) (q (w 0x17d449884df0a3a 0x24c65cb862c8ae3 0x1a3c2b883bf0cce 0x219c2fa856b0ece) (w 0x15c62a88129000a 0x541148f0500c5 0x219431f81f903ea 0x9341e9885b141e))) (q (q (w 0x147433b803f0dbe 0xc4426f874b0a3e 0x214c13f83911c56 0x12bc24d877f0e5e) (w 0x124c2b886d3192a 0x17d42fc8e210ad6 0x142f480030e7a 0x16fc0948551070e)) (q (w 0x10fa002c55102e6 0xdc43ab412989ce 0x1f1476988088aa3 0x23e409586f109be) (w 0x2c245bd82788ae3 0x251e5aa83631362 0x264e402857517d1 0xeda4d8c0f70a3d)))) (q (q (q (w 0x283e20a8411002e 0x1e5c3c384e1063d 0x104420a801700c2 0x196218fc3db1e56) (w 0x16044c94a238e0a 0x290679382b09477 0x29065208d9710d5 0x21943ba8dcd10cd)) (q (w 0x216461882c3019e 0x7ac49d82b110d6 0x33e5208857000a 0x248c42d899910cd) (w 0xbdc07b80451216 0xe24007886303b2 0x279456680e510ca 0x30c442a8f7d13ae))) (q (q (w 0x24ec158886b10b2 0x290442b800503d6 0xefc21440cf819e 0xb145d349e58cd6) (w 0x8840e642c58daa 0x190c79e83811d82 0xa9415482c50c72 0x2794431860d0df6)) (q (w 0x147407b803f07a6 0x137c2aa85530a3e 0x216c03883391c56 0x368c64a849b1092) (w 0x1cf4397876710ce 0x215c00281eb0006 0xb0c08888651482 0x17d42fc84931c42))))))))) (q (q (q (q (q (q (q (q (w 0x251c2fc42a9819e 0x3712162cded1c42 0x15c416289a70d4a 0x3884154886b1bda) (w 0x7ac161811110ca 0xaa60678a41000a 0x2b82162c66b0d7d 0x28bc6eb84d71362)) (q (w 0x1c5c39780050c26 0x35922a9ca4110ae 0x154c0d081db0702 0x2b3418283891cbe) (w 0x290442b82b5000a 0x76461b87aa8aa7 0x2b3418282f71302 0xcf4534412f825e))) (q (q (w 0xd4458487571c42 0x21440678bbf025e 0x215c00283050b1e 0x21542a9886b1482) (w 0x3524432412f8552 0x215c0028867025e 0x21542a9886b1482 0x248c431412f8552)) (q (w 0x55c4248071058a 0x55e1828c8510b6 0x219423b81db037d 0x154c435812f02ae) (w 0x141548855060a 0x16fc0678a4110ae 0x1c42002c0cf02e6 0x1c4c4db82b7122a)))) (q (q (q (w 0x7f418040cf8e5e 0x4be38686ff178a 0x55e67381a90221 0x1dcc002c00510c1) (w 0xaa62398004837f 0xb1621780490849 0x122a9cb331521 0x2e444334555806a)) (q (w 0x15c615481bf0aaa 0x18e625c84c3087d 0x191a35fc1811ddd 0x2192170ca4705c2) (w 0xdd450f45718ae2 0x2456755834e8f57 0xb92491c1110ae1 0xb5a4a3c9a318fe))) (q (q (w 0x21424d3c74b15f2 0x181c57589b19d2e 0x214c433827f006a 0xe1c0df80051246) (w 0x7bc42846078552 0xd40f7c85310ce 0x116c3a549b781d6 0x135c3858a8a943f)) (q (w 0x181c2b88ac90e02 0x6fc15480350cea 0x3ac0f74607800a 0x248c00280350c0e) (w 0x269a0f7c1bf0552 0x322c383870f0772 0x181e2a2859f1592 0xd430380eb1361))))) (q (q (q (q (w 0x6fc429886704fe 0xaa400281ef1246 0x21644eb8d20837f 0x248c2b8873d126a) (w 0x7be2aa8c11037e 0x11da303c35d128d 0x215c18281db026a 0x15540df89230ae2)) (q (w 0x1c6c75341bf83de 0x1d2a0f7c1db060a 0x1556384870f19ee 0xb4a4a3c16b1675) (w 0x18ca2aacb7d0aaa 0xc2c2aa49a78796 0xe1c491859f05b6 0x15560df80050552))) (q (q (w 0x363a4d3c1b3134d 0x7443e1878701f6 0x1fb24d8c6370476 0x1ccc3a586770c4e) (w 0x16c0dd89b1043e 0x1c6c0fd81f500ba 0x219c01a885704fe 0x167c3b985710c22)) (q (w 0x6fc0d788530316 0x248c2aa8b7d1246 0xd600282a9070e 0x248c01a8773136d) (w 0xd642d80050552 0x356c42b8c1110d5 0x1dcc31780cf0552 0x248c0d4819f000a)))) (q (q (q (w 0x184401a865f077a 0x386a2aac571037e 0x2864174851b14c6 0x1f2c3e18607039e) (w 0xd74109833d065a 0x7ac433886b10a2 0x67c1cf86370066 0x3ac007838910ae)) (q (w 0x1dcc067855501ca 0x19dc0cf83bd1a7e 0x197c30881a90c5e 0x6fc00280351246) (w 0xd642d82a90ae2 0x3c6bd83f50849 0x1514561893901ca 0x248c0d980050b3e))) (q (q (w 0x197431681570d32 0x184401a8ce7077e 0x30aa002c571037e 0xd446b2403582f6) (w 0x55e4c487d0819f 0x14ca0cfc3a71399 0x188a0dfc5db0a86 0x3b44c142a9874e)) (q (w 0x139429f8532877b 0x155635e8ace8a37 0x39ba2b8c4d70a79 0x6f4779460788fe) (w 0x1fb622586888fa3 0x79a491c6790dbd 0x2626328864f00aa 0x21724d8c00310bd)))))) (q (q (q (q (q (w 0x15418049b7800a 0x217c00189b693af 0x298e1f585329483 0x1d4a545c3a71765) (w 0x2b0e3528aa19e36 0x2b3e31782331ae1 0x298e2ec854314c5 0x1962570cc41001d)) (q (w 0x2832374c6110dd2 0x216c4248867158e 0xdc430e4aeb90a6 0x14cc385865895f3) (w 0x1c2c2994b1b8e32 0x2cd61b7891e9667 0x2c4a0dfc715037d 0x1aac3ab4b138dfa))) (q (q (w 0x14ac2014b3b8b82 0x1b141fb8d688807 0xcfc19787ce9723 0x1d2c397877e972f) (w 0x243c02a87c0975b 0x1c7c59e85369823 0x289a59ec6fd0e0e 0x10da54dc1b31536)) (q (w 0x9c45c34c2b8ade 0x3ac4b5426f84de 0xaf408380ca92d7 0x1c3c2994c3189da) (w 0x12b45064c378e06 0x1f54419868c941b 0x2c462528b108d1b 0x1c8e39287230f75)))) (q (q (q (w 0x43263fca950db9 0x171c47c4c858176 0x144634c8b89be 0x177c21f48c78006) (w 0x1f3a66ec5e1197f 0x7d267bc3e50ffe 0x34860c78ba7044e 0x385a03ac44900e9)) (q (w 0x9fc4914d3f86ba 0x35a634b86329a93 0x258268dc5a31a35 0x123c6d44d7188de) (w 0x3cca244c7150912 0xf7c3234d8981a6 0x137427e4d8f8396 0x17c40ac85fa9b2f))) (q (q (w 0x36e6200853c82b3 0x1a9468e8c87148d 0x37162e185f0990f 0x2fb25bfcb7f0509) (w 0x19fc4824dc786ce 0x1a945a04dcd8742 0x2fde5fb83e49bcb 0x318e3218c630c81)) (q (w 0x281a6f6c56f1875 0x176c51a4a078af6 0x37fe1b78e7e9bdf 0x25aa701c67713b1) (w 0x16146e6496b8b42 0x38463908a2a9b9b 0x384e40487ff18c5 0x8de11b8a670c65))))) (q (q (q (q (w 0xcd41a4874112c1 0x19d2533c58b0aee 0x385e32c864f03b6 0x386626f8ef70a39) (w 0x38a625485b50be1 0x341a715c5d91a0d 0x1bc42904e2d8baa 0x1c442b3843e9c5f)) (q (w 0x2df2719c61107ee 0xad44c181b30606 0x13a419349839ab6 0x1cd45db4d5b9af2) (w 0xc140ec8204976f 0x396e26284289c6b 0x250a22bc4571371 0x39767d78f3b0d56))) (q (q (w 0x397e7898fb90fa5 0x7ec0fa8ab303a1 0x8461088229045a 0x8b439386170f3d) (w 0x2efc72f821112a6 0x21643e385f31eaa 0x84672e88591d2e 0x287a30bc3490fa9)) (q (w 0x299a50fc70508b2 0x19e439089d91cae 0x24de49b84fa94cf 0xd242bb858b12c1) (w 0xf544024e5d866a 0x127c2bf85fa9cbf 0x15561fb85549cc7 0x33d26eacdd50a1d)))) (q (q (q (w 0x120c04f4e65877e 0x1a4431644838152 0x39967328cf89ccf 0xeca734c27f03e9) (w 0x166421f4e6b8fe6 0xfdc5294e6f8b52 0x5b42fd4a538e32 0x24b41248ea89cef)) (q (w 0x211273cc60d0c8a 0x30c0a04e898c22 0x15840914e8f8176 0x311274ac14b0ac3) (w 0xccc3e84c4589d2 0xfd403384289d43 0x30062d08c009d4b 0x17ec2fa84690965))) (q (q (w 0x159611985648967 0x240a753c443076d 0x17546a14903892e 0x207e1f8881e9d53) (w 0x1432756c5990a19 0x3a75bc4e901ca 0x340a760c02d017e 0x194c2fd4d0382de)) (q (w 0x10f42d84ec58af6 0x11fc2684ecd8872 0x1f62d1807c89a3 0x2042047c263011d) (w 0x6ec53742638d56 0x2cdc5d58e128b47 0x384e00480ee94df 0x321a76cc5d11285))))))) (q (q (q (q (q (q (w 0x2e9a643c6470376 0x88e33e8ab30446 0x1f42664c3fd1991 0x9dc37247d1855a) (w 0x32e15f80ca9db7 0x2fc29b85630e21 0x1c642aa40bf8176 0x14de34880b8857f)) (q (w 0x15566388d330801 0xffa047c48f011d 0x253a2b1c90f1822 0xe842814edf86de) (w 0x3b9e581809e9dcb 0x2e2777c35d0ea5 0x1fcc5074ef38d26 0x3be63068b5c9deb))) (q (q (w 0x2eea5d1cba318d5 0xf4c3204bbb8b8a 0x135c37a853318d7 0x197412e86549df7) (w 0x1b4438c83f10c22 0x2cac53746cb8d96 0x354621c8d5094df 0xafa50dc3a11435)) (q (w 0xe2c3aa42bf8cb6 0x3c1623884108717 0x3c2e2e084950ea2 0xfa278bc3e90825) (w 0x3c6620884170072 0x3c862e084950be1 0xc443a380fd1285 0x33ca07ec72111fe)))) (q (q (q (w 0x41c17e4cf387fa 0x2792792c71d057a 0x1442798c06907de 0x3cce1df84e901c6) (w 0x3aea79ac5b912c1 0x31ac29a4ebb9d56 0x3cde07487f498d7 0x384a79cc59d087d)) (q (w 0x3a6c2b44e13801a 0x2dec1c84e9b8a16 0x8941c84f139e26 0x3cfe1e58bc89e77) (w 0x1b427a0c35d1585 0x2e545ec4f4384c2 0x11741e64f478782 0x272c5c5402b8056))) (q (q (w 0x3a4e5c3a70cf2 0x1c2417c4f49808a 0x26d27a5c7170eca 0x219a7a6c4df09c2) (w 0x3bb27aac853141a 0x276470c823d04ea 0x62c33b81f703f6 0x12641cf86310172)) (q (w 0x184420a84130946 0x1de442c42758cb6 0x215a251c27d0933 0x6ec7448e1994e2) (w 0x9d41e984a303f2 0x17a432d876d10d6 0x218c7aa89b309e6 0x1443488531092))))) (q (q (q (q (w 0x151442d853f10be 0x2d5412689ee84eb 0x171c70a88ff0716 0x5c1d9438b8e42) (w 0xffc2428c288947 0x1c6c1fa838c890b 0x266e277899a93df 0xbb41c08f430ca1)) (q (w 0xad438d80c905a6 0xb4c17987929853 0x9841804e15856a 0x1c6c0f08a6d04c3) (w 0xffc5658c2894db 0x18444228487087e 0x13a4383821b001a 0x13be27780c109da))) (q (q (w 0x30a615a82ed05a5 0x3225dacbb50d41 0x13b427487070c22 0x30a427786508193) (w 0x184438d80c10192 0x10fc56583fe8193 0xc042438a65020e 0x1ce400688450ca2)) (q (w 0x32438889e70646 0x87438d8611056a 0x116c5da44ef8436 0xb3c3cc86310c5e) (w 0x385407280bb1556 0x1ccc39c832309de 0x86c0648711064e 0x32615a86110e36)))) (q (q (q (w 0x13be21e8ce90e75 0x10fc565c7350ef9 0x3043cc871109de 0x1a4c16b8b3101ca) (w 0x367c318862f08b6 0x1c6c0f0821f035e 0x13be06482b50c22 0x1d8431786931e85)) (q (w 0xbf4388821f059e 0x2ec0608a6d0602 0x211424380c9056a 0x1c6c30884ef0ca2) (w 0x30a60d782d6976b 0x1c443be89c313e5 0xc0c08380c507fe 0x2a3c2608aa714da))) (q (q (w 0x121c5da8c29043e 0x32427788450ca2 0xad4308871b001a 0x326001885c818b) (w 0x2af442c44ef90be 0x2f8c733843e93e7 0xc04191871109ce 0xad432683ff00a6)) (q (w 0x18445838cad043e 0x1af635e871b09de 0x794583c1b3001d 0x367e513800e976b) (w 0x19545dac1e5176a 0x13bc30880c50d7a 0x6cc6cf46bd8e36 0x2ed43284d9f801e)))))) (q (q (q (q (q (w 0x1c6c27780c50c22 0x30a42838630976b 0x1d841c08711035e 0x14c536830114ca) (w 0x18446cf81e5108a 0x1c6c27780c5056a 0x25bc0074507976a 0x2ed428386bd13de)) (q (w 0xe32283c0c50c22 0xb5a1c6c71b07fa 0x1af6007802f17a2 0xad435e8b070c61) (w 0x1844283838d018a 0x31432d8866818b 0x1af627589dc8a0f 0x6cc21f83c91ad1))) (q (q (w 0x9fc40e8210908b 0x1c3c4878f181a 0x16c4da885910d6 0x125c254885300ba) (w 0xe7c42d84130822 0x131c50a40078156 0x214c50688488423 0x221c68188a6903b)) (q (w 0x2eb4108881d109a 0x1e4c12f81210b5a 0x6bc1678253043e 0xd4419180070c66) (w 0x1c446eb869700e6 0x13b421f83031a96 0x21140078f25020e 0xad4308871b0d7a)))) (q (q (q (w 0xf4c32d865f0cba 0xfdc1fe80c50c96 0x30a41c040078a0e 0xd040b3425f8e76) (w 0xb5c43488590b5b 0xc0c083800f0366 0xad438d82f90602 0x1c1fe80c50c96)) (q (w 0x207612a8aea8f27 0x196c34d83810ef9 0x1df63c98007018a 0xf260d983c90c65) (w 0x3c27687590e21 0x184438d877d0792 0x1c21d83fd056a 0x1fc11c43c98f26))) (q (q (w 0x3c9440681af0d36 0xad41818a4d0c56 0x192c38d87930792 0x2b9c406407f818a) (w 0x192c15a871b1e4a 0x2b2c38843c9818a 0x184438d843f09d6 0xfdc062865b056a)) (q (w 0x1c03f83c90606 0x43417e400790ba 0xad438d830314c2 0x217400389b080ff) (w 0xc0c4b3807e800f 0x197c13f885280ff 0x9521e4c507018a 0x14442d086030102))))) (q (q (q (q (w 0x6bc5098549109e 0x37544c1818b0c52 0x135c21c847d05ae 0x14c29083ff17be) (w 0x1fc1e982b501ee 0x196c325800710a6 0x956062865d0cbe 0xffc5ef843d04bd)) (q (w 0x29a12fc323056a 0x213c28885490bfe 0x18a41678dd504a6 0xd04428462b8316) (w 0xb5c07588690d37 0x97c024804f0c56 0x184426b87110646 0xbf40038853000a))) (q (q (w 0xc041a8839102d2 0x192c1e482b504aa 0x197c32e871b0cb6 0x55428e425f818a) (w 0xd441c8825f0a42 0xf4c15a82550602 0xf2438d80c50c96 0x192c03f885910be)) (q (w 0x10fa03fc007018a 0x3cfc4d3855f08be 0x14442d4812084ab 0x38cc2b3825f878a) (w 0x3c0838d791ab6 0x13945ef871104aa 0x1c03f83fd07ee 0x1e15a86110e36)))) (q (q (q (w 0x1fe2b384e504bd 0x1a645c685ab1759 0x1784374873b0242 0x14fc03f843f0916) (w 0x356c52c853d0ace 0x31432d81071af2 0xad42728711000e 0xb5a03fc71b0c22)) (q (w 0x1d7c7a141218366 0x14f432c8d4b0916 0x95638d810903ca 0x1fa090c0ed0241) (w 0x954090800f01ca 0x184438d84e50e22 0x1c062865b056a 0x1ba40f0826080ff))) (q (q (w 0x1c15a871b043e 0x17fc040881c8243 0x1524301859d0b42 0x18a40d78dd50a22) (w 0x1fc32d82b505ae 0x3432f807309d2 0x2e3400580c50cba 0x1cdc528408181ca)) (q (w 0x95615a8c2883c3 0x3134288862905ad 0x1c6c30882b50e22 0x320413a425f818a) (w 0x14442a486030b42 0x10e424786291baa 0xa843688c5905ae 0x19640f0825f043a)))))))) (q (q (q (q (q (q (q (w 0x196c32f865d0c2a 0x1c4403f8007018a 0x97e38d8611056a 0x794130cb0705ad) (w 0xad4040825504be 0x10fc2d3851084ab 0x1ba410f86c917c6 0x95439887331852)) (q (w 0x184415a8711000e 0x169c3a542558e36 0x9d64a7886884bf 0xb5a191c85906c6) (w 0x103429043c98316 0x1a8c1808d3501ee 0x6ec43586590702 0x21a40fd81f5157a))) (q (q (w 0x216c433800504fe 0xf2438d885f10a6 0x197c32e82b50c22 0x1fc00380c50cb6) (w 0x95642c825509ae 0x9541e4c1af1b05 0x9565c68611078a 0x219c2ffc27f0dbd)) (q (w 0xe045a7460390a6 0xad410e86d10e6e 0x3404191886a8c53 0x87c5538303059e) (w 0x1964351862914a2 0x3b4075800f03ca 0x196c15a871b04aa 0x10e40408007018a)))) (q (q (q (w 0x18441e283c90876 0xb3e1c08f4284ab 0xc8e52681af1661 0x10ee3628bb7087d) (w 0x21ac0028ed910d1 0x10ec351807f10be 0x95400381e50cb2 0x1fe38d8611056a)) (q (w 0x1fc00780ed1305 0xc8c6ef407f8102 0x2aaa040c2b50606 0x3a12ac3030646) (w 0x20412a80bb15ce 0x20615a8303171a 0x1cea12ac1091549 0x152c19385671c0a))) (q (q (w 0x13b452c8c310e22 0xc15a871b10be 0xc9c083885e864f 0x31432e86110006) (w 0x217a193c07f000e 0xc15a82610212 0xad416b4261864e 0x196416783008877)) (q (w 0x3c02c81bb00ae 0x6cc0d781fb03ea 0xad4308871b0316 0x10ec00380c50cb6) (w 0x141c13f832704c2 0x28dc2ed878080af 0xe046a5864903ca 0x197c15a871b0242))))) (q (q (q (q (w 0x16604080c50cb6 0x31432f805710a5 0x380202bc07f10ba 0x1a8c69a86df092e) (w 0x59c01981e50cb2 0x33438d88690682 0x98642e885b04fe 0x1c441e484d7142d)) (q (w 0x1643628761087e 0xd444a7888f156a 0x79432c83010d46 0x222c1a0886d161e) (w 0x984444888d0006 0x197415a86110e36 0x197c283807f000e 0x16602b80cd018a))) (q (q (w 0x217c43481090b59 0x15c02c885d0006 0x15e040885900fe 0x87a02cc2f313f1) (w 0x47c319869912aa 0xb44587802f05de 0x16432c86c905ae 0x42400781b3108a)) (q (w 0xad4308871b0d7a 0x1fc2778057000e 0xbc08384ee805f 0x17f42a5402f80fe) (w 0x13bc2768a590a7a 0x1974003807f005e 0xc0202cc71b018a 0x3c0f286591e86)))) (q (q (q (w 0xbc27786bd108a 0x31432d800700fe 0x1c6c30882b500ae 0x17fc47a426180b2) (w 0x17fc45442cf916e 0x1d4c393815b119a 0x18043a542cf859e 0x2bac01380a285e7)) (q (w 0xb3c09280f10042 0xb5c15080cd10a6 0xbcc33b86270d32 0x123c240830106a2) (w 0xad435186490d92 0x17a423280590e7a 0x1c6c29e84d70e0e 0x13bc13085d90a6a))) (q (q (w 0x1fc0408057005e 0x197c003865d0cb6 0x2c3c5a74027818a 0x1a6416b82ed0242) (w 0x3c17981b315ce 0x1c1c013865903ca 0x1af42ec853d0a6a 0x1c03f802f09de)) (q (w 0x1c6c30882b500ae 0x2043bf826100b2 0xc02013c0c50cb6 0x3c0f286590ec6) (w 0x13bc35e85e1108a 0x15c003807f005e 0x16438d8611056a 0x1da42a54059804e)))))) (q (q (q (q (q (w 0x13bc01380590a6a 0x1c03f8057005e 0x18b2003c0c50cba 0x1664709402797c6) (w 0xbe273850f0a16 0x15e532821d0e75 0x16626d85730649 0x3bca03fc2bb04a5)) (q (w 0x38fc1694081877e 0x5d2062c2d90366 0x1c546f740f18df2 0x17e42b78e228243) (w 0x1d920bace210bea 0x94e38f86ef14fe 0x178a130c60b14e9 0x1d43c789d9074a))) (q (q (w 0xb3e3588a690fa6 0x145c156863b0fcd 0xf8c2a985c7059e 0xbce79583db11fe) (w 0x35d447c84df059d 0x3cac17983670e9e 0x111c6d242cf87b6 0x250a179c07513b2)) (q (w 0xd9e47f8327849a 0x2a6a1d2c0530805 0x15144a643c981da 0x100e246848887c7) (w 0x207a21dc4eb1c59 0x1c140f044898a86 0x12361d3893683c3 0x385a247c5bf1465)))) (q (q (q (w 0x3ac62b45078e36 0x9be13782788a2f 0x256a13cc1eb1419 0x20a442b455381c6) (w 0x1ce408d87aa8b5b 0x14de1dd85368bc7 0x1bb432882511311 0x180653888688bff)) (q (w 0x1942313c3c30851 0x1c4c38289e704a2 0x12f625e849084a3 0x1bea314c18b0f15) (w 0x16344ec462b8f42 0x206421b87bb0c2e 0xeec21f458d8fba 0x185e24482bf1532))) (q (q (w 0x2c8231dc49f1e0d 0x192e10d821d0d9e 0x1c7400681071b71 0x1b465cd81f48d7b) (w 0x93436a846b0ab1 0x23fc4a185f114d2 0x19741e186308dd3 0xc4c18882e48e67)) (q (w 0x184432e893e8627 0xcbc40847398e32 0x1c542ed8d068e77 0x1d660718d228e9f) (w 0x6cc0d484190bfd 0x27ec30887190c9e 0x3d3a05cc65b0172 0x11a44a1441988de))))) (q (q (q (q (w 0x387c31845ff88d6 0x2604057821e8c9f 0x2be17d82bb178a 0x1d7e25781711961) (w 0x1d86122824d0c8d 0x310a3b1c1c51e81 0x338a22cc42508b2 0xc1456f477d8b42)) (q (w 0x346c6194793856a 0x139c2c98cc28f43 0x1f9e1dd8e5a8f57 0x201240ccd7b1881) (w 0x1374307481d8b86 0x207e28184fd09b6 0x340a414c2b51329 0x16ac5f0484586b6))) (q (q (w 0x213e1f7842c909b 0x140c5c5844f15e1 0x3b74578486d874e 0x15cc2c28b84910f) (w 0x1bd462f88869113 0x161437a89ea910f 0x49c07e488f98be 0x16f42b78b0d0bea)) (q (w 0x22de2de8366824f 0x1b8a49bc4af1d05 0x19420b0c5f102c2 0x19743088ce71602) (w 0x25363ee8ae8927f 0x2c2a4aac39f14f1 0x2f3a4adc6791bda 0x28a4172498187aa)))) (q (q (q (w 0xf1e1e385129307 0x1d1a148c2990521 0x1bc21749899022 0x8c4d243c38786) (w 0x17e24cac70b19ea 0x279c3b249a7892a 0x1a2475e49dd8d9e 0x25824fdc833086e)) (q (w 0x137406e4a0d9dc6 0x87c4f389ce9427 0x14f43268764939f 0x285639787808c9b) (w 0x8f41218f1b0e8d 0xd7c62e83910d12 0x20c4197833f12c2 0x183448a4a17900a))) (q (q (w 0x8f412186469453 0x1d1a323c7610722 0x28ce2bf85f1088e 0x279251bc4e91b61) (w 0x19124f2c4cd00e2 0x135c37a82e7185e 0x6c1da4a658df2 0x1fcc5858c0d199e)) (q (w 0x17ec19f8b970faa 0x29b62ba8b370bea 0x3b6a53ac4a91d0d 0x2541424a7f8d02) (w 0x126c2dd85f0850b 0x2e2c1e985709537 0x2ccc67745719416 0x2a9e2a187a0954b))))))) (q (w 0x1b74371822716fd 0x236646c88fe844f 0x38842fc82251e3d 0x2eec5bd8b0916aa) (w 0x2aae1b181730722 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,16980287575),(3,127008962437301),(15,6789194545579405975685),(19,71335183677961896652873934),(20,8117549279416625111173),(21,116561655931021),(23,8080646798915438805127),(26,436900845800923153),(29,55617266090229096805867612),(43,76776087835077566113988807),(44,563001636575420442),(58,51132458672198),(62,8301958159064376705157),(63,860288146155643045),(64,8892371100950303678637),(66,4685981958110337048617),(67,27203708975712865108738092),(68,140204578554060),(69,4422080338314117699579800034803847),(71,16040190086),(72,628947897750361596845895303334),(73,69827377356839),(75,9408924972108949561510),(76,68010047270111171421732997),(77,9371648620262064889941),(87,609139345558503447513672261782),(92,4888650045273899197649841059971253),(95,609134811717862121814629720211),(98,1031425481885515910),(99,100067639189659),(100,1736791),(101,7748474768760792842387),(103,8523224525002509697087),(104,15089819474207067652100),(106,571987392802971689),(107,1085493417432424617),(111,3099179116718851145732),(112,27203708975713965157335084),(120,391853303447052295),(121,116560313417877),(122,139653010940118),(126,38388006882171850487922716),(136,139103724535895),(138,508963388110798895),(140,9224371956933029240979),(144,1148541614467752086),(147,38388006895682101157822516),(148,117112150016204),(149,88859848194340627136561192),(151,8375677594009993519254),(154,69822255308813961362661463),(155,9408924955616275120230),(161,8301958157414907936913),(164,8892402627796626940069),(171,4685981957011764920356),(172,53332488618047),(173,307038147283241843596432998420),(174,16175079550),(176,5172633493306766826251792895574064),(177,17114734656),(179,99515802632220),(186,309514329740787404001386004512),(190,98966516178965),(204,9076653871010919268502),(207,4612194980717128228937),(214,828761848849604741),(223,9408852905719624179910),(230,17531416839961858464342022),(232,10847144912193109417993),(240,9408970008105223291046),(246,4058770141607484596265),(247,1040435979809628329),(255,126455716831369),(264,68009641311112967805321352),(265,572019282331312175),(266,648580475258634272),(267,4575080792545045086236),(273,572019281996062765),(275,279807697290302658488111005712),(279,2656412220204165152772),(283,567044850418962585529831628948),(287,17114603584),(288,33247747683392912806502438),(291,255046176790498861839869681708),(293,30239925592079),(296,77078282337941882249027756),(297,77078097798420454123036742),(298,8523364137141049639047),(301,13825794191),(303,1139548160517644493),(304,9076870067981147463751),(305,2576175538829833489089161882615852),(309,90716622331972),(311,2271852729299684337516471925555249),(314,138546988826686),(316,8855468541822558871569),(322,752686888506613150203798364169),(328,132503634845841),(340,454917444139032612),(344,17114832960),(345,4462585730052859261148631011664020),(351,1085494519158989007),(352,8707655931444088512657),(354,8560262142083443753095),(356,1319623416538112078),(359,314474553005990649944881946668),(366,1035951617675673664),(367,55617339886213690410459230),(368,4058747614811174461495),(377,572025877320769606),(378,105014636109975),(379,855785096552431766),(383,9076653869361651949718),(393,3959873558),(394,140202833059893),(395,574473998380395573308752715798),(396,15101075568),(398,495452588557656105),(399,31133049948873632766033936),(401,1031430430359216309),(402,4612109407376003186714),(403,572025878461538351),(423,4575053767648745979932),(427,17113776192),(435,69827377741871),(441,9408699765738161119380),(443,140200686117036),(446,69825297276990),(448,140200551833772),(449,105565935550637),(452,125906363785385),(453,314474553042879636692636647468),(454,8560329705974398378119),(466,1035947224730230935),(469,454917443333464069),(471,9076843046385531273315),(478,8449568153646822473861),(481,70126147119326133319180421),(483,8117540287063461625989),(484,8560320691626237665413),(497,1013427028241260745),(509,131406270963909),(513,9408807865323961368719),(517,9664208929),(524,69827377619015),(525,66498779337646440900370566),(537,382836208453361669),(539,224306412503116),(541,9076811514592278274183),(550,9076820505846466666662),(552,4169419074803425943564),(553,391843407506776071),(555,76171182117838041390915780),(556,574473095154568256077478568134),(560,17114341500),(561,9335083938325132976273),(569,16980385856),(571,1040432131384615062),(572,38387453479846891496267846),(577,7637744768020833730696),(578,631424986976031819071848169606),(580,8892371098751414640836),(582,454914145604149284),(583,85768417280087),(588,16175079488),(590,240187571441019951737509085201),(593,11953868503918762827785),(595,563003284902903825),(601,831929559901807477600748306448),(606,72846562295392469364818062),(608,74357830281905344559308966),(616,8855446084306689687696),(617,1080987069898621072),(618,1071984270166769830),(620,53332488675393),(631,1753300),(632,328789163828887559),(643,594283158466672309414565298359),(651,564567156693426004801430487197),(653,9076811516241478590662),(666,999917878962077846),(667,1085494519158907081),(669,1013428127551529110),(675,15100510272),(680,69826371108911),(681,66498890031623881197068435),(682,5172623584951930333818784113606856),(684,33854018585804027250196524),(685,15101075582),(688,121508518387858),(689,77077913371533560258347208),(690,108312969576589),(696,4990022472861050915551807011364884),(698,508942495712141344),(704,508960089374457885),(707,906210194089666827543739220009),(710,21104030014089462360109902238228889646),(711,1139527816062607517),(712,37480131907821365579317276),(717,139104060399773),(721,752170964343382117),(726,100061397131317),(750,140202833862860),(753,986394433817075869),(755,68726255394893),(761,37480869804611960045961244),(767,69827377635407),(768,138546988638263),(769,1080956276928512065),(771,552186547153396171486105084037),(775,27203967239142594794635270),(779,8892371100951109099721),(780,15089896044747857125382),(782,572024230469156911),(786,572024780225306694),(787,70126147083293487807922309),(788,743144521755697172),(789,302088200883787143912926838834),(796,132505782591689),(797,436895898267099168),(803,463909248888594464),(805,631424986754742959876469121207),(806,42374213577181429352227435052864430230),(807,70126147137343280272146580),(809,68725181653069),(811,572019280922140745),(833,980486898678163469707078221865),(837,1139541013222080686),(838,37480722248663321169739820),(842,571992889958408224),(845,10470006849),(857,463926292661289037),(858,252568181091784311385539313736),(862,569519521387309359252769267859),(863,68010268698602296885616785),(869,76775645059170552631640265),(872,2029367053930694230052),(880,16980123760),(883,8523301086745326813319),(884,21104030004186244424891751680094715948),(913,4612240023311276949550),(917,68726725247027),(918,7121298997547969519761),(921,8523427210626784854149),(924,1040457422434017446),(925,37782363340203725328597036),(927,4612194984565687418948),(928,572024230469533743),(935,9408852906269715611783),(940,990910679572783251),(943,62128917241873),(944,56629546967087),(945,4685981958109330333737),(958,8302007727800288780421),(961,213856219611140),(962,436900846605959197),(963,216055242866692),(964,218254266122244),(965,414377898519330836),(966,213858904293420),(967,222652312633348),(968,224851335888900),(969,824258248953725061),(970,1080917243191697440),(972,70126147164364328548991125),(973,3350793),(974,10469777441),(975,508966136890007593),(976,4564091872093495685051753457516701),(977,12483657775),(978,1040457421293019176),(979,3252501),(980,81368155865140),(981,1031448024424554697),(982,3350805),(983,495452590436704303),(984,495452588557590569),(985,508963389318815791),(987,2400521),(988,3252517),(989,37783101318059662709833774),(990,123709890871453),(991,3350821),(992,1148550411634647206),(994,3252519),(996,3350823),(997,216057927548972),(998,14646976032994075500562),(999,217707194990636),(1000,16624611785777595736539140),(1001,222105241501740),(1002,224854020571180),(1005,591772819648234395010685583436),(1006,213861052039244),(1007,216060075294796),(1008,37480242601799905253621788),(1009,14905478154053499658272),(1010,279805279438555332391464910852),(1011,70126147069782688925884552),(1012,62129655373872),(1013,3350845),(1014,13429734148748914237484),(1015,8523251547150365327510),(1017,3252549),(1018,959353042293014660),(1019,77077839584549018143350918),(1021,76473450452711899523522708),(1023,3252551),(1024,3318087),(1026,222657145061452),(1027,218259904036963),(1028,217709342736460),(1029,224307217989731),(1030,74356280539203979342659716),(1031,222108194734179),(1032,37782363340203724858834988),(1034,3318097),(1036,70125999554385140944257157),(1037,74356059178275094828253334),(1038,1824011181775077452),(1039,3394583758416736583686),(1040,10773389486384832880644),(1041,486444288650321940),(1042,15053052124237509918810),(1043,33853944789819433645621292),(1044,7932928714644005372054),(1045,486444289657053225),(1046,9335065928324669931654),(1051,138548934615093),(1054,8892362091552025682056),(1055,72846230253995843654844549),(1056,1076477972109123721),(1057,47833118335026),(1058,35737819226129),(1059,10469515317),(1061,85771571437601),(1062,9335020892328060952733),(1063,70125667467950870095790215),(1078,269901457077455982749745725444),(1089,250091091644622525645818544165),(1090,8523260544995784310824),(1091,309515538334610672296990679046),(1092,309518863286488021993932832784),(1095,563005484463398985),(1096,508967237542346769),(1097,15053052120388346691657),(1098,722987208486467894123423760388),(1115,572025878663061551),(1123,139103254085719),(1132,9371909829592087273534),(1133,572019281996005441),(1134,4575080792545045028892),(1137,106115288703030),(1148,463922444504809545),(1149,869294244891885622),(1150,828761848581169285),(1151,69827377741886),(1152,69827377741879),(1153,307043285439372167850207289372),(1154,563009333223923780),(1155,9408812373322977894601),(1156,463909248217432086),(1157,463922444504735766),(1158,69827377766455),(1159,1148550411634647238),(1160,1071984270166614182),(1161,572024230469492798),(1162,37480427091741046554869788),(1163,102265387180181),(1164,67624126308374),(1165,69825297047574),(1166,51682885394454),(1167,34088551882774),(1168,47832917008437),(1169,563012083211083824),(1170,9408852906269715611798),(1171,815249400431542409),(1172,7969952822025367224453),(1173,7969952822025367494789),(1174,60480052568134),(1175,201766424133708),(1176,9335115478367811109060),(1177,12953043068),(1178,8456732736),(1179,62128917282833),(1180,1139531116745236676),(1181,101709120978984),(1182,8338387735762541396008),(1183,609138438938101369166222458921),(1184,8523368657784919367830),(1185,69827377872990),(1186,30240126828564),(1187,35737819283485),(1188,968384434159108228),(1189,101716972797992),(1190,27203930345656096844718084),(1191,69827377872958),(1192,9408852905719019782279),(1193,572024229194113079),(1194,887277853652852772),(1195,135802035544212),(1196,30240126607365),(1197,15053106176229601189969),(1198,76473781971622239651889184),(1199,137997232881726),(1200,3320765255823988736044),(1201,7932928714643804070023),(1202,101167217746067),(1203,117110337872019),(1204,626466576951970530033482834068),(1205,1013428127954018461),(1206,9408668240540568223894),(1207,8560320698774204096645),(1208,9076653869361651695763),(1209,16949563708181030193928527322701692967),(1210,463901001746030614),(1211,8560262140434176327816),(1212,9076843046387410083975),(1213,7969952819276588228755),(1214,100617327526020),(1215,8781695141206178586793),(1216,436896997912944648),(1217,391851654649405462),(1218,125352715100269),(1219,56631627382820),(1220,309521886043722883689045409836),(1221,950360688727212182),(1222,46733808001044),(1223,572019281996005438),(1224,572019281996062790),(1225,279801652587471656091822325789),(1226,4706086068968265568331064403099785),(1227,101167352160404),(1228,72845197092194933510815880),(1229,9076816019291618295955),(1230,7969952819276588228756),(1231,53198639728292136364343429),(1232,9408947493956988068030),(1233,571992890495352870),(1234,8560320698775009566884),(1235,436900846203641888),(1236,9076816018191838306482),(1237,33854018585810625662386222),(1238,90712930852902),(1239,69823350833184),(1240,1753173),(1241,109960826789897),(1242,2292135137996457148764911801876486),(1243,16979255380),(1244,76171182117838041390874820),(1245,563003286044147789),(1246,623994323909329235074650570885),(1247,178676679950412),(1248,572010484829143110),(1249,9335097462319832735945),(1250,9335097462319832735908),(1251,9335160511064274591891),(1252,34088551882790),(1253,4612194980716322824212),(1254,4612194980717128228932),(1255,77077544414123640489361580),(1256,131400163139639),(1257,454892702644117542),(1258,70126220825214540153888823),(1259,74356280566225577106915463),(1260,69827377856604),(1261,571992890495377446),(1262,5172623587974540044265836049186988),(1263,436895898602479645),(1264,463926291520200745),(1265,8855464076159572877366),(1266,72846230199944401588134033),(1267,140204578291884),(1268,9076883578784056991945),(1269,454914145604223049),(1270,574464934056645516158470684704),(1271,8560329705973458854023),(1272,563017029805252677),(1273,105561640116311),(1274,7383104139014794921884396546482217),(1275,81919790981188),(1276,101167352160420),(1277,1010196855121254340687550840876),(1278,508960089106333704),(1279,1031425482020004013),(1280,508960089106333764),(1281,495452588020785190),(1282,9408965512754617892927),(1283,563009333559468052),(1284,2398315445652467793924),(1285,454910296977907782),(1286,314470018759291247951140470828),(1287,97926681115946059326627910),(1288,382843355278901268),(1289,83419017873729301931794436),(1290,1148555909796724928),(1291,2535578530158493189528100138393632),(1292,69825297104947),(1293,436895898602676297),(1294,70126220757660545743331415),(1295,139103456305349),(1296,47833118335014),(1297,9261373541367915528358),(1298,30240126844950),(1299,8560320698775009263749),(1300,37480500892228140275187740),(1301,563017031214735452),(1302,8449599696438547423365),(1303,9224480046622218576019),(1304,35737819324454),(1305,563017030140936269),(1306,9076811516241478590614),(1307,8449599694788474601619),(1308,990910679572709445),(1309,279803768650386846661162041373),(1310,70125667467947571225600133),(1311,972895731307806868),(1312,2072790),(1313,69824827285557),(1314,60480052420678),(1315,495452589698629654),(1316,572024230469492830),(1317,4169401049959085973511),(1318,106115691372716),(1319,14362534021),(1320,77077544414117043620905126),(1321,8523409190731657134287),(1322,9076811514592278274246),(1323,9076770979995400183955),(1324,972895730301067411),(1325,8302025731200729120908),(1326,60480052568102),(1327,1026923531727184040),(1328,9076694401758298259591),(1329,9076811512392852299977),(1330,74357129228998971589320742),(1331,572025879736918045),(1332,38387490413869084560539692),(1333,3800452665382795665449),(1334,170159960834390842209610598082578957656096),(1335,21103786617748694219743315196033695776),(1336,69827377684535),(1337,67627347927110),(1338,572019281593335881),(1339,727939572700690847966047551493),(1340,563012082606833700),(1341,508946894631018513),(1342,8523251547150365376687),(1343,563012081197359145),(1344,8117526747124300128389),(1345,1764713253186938012756388855562244),(1346,69827377684542),(1347,9408708773487305965734),(1348,101167217582213),(1349,486445391383535689),(1350,101167216762901),(1351,9408884439714383716527),(1352,463918595878494230),(1353,572025879736934494),(1354,34156250045217882449068076),(1355,124806919266468),(1356,1040455223679312073),(1357,508960090381541455),(1358,8302021240249378193558),(1359,9408852906269715513494),(1360,572017632728301606),(1361,508966136420106257),(1362,4990062092083231698630300707397830),(1363,557140121105158536195325821085),(1364,76473819184913246393303190),(1365,69825498693697),(1366,70126220906302428157116551),(1367,22542538678277),(1368,138001058799764),(1369,572019282331623472),(1370,1148538315932745878),(1371,8117310574342186369157),(1372,56631627399206),(1373,139102985871469),(1374,69827377684545),(1375,131951059410985),(1376,68725987065885),(1377,572019281995743270),(1378,6494006103054195196039),(1379,131954818285649),(1380,9335065929974743187604),(1382,959367338091946117),(1383,71335183677961894102368397),(1384,30226466255621554296102916),(1385,309519165997544756919897989124),(1386,125355601207437),(1387,72846082639502610793832584),(1388,1787980734951661572),(1389,222657480679500),(1390,508942496181780497),(1392,70125667467947571359662214),(1393,900819985864597567),(1394,950363987329343654),(1395,101167217918085),(1398,1071983720276877513),(1399,563009333827960868),(1400,3136320334185749331972),(1401,508960089106317320),(1402,508960090381459488),(1403,6789217026189180969028),(1404,69827176570927),(1405,31131979875570177766735876),(1406,1139534415213011077),(1407,91812442480676),(1409,106115355779217),(1410,869295894964731967),(1412,69825498669118),(1413,1837530776884428881),(1415,99516339626118),(1416,508967237811183693),(1417,1130522268155822230),(1418,495452590638030889),(1419,53332488708128),(1420,53332421115933),(1421,71939609662750368669941926),(1422,37480722248671019093557292),(1423,50583642480660),(1424,9408965508355497320620),(1425,53332421550112),(1426,15053052124237375643680),(1427,53332421550148),(1428,572010485097168925),(1429,572010485097603104),(1430,70126220933327874010955926),(1431,70126220825214540153864254),(1432,106115154485412),(1434,69822679785494),(1435,508960089911697440),(1436,69826572460049),(1437,572019281593229374),(1438,9261238420729274294334),(1439,463924642386993193),(1440,69826371133495),(1441,65289669037080275546341511),(1442,9335025395928627847325),(1443,9335025395928628043977),(1444,463922444504588329),(1445,9335043363041425858654),(1446,69822679752751),(1448,62871559003799854209179781),(1449,9076667383459068944534),(1450,8523595835),(1451,8523620411),(1452,572019282331623504),(1453,66498963696978244131766412),(1454,563012082607079492),(1455,2361444478803599786012),(1456,56628540219439),(1457,623994323614019177216954728608),(1458,4612194980717128228900),(1459,53331683303456),(1460,15053052124237241376800),(1461,15053106181727964635217),(1462,564567156693471051243937071261),(1463,990910129817329812),(1464,2535548814156867580247910194921476),(1465,4362461201),(1466,9408965508355497582782),(1467,508963389318750249),(1468,69827176046639),(1469,69825296998447),(1470,864790645533081748),(1472,33852284393686771224117264),(1473,486444287844851717),(1474,33853465129440271045066768),(1475,33853243727977340482420752),(1476,1040453574143418569),(1477,454910297112125460),(1479,9076798001594171465878),(1480,9408884439714182652111),(1481,968374535333134468),(1482,118209782145156),(1484,62129789337645),(1486,38085258954455229361668140),(1487,68726255427661),(1488,454893802491289620),(1489,463924641380319239),(1490,56631627227183),(1491,59380540940324),(1492,85768417058849),(1493,463924644199129120),(1494,9335133494965008302272),(1495,279804977871408416812916228142),(1496,105007051849766),(1497,59380540940356),(1500,55531578957860),(1501,69826371133505),(1502,69825297080375),(1503,69825297129531),(1504,69277554966592),(1505,454917444139106381),(1506,1022421581367271574),(1507,56631627014151),(1508,990910129817288852),(1509,76473782453516195873693729),(1510,572024229395554336),(1513,563005485000196132),(1514,15100526704),(1515,631425591586592153365460287678),(1516,1040449725718405270),(1517,69827377766462),(1518,7932969250889076744342),(1519,117110136283270),(1520,8117535783463230546077),(1521,1031444175731146949),(1522,972895727079120967),(1523,436899745617936407),(1524,222105711263773),(1525,972895723387936791),(1526,69826370846779),(1527,623989487689483388551901184148),(1528,1837521980522930254),(1529,33853944789827131569438764),(1530,572010484829044787),(1531,27204004132632391682940934),(1532,5172633490890096238072543470485671),(1533,828762948897914908),(1534,109407917236306),(1535,1819489987478298665),(1536,8449622212786611527828),(1537,680113367083835445),(1538,9408947493957323702462),(1539,7969961829224622252167),(1540,314465183056012789434441646124),(1541,139103053717710),(1543,51683154124822),(1544,1148550411634647175),(1545,959372835784401053),(1546,14905473675745324285998),(1547,70126220906306276918108296),(1548,68916741670855888258367620),(1549,33852284393686771089858576),(1550,609133602681357536392912232594),(1551,563003286043754525),(1552,1824027674583752780),(1553,1139529467276009619),(1554,563012082606932016),(1555,121502545199136),(1557,15053106167432971141196),(1558,9076798001593969721415),(1559,9076798001593969074199),(1560,968374535534575763),(1561,981902929958609095),(1562,564555368375268550273622294676),(1563,999917878962077875),(1564,968391031363379333),(1565,68726725247067),(1566,574473094970082794893887996036),(1567,72846340893919642727358599),(1568,8560262142083443769477),(1569,574473094970082798742581878982),(1570,972894630655205523),(1571,65289669010057028514799751),(1572,67103352950434537419497510),(1573,7969916788280344584325),(1575,8191327264457543311495),(1576,8523395679932774531204),(1577,8117490718327281189009),(1578,959367887847833757),(1581,436892599463739424),(1582,463926291318824992),(1583,563005485335814217),(1584,53331616145440),(1585,98531513046213137300832328),(1586,1035913684591624257),(1587,1026906485336866881),(1588,463906499438460975),(1589,67103352950408152362049634),(1590,109406776270916),(1591,77077913394053208803508400),(1592,1148538315999994054),(1593,88255311515560969450618884),(1594,1013431426489106636),(1595,123709890928846),(1596,8302007727800893161668),(1597,122608969900183),(1598,119859250946199),(1599,279807093676060184251115978796),(1601,436900846606229533),(1602,117657878831238),(1603,3732416491514292774937048946237510),(1604,1035950524204638342),(1605,572013783632502857),(1606,55617265986633110162939977),(1607,454910296508121096),(1608,130298906689604),(1609,69827377766429),(1610,508960090515644448),(1611,4990042280206309504225034221305990),(1612,508963389319012425),(1613,572019281996030017),(1614,16980516928),(1615,463918595744276548),(1616,30225949719762040749342724),(1617,53332622934033),(1618,69825498578973),(1619,572019281593180192),(1620,572019281593180189),(1621,609138438975003851867372839078),(1622,8892375604550803300525),(1623,508960090515800137),(1624,53332153073696),(1625,53332153073729),(1626,70126147164368727669645445),(1627,10219933115482406223945),(1628,9076770979996407218326),(1629,609136019573626447386241253544),(1630,572019281391935567),(1631,1148540514956067020),(1632,1031445275377049801),(1634,887268506998317097),(1635,8449437547608159789189),(1636,8523368657785120546951),(1637,454914145604149268),(1638,563003285842878496),(1640,9224480049372071608498),(1641,990910679573217413),(1642,887310293809660038),(1643,8523355139278918459429),(1644,66498779337637093843378310),(1645,549493036112338997),(1646,140202699579596),(1647,68725987008541),(1648,100065961238662),(1649,8117540287063193264261),(1650,35737819324438),(1651,1040457422299799716),(1652,9408884439714182586569),(1653,53881573171255),(1654,8302025743298712903840),(1655,8781695141208057897161),(1656,69823350833169),(1657,8523368657784918950023),(1658,70126147096801536703266948),(1659,212949263467218826628199448582),(1660,8449581680390569533588),(1661,1139548160517644445),(1662,9076770979996205965462),(1663,972894631594926228),(1665,35738288988177),(1666,572025878461554743),(1667,9076798002144061571207),(1668,1080994217999245484),(1669,53330676531248),(1670,53330676473904),(1671,9335137996365948010660),(1672,4686035998007800373303),(1673,1139528917520589001),(1674,72846340893922941463986312),(1675,37782252628212986168066092),(1676,62126769496081),(1677,68010268680581851062206621),(1678,572025879736934462),(1679,572025879736934455),(1680,463926289976598566),(1682,8449581680389965119635),(1683,75566940541929214574641284),(1684,74357129233564152391417988),(1685,8781695141207319584934),(1686,571992890495352854),(1687,571992890495377430),(1688,508967235931873297),(1689,9076798003793396162695),(1690,508967236401635369),(1691,8892362086054467592393),(1692,67405584369311056089612424),(1693,4990042282019735149658621567631494),(1694,810733704968315012),(1695,572017630178107414),(1696,9076622340864584368191),(1697,9076798003793396162710),(1698,463918595274448951),(1699,222104905957405),(1700,4612194985665198825513),(1701,7932955736241568268438),(1702,9335065929974743187652),(1703,454917440850173957),(1704,139653010940109),(1705,828762948898160788),(1706,30829748465705265861550086),(1707,10469515297),(1708,100617462030484),(1710,65289853509024612403519621),(1711,423386197419933718),(1712,1144046262788145329),(1713,463926290647785513),(1714,8523251547150365376678),(1715,14315123807345938309124),(1717,1837528577726980174),(1718,9408924972660920205478),(1719,38386715538020300621275180),(1720,28715308972093318854197292),(1721,88859848212345678522023942),(1722,51682885427219),(1723,1842018980395655174),(1725,123709689569481),(1726,423386197889835030),(1727,6789194545579406041221),(1728,53332622778385),(1730,436891499951816733),(1731,131957436235919),(1732,1787975784867209222),(1733,12027736547755672788998),(1734,139100301344855),(1735,495452588758982663),(1736,117107988004892),(1737,70124486754712069675851909),(1738,563012082607030308),(1739,50583239294995),(1740,53332622876701),(1741,69825498677277),(1742,69825498619933),(1743,70126147164364877029589126),(1744,1031442526463664276),(1745,9335178463332792803345),(1747,463926293466570784),(1748,631423777755100336306609701014),(1749,572025879535558743),(1750,1008892084880941089),(1751,131399223705680),(1752,8449599694789079015572),(1753,131957302001805),(1754,1144000075715584033),(1755,88859811120687052333850660),(1757,571985728915503451014106456151),(1758,1139534415213011092),(1759,81917307691044),(1760,8301940153461960220805),(1761,4685981960860659916841),(1762,53332488618063),(1763,69826370822199),(1764,2656506796896321347588),(1765,454892702778163205),(1766,563012081533165641),(1767,9224480048822248685746),(1768,3959873574),(1769,508966138030661649),(1772,54432000286740),(1773,121502545084448),(1774,508962288800735305),(1776,4685981958111276490793),(1777,4685981958108659130390),(1778,572019281996030007),(1779,563017029335531597),(1780,508963389520404559),(1781,1918587496001439842308),(1782,68726725288027),(1784,563003284634443793),(1785,508960090045882400),(1786,3984951635166512840726),(1787,1144031959606591520),(1788,8523538487),(1789,572019281996005431),(1790,563003286044188752),(1791,572013781216305193),(1792,309519165997522238921827844102),(1793,130300651741276),(1795,62127776063527),(1796,1139534415213011140),(1797,307043285955912527111399260236),(1798,999917878961823879),(1799,999917878961578119),(1800,572025879736918108),(1801,98966516703367),(1804,100064081977431),(1805,38386900045993434027507756),(1806,1013429776953213073),(1807,1022438075987951764),(1808,53332622811168),(1810,2190750330704319398414422263578668),(1811,30829305680793252013326340),(1812,4169401060405856100425),(1813,74357239914028594649227399),(1815,67625804152854),(1816,27203967239144242988359686),(1818,55315034761450421757214855),(1819,161079661477892),(1820,3431328597536392921092),(1821,508967237542551600),(1822,139103053660317),(1824,828761848245461126),(1825,495452587550908438),(1826,1148524020670062645),(1827,999917878961954963),(1828,37936372719621),(1829,454892702778335252),(1830,66801121450496542247518344),(1831,65289853518034010883276933),(1832,7231929911395786563693),(1833,29017651170518961356374044),(1834,8707908163811694452869),(1835,572024230469533775),(1836,3984951630218375274549),(1838,563001085946871837),(1839,14942268071505056833607),(1840,74357498236005668642668679),(1841,563003284903239712),(1842,4706086069875033720009534223843460),(1844,508942494772543524),(1845,14647093138680357363716),(1846,563003286044188737),(1847,121510330744989),(1848,66498890031625530464845957),(1849,9076870068535266394151),(1850,563003285440184340),(1851,53332488618013),(1852,311994743623349224523654709292),(1853,9076870068535266394247),(1854,30830929165428868883472390),(1855,463904850171043881),(1856,463901001410486280),(1858,314474553411819013518439956524),(1860,8560329707622524969126),(1861,69822679662614),(1862,28715419661567709145317420),(1863,720662262176702604),(1864,549493036447842323),(1865,122604070346807),(1866,56220954277334207261982860),(1867,69823350833181),(1868,51682885550135),(1869,5071152112789361040432389019574406),(1870,572008833883758630),(1871,427876053151957025),(1872,309501634506917822615355801604),(1873,508960090515644481),(1874,70126220870269782511984775),(1875,11953940565911451246596),(1876,9076811514592278274198),(1877,6778798125),(1878,8080646798916378140820),(1879,224854490390574),(1880,31131795439656287464644612),(1881,4612091385279905538094),(1882,3800484189480675614761),(1883,990910679572979859),(1884,161082346160172),(1885,250093508758283898966786744324),(1886,68726725238869),(1887,135802035544228),(1888,98417364869254),(1889,1035941177416278183),(1890,563003285440143392),(1891,4612194981816908029993),(1892,2576175538225075449395465706487852),(1893,572010485164728400),(1894,1135030266232430748),(1895,34156176249234388490338350),(1896,8302034750498370273430),(1897,572024229798355023),(1898,68725584339012),(1899,563005484866117705),(1901,508966136889843753),(1902,454917444138770437),(1903,69827377872951),(1904,3726683708984293662752),(1905,69826370871355),(1906,414377900130246676),(1907,58337533705856942135672968),(1908,549493036112338963),(1909,563017030879060045),(1911,572024230267854903),(1912,14646962515047495122948),(1914,119989577323913041765015622),(1915,68726725271643),(1916,563012082741321796),(1917,74357129233564145680179283),(1918,3320765255823988760622),(1919,1787940598146211846),(1920,4612194981816908292169),(1921,62129789599789),(1922,499943544405434436),(1924,30829748429675369062522886),(1925,4686022487208381456452),(1926,563017031214809165),(1927,52232104517700),(1928,2535603291982257528956823393386540),(1929,122106193677446371126640672),(1930,572019281995808830),(1931,807167736395659413863899660294),(1932,98531217821736868141146180),(1933,67627347927078),(1934,572019281996005414),(1936,572010485164662857),(1937,309514329703916443748513726508),(1938,968375087236694163),(1939,53332152950839),(1940,51682885427238),(1942,56631426015279),(1943,62127776071725),(1944,69218862422775455957721223),(1945,8449599694788474675347),(1946,29319956358351318570876972),(1947,117108525670534),(1948,1013431426824708302),(1949,35738289020960),(1950,9408695262138332397718),(1951,8449599695888791535749),(1954,454889953395015685),(1955,8523364153085176357047),(1956,83022926913668),(1957,77077802650515278864507046),(1958,2292127711867563191954186176897030),(1960,572025877991931983),(1961,549493036112371731),(1977,88255274414892394825711620),(1979,508966136890007569),(1987,17114603644),(1989,8456732768),(1990,1819484489450373164),(1992,15101075580),(1993,17114603632),(1995,17114833008),(1996,1751948085346484228),(2000,62129655373895),(2005,13429788191944442880044),(2007,1783494178157273166),(2011,9335137994714801275044),(2012,572019281391763503),(2018,217707664891948),(2020,1148524020133707828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c2368c1bd0da1 0x1443449f18892 0x10ec715843e9597 0x184432d8cac95bf) (w 0x3c6078845295d3 0x2a92575c57d119d 0x2a9638c83f10a86 0x3a580c4a91bf9)) (q (w 0x18945244b0799e6 0x29262ce83c68c4b 0x1f42558cab110a9 0x3d4435a47d1855e) (w 0x3a449446b58b7a 0x2c360c58dbe9253 0xd1447f8a331add 0x35ac5d94b338e42))) (q (q (w 0x2d365a6824e969f 0x1cd42ef81191291 0xc4c12288dc96ff 0x144a122c2e705ca) (w 0x2e362b58745198a 0x2cd2511ca230ec9 0x177c6a14b9781ee 0x3a4c68d4b9b8e2a)) (q (w 0x2ede1f78424976b 0xca25e7c4690bf5 0x2f4610f837713ce 0x2152247c583091d) (w 0xaac7484c0d8606 0x15402384268557 0x30a6029842680ab 0x31361f585d90921)))) (q (q (q (w 0x21a462bc34710a1 0x11c02282f698b3 0x32b6351894e9903 0x41c52c8ea91865) (w 0x10fa661c71d0a86 0x150c084843b0a76 0xc1c4cc443b8e3a 0x1ba40a78058998b)) (q (w 0x23fc5aa85f51466 0x276411687210b8a 0x3a540a04ccf8af6 0x3406199896099e7) (w 0x2582691cc1310a9 0x3f26adc36906e2 0x21742bd83870b8a 0x3f642a88511826))) (q (q (w 0x49c4ec8a330dd1 0x160c3908349066a 0x301c5ef8996824f 0x1e1442e84e50a82) (w 0x1714093885f02da 0x2154181838701fa 0xc0e58288fe81fb 0x1ba62bd858310e9)) (q (w 0x218442d80fd10d1 0x1dbc43540fd8632 0x1dd443380fd0f0b 0x30cc29e40fd90ce) (w 0x304e010800e960b 0x234a6b4c00510bd 0x112c25148c7918e 0x3b22225cba7130e))))) (q (q (q (q (w 0x2a3c4e748d38afe 0x208c0668b8c9af3 0x1f525c6c19315de 0xde453e4d83867e) (w 0x2c1e5ca8b0694fb 0x2c1c00781e51315 0x36962b081409317 0xe9c20b805b110d)) (q (w 0x36e65878874910f 0xb5a6dfc65312c1 0x303a6eac2b901ca 0x19e439f45b58b6a) (w 0x10fc73783c68e7f 0x4141ee8522878f 0x13541fd842c820b 0xd1468043dd8856))) (q (q (w 0x3dc0dd8b2c87f7 0x3962607cd2f13b6 0x19e439f89cb09ee 0xb943e882e889ef) (w 0x34067558e248fa3 0x21526ebc3451d41 0x139c7564af795ee 0x2ab64bc8aac9bbf)) (q (w 0xf76022805107b9 0x21de455834110ed 0xe9c4e58a8d14f1 0x37be72e8e10951b) (w 0x3c226fec7eb0695 0x31c421f4e058656 0x359e3ee8d669c2b 0x1b7c37284451529)))) (q (q (q (w 0x385e2d08758888b 0x213e21f8d7b109d 0x227c44e89e31765 0x388e0b885f693c7) (w 0x39a2712c4db12c1 0x3a6c2864e2b838a 0x142a398c7310b2e 0x19fc5074e2d97c6)) (q (w 0xf5c23d4e338cf2 0x16a42a0855288f7 0x5640aa891e8aa7 0x2b9c42a4e3f8bf6) (w 0x3966383850e95cf 0x34aa72dc4df19b5 0x252c42a4e5d8cc2 0x1ab45bd86e29297))) (q (q (w 0x2aae2e28aaa96f7 0x33fc7278a57001d 0x1147264e4f89ca 0x32e41dc8e4f0a16) (w 0x15044838715087e 0x39362a08c7109ca 0x21524b5c96b10a9 0x177c2aa4e4f81d6)) (q (w 0xae442a4555887a 0x399e2b785f48573 0x1b8a075c0eb0295 0x21d2741c6ad16f2) (w 0x12a453f487582da 0x105a743c9610b1a 0x1482748c9f10942 0x1d847a6862b016a)))))) (q (q (q (q (q (w 0x248c206840f0f12 0x187474186831e1a 0x195c39086ad16f2 0xaaa05ac05d00b6) (w 0x2d7c3ea882b1016 0x162c3528edb0f3e 0x1e244f88f0d0942 0x1eec4ec86831d0e)) (q (w 0x16c32b8721016a 0x2b643e740b580ba 0x14741b3840d14fe 0x17405a84df0b8e) (w 0x6860d08854816b 0x2152155c2d110a9 0x6b442a42d185aa 0xb5617f8854835b))) (q (q (w 0x2152169c2d310a9 0xb6442a42d785ae 0xbfe47e885485b3 0x2152077c2c301dd) (w 0x39442a40e781ce 0x3b6076885481cb 0x2152184c30910a9 0x249c42a41a7834e)) (q (w 0xc161828854881b 0x215215ac2b510a9 0x6a442a42b7856e 0x6be0d788548353) (w 0xc320d9c1b310a9 0xb0c0da430d8586 0x6e616181b8836b 0x2152290c99710a9)))) (q (q (q (w 0xb0c06345c793f2 0x18ae5448854818f 0x215232bca9710a9 0x297c42a482b968a) (w 0x249e5a9885491fb 0x21524cbcbdd10a9 0x2f8442a49f99662 0x2a265be885494bf)) (q (w 0x215254bcb6d10a9 0x315442a492b9256 0x2d165ef88549663 0x21525a9cc3510a9) (w 0x331c42a49ff93fe 0x2df666c885496db 0x33d25eecd9310a9 0x30e442a4bdf8586))) (q (q (w 0x30d66a9885497c3 0x215220dc41b10a9 0xb0c0794c399ab2 0x2b36566885481e7) (w 0x215262ace4110a9 0x323442a4cc79d7e 0x2aa65548854991b 0x215201dc03b10a9)) (q (w 0xb0c0be48e391c6 0x59e0b3885482fb 0x215223bc47710a9 0xe2442a48fb91f6) (w 0xace15988548713 0x21521b9c37310a9 0x259442a495792ae 0x163e2c7885492cb))))) (q (q (q (q (w 0x21524b4c96910a9 0x2fec42a496f92de 0x446161811097f7 0x36320f7c1ef10a9) (w 0x145c42a4cd98586 0xf261e488548a2f 0x34f2567c2c3159d 0x3adc42a4cf58586)) (q (w 0x354e71a88549a7b 0x2152622cc4510a9 0xc8c42a496792ce 0x35666cf88548647) (w 0x2152017c2c3005d 0xb0c7094b0f961e 0x31606288549b1b 0x21521dec3bd10a9))) (q (q (w 0x2e442a4007800e 0x20a641488548173 0x2652426c84d10a9 0x1e4c42a49958586) (w 0x335666a88548f27 0x21526c9cdd510a9 0xb0c7324d9f9b72 0x2ba657488548587)) (q (w 0x2152546ca8d10a9 0x26346e540eb81d6 0x184439948558762 0x55c5e188828e67) (w 0x1aac3aa86ef06fa 0x318a441c7570d5a 0xfea4c6c60d0d4a 0x19e472b8ebd0e82)))) (q (q (q (w 0x172c6ad47418e42 0x39245694c638ba6 0xd941b587d295a7 0x1b4c13c4d5b8f1e) (w 0x36e637a864284f3 0x3bdc1888b791df9 0x250c4a78e570dbe 0x16326eac7211e1a)) (q (w 0x172c2e9836906e2 0x1c4c50a87649c27 0x1c2c5fc84d4942b 0x2e44362897f0e0a) (w 0x1d624bfc3f70bc2 0xd1c4ec88510ad6 0x151469288630cf2 0x219c006882d10d2))) (q (q (w 0x15ac5154bf990d6 0x218c4338bf91a7a 0x21ac39085451a4a 0x20b6006882d10d2) (w 0x2fe639b82b70e21 0x20444b083ad0e7d 0x7ba39fc6791d7a 0x150c60b481186e6)) (q (w 0x349615b82d6982f 0x38b629f84e51c59 0x2d146ac870b19f1 0x3114212842f0092) (w 0xaec3458cfa9c6b 0x2ec694468b8e12 0x1c542728afd1592 0x48629f81210bb6))))))) (q (q (q (q (q (q (w 0x1d92564c32f1b05 0x1b143328b1b05ea 0x1c2c383853519d2 0x2c6e1f887190a66) (w 0x3c3b286491881 0x1c1c29a8e0d05ea 0xfc438c853309da 0x1a0475c882085eb)) (q (w 0x150448346498cf2 0x13941f1482189ca 0x34a633c8dd49883 0x13946038cd3001d) (w 0x31046614d838a86 0x1dc44784d839b06 0x247c19d88b106de 0x106c39880f711de))) (q (q (w 0x150c56f8a551a86 0x2a6444f85d509ca 0x174c7674a559b06 0xab450c861d0c3e) (w 0x23b417286f30dee 0x23f2706c36f11ca 0x4ec48b830b01de 0x132456b86090ef2)) (q (w 0xfcc29a80f71c1a 0xe7c74d80bd1c1e 0x142c286856911e2 0x295437e871519a6) (w 0x153454c85d5113e 0x360c66084e50a86 0x34fc4a782dc817b 0x12c626836f0d46)))) (q (q (q (w 0x227c28680bb001e 0xfac47880f71ce2 0x208429d84b714a6 0x4ee6c184e50a86) (w 0x2f609d80bd087d 0x2f209dcf49084d 0x32e205ec4e507c6 0x2ec08542dd988e)) (q (w 0x3a6c21f43e3946a 0x1bf46698cf50a76 0x12de62084e50a86 0x1bac05185650555) (w 0x2b5c61f804b0616 0xfcc70787030a6a 0x1de4264854315be 0x1de40c3800f0a9b))) (q (q (w 0x31046c184c90c12 0x13942858be10b66 0x26322b2c5431a7a 0x2ecc33d87df0ffa) (w 0x1c0e2e985cb0dd7 0x1c0c47bcef911ed 0x23ac68f88e891fb 0x14543bb886711fa)) (q (w 0x1a9469f48fd880e 0x239e47588af11ce 0x174c2e586eb10cd 0x145447e88e710d6) (w 0xfcc29a80f7080e 0x1bae2d98543001e 0x2282473c9e31145 0x1bac452889d0e06))))) (q (q (q (q (w 0xe7c2b2800f0e9e 0x14545f0850b1a7a 0x33042728543080e 0xf8a2b2c0bd1b06) (w 0x16cc2b28d8d096e 0x30cc29c43e39b06 0x150c56f810b1d52 0x14ec54e843e8acb)) (q (w 0x61a375c3f30a86 0x132430487790a9a 0x13942858c411b06 0x37ec47b454d8a86) (w 0x23ac48088e891fb 0x219c31b88e711fa 0xdbc45148e7873e 0x239a47eca930eae))) (q (q (w 0x47410d8d090e96 0x219c47e886a823b 0x95c04581870eee 0x313435186cd0432) (w 0x15a421f8d7b19da 0x114025854d023a 0x3bc00786eb0a62 0x1bf438a8cd30a16)) (q (w 0x330427285430aca 0x310405e86371b06 0x12dc6a1408b87c6 0x2ec29d843f0baa) (w 0x31042a1800d1a7a 0x2cd4435408b8116 0x47607b80bd90ae 0x25ac38a8c410dd6)))) (q (q (q (w 0x338c0078d830116 0x159404580e30a86 0x360c272808b01c6 0x13942a1850d1882) (w 0x61e3908e848117 0x2f461b840d15ad 0x30cc41085d901ee 0x10fc29d80bb0a86)) (q (w 0x22c2ce8cc30b26 0x714745886a87c7 0x208407b83e310a6 0x16742c9843f0a76) (w 0x9ac6c943e38116 0x2f41f1889d073e 0x368407b88211986 0x14ec05d85430a1e))) (q (q (w 0x22c2ce8593087e 0x150c529886509ca 0x22c2ce8593087e 0x384447640bd89ca) (w 0x9ae47788f111ca 0x23cc1b78703131d 0x23ac47b88f487c7 0x228477c88a2881b)) (q (w 0x2f441644b7913a 0x10fc410853b0176 0x2f6045859d0b26 0x14c62138e0f1825) (w 0x153627283bf19f2 0x23a2298c5090a61 0x19e443345659dbe 0x10342b283e31766)))))) (q (q (q (q (q (w 0x20842038515096e 0x1394287839f0a9a 0x12c62686a304d6 0x14c428783c1001e) (w 0x294c531871d0a9a 0x30cc410853b0bb2 0x13942a1843f1af6 0x16742c9859f0ad6)) (q (w 0x32b2135c0bd0116 0x3c0258c4d06de 0x227c298850f0782 0x22c2cf88ef11e2) (w 0x208413584c9017a 0xfac2ec8a530a76 0x1394531871d0a86 0x3b7c58a888c87c7))) (q (q (w 0x33dc320440d8aca 0x253c1a4836906e2 0x227443788a30c1a 0x2b5c203886b081a) (w 0x14540858033008a 0x2f404585a10b3e 0x9ac69b882108ca 0x1c742a183eb0a76)) (q (w 0xd261f184e514c6 0x1a8c25e804b0215 0x176429d80bd0692 0x298c38e826b07d6) (w 0x164c2ce843f09ca 0xc5c291408b8116 0x37e446240bd9abe 0xb8c37b8b3e84d7)))) (q (q (q (w 0xd266b7894e862f 0x382467e8ea917c5 0x42a1f1c4e50a7e 0x1b2c576400b8016) (w 0xf4c31f8c48881b 0xb8c5d18d5a896f 0xc5a25ec6f909ba 0x86c6794317838a)) (q (w 0x14e42fe853c8a1f 0x70c07f82e68a63 0x15365e9848c8a77 0x15322b2c05d1e89) (w 0x199c316454d874e 0xd3a2c9c3bb0d22 0x20122cecd2f0626 0x17ec2fa849f0b72))) (q (q (w 0x199c31c842e8bfb 0x12f637a84bc885f 0x1b36124824d1391 0x2bca375c26d0dc6) (w 0x11542d843b7876e 0x456136811488ab 0x17ea37ec4bb1685 0x1334381c8611096)) (q (w 0xefc21284930992 0x21ba416c56b0cce 0x1c6c4a288a3068e 0x33e40668ec119a2) (w 0x62c2d884e70abe 0x3b342028ce70a6e 0x17a44168515000a 0x344c49c843e8a6f))))) (q (q (q (q (w 0xd1c4348d37077e 0x14de29b885f10a2 0x21822afc59f118d 0x265467c482d8a6e) (w 0x22361df806f0042 0x1de444ec33b10b1 0x157c4168869113f 0x22c430455f8a6e)) (q (w 0x16c229bc5370abe 0x1c2c0348593107a 0xbc67c87fb0586 0xefc29b80091b1a) (w 0x32d4077402f8cce 0x142c289870b09d2 0xbe33383bf005e 0x164c0348d15087d))) (q (q (w 0x1c2c2738bdf001e 0xefc2858a2d0eb2 0x3cc2161c02f0cce 0x10fc5ef800f0972) (w 0x14de33383bf09d2 0x12e621f84b9176d 0x12e429b87f519f1 0xbc16185a90b32)) (q (w 0x10ba2afc3bf0cce 0xb0c2cc855f111a 0xbe33383bf005e 0x1c2c25c896f001d) (w 0x393c4ce8cf91bbe 0xefc0178c450cce 0xbc622800e8587 0x130c162442f877e)))) (q (q (q (w 0x1c2c49544b98972 0x12e421744c392de 0x199c01784c3077e 0xb0c2498702885f) (w 0xb14266856b0f56 0x311433384c3001e 0x139c1df802f0a16 0x5c4424402f885e)) (q (w 0x217a162c4cd0587 0x150424982c51962 0xbc2a28861005e 0x6ec1cc82f8858b) (w 0xf4c24386450dda 0x39540118a4d0852 0x18b4305870d0dfe 0xc02217c667077e))) (q (q (w 0x12e62148047008a 0x1c42261c05313ad 0x6bc31a455f8572 0x151443047038d26) (w 0x150442f470b805e 0xfd42144759805e 0x1fee6fc87588feb 0x2162416c6ff1809)) (q (w 0x1d64385876f1e4e 0x14da3fdc7fb10d6 0xcec43444e789ce 0x150442f80050a6f) (w 0x5a4181483d805e 0x1dbc43585bd0bea 0x20f442c893b053a 0x150442f800510d2)))))))) (q (q (q (q (q (q (q (w 0x15ac3fd870b005e 0x1e1442c430383d6 0x19dc41e886913b2 0x199c1df8fb70c6a) (w 0x36ac435488d8ad6 0x21aa450c6a30d82 0x21943b7842f1c06 0x6d4011842907da)) (q (w 0x166421f88a10292 0x21641a388510b52 0xefc42f883d10d2 0x1c2c16285410cce) (w 0x223401783030ad6 0x1d741868cba8607 0x35a418143ed8ede 0x1fec42b802f0a82))) (q (q (w 0x10be3fd88568607 0x217a41ecaab10d5 0x1504385856b09b2 0xc0c07e8859005e) (w 0x1fec42b84070da6 0x3224360882c8607 0x1c341f6814889b3 0x204349862d0c6a)) (q (w 0x199c1df821901ae 0x2062178717058a 0x10a206bc4c30971 0x74c0348265009e) (w 0x87c0da86c3051a 0x35c38682bb134a 0x1c5c1628667077e 0x13e21780810702)))) (q (q (q (w 0x2bc0fe8ec10601 0x2041c08717036a 0x15040278c85085e 0x136420240af805e) (w 0x8043b7830c84cb 0x2f1418082650852 0x321405789a50e1a 0x150433383bf009e)) (q (w 0xe0438b82c5005e 0x10a2027c42f0102 0xb401089a504ca 0x199c1df804f0012) (w 0xe04162802f0a82 0x35e2027c42f0102 0x199c040804f0c22 0x13e0178505085e))) (q (q (w 0x2064348c1f10a1 0xf4c057cbf50599 0x212c040420190be 0x217c2de820113ca) (w 0xbc2a080cd01c6 0x13c435868f0316 0x18b434981b50e16 0x199c4d2802d077e)) (q (w 0x199c4d2802d001e 0xcec66288aa8103 0x10a41e980af11ae 0x6d404081d900d2) (w 0xb4435868f0d26 0xefc4d2862d0316 0x10bc38582c50cce 0xbc2a0804f019a))))) (q (q (q (q (w 0x52409781b48103 0x2474351835101ee 0x1d642de87510eaa 0xb1433382cd0de6) (w 0x62c04080cd085e 0x1c2c027886b005a 0x3c1a880d6805b 0xd1c42880e30eaa)) (q (w 0x199c390870d0dfe 0x21a4040842f058a 0x16f41df802d1f6e 0x1c2c017854110be) (w 0x315a027c04f10d6 0x3edc434804f01d2 0x1f52016c3bf005a 0xd1421b88d30f62))) (q (q (w 0xccc4ec856f0afe 0x270446b88d51116 0x32242438b2110d6 0x24011842907a6) (w 0x1a3c349846513d2 0x4a427381ab0cee 0x164c380870709ae 0x387c6d889a50c5a)) (q (w 0x150433383bf005a 0xc0c38582c5005e 0x1a8c13a402d885e 0x21ac07a80430922) (w 0xfbc1a883810852 0x4a4347800f01ae 0x164c4b7870109d2 0x151470f8db10c5a)))) (q (q (q (w 0x199c3818303058a 0x10bc01682b5077e 0x24c2021c02f0a82 0xc0c33383bf0d1e) (w 0xe0446c886a809f 0xcfc604408186a2 0x21c445b85bd1da6 0x160c2bf887710fa)) (q (w 0x19dc39089d90ade 0x1bfc38b862d10d6 0x2bc06b8b44815f 0x199c38182c50102) (w 0x150400382b5077e 0x3f438580431c9e 0x10bc20386d3005a 0xb60278869005e))) (q (q (w 0x2a4a017c0670df9 0x303417b40438b7a 0x2e544cb404f8646 0x2f84072800e8103) (w 0x291428e40af9b42 0x35e2dd86a707c2 0x1e42093c5bd024d 0x16dc73341298072)) (q (w 0x30841938b08825f 0x20bc4188bf30f1a 0x8063a286891e42 0x314a132c6cd0ea5) (w 0x5fc54042758b52 0x177c398428d8b56 0x2d1c72683f31866 0x28e13380a2858b)))))) (q (q (q (q (q (w 0x2e62181c0410399 0x8b4100432784f6 0x15ec4ec8a330622 0x3ee2100c72111fe) (w 0x39c0a543ed86c2 0x35ec17a43ef80ee 0xbd654c85db0a86 0x1b72202c4a90db9)) (q (w 0x1374774442f892e 0x13663fe8f188973 0x1a947418e071e35 0x105c1ef8efe89cf) (w 0x13ec32982f309ba 0x27643f686890a06 0x172c2e984368a0b 0x2de411e8f1a8b27))) (q (q (w 0x1a260b98a168b77 0x6cc16b46c18b72 0x1bf6019881e8d87 0x1c7427681070a79) (w 0x272401e891e8dff 0x16e42e186888e03 0x1c2e6c4881e8e07 0xb5a3acc9f705ad)) (q (w 0x1a9453747b1819a 0x84c72b873e8fdb 0x19e4390833f065e 0x13663ef84d88e7f) (w 0x1823fdc4a91205 0x20243cb8f0f006a 0xd60698d890f0e 0x11c462d838f0dc5)))) (q (q (q (w 0xd4254841110da 0x104401c867b164e 0x36c42a40358952 0x1bbc648874a8cf7) (w 0xfa464747978e3e 0x1ff46398001002a 0x136c21b87df0f7e 0x323a1f4c6f50552)) (q (w 0x32f2418c41708ce 0x1427748559e1e 0x21de351849090db 0x992445c3651241) (w 0x14dc42c426586da 0x22864b18b92911b 0xad438b837305f1 0x3b8c1b08e1a9157))) (q (q (w 0x1a9468e8a931e1a 0x21a21b0c721067e 0x2e1477a48c593e6 0x173423c48c79012) (w 0x21aa23cc5ff0d5e 0x21b628a886d118a 0xc1423b8acd1141 0x1c43148a1856a)) (q (w 0x1d5443286ef122a 0x23161f68bbf131e 0x314459685430ce9 0x39c08483fd03ca) (w 0x2144003896902ce 0x2acc55d891291ab 0x23142d988d510ca 0x9fc1b1839102d2))))) (q (q (q (q (w 0x1b4c39e885903d6 0x2162462c8510b4a 0x257411a827f149a 0x15ac2f585ed0e96) (w 0x14f438384d709fa 0x24d246ac71d0b66 0x1cf446a82df1cd2 0x6ec38e82b505f6)) (q (w 0x21742e3818b1052 0x1ddc734885885bf 0x20a40dd82df10c2 0x216a16fc5c70316) (w 0x219c3838db11952 0x5b461387750e96 0x23563bb88610b8a 0x166c09183970289))) (q (q (w 0xdd446a88510b56 0x293434c837b10d6 0x18bc210853891af 0x8cc22e8c7d1866) (w 0x8dc0a581450056 0x1d2c1cb87050e0e 0x7a2015c6990b36 0x8e438881a50c22)) (q (w 0x3415e84ed1e4a 0x4f638e8123027a 0x50403c8ca31091 0xe4c1ca8397027a) (w 0x1ddc43085c50e92 0x1a642cd837b10d6 0x13bc38e802b0ad6 0xae1ba8a4d06f2)))) (q (q (q (w 0x21740158d9910a1 0x21ac3bb88610b8a 0xb0c64a402b86f6 0x216c433814b00f2) (w 0x16ac6d88775072e 0x235446b885109d2 0x1ddc43085c50056 0x293434c837b10d6)) (q (w 0x33043398ace8057 0x217c4b18255028e 0x1400781230e0a 0x16ac0718cfb0d16) (w 0x8e2091c59b01d2 0x1d2c2b5813f0c52 0x1dd4091885d12be 0xd441c98395072e))) (q (q (w 0x21842e2837906ea 0xc8c1bd886b0eee 0xac0668a4d0d32 0x14cc3038cf48247) (w 0x24e46058c3319fa 0x150468983bf1982 0x217c42d871d09ca 0x1dd443380051952)) (q (w 0xac091885101e6 0x21841bd886b0646 0x8451f402b8eee 0x11fc1e0842701e7) (w 0x30cc67e8533172a 0x2144654885b0a82 0x16ac2d385971816 0x217c272871d10ce))))))) (q (q (q (q (q (q (w 0x168c4324123800a 0x334c0078f471e4a 0x13942a08c070a16 0x16441d18796827b) (w 0x2c2459d87550be2 0x4f442d84a91952 0x13cc002885f0246 0x48e43385c50e7a)) (q (w 0x55c441818b13f1 0x48c42e8b571612 0xd441c9877510ce 0x21ac3bb88610b8a) (w 0xae015886306f6 0x171442f8a3510c1 0xbc447f85b30ba2 0xdec435835105de))) (q (q (w 0x2182091c02b10d2 0x2a14435413d97b6 0x3474433413f90d2 0x2f6c43082378ef2) (w 0xac434835110ca 0x8e2161c37b10d6 0x35fc00f8a490d3a 0x76c7928b070346)) (q (w 0x214200fc53f09ca 0x299c2b58b8d16fa 0x19e400f885313b2 0x1de429f88671992) (w 0x21a44318bdb10c2 0x4fc42f82c309ca 0x29341a88123072a 0x7e015837b10d6)))) (q (q (q (w 0x2e52091cbdb10d5 0x294c51a8c790796 0x174442f84e50a7e 0x1c6c43588ff0b66) (w 0x2192091c12310c2 0x21a400f8123046e 0xdec43583510056 0x21ac09e8868803f)) (q (w 0xac1bd8351003e 0x48e667885c803f 0x21ac0158869003e 0x2bb4432413d86f6) (w 0x219c3a986a30d4a 0xc6209fc8690e42 0x13bc09f82378da6 0xb0e3bc8860827f))) (q (q (w 0x18741fd42f1827a 0x23fc2e985cb1b9a 0x217439082f110ce 0x218409f885b10d2) (w 0xac00f8323027a 0x4f61a8837b10d6 0x4fe4ec85850e81 0x4fa178c679181a)) (q (w 0x1624515413f8cf2 0x6844b188fb02ce 0xdd615a872105b6 0x60c1598255161d) (w 0x370c2b5885110ca 0xdd442989d914ce 0x19e4178813f056a 0xc42f823710ce))))) (q (q (q (q (w 0x218211bc86310ba 0x4f411b82b3999e 0xac434801f10ba 0x7e1bd8a4d10d6) (w 0x3c62015c6611549 0x12d4015885b074e 0x26ac3ff881316e6 0x1a8c34288090fbe)) (q (w 0x27642d985d30b96 0xc42f88ff129e 0x18dc4338aab10c2 0x8de14882c0827b) (w 0x7c42c83510279 0xbc63d085348523 0x1bec3e680b109f9 0xcbc3e78a690aae))) (q (q (w 0x1ac434286870676 0x183447f894f13b2 0xb6c1a8829110ca 0x2c6390801f10b2) (w 0x253c35786b11d65 0x161442c835110ca 0x222478c42918ae6 0x216c3ff8b73074e)) (q (w 0x11d40158faf1356 0x23fc4a785b30d46 0xc42f82910c6e 0x15ec2c2857310c2) (w 0x7c42c83510162 0xcec003402b90ce 0x214c68188488163 0x3c41f83c300da)))) (q (q (q (w 0x150c2648e47189e 0xcbc4c442918cce 0x1f3c419850486eb 0xdd419787451592) (w 0x1abc358829110b6 0xcfc3aa87530b66 0x2194390800310be 0xa4643388630162)) (q (w 0x21641a8802b0566 0xbcc42d402b803e 0x21845c783d31842 0x25ac2d982ef0a7a) (w 0x23fc169871d09ca 0xad44368e4f10be 0x1f4c1a0833b10a2 0x7c42c8351065e))) (q (q (w 0xcfc015885d0e9a 0x21641a8894f0d62 0x26b442942b3803e 0x2de412488a11512) (w 0x21442ac885f1c9e 0xd04197833f10da 0x23fc4a784750676 0x2194390874d10b2)) (q (w 0xd44015885d0566 0x15fc430402b803e 0x3bdc42e896b12c2 0x1cfc7088851065e) (w 0x217c4318def0cf2 0x21944368007067e 0x11d435286ad0676 0x1d3401588ff129e)))))) (q (q (q (q (q (w 0xae00f885906a2 0x5cc07585a110c1 0x2b5413f839102d2 0x393c61c8a8910a6) (w 0x2174159c33b10b2 0x7c42c834110a2 0x424587437586a2 0x19421bcc37308ee)) (q (w 0x2a3433a860b05da 0x12c420784070c3e 0x1f7c124881303f2 0x1fa42f38173173a) (w 0x340c3cf86a30722 0xde4429860304fe 0x1c5c1978ebd0676 0x18dc36983810442))) (q (q (w 0x218c33c834110a2 0x7c42c802b10d6 0xdd4001885f06a2 0xdd65ca8a3485db) (w 0xbb400f80b110b1 0xbb600f889c8163 0xe241a08d911511 0x21ac1c082ed035e)) (q (w 0x217400f88590056 0xacc42842ed8006 0xc42e82ed0682 0xbb600f885906a2) (w 0xc0a159c2b310b1 0x1b7c321864104e2 0x3af41d68a951a92 0x3be419782b310ba)))) (q (q (q (w 0xb6c431860d0cf2 0x150c35f42b390b2 0x1ef442d85db06f3 0x2c2c232849710c2) (w 0x9c442487d512c2 0x2a5436f86dd0506 0xe561c488528727 0xe4c221833b0f3e)) (q (w 0x19ca1cbc32f1d7a 0xbbc4308b0f12a2 0x5cc16b8635060a 0xe4415a81af13fe) (w 0x217c42c86d30676 0x2c443282b305da 0xac43583810442 0xb02177c351003e))) (q (q (w 0xa0c4298849034a 0x19dc177826704fe 0x217c42c839f072e 0x2c443282b305da) (w 0xac43583810442 0x1d62141c351003e 0xcec15a81af0e8a 0x2c443282b310b2)) (q (w 0xac43583810442 0x21741418351003e 0x6bc3d885008583 0x1d1c19d86f1056a) (w 0xcbc75e83930b0a 0x216442e82830582 0x219415982ed10be 0x21ac1c082210162))))) (q (q (q (q (w 0xa0e1a8801f0056 0x6bc1c48e4f1511 0xd4415982830676 0xac43583810442) (w 0x7c42c80b110ca 0x2c600f88590d36 0x214c68182371091 0x6be34981af0712)) (q (w 0x8de0b9876d10c1 0xd04428833b035d 0xa0e63085fc835f 0xace2fd85e70965) (w 0xb060ba8c611e69 0x1d140f642ed98be 0x18345d582b30d6e 0xa1c3b6886105da))) (q (q (w 0x1e3440b883b0fae 0x8dc62e83911592 0x6bc431860d0442 0x219c432832f06fe) (w 0xac43583810162 0x6be00f885906a2 0x59c42e89631361 0x214418283731662)) (q (w 0x340c0d741ed856a 0xd0419d81ed10a6 0x21ac00f885906a2 0x332c25941af8056) (w 0x393c42e8ec50af6 0x13340a44287819a 0x15fc16041498cc2 0xb5c0a4885b0506)))) (q (q (q (w 0x2ffc1348815050e 0x8dc3b6839110c2 0xcbc4298d031092 0xd441a0885103da) (w 0xe04110801f10b2 0x219c015886b0d76 0x1c43182b50162 0x7c42c833b035e)) (q (w 0x104400981288057 0xe46f54129882e 0x4e20b84110026 0xa3c14b89e702c1) (w 0x1dc41ce886104ce 0xe60bf886706f6 0x219c4248abf1121 0x5862be88508293))) (q (q (w 0x21aa0d7c90d10d5 0x336430041ed94e2 0xa0e2968f3c846f 0x13fc27d803d1c71) (w 0x3bbc37986f11346 0x2bac43f42879a7e 0xccc3e9428f8dd2 0x19443fb86548567)) (q (w 0xbbe1f881be85db 0xe2621c843d0b5d 0x109a1cbc4ad1eed 0x83c42943a38c72) (w 0xeb61918080841f 0x2f421e1c70d05a5 0x6a4429411f823e 0xfee15c82d08353))))))))) (q (q (q (q (q (q (q (q (w 0x108645c857d10e5 0x109a194c2b70651 0x11fe2978d5109a2 0x12b635283db190d) (w 0x214a105c20b10a5 0x14644da44b19332 0x1fc451284971d4e 0x2a0c3c18dd70dd6)) (q (w 0xa9c22981910326 0x12d619984df09c2 0x6c7488e5f0825 0x1b4406f87d300ba) (w 0x137c19984b5128a 0xd1422986f109c2 0x39c16b4413854e 0x13361888bec896b))) (q (q (w 0x85c16686f71d55 0x1cc461944d191ba 0x13a61f984e51a26 0x3bbc280c4750ab1) (w 0x7ea282c6f31432 0x7460c989d303a2 0x1df228cc67f16b1 0x62c544452d8a8a)) (q (w 0x1db4433827f03ea 0xc040dd8853070e 0x59c0158717056a 0x51c2b387648a73) (w 0x1ef4367843f0bba 0x28414c84bf098e 0x1340238079158a 0x84470e80a68533)))) (q (q (q (w 0xca408d876d0542 0x77c14c89e7043e 0xac1808047009a 0xe1c38b82b50a72) (w 0x18146ef404d90a2 0x84405384bf087e 0x168404e80ea8237 0x12440448b20813b)) (q (w 0x17743b682a104ae 0x274050807900f6 0x217c0648e4f0236 0x4240258053008a) (w 0x21240268851070e 0x5ac3a68f8b02de 0x2260b4817310c2 0x86c03c8e8f19e5))) (q (q (w 0x1cd42eb8b20813b 0x95c25f84c7087e 0xa82075c09f0142 0x27c05080eb099e) (w 0x21742d08144813f 0x41c42f80c30006 0x3ae04f8077001e 0x13bc08dc5451c2d)) (q (w 0x21840078073020e 0x77e01182d680e7 0x218415a80eb00e6 0x23421f4073813a) (w 0x2c84046c73513ce 0x293c03e85db01d7 0x8462ee8b2080fb 0x3c0618143011a))))) (q (q (q (q (w 0x274039808f00fa 0x5a4026808902ce 0x1d347c58861070e 0x21240b5885102e6) (w 0x30c194404d82de 0xbfc558821f001e 0x22ac16a81d3013a 0x214438b816706e6)) (q (w 0x6846a94073860a 0x19417c8381052a 0x134182807303b2 0xad40b5816f1092) (w 0x842026c71702d2 0x2740f0809f00f6 0x114029804b00a2 0x393c6a486a30816))) (q (q (w 0x219c7c5800310ba 0xe1c086886310be 0x134003874d02d2 0x1ce3b688530bd2) (w 0x198c4068bdd0f25 0xc1438b82b5012e 0x1d74283407d83b6 0x68440686e70cae)) (q (w 0xdcc1c080e7161e 0x1cc18281ef00fa 0x1340038717056a 0x30c4088b5280e7) (w 0x5a415a80730176 0x1ce6ab804d000e 0x158436287370ec9 0x1dc1f781410f7a)))) (q (q (q (w 0x59c424802b00fb 0x5a40b7800f1f16 0x17a402687170e9a 0x5ac08481070bb6) (w 0x2182039c0731aae 0x1ce039808982e6 0x369204bc1731b59 0x1f403b83ef06fe)) (q (w 0x1f65878717001e 0x145c540811b001d 0x13c46f5409d8b42 0x9fc4e580ab0aca) (w 0x6ec431886700fa 0x217c17a885b0bb6 0x79404e885d0006 0xad438b802b0602))) (q (q (w 0x1d347c58853000e 0x1db423b85e9024a 0x1cc0b4816f1092 0x1360448d57009a) (w 0x21a43b982df10cd 0x219416a88530056 0x954084896314c2 0x25ac29080cd02ce)) (q (w 0x224436885f0e3a 0x4940268387056a 0x1f6436885e80e7 0x2eca039c0731aad) (w 0x21a204ec68513e2 0xd8c36987730522 0x1f44b5885d10d6 0x2246ab8387009a)))))) (q (q (q (q (q (w 0x2314434409f8c2a 0x27c4338d1d0187 0xc14429800710ca 0xe1c03e836302d6) (w 0x1cc026886b0112 0x214c39f80c2813f 0x25ac42e816b060a 0x2246ab838700fa)) (q (w 0x218c039804d10d6 0x61c43240c3813e 0x2764197813d0d0a 0x4a086c33f06c6) (w 0x2e2c30681871ea6 0x216c1d388871e32 0x16147d783790ffe 0x174c086856b1112))) (q (q (w 0x1c8447f833f0b66 0x30c433877310d2 0x2174424809f10c6 0x21b41b1896b02de) (w 0x1341c3886b00fa 0x2240b9830510a6 0x136039816b1aae 0x1d944b086a31731)) (q (w 0x12942fa85b30b72 0x2582039c5fb0936 0x5cc19b8eaf16d2 0x2f340978c0880fb) (w 0x30e2bd8758813f 0x214a086c71d1a81 0x2d146cf412f8cda 0x50e07483c6827b)))) (q (q (q (w 0x2c6a0b7c7150aa9 0x13b435e41e18bc2 0x2fe06080be83df 0x16ea060c0db1b95) (w 0x1c4c17642118486 0x90e389864c8437 0x262a12bc57b1111 0xf8423c4291972a)) (q (w 0xa8621a838a8533 0x214a149c29310a5 0x68c4294295852a 0x6860d088528347) (w 0x214a145c28b10a5 0xa74429429b8536 0xb7e3348852853b 0x214a176c65f10a5))) (q (q (w 0x198c42942f58cd6 0xca6332885285ff 0x214a183c30710a5 0xa7c42943098612) (w 0x1c60388852853f 0x214a035c06b10a5 0x1a4429406580ca 0x69e0d3885280d3)) (q (w 0x214a182c30510a5 0x75442941d383a6 0x75e0eb885283ab 0x214a0eec1dd10a5) (w 0x69442941db83b6 0x6ae0d58852834b 0x214a037c06f10a5 0x80c42941fd83fa))))) (q (q (q (q (w 0x7660ec88528407 0x214a103c20710a5 0x8344294205840a 0x8261048852841b) (w 0x7a20f3c1eb03cd 0x7ac0db41e983d6 0x6d60f581b4836f 0xa8a185c1eb0615)) (q (w 0x7ac33a42a383d6 0xdfe0f5867286e7 0xc321c5c1eb0ce1 0x345ad41eb83d6) (w 0x3d623f80f4801b 0x5d2186c323124d 0x54c1b2815f06d6 0xc8e2b78b1682eb))) (q (q (w 0xf1e2a18d7b0849 0x6d21f0c1a90c61 0x6d6318862d046a 0x1952205c29d0419) (w 0x2c34318443583b6 0x11e636687ae88ef 0xf8223fc25903cd 0x32dc009449185be)) (q (w 0x654059834101ba 0x123476b8ccb13d6 0x2ce5cf857b074e 0x15ec24682cb1995) (w 0x10d638d8434897f 0x131e0ed830705ed 0x1bdc267c7450c41 0x89460d44f1859a)))) (q (q (q (w 0x141228bc1fb03ee 0xb9417482ad0492 0x1c841ae8eef067e 0x80c792800e8a0b) (w 0xc1c20542038046 0x35940d18a4c8817 0x56a29cc3070416 0x1c9c3ab85558ba6)) (q (w 0xc1c54345578de2 0x14c3f7456183b6 0x10d4526830707fe 0x8c010864e87ff) (w 0x159656d87d28047 0xb62217c6a7085d 0xa9416b45679c9e 0x405a8a768b13))) (q (q (w 0x76c09a82f6816b 0x219456c80b5060e 0x1f1442c885710b6 0xd9c1a283510f9e) (w 0xc55e8a851526 0x2d62e88b551486 0x2d409ac9b710d1 0x17453b40b58006)) (q (w 0xd9e3e28ad90002 0x2e322cdc1ab040d 0x3c3470945a38cf2 0x1c843528d1d1526) (w 0x16cc3778c6a8b5f 0x247c4c7875301ee 0xbda2ddc6a506de 0x389a2ebc1d90212))))))) (q (q (q (q (q (q (w 0x2ab457045dd81b6 0x197430886cb0902 0x179e1f8871915da 0x2dfa2fece6f19c5) (w 0x20842fe8c710b32 0x32e08b80ca8b33 0x144a08bc18b05ad 0x2dd21e2c5a9078a)) (q (w 0x2cfc35186f71762 0x1352300c1c5063a 0x32e21fac3f503ba 0x6ac5134603992e) (w 0x202303c2ed0c22 0xf2c51f462986f6 0x87c15d85388c73 0x82c149828b0372))) (q (q (w 0x6e619481db041a 0x14e64c78be51e29 0x180a326c0f91411 0x94079460389ca) (w 0xbf403f820c81e7 0x74c10f407f85ee 0x25b41c082bb05ee 0x4ae2e8812a8577)) (q (w 0x83217bc1a91869 0x274a17ec1db05fe 0x92613689230492 0x193e00e801b1289) (w 0x1eea32fcb9d1e19 0x1d43a346638666 0x1fc10546658cfe 0x250c7968d7080ff)))) (q (q (q (w 0x18345348753125a 0x65c31046678e42 0x2abc4a246698d0e 0x39fc1a28d5b0322) (w 0x19ae07c80ff038a 0x64c06c857d0f15 0x2e6c20e8ab48cdb 0x1e2423c87ce883b)) (q (w 0x3040cb8d970662 0x36430682a7128a 0xdec18385d68183 0x191421883e4832f) (w 0x1bd457d8ca10ffa 0x277c2818d970f0e 0xd0c198878b0322 0x764205434381b2))) (q (q (w 0x3ca2218c069025e 0x75c26044798b7e 0x71450144c185fe 0xdbc18b84b70baf) (w 0xb7c0d48634896f 0x176c3a78d3a8ce3 0x1a4433846738e2a 0x33fc63a467597c6)) (q (w 0x1f8a343cb450a1a 0x2c8c64a880502be 0x1a2e0b98c610c76 0x20142d98a050fc5) (w 0x18ec5918c61192a 0xa5411c469382e6 0x18ba11cc1a500f2 0x83a0d2c699034a))))) (q (q (q (q (w 0x171a11ac231046a 0x69c16842958342 0x318459187da8d3b 0x219c254863b0d26) (w 0x2bca349c17310b6 0x21941d38a8b006a 0x1a4a01ac85b10ce 0x1a4e30a872f0e7a)) (q (w 0x1a4c431867b0069 0x1e04430885910ba 0x20a201ac8570e2e 0x1a4e18281d90212) (w 0x3a14ac3050529 0x76457382d30176 0xa5415d838105f2 0x1c5c01a8305056a))) (q (q (w 0x3abc21b403590ae 0xa9c6348b2318c2 0x1a2c67240bb8c76 0x1f205dc0bb11da) (w 0x31a459b8b230656 0xa9c05d88bd117e 0x18fc03a40bb82e6 0x35ac2dc86dd0b22)) (q (w 0x32542fd83391d5e 0x31a4518817318c2 0x233415dc4a9054e 0x1cf405d88b91196) (w 0x34c27c81288d17 0x183c00a8af28d6f 0x3fc07c86bd8f22 0x2fc435b8945048a)))) (q (q (q (w 0x17ec5918c610afa 0x11ea122c4a9054e 0x894797447b8d4e 0xd941b582168d97) (w 0x15b435e8bf08da3 0x1af435b8a108d7b 0x15b423d8bf10c1e 0x5440aa80f90be2)) (q (w 0x1b2c368891f0e02 0x546254824502da 0x22a445888a71166 0x11ee01a873d0d16) (w 0x2ee05d833b119d 0x15ec2548e3f1601 0x22a445388b30d17 0xd423d80bb116a))) (q (q (w 0x8340d4866e8177 0x1c0c476420d840a 0x39b431d85fb0952 0x218223dc57b02e6) (w 0x183c63640bb8176 0x72c07b80f90a6a 0x9ec1a78dd10626 0x15d46868c6110ca)) (q (w 0x15f464a854f0b66 0x2ec2a584a90bf6 0x224001885f006a 0xd642d847b10ce) (w 0x1a344b0846f1259 0x1a8c36e8f03089e 0xd441a983590eca 0x217205dc54f0b66)))))) (q (q (q (q (q (w 0xd64308859006a 0x9ee33b839f0ce1 0x14dc1a9c7670069 0x113e026885686b3) (w 0x3b5475e827b10c5 0x1b4c43286891dae 0x17d42348ec50af6 0x22442d857b0bf6)) (q (w 0xd41a9835910d2 0x12546e2403590ba 0x1662dc805884f7 0x21621a9ce3f0be1) (w 0x3e1c01ac861006a 0x376223dc33b06b3 0x19c664c842f0e8a 0xe4a23dc47b10b1))) (q (q (w 0xcc70043939d7a 0x19c60668b0f0ce2 0x13ec40286f51931 0x31a41cf87d31daa) (w 0x19c416b82a51ca2 0xcbc42883930e8a 0xe5442b833f0682 0x3c0443181a91b9a)) (q (w 0xd6423d886710ca 0x13fa1acc00310be 0xd6442c447b881e 0xd43b6885d10b6) (w 0xd665208868806b 0x2422338c57b126d 0x72e1ef80ff0396 0x1f4c50d81c90979)))) (q (q (q (w 0x35dc3c789fb0666 0xd1440f80d301b6 0x237c2bd84bf04f6 0x1a262308034897b) (w 0x12a449b80391091 0x1c542bd886710a2 0x215c4308347060e 0xa4c08f403990b6)) (q (w 0x19bc16c820f161e 0x41c0d3862b03a6 0x3f243148a87072a 0xe40cb8307056a) (w 0x152c0b7803510ae 0x1a2c25e40398d12 0x47e42d88610396 0xb6406686fd161d))) (q (q (w 0x6a42fd816d10a2 0xc2443388630952 0xc242bd8c8d04f6 0x219408f885b10c2) (w 0xe601a86890072 0x218a08fc76710d1 0xe20b7c857072a 0xd43b880350ede)) (q (w 0x279c3518b74806b 0x99c149828b1c76 0x25645794039873a 0xccc3e741cb8c9e) (w 0x1d1463f41d38f12 0x217225ec56f0afe 0xd642e89b1006a 0x1f2315c49b16cd))))) (q (q (q (q (w 0x20143f1835f06aa 0x1f65918b370c56 0x2164044866f90ce 0xcec08f468990c2) (w 0x19ba35ec68910b2 0x1da429b466f82e6 0x216435ec6bd0da3 0x5cc03e46e790ba)) (q (w 0x1ba626e8cda80fb 0x2dd211cc6990471 0x87c12c825d19ba 0x6a410484630472) (w 0x8e6038872f05ea 0xa544b68ae71729 0x215c12cc2b5060a 0x1e0234cc6e708c7))) (q (q (w 0x194c36046fd8e7a 0x15ec2fd85f508d2 0x190436b861e8d83 0x1e441f2860d0762) (w 0x8e407c80ff10c6 0x21443ff830f0626 0x264c21b880912c2 0x99c1128271166e)) (q (w 0x5cc591862b1092 0x368c00184071a1a 0x1a6437380350e5e 0x8e6432886110d2) (w 0x2242bd832f14d9 0x1ecc75d430f880e 0xec63068b5d003a 0xcbc1878b6510ca)))) (q (q (q (w 0x1b9c01a823910c2 0x3e5c43442398d32 0x219404486c0861f 0x8e611c8861061e) (w 0x2d9451587250761 0x26c411c8858861f 0xec60668a068473 0xf4c35189a1037d)) (q (w 0xbe40dd8ab914ba 0x219415a83050056 0x176c38a816f10ae 0x1654553416f90d2) (w 0x1c435f8181085a 0x2122216c5430996 0x10b617a842d1a32 0x19e4197833f0725))) (q (q (w 0x21442168863173e 0x176c0b788650682 0x8e43b4803510d2 0x1d14222416f8dce) (w 0x36fc372442d8ae6 0x1d62222cebd0fd2 0x18d4317839f0e1a 0x216230fc6770b2b)) (q (w 0x5be11c8f9302de 0xeec21182350d41 0x6a417a83e10c5e 0xc0b7885e846b) (w 0x1dac451416f90ba 0x212211cc86f068e 0x1c4211c8690ce2 0xddc0468b748c6b)))))))) (q (q (q (q (q (q (w 0x2a46c3807900f6 0x17ec2d98493014e 0x15ec2fa829b02fe 0x19c643388690846) (w 0x361c03d8cbf16e9 0x2dd234cc0a70152 0x29c6c386990bc2 0x1e403d808d06ee)) (q (w 0xd4c24980a70152 0x15ec046c4230536 0x1dac338816910d2 0x18d40b7885710ce) (w 0xd40b788670ed6 0x2e8c71b463590c2 0x365c32786f5033a 0x1dac147850309fa))) (q (q (w 0x8e415389450452 0x18d40be861502de 0x1dac470423990ca 0x18d411c8879068e) (w 0x5fc046423982de 0x21a4211857b00e2 0xb2c503408d90ce 0x21a4431867916ca)) (q (w 0x21843b5808c8c6b 0x18345d180c0811b 0xa9c42888630afa 0x215c046886110ca) (w 0x26c401a816f0472 0x1cb2046c16f0ee2 0x219c21180c18536 0x8e63b5830706f6)))) (q (q (q (w 0x2182327c3070181 0x1dac62c42398472 0x1dc40b7808d0472 0x241c70a408d82de) (w 0x8d438783bb1292 0x259415583e112de 0x6a417a83090cae 0xa6c038820e8473)) (q (w 0x85642582148777 0x8e41dd8861051e 0x219c17a81a90ed6 0x5bc0468309006a) (w 0x218c2bd830e806b 0x1d34499885710ca 0x21840b7808d10ce 0x1dc40468259006a))) (q (q (w 0xd642e89b102de 0x160458c833112c1 0x2bd2046c16d0c56 0x1dbc01a42398afe) (w 0xff4047403582de 0x23e12d86510caa 0x8f43808f3b1c09 0x28c40b9835b1a1a)) (q (w 0xa3e337886082df 0xe044e7870f0505 0x3a245478611034a 0x1a22141c1db05da) (w 0x1cca187c8590da2 0x13ac4e3800f0356 0x270c0d2843f043e 0x75c0ee86110652))))) (q (q (q (q (w 0xf7400741ab8e72 0xbbc54f881909da 0x75e2a18a9907e2 0xd14512817505c5) (w 0x6ec44288b5054e 0xd418787c10ece 0x1d345e04175914e 0x5d445784bf0da6)) (q (w 0xc3c35e88a7115a 0x28c43b388a282eb 0x5d472e81db0376 0xcec01a830f0d76) (w 0xc3c3b689b110b2 0x218a177c46102eb 0x67e42d8867033e 0x68c103430f85da))) (q (q (w 0x244436389cf0526 0x2b94386800f061e 0x76c2b081971e4a 0xd442b837b060e) (w 0xc3e43082ef02ea 0xcc60e584a90fc9 0xb9c4e481530489 0x1a2c4334245854e)) (q (w 0xc3e42d82ef061e 0x21821eec3a709ed 0x1c3421a430f861e 0xca41f888570ac2) (w 0x2f9a25fc03502ea 0x6ec17382e302a6 0x18d4153857b0e72 0x219c177873d097e)))) (q (q (q (w 0x26c44308035061e 0x5d43b881750ede 0x75e19481d682eb 0x219c42d83dd10c5) (w 0xc3e0ba846285df 0x1c4c3088ce90355 0x124c05141ab8652 0x36cc36e86df011e)) (q (w 0x1a8c71e8bad0cee 0xca43898cef19d2 0xb62047c1ab00e2 0x184417681a90f32) (w 0x76c0158d648147 0x19dc1cf890488c7 0x18440d4862f0c62 0x66c3db8060897f))) (q (q (w 0xf64238867d1a62 0x125c00a8a0b1f42 0x1ae2275c3a71062 0x3e8413884f7925e) (w 0x2eb433b86e50dba 0xfa22c0c56b0af2 0x27ac2468ddd09d6 0x282c5938581074e)) (q (w 0x160642d84a9074e 0xbb443185150c6e 0x1d3449a88670e9a 0x350a32ac86910c2) (w 0xf342ef8d330016 0x18c45c889c5087e 0x2e38986110352 0x145431b874d0b01)))))) (q (q (q (q (q (w 0x1d3449a886310ce 0x195416d800b10c2 0xd40ba830f0a96 0x774104400b90d2) (w 0x1a7c118810b0342 0x2eb42ef841d0232 0x12ec2628e3d087e 0x466038872f0652)) (q (w 0x188c1e8818b0969 0x464214839f143e 0x1c4047870d0c16 0xfc4194830f05b6) (w 0x5d401a800b0356 0x1a4037800e811f 0x218c04788488233 0xd40d5872f1b46))) (q (q (w 0x1c44f6408f8016 0xe7c42888490afa 0x320c5e789928357 0x2c9c4288b370afa) (w 0xca40478ba90356 0xd43978da307e2 0x24d4433830f0016 0x2e43488610e9a)) (q (w 0x1fa2047c2ed097d 0x1ed43ee878d04e2 0x7475e8eab0336 0x2d944e686790c36) (w 0x219c1978863173e 0x15ec0ba8035011e 0x2e430800b10b2 0x34342e1826f0bf5)))) (q (q (q (w 0x4a0d5ce6d1646 0x13741f48341092a 0xe9c44789eb1996 0x18dc2bd885b10c6) (w 0x9be2bd808f0a2a 0x2e7c2bd80890355 0xcbc137840710c6 0x47c2bd86d3011e)) (q (w 0x2c187817510b2 0x2e4d88861006a 0x15ec33c83b10075 0x6ae230800a811f) (w 0x67c137c3090145 0xd40ba800b0356 0x33a422d8e14833f 0x6a43178631046a))) (q (q (w 0x8d61f883290c22 0x8d41d8c08f10c5 0x67c43381ab0e7a 0xd40ba800b0612) (w 0x26c4005876f10c2 0x90a0cfcf870017 0xb8c173835101ee 0xa94384870f0376)) (q (w 0xf3401282d70412 0x1e6422d86a10462 0xbb40d4862f0c62 0x218a0d5c0350c22) (w 0x66a11ac867151a 0xcfc27580190592 0x19e44e58a79120a 0x21644338863074e))))) (q (q (q (q (w 0xc3c0d581d710b6 0x176c0eb8769033e 0x26c40058175006a 0x2c3b8800b0eda) (w 0x3b8435182608017 0x217200ccb1100ea 0x35d4713400b8016 0x16fc794836b020a)) (q (w 0x1fa01ac1cb1242 0x3a2410d804900a6 0x76c389861105da 0x398c19f82c080a7) (w 0x1fe0b98575065e 0xac2082c3df1495 0x1c2c4044175851e 0x3734082827b0b72))) (q (q (w 0x2c434857b1602 0x29a0cdc17510b6 0x2e6c20e8ab5083e 0x2e54036899e833f) (w 0x1d945818d87033e 0xdec38a87350c96 0xe647a5419f82fe 0x2840548d8704b6)) (q (w 0x107c72341ab86f6 0x1b4033800f0dfe 0x1ec26281aa83af 0x67e0bf819f087e) (w 0x1c3c03c83991035 0x100c58280a1014e 0x10e40bf837b0e2a 0x3aa053c4bb087a)))) (q (q (w 0x2d4405082971b0e 0x12ec0538b9500ee 0x5fc0eb819f0872 0x96c0cc8b02814f) (w 0x292054c0a10152 0xaf479e825b03fe 0x2a40368067001e 0x312a052c37b0e2a)) (q (w 0x2945ca852f0a52 0x17c421f849300f6 0x29c2d985e10bbe 0x24dc62c884902fe) (w 0x66c42b88690af6 0x21944d8868902ea 0x14b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,16980287575),(3,127008962437172),(5,17114497064),(6,66498963696978244131717255),(9,24181209923200708931395602),(12,40878446518034855551489566645005393952),(15,12953575607),(17,70126147137343280271925381),(19,71335183677961896652873934),(20,8117549279416625111173),(21,12819292285),(22,132506520821961),(23,7969925795479465107591),(26,279805280065956318774257164328),(28,347124904697436231219154032313176653635624),(29,55616048501530842670792756),(33,4686036006804967399511),(38,100609676443681),(39,8449478081103512387636),(41,631419243951199351076136869928),(42,7969930299079092658311),(43,76776087835077566113988807),(44,563003285842862106),(50,79723788034088),(52,110510113611816),(53,79723788017704),(55,110510113595432),(56,110510650499112),(57,347129557624168725222643199173151435374624),(58,51132458672198),(62,508960089911599157),(63,4612194978516494196791),(64,7932969250889076342836),(66,4685981958110337048617),(67,27203708975712865108738092),(68,15032918049),(69,123709488275657),(70,4169401038962359107613),(71,55615199897253659164713012),(72,628947897750361596845895303334),(73,69827377356839),(75,123155771826209),(76,68010047270111171421732997),(77,9371648620262064889941),(78,563017030543646797),(79,21104030036372685446239567487525290016),(81,69823915646403678327701544),(82,42374010713469195588812390416886710325),(87,8449577176790337634356),(88,105015642398833),(89,309515538777341534515958808617),(90,900789752046477365),(92,4888650045273899197649841059971124),(93,2843685336055851557991865576946006006442745911),(94,70126220505419381507285014),(95,74357276821028091041325203),(96,7121298997546694352936),(97,53803250067910460447424564),(98,1031425479670808628),(99,100067571884085),(100,1736791),(101,7748474770410060284051),(103,8523224525002509697087),(104,15089819474207067652100),(106,571987392802971689),(107,508963389251969103),(111,3099179116718851145732),(112,27203708975713965157335084),(114,117107988783156),(115,86321663090740),(118,117107988668468),(119,702643465285042229),(120,391853303446970375),(121,972895731307323525),(122,42207857199140498549790271365409013896),(126,869295340913229876),(130,4169428084751191056391),(134,7932924208294592167999),(136,139103723774005),(138,508963388110790697),(139,97866467409957),(140,110510717607976),(141,1013427027636887699),(142,139650191777845),(143,17114734716),(144,1148557008301646037),(145,116556756394081),(147,38388006895679900590964765),(148,15089796980401340850194),(149,88860733678588561841373224),(151,132506789158952),(154,8322211924),(155,9408924955616275120230),(157,534852968530387177593239650436),(158,671110017394835484),(159,4686036006804833083445),(161,8043753310768690602117),(164,1080943082788888617),(168,2515298596435104534784692059562037),(171,4685981957011764920356),(172,53332488618047),(173,307038147283241843596432998420),(174,16175079550),(176,85768417288277),(177,17114734656),(179,81922609283100),(183,3763572675938422792232),(190,85767611654165),(195,38388006922695450907066412),(203,9408807857626910089256),(208,95118829191208),(209,95118829854760),(210,9335097462319832473640),(211,90718635196456),(212,125905154768936),(214,828757449729155124),(215,139646366130231),(217,125905155432500),(218,70126147164355527891656745),(219,1026915284114505769),(220,4685801179857093708947682840977448),(223,9408852905719624179910),(229,4169401049958079438853),(230,17531416839961858464342022),(232,727939574434689301094127222825),(233,37780887425018748244901892),(234,96218475716648),(235,8191322753160126275721),(236,100616522227752),(237,127005875298344),(238,127004801294376),(239,801722106727407668),(240,9408879927867479810249),(243,819750800901324841),(244,1035923583015108649),(245,105565531840553),(246,139646366048311),(247,69521425950597087592112275),(254,101716034101288),(256,314474553042870632792386609225),(257,64986515060305552884154408),(258,6789194543930004275240),(259,8560118009300832780328),(260,8560081975006121230376),(261,8560118003803140194344),(262,4868347817747552351949180765634600),(263,8560118009300698333224),(264,69825900978223),(265,572019282331312175),(266,702640714291093596),(267,4575080792545045086236),(273,572019281996062765),(275,279807697290302658488111005712),(279,2656412220204165152772),(282,72543961720906418655666228),(283,572013233607991349),(284,563012082338471968),(287,17114603584),(288,33247747683392912806502438),(290,2515298594621273029456835333496870),(291,255046176790498861839869681708),(292,4612194980714175127593),(293,30239925592079),(296,77078282337941882249027756),(297,77078097798420454123036742),(298,8523364137141049639047),(299,37783064352511172675223568),(300,1148536114760810536),(301,13825794191),(303,1139548160517644493),(305,2576175538829833489089161882615852),(306,572024226576769071),(309,963886877013344311),(311,69823915646403678931681320),(314,7859236301295347466385),(316,1031386441974095889),(317,53332488609865),(321,77078356093391329354506280),(322,752686888506613150203798364169),(323,314470018574778765169786257412),(325,106114751782952),(326,9335011874131072393349),(328,69823436044559764602110084),(329,106114751766568),(330,100616924201000),(332,572025879065714767),(333,106114751537192),(334,132504104607784),(335,132503030603816),(336,38388006963242143150956588),(337,8855234388183684874281),(340,454917444139032612),(341,101167016476724),(345,1819522972491563052),(346,12282388532),(347,12550823988),(348,12013690932),(349,2515298596435104530281092499300405),(351,1085494519158989007),(352,309514329076704617347842146336),(353,16174817376),(354,77078356025829638228558025),(359,314474553005990649944881946668),(360,828760198978109492),(361,101167016345652),(362,9076653869361651695668),(363,97867541938228),(364,101166076821556),(366,4990007617582904262690735348285575),(367,132506789388328),(368,4058747614811174461495),(374,128108608659496),(375,8855464086055177330741),(376,4564091872093495685051750840246422),(377,572025877320769606),(378,128108474212392),(379,8449437548705657290792),(382,72846303856306410151280680),(383,132506789404712),(385,21460573363691889757585447),(386,101717106917416),(387,106115288719400),(388,106115287646248),(389,105565532897321),(390,9076829514694921470004),(393,3959873558),(394,140202833059893),(395,463909248687333417),(396,15101075568),(398,495452588557656105),(399,31133049948873632766033936),(401,68725987041312),(402,4612109407376003186714),(403,62129789476909),(404,128108608430120),(408,18777414486423941722101818540110790662),(417,140212952488995496911803569438977681498118),(420,314474552969038610054706028588),(423,4575053767648745979932),(425,436899746758975541),(427,17113776192),(428,1753212),(432,4686036006804967317569),(435,982955222269371850474635305001),(441,1080992018976014377),(442,74357239941050192614580356),(443,140200686117036),(444,68010268698601747129802897),(446,69825297276990),(447,1080992019110232105),(448,140200551833772),(449,105565935550637),(452,1008927826794635420),(453,1080992019110461481),(454,8560329705974398378119),(457,2843637681736841455910906722502928430304542764),(458,125906362728488),(459,508966136420245521),(465,72845824385085578860331144),(466,1035947224730230935),(469,454917443333464069),(470,8449577165794013380660),(471,9076843046385531273315),(472,68915560682865070411784244),(475,6571780516258744250361220679401476),(477,70125113998062017532010536),(478,8449568153646620778548),(481,124806918996020),(482,8449581680390233628820),(483,70125999554384591188443332),(484,8560320691626237272116),(494,4612194980716322824245),(496,8560320698773867495464),(497,76473634920157584555679894),(502,572019281391788079),(503,8117288054693976645684),(506,8781695141206379520040),(509,828752501322965044),(511,38552297673994586739378987887391768616),(514,508967238280945737),(517,72846340790326953545629736),(518,76775645023141755612676297),(521,20771479561851480493236275650102632476),(524,69827377619015),(525,66498779337646440899985460),(528,7822320292946741272648),(529,1134986278518661205),(534,309519165776197342681616482348),(535,508966138433626185),(536,8892235973168259457064),(537,382836208453361669),(538,8560329705973257527336),(539,224306412503116),(541,8302003219252859297927),(546,309519165960628739777614954540),(549,97926791872973894003752969),(550,9076820505846466666662),(551,35737752207393),(552,4169419074803425943564),(553,391843407506776071),(554,9298167940976811319452),(555,76171182117838041390915780),(556,574473095154568256077478568134),(560,17114341500),(561,8523224525002509361192),(569,16980385856),(571,70126147164355529032523829),(572,53332152868902),(573,3136315832235188191241),(575,860287595594170409),(577,7637744768020833730696),(578,631424986976031819071848169606),(580,8892371098751414640836),(582,454914145604149284),(583,702630267856805917),(584,8892362092100639424552),(588,16175079488),(590,240187571441019951737509085201),(593,11953868503918762827785),(595,563003284902903825),(598,455617247499303317252587839561),(600,72845197092194933309243432),(601,831929559901807477600748306448),(603,67103352950395507508174889),(604,549493036313665555),(606,309519165776215361479648952364),(608,9076883578784056729640),(609,9076694405056833142919),(611,8523265061247782141992),(614,8523726907),(615,563005485335945252),(616,307039657481164056914999607316),(617,1080987069898621072),(618,1071984270166769830),(620,252566972018359216770139103300),(627,572019281995890735),(628,76472749417889753648931015),(631,1753300),(632,4612140933120600080404),(635,38085258954461827773857838),(640,33854018585813373099032620),(642,38388006963242141405863958),(643,594283158466672309414565298359),(647,6383294111765480226956),(651,33852284393682372506288136),(652,4686036006804967260237),(653,9076811516241478590662),(656,101167351889972),(662,1013427027636887685),(664,9076811512392852226198),(666,999917878962077846),(667,16911966261),(668,65289927034751441219412030),(669,30239925542919),(675,15100510272),(678,563005484463366180),(680,69826371108911),(681,7933059331129169125523),(682,2576173057811229875645282114568212),(683,2576173065972032587387836752429076),(684,33854018585804027250196524),(685,15101075582),(687,9224480046622016954420),(688,9408879915220948369448),(689,77077913371533560258347208),(690,3505273228957730586668),(691,959367886706810932),(696,4990022472861050915551807011364884),(698,508942495712141344),(707,906210194089666827543739220009),(708,90169886015539),(710,21104030014089462360109902238228889646),(711,1139527816062410804),(712,37480131907821365579317276),(713,224308895670348),(714,71335183677927803335647284),(716,77077101647232625978974365),(717,70126146975193350708174888),(718,314474249077219096182260989974),(721,65289853135177458309832745),(726,100061397131317),(727,4686036006804967391316),(730,53332421566486),(733,65289926931160952537014325),(739,101167352021044),(747,495452588020785193),(750,2069016245399113288403397306892294),(753,986394433817075869),(755,628946084029577262529404018834),(761,37480869804611960045961244),(766,7969952819826344042629),(767,69827377635407),(768,631424986090592553798444965929),(769,609136020532996767301737037958),(771,1040457422299242536),(775,27203967239142594794635270),(779,8892371100951109099721),(780,15089896044747857125382),(782,572024230469156911),(783,70126146885084519554785332),(786,572019281996005446),(787,70126147083293487807922309),(788,9408807857626910064692),(789,62128917176352),(794,9298185895993571713077),(796,8449581681490282053765),(797,436895898267099168),(803,463909248888594464),(804,309519165997400627436425879556),(806,19647073949301902701281284),(807,7121298996996938539048),(809,68725181653069),(811,124806919127092),(815,20937876536904406960561969098171727916),(817,37783101318059662709792814),(818,4612235519709502054470),(819,314474552710833739215743172652),(820,563005485335617581),(821,4612149919429133934615),(822,3726679198785985650717),(825,631418941572179510276503748808),(826,596756317982466026143079628840),(829,55531041890309),(833,980486898678163469707078221865),(835,68010047306144916779876404),(837,37783101264013718066749493),(838,37480722248663321169739820),(841,968374534258720808),(842,571992889958408224),(845,10470006849),(846,6789203541231573303336),(857,463926292661289037),(858,2576175535504770962805170025103432),(859,123616096532843496781291541),(865,1031422181135917108),(869,7583957037),(870,61026586763311),(872,140202832568373),(880,16980123760),(884,4501446953481548505107),(885,4169324478868675223593),(894,131956429291645),(895,999917328065290387),(896,34088551882759),(901,119989282180510362326441990),(913,4612240023311276949550),(917,68726725247027),(924,1040457422434017446),(925,37782363340203725328597036),(935,9408852906269715611783),(943,62128917241873),(944,56629546967087),(945,4685981958109330333737),(961,213856219611140),(962,16174817406),(963,216055242866692),(964,218254266122244),(966,213858904293420),(967,222652312633348),(968,224851335888900),(970,1080917243191697440),(971,1139531660259008580),(972,70126147164364328548991125),(973,3350793),(974,10469777441),(977,12483657775),(978,1040457421293019176),(979,3252501),(980,81368155865140),(981,1031448024424554697),(982,3350805),(988,3252517),(989,37783101318059662709833774),(990,123709890871453),(991,3350821),(992,1148550411634647206),(994,3252519),(996,3350823),(997,216057927548972),(999,217707194990636),(1000,2287643987311497232388),(1001,222105241501740),(1002,224854020571180),(1007,216060075294796),(1008,37480242601799905253621788),(1011,70126147069782688925884552),(1012,62129655373872),(1013,3350845),(1014,2576145825246096493595024995975200),(1015,8523251547150365327510),(1017,3252549),(1018,70126220870269782511911047),(1021,37480869791098411579678748),(1023,3252551),(1024,3318087),(1026,222657145061452),(1027,218259904036963),(1028,217709342736460),(1029,224307217989731),(1031,222108194734179),(1034,3318097),(1037,74356059178275094828253334),(1038,1824011181775077452),(1040,1148536116775346377),(1041,486444288650321940),(1042,15053052124237509918810),(1043,33853944789819433645621292),(1044,7932928714642998607924),(1045,9335025395928627650612),(1046,1148548762098712766),(1051,138548934615093),(1054,17046446145),(1056,1076477972109123721),(1057,47833118335026),(1058,35737819226129),(1059,10469515317),(1062,9335020892328060756020),(1063,574472188349523076264823423111),(1066,4685981947115153727556),(1082,954848889419759649),(1083,8191291231262276173935),(1089,2576145824641485978309372041183285),(1093,47832715681845),(1094,16913006645),(1097,15053052120388346691657),(1098,722987208486467894123423760388),(1102,12885925941),(1103,132506251665461),(1115,572025878663061551),(1123,18611220419660878860834362446597111824),(1129,314474553005990655443782287404),(1133,572019281996005441),(1134,4575080792545045028892),(1137,106115287662644),(1148,463922444504809545),(1151,69827377741886),(1152,69827377741879),(1157,463922444504735766),(1158,69827377766455),(1159,1148550411634647238),(1160,1071984270166614182),(1161,572024230469492798),(1164,67624126308374),(1165,69825297047574),(1167,34088551882774),(1168,47832917008437),(1170,9408852906269715611798),(1172,7969952822025367298181),(1177,12953043068),(1178,8456732736),(1179,62128917282833),(1180,1139531116745236676),(1181,101709120978984),(1182,8338387735762541396008),(1183,609138438938101369166222458921),(1184,8523368657784919367830),(1185,69827377872990),(1186,30240126828564),(1187,35737819283485),(1188,968384434159108228),(1189,101709120962600),(1190,27203930345656096844718084),(1191,69827377872958),(1193,572024229194113079),(1194,887277853652852772),(1195,135802035273780),(1197,15053106176229601189969),(1198,76473781971622239651889184),(1199,137997232881726),(1200,3320765255823988736044),(1202,101165607051316),(1203,117110337593396),(1205,1013428127953821748),(1207,8560320698774203703348),(1208,9076653869361651695763),(1209,16949563708181030193928527322701692967),(1210,463901001746030614),(1211,8560262140434176327816),(1212,9076843046387410083975),(1213,7969952819276588228755),(1214,100617327526020),(1215,9408884439713444389047),(1216,436896997912944648),(1217,391851654649405462),(1218,125352715100269),(1219,56631627382820),(1223,572019281996005438),(1224,572019281996062790),(1229,9076816019291618295955),(1230,7969952819276588228756),(1233,571992890495352870),(1235,436900846203641888),(1236,9076816018191838306482),(1237,33854018585810625662386222),(1239,69823350833184),(1240,1753173),(1241,109960826789897),(1242,2292135137996457148764911801876486),(1244,76171182117838041390874820),(1245,563003286044147789),(1246,623994323909329235074650570885),(1247,178676679950412),(1250,9335097462319832735908),(1252,34088551882790),(1253,4612194980716322824212),(1255,77077544414123640489361580),(1256,131400163139639),(1257,454892702644117542),(1258,70126220825214540153888823),(1260,69827377856604),(1261,571992890495377446),(1262,5172623587974540044265836049186988),(1263,436895898602479645),(1264,463926291520200745),(1267,140204578291884),(1271,8560329705973458854023),(1272,68727664648261),(1273,105561640116311),(1274,7383104139014794921884396546482217),(1276,106115154346036),(1277,1010196855121254340687550840876),(1278,508960089106333704),(1280,508960089106333764),(1283,563009333559468052),(1284,2398315445652467793924),(1285,454910296977907782),(1286,314470018759291247951140470828),(1287,97926681115946059326627910),(1289,83419017873729301931794436),(1290,631421964366411451708906930366),(1292,69825297104947),(1294,70126220757660545743331415),(1296,47833118335014),(1297,631423777755140872551546732710),(1298,30240126844950),(1299,8560320698775009263749),(1300,37480500892228140275187740),(1301,563017031214735452),(1303,9224480046622218576019),(1304,35737819324454),(1305,563017030140936269),(1306,9076811516241478590614),(1307,8449599694788474601619),(1308,990910679572709445),(1309,279803768650386846661162041373),(1310,70125667467947571225600133),(1311,972895731307806868),(1312,2072790),(1315,495452589698629654),(1320,77077544414117043620905126),(1321,8523409190731657134287),(1323,9076770979995400183955),(1324,972895730301067411),(1325,8302025731200729120908),(1326,60480052568102),(1327,8117535783463230349364),(1329,9076811512392852299977),(1330,74357129228998971589320742),(1331,572025879736918045),(1332,38387490413869084560539692),(1333,3800452665382795665449),(1336,69827377684535),(1337,67627347927110),(1338,572019281593335881),(1340,563012082606833700),(1341,508946894631018513),(1342,8523265057949247488175),(1343,563012081197359145),(1344,8117526747124300128389),(1346,69827377684542),(1347,9408708773487305965734),(1350,55615199897253658359308340),(1351,9408884439714383716527),(1352,463918595878494230),(1353,572025879736934494),(1354,34156250045217882449068076),(1355,564567156693471051242527760436),(1356,1040455223679312073),(1357,508960090381541455),(1359,9408852906269715513494),(1360,572017632728301606),(1361,508966136420106257),(1363,557140121105158536195325821085),(1364,76473819184913245789143092),(1365,8523620417),(1367,22542538678277),(1368,138001058529332),(1369,572019282331623472),(1371,8117310574342186369157),(1372,56631627399206),(1374,69827377684545),(1375,131951059410985),(1376,68725987065885),(1377,572019281995743270),(1379,131954818285649),(1380,224858517020718),(1381,14295203927),(1384,30226466255621554296102916),(1385,2535581007851886648687804327264297),(1389,222657480679500),(1390,508942496181780497),(1393,900819985864597567),(1394,950363987329343654),(1395,101167016222772),(1396,1085494519158644788),(1398,1071983720276877513),(1399,563009333827960868),(1400,3136320334185749331972),(1401,508960089106317320),(1403,6788856733270719103028),(1404,69827176570927),(1405,31131979875570177766735876),(1406,1139534415213011077),(1407,91812442480676),(1408,4612194978517903646793),(1411,69823436044574058253271172),(1412,69825498669118),(1413,1837530776884428881),(1415,86321663098932),(1417,1130522268155822230),(1422,37480722248671019093557292),(1423,50583642480660),(1425,53332421550112),(1426,15053052124237375643680),(1427,53332421550148),(1428,572010485097168925),(1429,572010485097603104),(1431,70126220825214540153864254),(1433,314474552489441285133971152949),(1435,508960089911697440),(1436,69826572460049),(1437,572019281593229374),(1438,9261238420729274294334),(1440,69826371133495),(1442,117107988676660),(1444,463922444504588329),(1445,9335043363041425858654),(1446,38387453335714109019439118),(1447,123314234084887155396165700),(1450,8523595835),(1451,8523620411),(1454,563012082607079492),(1455,2361444478803599786012),(1456,56628540219439),(1457,623994323614019177216954728608),(1461,15053106181727964635217),(1462,8449437545957482864692),(1463,990910129817329812),(1464,2535548814156867580247910194921476),(1465,4362461201),(1466,9408965508355497582782),(1467,508963389318750249),(1468,69827176046639),(1469,572019281391910959),(1472,33852284393686771224117264),(1473,486444287844851717),(1475,33853243727977340482420752),(1476,1040453574143418569),(1477,454910297112125460),(1478,65289853135174709530763305),(1479,9076798001594171465878),(1482,118209782145156),(1483,83021651173429),(1484,62129789337645),(1485,1148538315999994006),(1486,38085258954455229361668140),(1487,68726255427661),(1488,454893802491289620),(1490,56631627227183),(1491,59380540940324),(1494,9335133494965008302272),(1495,279804977871408416812916228142),(1497,59380540940356),(1498,4564077012883461696696524970369079),(1500,55531578957860),(1501,69826371133505),(1502,69825297080375),(1503,69825297129531),(1504,69277554966592),(1505,454917444139106381),(1507,56631627014151),(1508,990910129817288852),(1509,76473782453516195873693729),(1514,15100526704),(1515,631425591586592153365460287678),(1516,1040449725718405270),(1517,69827377766462),(1520,968391031362986036),(1521,1031444175731146949),(1524,222105711263773),(1525,972895723387936791),(1526,69826370846779),(1527,623989487689483388551901184148),(1528,1837521980522930254),(1529,33853944789827131569438764),(1531,27204004132632391682940934),(1532,9408947487359112798260),(1533,828762945743126556),(1534,109407917236306),(1535,1819489987478298665),(1536,8449622212786611527828),(1537,680113367083835445),(1539,7969961829224622252167),(1540,314465183056012789434441646124),(1541,139103053717710),(1542,106115288719412),(1543,4706091023448653364388929567383605),(1544,1148550411634647175),(1546,14905473675745324285998),(1547,70126220946838673564442760),(1548,68916741670855888258367620),(1550,609133602681357536392912232594),(1552,1824027674583752780),(1553,1139529467276009619),(1554,563012082606932016),(1556,65289669010055925983150215),(1557,15053106167432971141196),(1558,9076798001593969721415),(1559,9076798001593969074199),(1560,968374535534575763),(1561,981902929958609095),(1565,68726725247067),(1566,574473094970082794893887996036),(1569,574473094970082798742581878982),(1570,972894630654926900),(1575,8191327264457543311495),(1578,828752500584661044),(1579,10470006837),(1580,16912711733),(1581,436892599463739424),(1582,463926291318824992),(1583,563005485335814217),(1584,53331616145440),(1585,572009384579162156),(1586,1035913684591624257),(1587,1026906485336866881),(1588,463906499438460975),(1591,77077913394053208803508400),(1595,123709890928846),(1597,122608969900183),(1600,855785096552194183),(1601,436900846606229533),(1605,572013783632502857),(1609,69827377766429),(1610,508960090515644448),(1612,508963389319012425),(1613,572019281996030017),(1614,16980516928),(1615,463918595744276548),(1616,30225949719762040749342724),(1618,69825498578973),(1619,572019281593180192),(1620,572019281593180189),(1621,609138438975003851867372839078),(1623,508960090515800137),(1625,53332153073729),(1628,9076770979996407218326),(1630,572019281391935567),(1632,1031445275377049801),(1633,8302003219252859297939),(1635,135802035404852),(1638,563003285842878496),(1639,69827377766485),(1640,9224480049372071608498),(1641,990910679573217413),(1642,887310291594952756),(1643,8523355139278918459429),(1644,139095066730549),(1646,140202699579596),(1647,68725987008541),(1648,100065961238662),(1651,1040457422299799716),(1653,53881573171255),(1654,8302025743298712903840),(1655,8781695141208057897161),(1656,69823350833169),(1658,702644564997996597),(1661,1139548160517644445),(1662,9076770979996205965462),(1663,972894631594926228),(1664,267425577478554614064260530222),(1665,35738288988177),(1666,572025878461554743),(1667,9076798002144061571207),(1669,53330676531248),(1670,53330676473904),(1671,9335137996365948010660),(1672,4686035998007800373303),(1673,1139528917520589001),(1675,37782252628212986168066092),(1676,62126769496081),(1677,68010268680581851062206621),(1678,572025879736934462),(1680,463926289976598566),(1681,959372835784204340),(1682,102815344263220),(1683,75566940541929214574641284),(1684,572025879736991845),(1685,8781695141207319584934),(1686,571992890495352854),(1690,508967236401635369),(1692,67405584369311056089612424),(1694,990910679572701236),(1695,572017630178107414),(1698,463918595274448951),(1699,222104905957405),(1700,4612194985665198825513),(1701,7932955736241568268438),(1702,9335065929974743187652),(1703,454917440850173957),(1706,30829748465705265861550086),(1707,10469515297),(1708,70126147164364874680680500),(1710,65289853509024612403519621),(1711,423386197419933718),(1712,1144046262788145329),(1713,463926290647785513),(1714,8523251547150365376678),(1715,30226466282644251840389124),(1718,9408924972660920205478),(1719,38386715538020300621275180),(1721,88859848212345678522023942),(1722,51682885427219),(1723,1842018980395655174),(1725,123709689569481),(1726,423386197889835030),(1728,53332622778385),(1730,436891499951816733),(1732,1787975784867209222),(1733,12027736547755672788998),(1734,85771907293237),(1735,495452588758982663),(1737,117108995416116),(1738,563012082607030308),(1739,50583239294995),(1740,53332622876701),(1741,69825498677277),(1742,69825498619933),(1744,1031442526463664276),(1745,9335178463332792803345),(1746,66800014443165943831085196),(1747,463926293466570784),(1748,631423777755100336306609701014),(1749,572025879535558743),(1751,131399223705680),(1754,1144000075715584033),(1755,88859811120687052333850660),(1756,60480052420646),(1757,571985728915503451014106456151),(1758,1139534415213011092),(1760,8301940153461960220805),(1761,4685981960860659916841),(1763,69826370822199),(1764,2656506796896321347588),(1766,563012081533165641),(1767,9224480048822248685746),(1768,3959873574),(1769,508966138030661649),(1770,572025879736991852),(1773,121502545084448),(1774,508962288800735305),(1775,986407079945412756),(1776,4685981958111276490793),(1777,4685981958108659130390),(1778,572019281996030007),(1779,563017029335531597),(1780,508963389520404559),(1782,68726725288027),(1784,563003284634443793),(1785,508960090045882400),(1786,3984951635166512840726),(1787,1144031959606591520),(1788,8523538487),(1790,15089724914559892160540),(1791,572013781216305193),(1794,252559415014348375391522316294),(1795,62127776063527),(1796,1139534415213011140),(1797,307043285955912527111399260236),(1800,572025879736918108),(1804,100064081977431),(1808,53332622811168),(1809,436900847076114449),(1810,25692736177649662017519660),(1812,4169401060405856100425),(1813,4169428067157797052452),(1814,69219305198682468769243342),(1815,67625804152854),(1816,27203967239144242988359686),(1817,802222928558244474498941788230),(1818,574473397201542205999301558324),(1821,508967237542551600),(1825,495452587550908438),(1826,1148524020670062645),(1827,999917878961954963),(1829,454892702778335252),(1831,117108525670452),(1833,29017651170518961356374044),(1835,572024230469533775),(1836,1130522268021588116),(1837,4501446956782230888501),(1840,74357498236005668642668679),(1841,563003284903239712),(1845,14647093138680357363716),(1846,563003286044188737),(1847,121510330744989),(1849,9076870068535266394151),(1850,563003285440184340),(1851,53332488618013),(1852,311994743623349224523654709292),(1853,9076870068535266394247),(1854,30830929165428868883472390),(1855,463904850171043881),(1856,463901001410486280),(1862,28715419661567709145317420),(1865,122604070346807),(1867,69823350833181),(1868,51682885550135),(1870,572008833883758630),(1871,427876053151957025),(1873,508960090515644481),(1874,70126220870269782511984775),(1876,9076811514592278274198),(1880,31131795439656287464644612),(1881,4612091385279905538094),(1882,3800484189480675614761),(1886,68726725238869),(1889,1035941177416278183),(1890,563003285440143392),(1891,4612194981816908029993),(1893,572010485164728400),(1894,1135030266232430748),(1895,34156176249234388490338350),(1896,8302034750498370273430),(1897,572024229798355023),(1902,454917444138770437),(1903,69827377872951),(1905,69826370871355),(1906,414377900130246676),(1907,58337533705856942135672968),(1909,563017030879060045),(1911,572024230267854903),(1912,14646962515047495122948),(1916,563012082741321796),(1917,74357129233564145680179283),(1920,4612194981816908292169),(1921,62129789599789),(1922,499943544405434436),(1924,30829748429675369062522886),(1925,4686022487208381456452),(1926,563017031214809165),(1928,2535603291982257528956823393386540),(1929,122106193677446371126640672),(1930,572019281995808830),(1931,807167736395659413863899660294),(1932,98531217821736868141146180),(1934,572019281996005414),(1936,572010485164662857),(1937,309514329703916443748513726508),(1938,968375087236694163),(1939,53332152950839),(1940,51682885427238),(1942,56631426015279),(1945,8449599694788474675347),(1947,117108525670534),(1948,1013431426824708302),(1949,35738289020960),(1950,9408695262138332397718),(1951,8449599695888791535749),(1955,8523364153085176357047),(1957,77077802650515278864507046),(1960,572025877991931983),(1977,88255274414892394825711620),(1987,17114603644),(1989,8456732768),(1990,1819484489450373164),(1992,15101075580),(1993,17114603632),(1996,1751948085346484228),(2000,62129655373895),(2005,13429788191944442880044),(2007,1783494178157273166),(2018,217707664891948),(2020,1148524020133707828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25846bb818d1289 0x2cdc59185f517e2 0xdac0a9815f0c56 0x14ec73f897506ca) (w 0x2940058865054e 0x29e0698d96814b 0x29643080a510cd 0x1d9479e825d03d1)) (q (w 0x3e1c05240a98986 0x1dc405240eb913a 0x19ac4ba40a581d6 0x7e4136866281d7) (w 0x161c02d89fd0082 0x201440488390e16 0x2c046e6827b0b72 0x10520a9c57b0952))) (q (q (w 0x16e24b805b07b2 0x2cdc0c884a91941 0x251428180a706a6 0x3642be816d0cda) (w 0x2dc20afc2a70a76 0x1e4424d84a512b6 0xa9c29d868b06a6 0x5d62bd80a70866)) (q (w 0x1f3c40386e90f11 0x9020c8c3330e86 0x6f4366826d06d6 0x29c0e94199854e) (w 0x64c27c8a788337 0x6640cd81911742 0xa9c1a284330a76 0x33ac27a84108323)))) (q (q (q (w 0xeba0cdc80f13ea 0x282c1b982a907a6 0x20240cd86150326 0x1e0c3c4878f105e) (w 0x1b2c10b831301f2 0x9141a981bb0ada 0x10cc31b84070952 0x6640af82a70a76)) (q (w 0x67e03e83568337 0x3b9a0d5c0891929 0x3c21f80770bc6 0x5fc0eb86ff0fce) (w 0x1b140f2825b0eb6 0xfc457687390cba 0x2164428885b0c6a 0x1f442b81530846))) (q (q (w 0x1cf405286370e9a 0x21840cf800b068e 0x1f40ba819e80fb 0x247a03ec8610016) (w 0x28c41ad81bd0c9a 0x219a052c2a70a76 0x21a43b4807d80fa 0x8fc03e41538676)) (q (w 0xd3a03ec9b102a6 0x1a8c36f822d06be 0xe441a8831116ea 0x1f4005827f0112) (w 0x8ec03941538e5e 0x19dc3a583890d9e 0xd445ba86a30dbe 0x15f40bc8391065a))))) (q (q (q (q (w 0x9fc38a8153024a 0x54e430872f0016 0x218c1268a2910c9 0x2eb433b86970dbe) (w 0xc441c385f50ad6 0x2184641827f0722 0x54c2d98cdd0112 0xd5c434800b00fa)) (q (w 0xc441af807282a7 0x7ea039c39106a2 0x15ac03941759b92 0x1a8c36f86770e96) (w 0x1c541c88351142a 0x2c13f838702a6 0x1d3449a80890e5e 0x1b7c12684f680e7))) (q (q (w 0x15ac2b68bad0cee 0x25741c885f50936 0x24d4220827f0112 0x1cc2d98cdd0ed6) (w 0x54c31b800b0e9a 0x1ce43488610e5e 0x1aa400a86490889 0x9fc2eb8e2b1d02)) (q (w 0xe1c3c04015867e 0x30a0a9c0730e7a 0x218c59181b315a2 0xad4314808f0022) (w 0x126c254885711c6 0x30e2bd85fb094a 0x297469087251529 0x8ba0cfcad11456)))) (q (q (q (w 0xc7474080ad007e 0x3af436a86db1c86 0x39d427d8aaf033e 0x12a42bd81c514ca) (w 0x21940e9c4af094a 0x30c2fa85fb08d2 0x30e2bd871510b2 0x218c0b68b6d10a1)) (q (w 0x238c15a8629011e 0x2164061808f90ae 0x2c03e807302a6 0x17c40ac8e9e83d3) (w 0x7fc24d81d283ff 0x15ec38a8865038a 0x1f400580c303d2 0x36e2061c15300e6))) (q (q (w 0x74e5038e750daa 0x67c3d68a1309f5 0x50408780591616 0x1ec0e980cd155e) (w 0x23c0b681c510a2 0x5a4220873d0846 0x2c042f8849b0af6 0x17d442c88650af6)) (q (w 0x54c06185b319ba 0x1cc2bd800b00fa 0x238c00383b080b3 0x1cc02c86fd10ae) (w 0x1b6c569408f80fa 0x12a42bd8a070a06 0xcc0318f728187 0x1b1c0dd81e7155e)))))) (q (q (q (q (q (w 0x18e30a8aed0e72 0x1c9429d80d10695 0x654515872b031e 0x18c43186791b2a) (w 0x1efc3cd87eb0186 0x11a416d85b9164a 0x12a442d84af0bea 0xe1c047857b0bf6)) (q (w 0x1f403980590dfa 0x136c06140638016 0x1caa061c49b1cea 0x381c17282ad0f76) (w 0x5642dc85c302aa 0x13ea068c5f103fe 0xcc7528af1073e 0x6ec3638aaf03ce))) (q (q (w 0xb6c39c8aed0cba 0x63c3928dfc8067 0x218c6ca8a2b12b6 0x1294061885b0066) (w 0x34424984a90936 0x15ec39e816d0846 0x23c005807302e6 0xce03e805900c6)) (q (w 0xb5a00ac32f0029 0x218202cc0e7156e 0xdac3e740338066 0x1652031c7d106ca) (w 0x6ec33b81f50316 0x352c19f842d0726 0xac6e68863065e 0x215c42d8f01056a)))) (q (q (q (w 0x1b0a039c27f10ca 0xad45ca886301ce 0x215c42d80731e02 0x1ce1bf886910ca) (w 0x1da4005854310b2 0xcc3b8807d0066 0x1f4039823e811f 0x30e01987690016)) (q (w 0x1c1c39a8aa7037d 0x2e6c17840e78bb6 0xed427d41418bb6 0x352477d87f30cfe) (w 0xd7c3518fc5088a 0x2dd4008833f085a 0xac5ca8391065e 0x1c544328857009a))) (q (q (w 0x54e20385db04fe 0x39c434814110b2 0x1da404780c30ee2 0x23e019800b00fa) (w 0x19e419f835f0889 0x1344318391065e 0x30e13f8857000e 0x1da40058869047e)) (q (w 0x23e03e8033011e 0x346c54c81e1087d 0x3e1c01940e78a86 0x56634d88588283) (w 0x50601987710282 0x564434408f811e 0x21a400a8864833f 0x23c03e823f06b6))))) (q (q (q (q (w 0x5601987690016 0x33469a847b03f5 0xaac16986a30316 0x1c1c38784d716ea) (w 0x2c3c06241bf84fe 0x62c57f8658818b 0x1c3c0df82ab0eba 0x2820dfc27f0e2a)) (q (w 0x1143028a5100f2 0x14c4299804b00a2 0x176c38a81bf17f2 0x2c01980c507fa) (w 0x212403e80150c22 0x3e2c42c823504f2 0x17a403e874d10b6 0x23c16d830b0066))) (q (q (w 0xadc4d4408f8016 0x2a8c13c89848143 0x1dc404740c58502 0xcc2ed80e70066) (w 0xd0411f4015802a 0x502047c85110d2 0x30c0394015802a 0x21a41a0885106b6)) (q (w 0x216413f83910ed2 0xcc00a807d02d2 0x7432440738016 0x7ec53d86e51c0e) (w 0x2124563833503f2 0x216c4998851157e 0x1cc0c181851366 0x2c019807d0e9a)))) (q (q (q (w 0x1c1c0544073802a 0x176c38a8925153e 0x298c3de80288153 0x1c1c39a873705ae) (w 0xad438a80a902a6 0x1d342f48f8b0056 0x391c627800f161e 0xa62ed854310ae)) (q (w 0x78421f81df0131 0x3c01483f11532 0xad46278e47161e 0x604424884510ae) (w 0x542ed800b00fa 0x5601980730a86 0x5442883411f0d 0xcc3b8803310b2))) (q (q (w 0x56001885f10ce 0xb02014c4711a69 0x1d1437240339cc6 0x3e844fe40738952) (w 0xccc3a281f312c2 0x15fc2b78345128a 0x7c43f983b680fb 0x37c07c8a2500c6)) (q (w 0x23430a807300fa 0xa9c1a2853b0396 0x12a41a9857f0332 0x5600a885c80c7) (w 0xf9c1a987451f41 0x1f5420987ff1616 0x25d474c851f0f9e 0x6644458cdf0b6a))))))) (q (q (q (q (q (q (w 0xd1422981030b7e 0x1eec36f4073854e 0x71423785c9173a 0x260c6be82ad037a) (w 0x40c4218a21067e 0xe4203ec27f06b6 0xf9a04cc33b009a 0x2b6a014cd8b0052)) (q (w 0xa429285cf0cbe 0x70c56487d31006 0x1bcc37c81bd038a 0xcbc08188431442) (w 0x2a608f80148053 0x3b1473683231039 0xd7c0b9833f0fa6 0x30e43080a906aa))) (q (q (w 0x39e42c876f0029 0x2b417340c38186 0x1db40614141855e 0x1db400a40c3802a) (w 0x616685886082a7 0x36a2061c0e70186 0xba435183d301ee 0x1c540e285d7062e)) (q (w 0x1f04608847e8333 0x74e1168746837f 0x30e00a876d0185 0x17ec259849513f5) (w 0x1f5440a838f1d8a 0x77e2bd832f0fa6 0x2ffc40a81730965 0xcbc19d8b9f0166)))) (q (q (q (w 0x9a413e857b03be 0x2c054886104e6 0x39c06180150da6 0x2a621980a48017) (w 0x2e42e81530015 0xcbc19f82690065 0x97a059c1731a1a 0x30e2d3850b08b6)) (q (w 0x1cf40b782bb10cd 0x216c430800b09e6 0x3742073c85710b2 0x16441a780750c7e) (w 0x19dc21786dd1476 0x3cec1c88271175a 0x17ec2b5854f0176 0x1cbc39e84f3192a))) (q (q (w 0x219404484a90016 0x215c073871510ce 0x194035800e8177 0x2ec03f886882a7) (w 0x2fa205dc86710ae 0x2ec42d41df96c2 0xb1205dc85910c2 0x109a0f0c54109ca)) (q (w 0x11544a4800f00d2 0x2f842858c451cde 0x10fc1dc854109ca 0x7ce0f0878083d3) (w 0x1d205dc0bb0016 0x3a42c88b95185a 0x211c27284f3024a 0x218c3cd8b4e80eb))))) (q (q (q (q (w 0x2e540088f3f00c2 0x10441e983df0a7a 0x1d45e4839f15e6 0x15ac64a854f09ca) (w 0x18ac43384a90bf6 0x216c432873d0e2a 0x1cbc00588671b46 0x216a030c08904b2)) (q (w 0x1d62d988670356 0x17ec19f832f0979 0x216c04488690952 0x2ec030886710ca) (w 0x7cc42c886100ea 0x2d8401940618016 0xd6c686832f1e76 0x2194044876710d2))) (q (q (w 0x2184030885710b6 0x14429e407590b2 0x1b4442c40bb9d86 0xf2c6c9800e8357) (w 0x1d3c5a28a3f0352 0x39e20f9c4e50a7e 0x3be45d989870456 0x7fc0f98c6683ff)) (q (w 0x28fc1cf896b0e9a 0x14fc3a78b45065e 0x1194632800b09ca 0x25ac29f84e50ce6) (w 0x1a720f9c8690016 0x7fe5ca82b5060a 0x1da40d581f310b1 0x1c54030851b07a6)))) (q (q (q (w 0x7ce23080618016 0xd1410dc3330979 0x219425483530952 0x215c42d886710c2) (w 0x7ce030877103e6 0x19a464c8333048d 0x3cfc431860d184a 0x15bc2c1885101d2)) (q (w 0x8ae254856b0afe 0x8ac2fd81690071 0xc1c1bd81ef001e 0x1843b58869032e) (w 0x219c43084a910ca 0xe600581f310b6 0x142c72c80e90b61 0x1c2417d83a5172a))) (q (q (w 0x121c5008b75073e 0x10e4272871507a6 0x1dc24141ef887a 0x2124428829b00d6) (w 0x17ec49b816902da 0x7bc37f800f0456 0xdec43084a90072 0x219c42d8197060e)) (q (w 0x2194030876b10d2 0x1843b8800b03e6 0xa2c1bb89dc8073 0x124106406b8526) (w 0x832024c4011d86 0x12429e80bb008a 0x2ec4b3810a8177 0x1c5403580490a7a)))))) (q (q (q (q (q (w 0x126184800b09ca 0xa6c71d84d310ed 0x12c022820d04ce 0x1c541fc853d00a2) (w 0x116184800b09ca 0x3cfc2c1803b10c5 0x69c2b38ecd10a2 0x1145a28967001e)) (q (w 0x1dac00588610092 0x24cc433885b0612 0xee3a680610072 0xec15a8ae70c51) (w 0x18401c83090ee2 0xee0f088688073 0x10fa022c00b0072 0x15042cc810b12f6))) (q (q (w 0x11462b800b1042 0x2e3c27285411a0e 0x11601c800b0e2a 0x2e542fe81e118b1) (w 0x208438a8b8f008a 0x11600580390a82 0x252439a86130abd 0x1145f081e9015e)) (q (w 0x20840f08d070a66 0x1c5401c808b0a82 0x39a01cc00b09ca 0x11600580391712) (w 0x219c42b807f10b1 0x21a4024c86110b6 0x11400580391712 0x9c0638568808b)))) (q (q (q (w 0x218c176861119a2 0x3c22025c6770cf2 0xddc4e487010442 0x1a8c366876506a2) (w 0xd4a030c3330dba 0x1c54030804b0ad6 0x216c254863709ca 0x2f22025c00b1712)) (q (w 0x1861768be308ee 0x1f6464a82850829 0x2e743e584751f42 0x309419986dd0d9a) (w 0x182035c4a90cf2 0x218c176802708be 0x1cd41a2843f00d6 0x18dc3a6804b0e0a))) (q (q (w 0x216c3b58869070e 0x219c00580391712 0xd440dd8a22804f 0x14f407b891f144a) (w 0x139438a86c507ee 0x11442b80270016 0x6ac013c8610072 0x1642013c0270ee2)) (q (w 0x32542fd854f0032 0x1c5409281730c56 0x218c25481db09e6 0x216c43388690506) (w 0x2c01380391712 0x3cf41fe897c8033 0x76c38a8b950a7a 0x218400c8846808b))))) (q (q (q (q (w 0x2d8a00cc89d10b2 0x945e48e6f0312 0x68c10281530042 0x1b1436389cf0526) (w 0x1147928f4b0e1a 0xdec183876b0ac2 0xe40ed84e50032 0x6aa00cc00b004e)) (q (w 0x186200cc0190ee2 0xc4c6e8883b007a 0x19dc36e8b9d0d72 0x31843658271175a) (w 0x12a442c80891a1a 0x2246ed886710c2 0x218443384a910b2 0x1d3442d88570f02))) (q (q (w 0x2c01c8b890c6e 0x2f244aa88628043 0x393c737818b0352 0x9643383090ace) (w 0x12a442885831ced 0x1d34499802790ce 0x2c01c8b8910b6 0x1b141bb8764808b)) (q (w 0x393c01281a11562 0x24cc43080450ace 0x1c543a680210612 0x8600c800b0072) (w 0x20a400780ed03fd 0x76c18286931e4a 0x1d3c5298686808b 0x3982025c4e50a7e)))) (q (q (q (w 0x12c010406183ba 0x2c01c8019008a 0x25244bd8c328033 0x20842a085fd0b32) (w 0xe641b88b48043 0xe41a3833b10e1 0x1d42a085330042 0x643b384e50e2a)) (q (w 0xe600c876f0016 0x116451816f1169 0x2162025c33b112d 0x1d9c022804b02de) (w 0x218400c876f0c6e 0x47c00c40398072 0x12e4cd8bee808b 0x2d14010841b0572))) (q (q (w 0x341c29986131292 0x1c542a0802d17c2 0xe403a876709ca 0x643b7800b0032) (w 0x32c2958c1880eb 0x7f46b683fd001e 0x349466882d3034e 0x8ec4f3821f056e)) (q (w 0xbfc27287151592 0x2f5a03fce4f1712 0x6841c182d70e12 0x398c727843700fe) (w 0xd044378c610646 0x21a444c8897089e 0x6401c87670ede 0x2ee00580751712)))))))) (q (q (q (q (q (q (q (w 0x8f40d0858905c5 0x393c21b82c100fe 0x31841918e631e76 0xd6c686832f10a2) (w 0x216442d834102e6 0x2c5c480190ede 0x1d43b388690176 0xe643080190072)) (q (w 0x11203ac0e91e7d 0x11600c81630676 0x1a4c1828b450a41 0x1db40058039008a) (w 0x30bc30040198032 0x215c432871512ea 0x2c27288690e5e 0x3ac43240398032))) (q (q (w 0xe601c801910ae 0x640e580a510b1 0x2c5c4885710b6 0x218443384610072) (w 0x3a03fc6fd008b 0x182c05586a31cf6 0x188406f86dd1502 0x64c5d0867902fe)) (q (w 0x15ac1b9886310a2 0x14ec1a98063011a 0x72c1a282a709e6 0x31442484a90dd6) (w 0x640058b890e2a 0x215c022807f10b6 0x219c01c800b1712 0xd440c2403990c2)))) (q (q (q (w 0x9fc69a86a316ea 0x216c42c872f0952 0x219c230801910d2 0xee01d800a808b) (w 0xee01d804510c1 0x94c3324045913a 0x1fe00584f3141e 0x26f43dd8daf1059)) (q (w 0x3a479f85a90b72 0x1cf4019816d10a2 0x2e5411585f10952 0x1fc1e983d70a7a) (w 0x218c19987d50ff2 0xdfc4328ec7022a 0x12a453f84e50e2a 0x1fe00c800b10b6))) (q (q (w 0x1f7c41a87450b0d 0x8e42fd83230c56 0x2f22046c6370952 0x2804737839f1e6e) (w 0x14f41e983fd07ee 0x3692052c4e50e2a 0x184479f89cf043a 0x39bc54040ab89ca)) (q (w 0x143c055837312fe 0x2e540838f3700ee 0x214442480a50212 0x2340b4816d02e2) (w 0x2c42d80190e9a 0xec022837b00fe 0x315a01cc8670072 0xe42a085330042))))) (q (q (q (q (w 0xec00584e50e2a 0x227408f803990c2 0x227201cc0390ede 0x25c4ae403b8ede) (w 0x24d4254827f0b1e 0x21a439788670616 0x6400580390e9a 0x2b8c6854045823e)) (q (w 0x229c3b388bf04fe 0x11600c80451182 0x12a413f804d12b9 0x21a443389350e5e) (w 0x216c08f80190e9a 0x1d344998039008a 0x14cc2748868808b 0x139438a80450a82))) (q (q (w 0x12602480458016 0x1fe4b083650331 0xe7c03c8c5b06ee 0x393c0bf8a5f0296) (w 0x153c2b5858310a2 0x2c11c8c950bf6 0x45453f80c51092 0x1fa046c0190952)) (q (w 0x1e4500837707ae 0x15fc52f814b073e 0x29fc068856b0ade 0x5a400c84a9022a) (w 0x314424800b1c9e 0x2343ce808d0032 0xe7c62d84d880ff 0x15ac2c1885114be)))) (q (q (q (w 0x8e464a85fb0a9e 0x3382046c4a90a2a 0x87c29e8a5103c6 0x1e45008bf907a6) (w 0x2a5c0a5839f0c22 0x3442b5814514be 0x5a425484e50e2a 0x314424800b1c9e)) (q (w 0x215c03f808d10ca 0x2343ce800b0032 0x2c42b886700fe 0x216c01c8049008a) (w 0x215c05988588093 0x1243b78019008a 0x184c025404990b6 0x845a2841b0572))) (q (q (w 0x341c2998949015e 0x1c542a08b8917c2 0xd7c564404b89ca 0x10dc4028bff0722) (w 0x398c191832f18c2 0x6442c804d00ff 0xe439e804b0092 0x9a00cc0450016)) (q (w 0x12400c876f1a46 0xe4022873d0096 0x1cf4025885b0016 0x218401c800b008a) (w 0x1dc444e8f870033 0x25ac04740278032 0x2c00c8121004e 0x216475188668033)))))) (q (q (q (q (q (w 0x2f8c5e4402790c2 0x1d9c3b580268073 0x21a400c85db0b66 0x218a024c89d008b) (w 0x1cdc035886519a2 0x341a284bd018e 0xe1c3a68333028e 0x2a006c56b0952)) (q (w 0x17842ef843f04ea 0x3cda025c8510032 0x214403d804b001a 0x5a40b8816d1092) (w 0x219c2548c9501a2 0x139438a885710c2 0x10fc2ed85b30016 0x11400c85e10bbe))) (q (q (w 0x36024876f0092 0x12e0b880c11091 0x642d98c95060e 0x11444e837b10ce) (w 0x2b04428400d801a 0x642d9800d00d7 0x642ed8861008a 0x2e544b8800e801b)) (q (w 0x343b7804880f7 0x176c2d98026801b 0xbfc63740278032 0x219462e8ac88093) (w 0x2f2414f845b0092 0x16a442484370926 0x318419185f91c9e 0x5cc1a088511b02)))) (q (q (q (w 0x11042d9885910c6 0x340138675008a 0x642f085df087e 0x642ed88610016) (w 0x5b401288508093 0x1142d98867192a 0x2c00680190bc2 0x2184024876f0092)) (q (w 0x1e52006c0190bb6 0x9a012c0190b66 0x18c433404588c2 0x12a453f84bc8093) (w 0x1d146d740638666 0x219430881e50cb2 0x149c024885700c6 0x2f8c01c850b1e6e))) (q (q (w 0x177c27284f30e2a 0x940b688511cde 0x17c42f0800b008a 0x16cc00688670952) (w 0x33413a40498032 0x124431819309e2 0x12a46c085f11092 0x5a40b6886710a2)) (q (w 0x16cc0058045004a 0x642f085df087e 0x393c13a4025801a 0x1160b6884910a2) (w 0x219c64a80c502d2 0x342d9874d1266 0x177c21f8025004e 0x9600580190bc2))))) (q (q (q (q (w 0x943b7889d023e 0x12603f8858804f 0xe4424817f152d 0x160c4288e4f1b02) (w 0x139402485f50ad6 0x21a400684070b66 0x177c0128767004e 0x3600580190bc2)) (q (w 0x340b481710089 0x177c21f800b004e 0x176c43080190bc2 0x344c42d400d8032) (w 0x2c44e802590d2 0x642f085df087e 0x940054027801a 0x642f085df087e))) (q (q (w 0x86c2fb4039801a 0xd14194849310ca 0x3cdc0348977084e 0x219c2d9899d0042) (w 0xe442d83b90a82 0x17842ef843f001a 0xe462b800b0032 0x315a01cc0270ede)) (q (w 0x168c4318cc10b52 0x177c21f80250072 0x216c2a080190bc2 0x1dbc433800b001a) (w 0x5cc42c4027804e 0x50c09d8cb88073 0x214426280210aa6 0x5b42a083b91092)))) (q (q (q (w 0x2c013885b02e2 0x17842ef843f0e2a 0xb72010c00d0032 0x393c5a2894908aa) (w 0xee467f8c450a16 0x216c2a08be11a26 0x2c27287150042 0x17842ef843f0bb6)) (q (w 0x35b2006c00d0032 0x34430402183b6 0x3252006c0190bb6 0x54447840199842) (w 0x26c468402791a2 0x21ac6538866808b 0x10846cd4049801a 0x12442d406390e6))) (q (q (w 0x236006886a8093 0x3c4c604408f8b8a 0x17e424a8337100a 0x251204dc63b1656) (w 0x1dd443440a591ba 0x95c04d80ab90b2 0x17e42fa84ab092a 0x23402486d3011e)) (q (w 0x1e2405688948093 0x216c024885c811f 0xd3204dc1730093 0x1fac35b89450452) (w 0xdb436687568167 0x3e42ee80a48177 0x1b343578e9d0e02 0x2ef45a0836f1236))))))) (q (q (q (q (q (q (w 0x2ce5de80b317e2 0x29458487011c61 0x127c060cccf06de 0x17c45de80bb018f) (w 0x7c02540cb8b8a 0x12e42c893b10ae 0x17bc2f6857b0166 0x32c02540b3824a)) (q (w 0x23404d80b31e42 0x26e42d81250092 0x3c62059c3371e11 0xb34400880b0c36) (w 0x2b43e387c90df6 0x1a9419881cf016e 0x381c15387291b8e 0x26e04d885c816f))) (q (q (w 0x26c2e2800d1b69 0x1b8462c40cb8092 0x5842f884a90072 0x216c024809b0196) (w 0xe6024809b10ea 0x3a72024caab0119 0x2d041b786a31ce6 0x1adc27f409b8b8a)) (q (w 0x174578843709f6 0x104420b844107ae 0x32e1cf83cd164e 0x32a042c4a90109) (w 0xc6317862d0062 0xc6c2db856d0ab9 0x2c74578872917da 0x105c1d083a90d1a)))) (q (q (q (w 0x182c64c864303e2 0x101478186770062 0x41435281151c76 0xe443284a90c2a) (w 0x23401c837f10ce 0xc60468ccf10b6 0x230c4788eb511d5 0x34626682168197)) (q (w 0x37e4328eb510c5 0x392c06984cd15f5 0x88c33d8a5d1d62 0x22fc45e88bb0d4a) (w 0xe401880cb01be 0x71c3214031801a 0x2d2c20240cb8dea 0x9dc0c68db681bf))) (q (q (w 0x1aac34189610f8a 0x15ac2b6857901be 0x17145ab85f116f6 0x43450c40e78952) (w 0x18dc07340e9854a 0xc601c808d0062 0xc4073cccf10d1 0xc642d8867011a)) (q (w 0x230a075c5c502ad 0x64c246406380c6 0x1abc1eb8a72820b 0x2aac055410b9da6) (w 0x804055410d8af6 0x4340828aab0b8a 0xc43698039011a 0xce45e0403190b6))))) (q (q (q (q (w 0x4163698881068e 0x43601c80a90061 0xc401387190335 0x15ec00688f50072) (w 0x3c12013c10d0af2 0x29406084f9092a 0x15e42bd8b4116ae 0xe401380a581aa)) (q (w 0x9e08681250062 0x9c05286d31781 0xc401c857b021a 0x31c1a94027824a) (w 0x354063cf2116ae 0x9c0548125011a 0x302013c0310072 0x3065a08b570d56))) (q (q (w 0x3542bc80a9117e 0x1dd4092800d1186 0x15ec46080a9114e 0xd743808a08821b) (w 0x1294060411581aa 0x35409288bf06a6 0x230c08680a7022a 0x3052060c433001a)) (q (w 0xd4c3c78e7f08d6 0xa9c29d8b4106de 0x29c06086d301aa 0x3401388c3021a) (w 0x9e01c80310866 0x1142be80a90149 0x9c01c8031001a 0x4140af88f4808b)))) (q (q (q (w 0x366c06340a59102 0x10cc053811501aa 0xc40068045014a 0x9c03180270072) (w 0x9b471d4027801a 0x184c05f40318d5a 0x33f46898cc1087e 0x33d46c680ef0c06)) (q (w 0xbb4317404589ca 0xd74601853880c7 0x334c7a38044814b 0x13942a08b6f0a16) (w 0x43c0b240458e3a 0x17542ec8e2c814f 0x3c6b0859a817f 0xe34792865107ee))) (q (q (w 0x1c7430881db086a 0x1ab413140c185da 0x92c7038b4c818f 0xd143e740d586da) (w 0xfac1d140ef8666 0x17f403783c1087a 0x136c1d08bf2820b 0x43627e85030e8e)) (q (w 0x1e22087cee512c1 0x123208fc0ff01f2 0x8440fc413b8596 0x3ce405f41438382) (w 0x2c2c28c41478bb2 0xffa0a8c5b71842 0x24432882190d92 0x1844176871b03b6)))))) (q (q (q (q (q (w 0x57e00e894c82a7 0x6e2029c30700a5 0x158415e83070232 0x5962da882482c3) (w 0x1942031c61100c5 0x5be30881db05da 0x76c17f844d0869 0x29a20bfc71b060e)) (q (w 0x6166d58b57068a 0x244426187050909 0x1a9c4df41898ca2 0x63637286e31c66) (w 0xc920cbc6cb042d 0x1a82089c5c90226 0x666107862f0526 0x66e35282e11a39))) (q (q (w 0xbe49c802f087d 0x2bea0d1c4bb087d 0xb443141ab8756 0x4b42fd41b990b6) (w 0x1c6404d412d8272 0xbb4279813510be 0x2194431890d0c22 0x6204dc86110d6)) (q (w 0x114461040199b0a 0x640998131195e 0xa9c36680d48033 0x6600c8d4681ab) (w 0x15fc2b78e571009 0xccc70886790fa6 0x1c0405b41318e42 0xc441898dd11676)))) (q (q (q (w 0x640988135042e 0x12a4365809b01aa 0x13cc433886110d6 0xc013885e8137) (w 0x101c04d886110ba 0x35438080b28137 0x12a41ae832b13b6 0x26c433886110d6)) (q (w 0x1b345b08e3a8137 0x2de1128b988167 0x674098801909a1 0x1ee40e582a7059a) (w 0x54454940198f9e 0x64096821681ab 0x666e384a91e06 0x2c2459d8ecf011d))) (q (q (w 0x35400c835d1a5a 0x1f3c3e987d50f72 0x3c0c36e8d8f1b8e 0x12a40e586a50166) (w 0x26c433886110d6 0x17043a84019854e 0x1c6c0b7409b8d56 0x54c18380c08167)) (q (w 0x2144146877a8183 0x2e5459c8ca91092 0x131c6dd885f0072 0x219c49d8859003e) (w 0x76c435840710c2 0x2194555801910ae 0x89a00cc86b10c2 0x2aac3528b3916ae))))) (q (q (q (q (w 0x21ac254801909ce 0x217200cc86710c2 0x47c3414027804e 0x2d5c48d8b091676) (w 0x65a01cc5c506de 0x329c0b98ca916ae 0x218443580310952 0x215a06ac8670032)) (q (w 0x26ec791412d921a 0x26c2e28b57195e 0x12a406a8721068a 0x64430886b0062) (w 0x4a4401401990ce 0x37cc43340319e32 0x218400c800d10be 0x141c63d8f4a8137))) (q (q (w 0x1c3433c86dd0d46 0x14c2b084c710c6 0xd442b893b03b6 0x218443384a91c8a) (w 0x217c00a84f3026a 0x21942038019001a 0xd604d808910b2 0x1fc2029c56f1c51)) (q (w 0x283c291805d1f32 0x20241ea805b1302 0x16fc65783670afe 0x4d402985a300e6) (w 0x13cc006885f0952 0x21844338549006a 0x101c00c800d002a 0x2e9411282b2806b)))) (q (q (q (w 0x5c402818d1ace 0xc7c0e64017882a 0x254322803d03e2 0x1bbc71786a9044a) (w 0x199419986dd0dca 0x105400b867f0472 0xd406b83db193e 0x217c254813500a6)) (q (w 0x34279886710c2 0x190a00ac019002a 0x2da00bc6410606 0x308c58340198d4a) (w 0xd629f84e515fa 0x29a44b08761129d 0xa6464582f3068a 0x334a01ec33307b6))) (q (q (w 0x384442e856b0a7e 0x2b9443182ef172a 0xac0ed80c1098e 0xe1c43388571276) (w 0x3c22044c74d1f22 0xdbc4e487010666 0x1c84044834504ca 0x101c42f800d10d6)) (q (w 0x22600a8f9110ca 0x101c04480b510cd 0x2ea044c0150ab6 0x1c04702857502aa) (w 0x268c1ae8d2d066e 0xd44234095854e 0x1bc43938554806b 0xd8c2ab87528137))))))))) (q (q (q (q (q (q (q (q (w 0x17a40b786a30672 0x2174006886b0e32 0x22442c8869006a 0x1f8205bc01510ca) (w 0x136c19c850310aa 0x218c5c583a71bba 0x21ac43385e9016e 0x21a401a885d001a)) (q (w 0x54432808910b2 0x12841d08410816f 0x1d5c39385d312c2 0x3b8c1b183370ea6) (w 0x24435183d30476 0x1844176816f0f4a 0x34435871910ce 0x216401a885d03b6))) (q (q (w 0x24600a88650112 0xc425086d91419 0x2ee13885cb0ba6 0x2d543aa87271105) (w 0x17cc09d40c186c6 0xe9c19b80c10176 0x34c06c809110c6 0x215c01a885d016e)) (q (w 0x542f48869012a 0x219c044885910ca 0xcec42f800d10d6 0x14da048c08910b2) (w 0x22442c809119b2 0xce406d815a8113 0x1ee42e9885d011e 0x263c29f86f10e4e)))) (q (q (q (w 0x363c77783370f9e 0x31a41ae8d2d014a 0x216477185e9054e 0x21ac35280151f22) (w 0x224433885f001a 0x2bf45ca83e2811f 0x26c48940918e3a 0x17a419c836311b6)) (q (w 0x344358f9110b2 0x224c273409590ce 0x174c02083030f22 0xcdc5618f150b96) (w 0x34c06d836311b6 0x215c048885d012a 0x3b8c4348863011e 0x1a9400a8f9110b2))) (q (q (w 0x22442f800d10d6 0x1acc42e404190ce 0x14fc3788727100a 0x31a40528eef0fa6) (w 0x88c3528ee3054e 0x2172047c00d10d6 0x19dc6ab84fb19f6 0xce42f9871f0de2)) (q (w 0x84c1f68c5d0812 0x5c273821115f2 0x18344c88c99011e 0x216477180410446) (w 0x542f48f9110d2 0x217c006886b0d4a 0x318a020c08910ce 0x3474047cf0d068a))))) (q (q (q (q (w 0x1a940208a930e42 0x219c42f800d10d6 0x24ec25640418112 0xf6c0cd836110ae) (w 0x2244338003026a 0x1dc400a40898082 0x21ac11f8014812b 0xc09a833b0112)) (q (w 0x3a4c68340418082 0xd1c428850d1e6e 0x31dc38c800d10d6 0x2267c884e514a6) (w 0xf8c59e80c3079d 0x21a407b8d4d15fa 0x216419d835d1a5a 0x1c6427282a70112))) (q (q (w 0x14fc006886b10ca 0x224054885c8113 0x547c88859080e 0x17cc087409b8082) (w 0x2be43aa85cb0ba6 0x2f2c3fd84fc814b 0x29438f86f10e4e 0x169419b83390bd2)) (q (w 0x21a413f89af1aae 0x219c02083630656 0x29600a8f9110b2 0x3554190823b0709) (w 0x1e401b8b950fde 0x5140fd81f500ee 0x29406682cb0296 0x5a442485a50656)))) (q (q (q (w 0x26bc6788d57066e 0x26c42b803510ba 0x21a442c81eb04fe 0x10443380151f22) (w 0xd6006886b10ca 0x54044819110b9 0x10442f8035080e 0x334c1ba403790ce)) (q (w 0x294c4318c77017e 0x219c29f84e50b46 0x2c7c4b040778e32 0x164c4a186ab018e) (w 0x1bea03cc3330faa 0x3624403805b1c4a 0x1e419980ef058e 0x3734390834515f2))) (q (q (w 0x215c03b885d07ba 0x344358035006e 0x104433801510be 0x254435403590ca) (w 0xd44338407016a 0xd601a8cd9111a 0xcdc56181c10fa9 0x128446d83630b26)) (q (w 0x21ac3528d351dc6 0x104433885f001a 0x547c88859006a 0x1060018134806f) (w 0x23c5494037806e 0x16e39086a51a3a 0x219c42f800d10d6 0x21aa03bc037006a)))))) (q (q (q (q (q (w 0x1dc01e8079862a 0x5600a8035006e 0xd644d800d1149 0x80c1c6870d04a9) (w 0xa74183840b040e 0x287201bc1db05fe 0x624010403d83b6 0x1ac41b8894e8043)) (q (w 0x30844d3880480ef 0x52044cd851652 0x21ac486808f8156 0x216401b8857001a) (w 0xb0c00a886510be 0x22204ac01510b2 0x1dcc00a409b82f2 0x2a60248860814b))) (q (q (w 0x2ae43480a5814a 0x25642f80950676 0x218205ac7790029 0x1dcc43040b79556) (w 0x5fc42089108177 0x76c00f82fd1aca 0xa7417f88571276 0x219428a823710b2)) (q (w 0x30604a8407002a 0x21aa061c1630029 0x21a2060c0c30182 0x2540608cd9157a) (w 0x76c01580208187 0x16b435d871305fe 0x21a406080c310d6 0x219404a851519b2)))) (q (q (q (w 0x6ba010c015080e 0x218204ac85f001a 0x216404a80b5816a 0x12c0194095811e) (w 0x21445ab8bdb06e2 0xb0c006886b068e 0x23c04a8859002a 0x2ac42f409590be)) (q (w 0x25604a833b012a 0x1c7408382bd1035 0x2541a2808e8157 0x543b980b68183) (w 0x217c006886b0182 0x30c19f88688187 0xd2204ac0950182 0xf6c1798299059e))) (q (q (w 0x1f7c3e1812b1916 0xf6c14c82f31916 0x8404a8003026a 0xd1442c80150f0a) (w 0xcec04a8003026a 0x8604a8003026a 0x23e43480a5011d 0x250c1cf8f0b0ab1)) (q (w 0x2f6c2e281b506e2 0x196c737807516ae 0x5436982bf0c22 0x214420380270e42) (w 0x84432808f068e 0x274a013c00d10d6 0x1d63908b790126 0x17140e88d811701))))) (q (q (q (q (w 0x243403a87cb0f86 0x1b4c01388630666 0x84006886b002a 0x2d4047833b011e) (w 0x217a013c08f113a 0x6ac4e9408f811e 0x157441386f509c6 0x2e0440288d313b2)) (q (w 0x1f4c4a18a33029e 0x2f6c2e280331b02 0x1b4c085833300ee 0x1c840138021002a) (w 0x217c006886b011e 0x23c19d8859016a 0xce0248c9c804f 0x9e0138345011d))) (q (q (w 0xdc41b483670f9d 0x4d454285d114e2 0x12601080270006 0x12203bc76f0029) (w 0x216403b886b068a 0xcec0138003026a 0x1260138003026a 0x2582047c8b70565)) (q (w 0x231c199805f0286 0xccc333405f85e6 0xbcc402808f00be 0xf6c0018c8b0532) (w 0x1dc44e405f868a 0x4d4024805f10d6 0x1b4c01080270006 0x17142a84015802a)))) (q (q (q (w 0x9e1948d2a8043 0x1263038f33001d 0xca403884cb182d 0x1c652c85e680bf) (w 0x303c0dd85b3165d 0x68a03bc35d13b6 0x308c007408f898a 0x13942a08929180e)) (q (w 0x7041b88aa08127 0x1abc1f240958d62 0x1f4c40080171ae6 0x342052c7cb0f86) (w 0x18ca00cc6a50032 0x2c46840b58316 0x30e2bf8c2a8183 0x4c2038c3f100e1))) (q (q (w 0x6d2063c3450492 0x339c308865d147a 0x173465e8f5081ab 0x42e2248e6a81b3) (w 0x4b2087c89f10cd 0x2184006886b006e 0x38c0538c30806f 0x3c4248bc70106)) (q (w 0xdc4218864f014a 0x23fc42b804b06a2 0xdc432860d1202 0x150408281b910b2) (w 0x21842e2801510b6 0xd1442f800d10d6 0xd1c428833b0666 0x21ac08788610246))))))) (q (q (q (q (q (q (w 0xde433885f001a 0x2a4041c77310d1 0x219c01b8869193a 0xce442c403790be) (w 0x2964288c571f22 0x109c299808f01e9 0x1bc1e08c3319fa 0x301c03d85971816)) (q (w 0x1c7400f8307008a 0xce442c80370da6 0x21a4272885b0a82 0x366442e8c57004a) (w 0x21ac05288610b8a 0x5442f8851001a 0x1165cb8856804b 0x2192037c00d0239))) (q (q (w 0x215c0378bd90b76 0x366442e8541004a 0x214401b801510b6 0x21ac05288610b8a) (w 0x2502012c85f001a 0x4642768a59008a 0x2a641f88d7b182e 0x150c006886b0652)) (q (w 0x11642f801510b6 0xc0c1bc8b731091 0x236c78a8ac30b66 0x21641b18ee3066e) (w 0x16ec4348f910b4a 0x11443286a500b6 0x21ac00a885b0a86 0x9401b885f001a)))) (q (q (q (w 0x1d5c49d80ce808b 0x1c3426a86a31776 0x171442b893d03b6 0x34435804510c2) (w 0x217c1f883290c6e 0x2bb2037c01510b6 0x6ec4ea407b93a2 0xfc4037836f1d3a)) (q (w 0x171400a885b0652 0x34435804510c2 0x18f43f6406f90be 0x24c312804b10ba) (w 0xd8c1b788571e3a 0x219402d898f10d2 0x11443085c500de 0x34435801510b6))) (q (q (w 0x96012803710be 0x21a4369810f10c1 0x2f201bc0250222 0x16f401e88570206) (w 0x5442d812f006e 0xec4354037804a 0x940888869006e 0x4d418c89f2806f)) (q (w 0x57443086d30006 0x61201dc02510c2 0x193c42481710646 0x28cc428833b10b2) (w 0x4d439083470056 0x16f401b886509e6 0x2cca022c03b004a 0xa6430688571cb6))))) (q (q (q (q (w 0x4d40dc80450e42 0x542de800310ba 0x9401d803710ca 0x13cc44e8134806f) (w 0xdc435800b0077 0xdc435876f004a 0x27bc02b8d26806f 0x2cc3d286070f56)) (q (w 0x11638d83290c22 0xcec351893b1955 0x11443186791baa 0x145427780050e9a) (w 0xc09a80b105b6 0xca401b8867004a 0x76c38d801510b6 0x94001813500f2))) (q (q (w 0x182c7968016808b 0xbd41df862d0666 0x375433b867910c6 0x219c68e86a5068a) (w 0x5442d851509de 0x219416d8003026a 0x5e0128037008a 0x94001833b0269)) (q (w 0x5c435823f008b 0x21643b881ec802f 0x940018135008a 0x5e430801710ae) (w 0x214402480690fe9 0x26e422b845f068e 0xdc30883bf0c5a 0x5442d83290e7a)))) (q (q (q (w 0x21ac0b0889c808b 0x5442d8329007a 0xf600b8045004a 0x16fc79489731241) (w 0xccc01e8857054e 0x18dc0128017068a 0x2174667886a807b 0xf600b803d0016)) (q (w 0x2144327875f1091 0x5c058889d068e 0x116012803710ce 0x72431f86f11e21) (w 0x3ca474c85b50a3e 0xd1419981030b7e 0x219406b804510ae 0x5c01b8867007a))) (q (q (w 0x5e0128041004a 0xc6442c833b0105 0x16c432402590ce 0x4fc4318071006f) (w 0x21ac369801510b6 0x16cc1bc403d801a 0xd8c68181571092 0x5c0c988470b4a)) (q (w 0x2164434800d10d6 0x2174012803d1f22 0x5442d85430116 0x111c19b868c808b) (w 0x2545598d351dc6 0x218c03888650d4a 0x3e4442c827f008a 0x5c01286d3007a)))))) (q (q (q (q (q (w 0x2184045885d0a86 0x34435801510b6 0x117452d8858804b 0x5f4621807708b2) (w 0xfc43308489019a 0x218c6b188651742 0x22c42e8543002e 0x216c264800d10d6)) (q (w 0x37fc432403d802a 0x216c01e8617008b 0x344358017002a 0x36c08a8858807b) (w 0x4fc5d08f9101a6 0x13b45314049802e 0x150c38c840d0bce 0x25d45f5831c8097))) (q (q (w 0x12c43286a51bc2 0xf4433804910c6 0x21ac42e802510ae 0x216c006808b0a86) (w 0x964308017002a 0x9442f889f0081 0xefc06a403d90c2 0x168c43187ab1af6)) (q (w 0x5c2a2803d10ce 0x94277885f0082 0x126430801510b6 0x10401e805b10cd) (w 0x124432802510be 0x217c01d84ee807b 0xf42ad4025804a 0xa22012c861004a)))) (q (q (q (w 0x15646db85ff1c46 0x1f2c3e1878d0fae 0x64c199834500ea 0x5c01285c51286) (w 0x6ec08380e88077 0x6c0fb800f1c96 0x27841d984a30022 0x1a143a285c50076)) (q (w 0x139419d8b8d180e 0x5442d84f30a82 0x1d43ea87f9004a 0x218c1a281930666) (w 0xb6c006886b002e 0x3443580250246 0x344358025025a 0x2aac42c401b90be))) (q (q (w 0x21ac024c6e1007b 0x6c0128869001a 0xb4091401b90be 0x219c00a885b0036) (w 0x217c006886b004a 0x21ac02480248037 0x6c434885f001a 0xec37a84ce8037)) (q (w 0xd140c982a10d6a 0x16f451980150676 0x1043908025002e 0x5c46fb402d8036) (w 0xb422588d30a2e 0x22dc6d580ef0fe6 0x64c19985150e9a 0x9400183450676))))) (q (q (q (q (w 0x6c0208015002e 0x216443382db0f0a 0xb600d80410676 0xb442b8a710f09) (w 0x104433833b10b2 0x6e4064402d8036 0x54433801b005a 0x75c313800e8037)) (q (w 0x79424581490dfe 0x1ce420686a30902 0x216c1f8865d15da 0x343698025002a) (w 0xdc016c0170036 0x5c00d80c710c6 0x4b4006886b004a 0xde006886b004a))) (q (q (w 0x24e42f280f31a71 0x3d1c5c48a59160e 0xee1f8854109ca 0x344358aab0049) (w 0x34c0ba89d28093 0xdc410b84d104ee 0x17145ab81571672 0x2174336867b0092)) (q (w 0x17a400a885b0076 0x6c006886b004a 0x5c0c9803710d2 0x24e404784248077) (w 0x19b406840578a82 0x52402b885d0092 0x1a945bb839f07a6 0x183411189e11322)))) (q (q (q (w 0x218c01d88650716 0x1b4c012801510b6 0x5c00d800d10d6 0x3a01dc03710d2) (w 0x30cc52b808f1aba 0x36841df8939005e 0xd0a017c5411a26 0x18542be89df0196)) (q (w 0x1a940a4802f10ba 0x21ac369802d10ca 0xec00b801b001a 0x217c01b88690e3a) (w 0xbe012801510b6 0xbc64d80210031 0xec01688650d4a 0x6c006886b004a))) (q (q (w 0x3aa00cc85f006e 0x21ac012819306de 0x5c00d885f001a 0x218a010c01910ae) (w 0x5442d802100f6 0x217c006886b004a 0x215c022801910ae 0x217c006886b0032)) (q (w 0x1b647654019802e 0x1f5435180c3127e 0x36445b8dab10c6 0xccc1a28025018e) (w 0xc42e801510b6 0x6402080170036 0x208c5c1810a8043 0x29e41248d9501de)))))))) (q (q (q (w 0xc02080150cf2 0xb600b801b0032 0x273c21484d717f9 0x115c0d8845f0046) (w 0x2a3c4dc862d036a 0x197430883bf19ce 0x84435802d10c6 0x5442d871b19ae)) (q (w 0x217439e80250da6 0x10400b801b0006 0xccc02040218032 0x5342ae40238032) (w 0x1f544b0816509be 0x30ea016c5bf0bea 0x12943ea89610186 0xd1436f86dd04da))) (q (q (w 0x6c011802501ae 0xbe00b80190082 0x30c3a38b6b0be1 0xd1401786a90faa) (w 0x84432802301ae 0x642df80410036 0x30c016402f804a 0xb633f87d50e46)) (q (w 0x70430580b503e9 0x19dc016826d16ee 0x218c1df8023005e 0x844328ec701ae) (w 0x2174012801510b6 0x10400d83450006 0xac0170032 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,712789),(2,16980287575),(3,127008962437172),(5,2089172),(6,2089175),(9,24181209923200708931395602),(10,1499189),(11,434216),(12,704565),(13,917557),(15,12953575607),(18,786485),(19,8781690628810659381288),(20,2555893129225296280363089080451113),(21,12819292285),(24,252565762871169663307878670354),(25,139104395911265),(26,100064014549046),(28,38387564173814434376261636),(30,12885942369),(32,1015895),(33,4686036006804967399511),(37,76775645023141756283838665),(38,100609676443681),(39,8449478081103512387636),(41,4612194978517702336585),(42,7969930299079092658311),(44,8117369121137342062644),(47,8523409190180961263656),(48,74357498236005668642414632),(49,1062976521021718568),(50,79723788034088),(52,110510113611816),(53,85770296369246),(57,309519165554809391649380540457),(61,69823915659915023140790327),(62,38085775512833837402349609),(63,4612122907727779668000),(64,7932969250889076342836),(65,16175079548),(66,38387564200849227488174121),(67,27203708975712865108738092),(68,14942434710188626018333),(69,123709488275657),(70,1761406),(72,9335083949321189236919),(75,123155771826209),(76,824227455648120880),(77,14942434710188626288669),(78,563017030543646797),(79,21104030036372685446239567487525290016),(80,9076816018191838306356),(81,69823915646403678327701544),(85,7932969247590541787283),(87,8449577176790337634356),(91,15033425985),(92,4888650045273899197649841059971124),(93,16980516960),(95,8449622218285445210325),(96,14228111444),(97,1837537373954220110),(98,563012080727564305),(100,1736791),(107,508963389251969103),(108,572025879736803407),(111,626464155484463185663334531145),(112,27203708975713965157335084),(114,117107988783156),(115,138546988720213),(118,117107988668468),(120,391853303446970375),(126,869295340913229876),(134,20771662165439751357913012605045538836),(137,4612100399626724196381),(139,97866467409957),(140,110510717607976),(141,1013427027636887699),(143,218256749289476),(144,1148557008301646037),(145,116556756394081),(147,38388006895679900590964765),(155,9408924955616275120230),(158,671110017394835484),(160,30239120072723),(163,8449622218285310992597),(172,12886179965),(175,27203930345656096844718117),(179,81922609283100),(195,38388006922695450907066412),(204,343044507402265591544284910129212891922472),(207,16913006748),(208,95118829191208),(210,9335097462319832473640),(211,90718635196456),(212,125905154768936),(214,828757449729155124),(217,125905155432500),(219,1026915284114505769),(220,132505446154312),(223,77077913371533558714646569),(233,68727664771117),(234,96218475716648),(236,100616522227752),(237,127005875298344),(238,127004801294376),(239,14905433118056756158493),(243,819750800901324841),(258,6789194543930004275240),(259,8560118009300832780328),(260,8560081975006121230376),(261,8560118003803140194344),(263,8560118009300698333224),(266,702640714291093596),(275,279807697290302658488111005712),(284,563012082338471968),(287,17114603584),(296,77078282337941882249027756),(309,963886877013344311),(311,69823915646403678931681320),(323,314470018574778765169786257412),(328,69823436044559764602110084),(329,106114751766568),(330,100616924201000),(332,572025879065714767),(334,132504104607784),(337,8855234388183684874281),(341,101167016476724),(346,12282388532),(347,12550823988),(348,12013690932),(351,1085494519158989007),(360,828760198978109492),(362,9076653869361651695668),(363,97867541938228),(364,101166076821556),(367,132506789388328),(374,128108608659496),(377,572025877320769606),(378,128108474212392),(379,8449437548705657290792),(386,101717106917416),(388,106115287646248),(389,105565532897321),(390,9076829514694921470004),(393,3959873558),(395,463909248687333417),(398,495452588557656105),(399,31133049948873632766033936),(401,68725987041312),(403,62129789476909),(404,128108608430120),(423,4575053767648745979932),(428,1753212),(446,69825297276990),(448,140200551833772),(458,125906362728488),(459,508966136420245521),(469,454917443333464069),(470,8449577165794013380660),(477,70125113998062017532010536),(478,8449568153646620778548),(481,124806918996020),(482,8449581680390233628820),(483,70125999554384591188443332),(484,8560320691626237272116),(496,8560320698773867495464),(503,8117288054693976645684),(506,8781695141206379520040),(509,828752501322965044),(524,69827377619015),(541,8302003219252859297927),(551,35737752207393),(555,76171182117838041390915780),(561,8523224525002509361192),(569,16980385856),(572,53332152868902),(578,631424986976031819071848169606),(583,702630267856805917),(584,8892362092100639424552),(588,16175079488),(590,240187571441019951737509085201),(595,563003284902903825),(600,72845197092194933309243432),(603,67103352950395507508174889),(604,549493036313665555),(608,9076883578784056729640),(627,572019281995890735),(640,33854018585813373099032620),(642,38388006963242141405863958),(662,1013427027636887685),(666,999917878962077846),(668,65289927034751441219412030),(675,15100510272),(678,563005484463366180),(689,77077913371533560258347208),(690,3505273228957730586668),(691,959367886706810932),(696,4990022472861050915551807011364884),(710,21104030014089462360109902238228889646),(711,1139527816062410804),(713,224308895670348),(718,314474249077219096182260989974),(727,4686036006804967391316),(730,53332421566486),(739,101167352021044),(755,628946084029577262529404018834),(771,1040457422299242536),(775,27203967239142594794635270),(782,572024230469156911),(783,70126146885084519554785332),(796,8449581681490282053765),(803,463909248888594464),(809,68725181653069),(811,124806919127092),(818,4612235519709502054470),(835,68010047306144916779876404),(841,968374534258720808),(842,571992889958408224),(845,10470006849),(869,7583957037),(880,16980123760),(925,37782363340203725328597036),(945,4685981958109330333737),(963,216055242866692),(964,218254266122244),(966,213858904293420),(967,222652312633348),(968,224851335888900),(971,1139531660259008580),(972,70126147164364328548991125),(977,12483657775),(979,3252501),(980,81368155865140),(981,1031448024424554697),(992,1148550411634647206),(999,217707194990636),(1001,222105241501740),(1002,224854020571180),(1007,216060075294796),(1012,62129655373872),(1021,37480869791098411579678748),(1023,3252551),(1026,222657145061452),(1027,218259904036963),(1028,217709342736460),(1045,9335025395928627650612),(1054,17046446145),(1057,47833118335026),(1062,9335020892328060756020),(1063,574472188349523076264823423111),(1115,572025878663061551),(1137,106115287662644),(1148,463922444504809545),(1151,69827377741886),(1152,69827377741879),(1157,463922444504735766),(1158,69827377766455),(1159,1148550411634647238),(1161,572024230469492798),(1164,67624126308374),(1165,69825297047574),(1187,35737819283485),(1188,968384434159108228),(1189,101709120962600),(1190,27203930345656096844718084),(1191,69827377872958),(1193,572024229194113079),(1195,135802035273780),(1199,137997232881726),(1200,3320765255823988736044),(1202,101165607051316),(1203,117110337593396),(1205,1013428127953821748),(1207,8560320698774203703348),(1212,9076843046387410083975),(1230,7969952819276588228756),(1233,571992890495352870),(1237,33854018585810625662386222),(1239,69823350833184),(1240,1753173),(1242,2292135137996457148764911801876486),(1244,76171182117838041390874820),(1250,9335097462319832735908),(1253,4612194980716322824212),(1260,69827377856604),(1272,68727664648261),(1276,106115154346036),(1277,1010196855121254340687550840876),(1292,69825297104947),(1299,8560320698775009263749),(1301,563017031214735452),(1303,9224480046622218576019),(1305,563017030140936269),(1306,9076811516241478590614),(1307,8449599694788474601619),(1308,990910679572709445),(1312,2072790),(1315,495452589698629654),(1321,8523409190731657134287),(1324,972895730301067411),(1331,572025879736918045),(1333,3800452665382795665449),(1336,69827377684535),(1338,572019281593335881),(1342,8523265057949247488175),(1343,563012081197359145),(1346,69827377684542),(1347,9408708773487305965734),(1350,55615199897253658359308340),(1352,463918595878494230),(1355,564567156693471051242527760436),(1356,1040455223679312073),(1357,508960090381541455),(1364,76473819184913245789143092),(1365,8523620417),(1367,22542538678277),(1368,138001058529332),(1372,56631627399206),(1374,69827377684545),(1377,572019281995743270),(1380,224858517020718),(1381,14295203927),(1390,508942496181780497),(1395,101167016222772),(1396,1085494519158644788),(1399,563009333827960868),(1400,3136320334185749331972),(1401,508960089106317320),(1403,6788856733270719103028),(1404,69827176570927),(1406,1139534415213011077),(1412,69825498669118),(1415,86321663098932),(1417,1130522268155822230),(1437,572019281593229374),(1440,69826371133495),(1442,117107988676660),(1444,463922444504588329),(1454,563012082607079492),(1455,2361444478803599786012),(1468,69827176046639),(1473,486444287844851717),(1475,33853243727977340482420752),(1482,118209782145156),(1486,38085258954455229361668140),(1491,59380540940324),(1495,279804977871408416812916228142),(1497,59380540940356),(1498,4564077012883461696696524970369079),(1500,55531578957860),(1503,69825297129531),(1505,454917444139106381),(1514,15100526704),(1516,1040449725718405270),(1520,968391031362986036),(1521,1031444175731146949),(1531,27204004132632391682940934),(1533,828762945743126556),(1536,8449622212786611527828),(1539,7969961829224622252167),(1541,139103053717710),(1542,106115288719412),(1544,1148550411634647175),(1550,609133602681357536392912232594),(1554,563012082606932016),(1556,65289669010055925983150215),(1566,574473094970082794893887996036),(1570,972894630654926900),(1578,828752500584661044),(1583,563005485335814217),(1584,53331616145440),(1595,123709890928846),(1600,855785096552194183),(1605,572013783632502857),(1609,69827377766429),(1610,508960090515644448),(1614,16980516928),(1618,69825498578973),(1620,572019281593180189),(1623,508960090515800137),(1625,53332153073729),(1628,9076770979996407218326),(1633,8302003219252859297939),(1635,135802035404852),(1638,563003285842878496),(1639,69827377766485),(1642,887310291594952756),(1647,68725987008541),(1654,8302025743298712903840),(1655,8781695141208057897161),(1656,69823350833169),(1661,1139548160517644445),(1664,267425577478554614064260530222),(1665,35738288988177),(1666,572025878461554743),(1667,9076798002144061571207),(1670,53330676473904),(1671,9335137996365948010660),(1672,4686035998007800373303),(1673,1139528917520589001),(1675,37782252628212986168066092),(1676,62126769496081),(1678,572025879736934462),(1681,959372835784204340),(1684,572025879736991845),(1686,571992890495352854),(1692,67405584369311056089612424),(1694,990910679572701236),(1695,572017630178107414),(1698,463918595274448951),(1700,4612194985665198825513),(1703,454917440850173957),(1706,30829748465705265861550086),(1708,70126147164364874680680500),(1711,423386197419933718),(1714,8523251547150365376678),(1719,38386715538020300621275180),(1722,51682885427219),(1725,123709689569481),(1726,423386197889835030),(1737,117108995416116),(1740,53332622876701),(1742,69825498619933),(1744,1031442526463664276),(1747,463926293466570784),(1758,1139534415213011092),(1760,8301940153461960220805),(1761,4685981960860659916841),(1763,69826370822199),(1766,563012081533165641),(1767,9224480048822248685746),(1769,508966138030661649),(1770,572025879736991852),(1774,508962288800735305),(1775,986407079945412756),(1776,4685981958111276490793),(1777,4685981958108659130390),(1778,572019281996030007),(1779,563017029335531597),(1780,508963389520404559),(1782,68726725288027),(1784,563003284634443793),(1786,3984951635166512840726),(1788,8523538487),(1796,1139534415213011140),(1797,307043285955912527111399260236),(1800,572025879736918108),(1804,100064081977431),(1808,53332622811168),(1818,574473397201542205999301558324),(1831,117108525670452),(1833,29017651170518961356374044),(1835,572024230469533775),(1841,563003284903239712),(1854,30830929165428868883472390),(1862,28715419661567709145317420),(1865,122604070346807),(1867,69823350833181),(1870,572008833883758630),(1874,70126220870269782511984775),(1876,9076811514592278274198),(1881,4612091385279905538094),(1886,68726725238869),(1896,8302034750498370273430),(1902,454917444138770437),(1903,69827377872951),(1909,563017030879060045),(1911,572024230267854903),(1912,14646962515047495122948),(1916,563012082741321796),(1921,62129789599789),(1926,563017031214809165),(1930,572019281995808830),(1931,807167736395659413863899660294),(1932,98531217821736868141146180),(1938,968375087236694163),(1939,53332152950839),(1949,35738289020960),(1950,9408695262138332397718),(1990,1819484489450373164),(1992,15101075580),(1993,17114603632),(2000,62129655373895),(2005,13429788191944442880044),(2007,1783494178157273166),(2020,1148524020133707828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc00a807310ad 0x9400d80190082 0x5dc0444015802e 0x6600a80a0802f) (w 0x13042488be3043e 0x1c643088ae9057e 0xfec007401b802a 0x259c4bc800e8043)) (q (w 0x181c1f0845b0332 0x1c6430882ed00c6 0x8e00a83090352 0xbd41f980690855) (w 0x541df80af0a82 0x26c0ef8390804b 0x214464e835d012e 0x2184432870519f6))) (q (q (w 0x1a3c16f801b1a1e 0x3443581a90ee6 0x1442f802510b6 0x3dc29c401b802a) (w 0xb6352835d1a7e 0x1442f800d0efd 0x341c38c8864805f 0x14fc5a280bf005a)) (q (w 0x21640178dbd0b3e 0x217c006886b09ca 0xbe00a8867000a 0x3c0c3e98017044d) (w 0x12a435284e71b8e 0x21941768060802f 0x331c5a28851002e 0x218416c858f0cae)))) (q (q (q (w 0xbc1c38f910612 0x21ac0d4801b10ce 0x217c012885b001a 0x5e00a8869000a) (w 0xc143498b4505ed 0x1442f801710ae 0xe5200bc01510d2 0x3794432401b802a)) (q (w 0x218407285e7004b 0x22c6d0854110ce 0x1854435885b0372 0x301a01bc015001a) (w 0x216c42b80af0a82 0xeb201dc01509ca 0xdc01d404581da 0x2bcc02e8038806f))) (q (q (w 0x3294428403b873e 0x219c254803b109a 0x54006886b0066 0x216402287a88077) (w 0x21940198867010a 0x21a401d8857000e 0x344358017006e 0xbc42b4017802a)) (q (w 0x21847c880910ee6 0x1442f8869002e 0x3b431c401790d2 0x27e40d983ac805f) (w 0x25ac34d4033802a 0x5442f801710c2 0x5a01bc8591556 0x16bc432403b9926))))) (q (q (q (q (w 0x21843bc88670046 0xc242b388510076 0x1cf4279885f006e 0x37e400a81a9002e) (w 0xde00a81268047 0x1eac2a28d7b1c69 0xee00a83bf05ea 0x664663897918a9)) (q (w 0xbb403183e108b6 0x243400b40458c22 0x5c48688608093 0xafc683868680af) (w 0x16cc25b88650e32 0x5c02b853f1202 0x15e00a885f09ca 0x16dc07b8ed110c1))) (q (q (w 0x106437b8d6f05ce 0x190c2d9868107a6 0x37846ea831d1e1a 0x1c840e28d1d0d4a) (w 0x34f460e8a3480b7 0x14fc5298c77017e 0x219438c804910c2 0x139402b886700b6)) (q (w 0x5416d801710be 0x8e00b802314e2 0x83c0238b450041 0xb7c14e83c9040e) (w 0x112010c0150352 0x840d480170e7a 0x2b240614045802a 0x8ec37686770e8e)))) (q (q (q (w 0x12140f3871f04a2 0x1c4c35d846508fa 0x243c3e08c11037e 0x5432d8ae90ac6) (w 0x1262df8a6a808f 0x6f42bf83d5010d 0x357c65785231afa 0x29fc02981030b7e)) (q (w 0xcfc01440538952 0x540d98a268053 0x21442c1821480af 0x21644a585670776) (w 0x6e417a88671e4e 0x6a400b861510b6 0x3c9c430405b802a 0x21ac006885f00c3))) (q (q (w 0x37c418f40698046 0x219c43288510952 0x252c01080450ace 0x218402d806910b2) (w 0x21ac006885f002e 0x8600a81a90046 0x217a01dc03b10b5 0x116435800d1a8a)) (q (w 0x21240ee80650411 0x364c1cb82311ab2 0xf8433b845b0d42 0x219430882ed00c6) (w 0x1cf43b68867008a 0x5c435803b0352 0x21ac010823f002a 0x71423c40218046)))))) (q (q (q (q (q (w 0xee435800d10be 0x148c0e18fa11cf9 0x40c2df84790b6a 0x2d1451b800e808b) (w 0x117c6e988491d4a 0x115c31689b90cee 0x2194308865d00ae 0x6e41df88670076)) (q (w 0x8439e861510b6 0x5400b802310c2 0x1dbc02388588077 0x217c16d804910ca) (w 0x11e203886b001a 0xec023805310cd 0x3442f801710c2 0xee010802310d6))) (q (q (w 0x21ac006802910bd 0x3403e885e8053 0x6f47c6404790d6 0x44a024c2e905ca) (w 0x8fa029c4df0aee 0xec3b68867008e 0x8c00b886b0042 0x34247885e8043)) (q (w 0xc242b3402390a2 0x54017403b802a 0x28d47548146805f 0x162c4ec40478a7e) (w 0x6c42b40578cfe 0xf601e886080b7 0x217c00688e310d6 0x2e5416a4063802a)))) (q (q (q (w 0x1c7403183bd0056 0x217c00b8857056a 0x2e540234063802a 0x14fc01788570e3a) (w 0xbe010885f00c6 0x215a023c17300fd 0x393c60040638042 0x30a40274065802a)) (q (w 0xef400780551902 0x7d202ac19f11c6 0x6ec13f8e4f022e 0xc3479e8859033e) (w 0xac15a805b0e7a 0x1a600a8717002e 0xe4411c832f01c1 0x2164227827f067e))) (q (q (w 0x5400b805b1a46 0x1c6247885080df 0x1a407b85b500de 0x219c02180d710d6) (w 0x1c30a81b910ca 0x3aca021c015002e 0x11947318647199a 0x377c42c843f089e)) (q (w 0x5c6918e4f078a 0x10c003886507b6 0x101c2a48071002a 0x18c28a88610086) (w 0x10e00b802f0042 0x15146228d7b00a9 0xac1df87ab00ca 0xad400b873d10b6))))) (q (q (q (q (w 0xbcc68b4055802a 0xf6c32382991916 0x23e4197856480cb 0x1bbc37a88670cca) (w 0x3cf40dd86450eda 0xcfc323806510d6 0xf6c01582b5009a 0x174447c4069802a)) (q (w 0x21ac0dd86450dea 0x1a442c8fc9009e 0x54003886507b6 0x26d40328bd4809f) (w 0x1444026839f067e 0x348c72785a110b2 0x21aa032c01507b6 0x5644718a870ba2))) (q (q (w 0x19140dd81c700ca 0x135c37a84df09c2 0x242c5488a4708ea 0x21941ed804f01ee) (w 0x1c15a804300aa 0x8402d801700c6 0x163200bc015005e 0x2a140298af906d2)) (q (w 0x2762010c0570e42 0x2c41e402f8c3e 0xbe00a802e8087 0x21a2021c0170085) (w 0x2c435804f8246 0x15664e8053802e 0x82a02bc90d10d1 0x464007821f03aa)))) (q (q (q (w 0xae415b81a512de 0xbd402b82ab0cae 0x9202dc0150352 0x215c4a5805b04de) (w 0x154433800b10d6 0x5400b804310b2 0x17042f58e0a804b 0x219202dc6a51bc2)) (q (w 0x15e402d806380f6 0x5c42e86150ada 0x1e1a032c73d10ce 0x13f43fe8aaf0282) (w 0x170401f86f507ca 0x37846f1831d0c86 0x19403186a5038a 0x219c435840700a6))) (q (q (w 0x2c42b885f00aa 0x13a01fc01710ba 0xea401c404f802e 0x12a43ef87fd1e32) (w 0x37a01cc5790ada 0x16c01c85c10d56 0x18542b5856d0af2 0x5c42e800b10d6)) (q (w 0x216c0278a750e7a 0x1544338025007e 0x215c00b800b10d6 0x5c06440258086) (w 0x3a012c0250073 0x217201fc06700da 0x9405d4043802e 0x14e00a82d0809f))))))) (q (q (q (q (q (q (w 0x303202ac0150359 0x5416b405b802a 0x19600a82d880c7 0x3b2033c0151c9d) (w 0x5406e4069802a 0x1be00a82b480db 0x171a038c0151295 0x544154073802a)) (q (w 0x1de00a8af680eb 0x27e203cc0151561 0x5454b407b802a 0x1fe00a834e80fb) (w 0x2f82042c01515cd 0x546634087802a 0x23e00a8aa88113 0x1ea2048c01511c5))) (q (q (w 0x540b34093802a 0x25e00a8956812b 0x259204dc01516bd 0x545fd40a1802a) (w 0x29e00a896a814b 0x2d12054c01512cd 0x5400340af802a 0x2c600a80b8800f)) (q (w 0x3352059c01501f9 0x5409e40b5802a 0x2ee00a8ae88173 0x163a05ec0151a45) (w 0x5458740bf802a 0x31e00a8a8c8187 0x202065c01507dd 0x541f04081802a)))) (q (q (q (w 0x33e00a81a8819b 0x4a068c0150611 0x541434013802a 0x35600a83c281a7) (w 0x13206bc015034d 0x54182404d802a 0x37600a81a081b7 0x1a4a06fc0150529)) (q (w 0x5405140e1802a 0x38e00a844e8147 0x219a00ac01500b1 0xba027c869009e) (w 0x1ac4357833f0e76 0x5c005886b129e 0x2c43580cf06ba 0x10c027801705be))) (q (q (w 0xbe01288610932 0x2c4358e93096d 0x2abc27f4059802e 0x172c2c9860f0f22) (w 0xf7c37c82af1bce 0xc5c47f82e30832 0x216c1b78721038a 0x2c43580590a86)) (q (w 0x2184021804f002e 0x10c4d8802f004a 0x13e56489fa805f 0x1e8a017c02f10cd) (w 0x9443040198032 0xcbc19f8500804b 0x258202cc8ff129e 0xcbc21f85850032))))) (q (q (q (q (w 0x1a4423a89d91d7a 0x2c419f8d050cee 0x5c1ae894f0d46 0x1c6415f80bb0c22) (w 0xc435885f0932 0x10c04188650eda 0x664338025005e 0xbe393854f0ea9)) (q (w 0x215a058cdc1001d 0x137400940198032 0x379c4f88653021a 0xcfc357804f0b0a) (w 0xc4a009c721129e 0x2192027cbbf02aa 0x6442c8543005a 0x13ea05dc0250eee))) (q (q (w 0xe8441786dd1f56 0x7244b0878d0942 0x2b0c378872707ae 0xd7419389131e2a) (w 0x216c42c86a51b8e 0x2ec01287770c2a 0x2194021801910d2 0x268c15280628177)) (q (w 0x34c35186510376 0xe7c1e688590022 0xbb40668799138a 0x2ec30887190096) (w 0x1d3400c86d3002e 0x944348777019e 0x1a9476f80118086 0x1cea069c01910ca)))) (q (q (q (w 0x276472b82210d5a 0x19dc22d86a11baa 0x28c317885d00e2 0x184402582ed019a) (w 0x4439e872101a6 0x1d3400c86d3002e 0x216a008c025019e 0x943a6804b8096)) (q (w 0x1fea038c0190da6 0x103c57884fb005e 0x1aac03f86cb0942 0x5543ab402f8d5a) (w 0x2172051c35d1a7e 0x7ec0e1805d005e 0x1ab403f822903ea 0xe44027816b0146))) (q (q (w 0x6413f835d002e 0xbe05d80710022 0x246417484b91de1 0x92027c807023e) (w 0x2192017c02f0a8e 0xbc00c836f1a3a 0x943a6804b00e3 0x3c5a012c0190da6)) (q (w 0x13c000805d0752 0x174c2e588090ffe 0x10c6e6836f1202 0x18540388637004a) (w 0x6401780110a2a 0x26c400b826a8003 0x2c43540018002 0x400cc0170023)))))) (q (q (q (q (q (w 0x6e00d800190ae 0x219a012c0b70031 0x96012802f8106 0x9fc000804d135d) (w 0x6600c80250036 0x2124661843b0161 0x340c133844110b6 0xd8c4d781870026)) (q (w 0xcfc1a0885110ca 0x1c34a832f0c2a 0x2dc000804d0086 0x9fc4d740078036) (w 0x402680070027 0x6400b80110036 0x5c55e80c0800f 0x64001800710be))) (q (q (w 0x2162003c00710be 0x217c00080070066 0x35c02940018072 0x164c4a9400780d2) (w 0x2fc02b8856802f 0x1a7a00cc0d1017a 0x6e000874b0eea 0x6c2848d391815)) (q (w 0x2c4c04b808901ba 0x252408c8cb90a6a 0x9604380d10152 0x812019c0d10961) (w 0xe6068829301ba 0x17142b5895f0035 0x9402885f50072 0x15046898119001e)))) (q (q (q (w 0x171406880a9010e 0x21440b6885706de 0x3254370401b8032 0x17140b6801b10b6) (w 0x19200dc01910a2 0x2bc012c00f01ae 0x38400d40398152 0x324c06888690072)) (q (w 0x6642e801910a2 0x3a00dc0c30049 0x34406e80d70156 0x6401e402581c2) (w 0x150403e401990c2 0x2fc03a85ab0736 0x214402b800109ca 0x32a463089aa8073))) (q (q (w 0x21945ec885b1c42 0x3a7407b81c5037a 0xdbc5a0891b1612 0xf401c85c502da) (w 0x42405780928073 0x1bc38e801f05f6 0x217401c88570122 0x218400c803d070e)) (q (w 0x1a9401388648033 0x9e351803310ce 0xce3578bf71571 0xca4677809501a9) (w 0x3fc019886503ba 0x2f0c01381bb05d6 0x28641be86a30dde 0x3445a08b090eaa))))) (q (q (q (q (w 0x101c1b785c510c6 0x34405081190002 0x9e2e28d9910a2 0x1d5403b856b0f2d) (w 0x216c66783a710d2 0x3442e2836f004e 0xf400c800110c6 0x215c012807a804f)) (q (w 0x9e430803d004e 0x20243ba8b3b10cd 0x1bbc76e8bc3023e 0x246c584837d0eaa) (w 0x443185c506de 0x3674052403381ce 0x1c7400f82fb0212 0xcc048885700de))) (q (q (w 0xf400c802710c2 0x9e565801990be 0xc0138aab1151 0x344442b40338032) (w 0x22dc19f809e8073 0xf62de87211466 0x6401e804d0071 0x218a019c03310b2)) (q (w 0x2f470c40398002 0x641c3803710a2 0x6406480270066 0x2ee40e9401990c2) (w 0x9e3e78809031e 0xce00c80a70d35 0x2582017c02f0031 0x11d42e58059013a)))) (q (q (q (w 0x26bc4a788ff16f2 0x1c8419f832f06c6 0xf602680378072 0xb9404e82ad030d) (w 0xcfc01b81550a0a 0xe4682835d0e42 0xf442b4037805e 0x62017c02f006e)) (q (w 0x29c42840378ef2 0x27642c2858b10ba 0x219a01ec0190d0a 0xbe0178859006e) (w 0x3c9404781db1b9d 0x21400784ed020e 0x1c7406d80e101be 0x3baa01bc00100de))) (q (q (w 0x2af402040438d0a 0x6546a781f68097 0x13e3e9878f1aaa 0x540318233036d) (w 0x1c3c00080670296 0x22c42f401580fa 0x17c43240518032 0x3464029c02d1092)) (q (w 0x6442f88570a86 0x15e1c3830b005e 0x30f4016832910c9 0x215c00483f30a86) (w 0x6400d811910be 0x2600080a1005e 0x1e5a00dc763005d 0x16cc2138953073e)))))))) (q (q (q (q (q (q (w 0x21240b48609007e 0x2a6467889af1af6 0x217c431854307e2 0x9fc42b801b10ca) (w 0x169402b80a10012 0x21a4028802f0032 0x14a004c8510002 0x217c42b854315ba)) (q (w 0x215a00dc02f0032 0xbc00d827f128e 0x26004816b06c6 0x15c200dc54310bd) (w 0x1b6407b80f90062 0xd8c4d78f3b0b3a 0x1c6401786ab074e 0xab45d7402d90ca))) (q (q (w 0xb40aa8d2d0dee 0x244c35585b30b96 0x1e5c30e8eef12a6 0x29c2d2885d074e) (w 0x218c42b885110b6 0x21a4017801910be 0xb6000800906c6 0xf3c3cb8441002d)) (q (w 0x167c57e8e09073e 0x13fa00bc0010032 0xdf2018c4fb0272 0xe9c0188ddd0b26) (w 0x9c43ea801710ba 0x216c74b833d065a 0xd8c0178a4110c6 0x2401688570002)))) (q (q (q (w 0xcfc746400990d2 0x23fc35686ab065e 0x19e44ec8dd5007a 0x215c1ae885f10c6) (w 0x26000802f0012 0xbc42f8013006d 0x3aca004c009009a 0x21742b986ad0d56)) (q (w 0xf401989d91baa 0x21a442f88630cf2 0x26000802f0012 0x2443484730031) (w 0x296404282908027 0x1bc00c854307e2 0x1a946948038802f 0x2162016c013005e))) (q (q (w 0x25405a40318012 0x2a641f883c707ea 0x31c42d40338652 0x2144053885d0066) (w 0x21946ea8a670d46 0xbc33c80d10032 0x4c01680310072 0x2a645da843e805b)) (q (w 0x21640c1886519da 0x214400980190036 0x2b4024401b8012 0x2e0c0c7806d1ade) (w 0x6c42d89cb0a9a 0x3af47d788050f4e 0x2144053885d0086 0x370c00c885714ce))))) (q (q (q (q (w 0x15ac39086791cae 0x4c01680391c22 0x5c439401b805e 0x2e406180c710fa) (w 0x36c42c802500ca 0xe7200bc02f01c2 0x29f406580550546 0x214443280810306)) (q (w 0xbc3698019003e 0x5c42c805b00de 0x37542b586a514ce 0x2401c867913b2) (w 0x217c00d802f0026 0x22009c0410013 0x386400440178096 0x364010401b8026))) (q (q (w 0x22bc46480bd10f6 0x64001802f0bd2 0x6c00b80130012 0x2f442840198002) (w 0x2174533801f90b2 0x6400d80170006 0x260098009005e 0x217a009c01f10b9)) (q (w 0x1400bc009011a 0x21aa00dc8690033 0x6c008401f8012 0x110c4a640118012) (w 0x1db45ae88668043 0x1684289886b073e 0x183479388610a8a 0xc06080670022)))) (q (q (q (w 0x216c00480170072 0x4434d80171a8a 0x1e4517402590ae 0x764016c0af001e) (w 0xac435871705f2 0x2403780db000e 0xbc00180c0805f 0x18dc3098011002e)) (q (w 0xe0048001004a 0x1ca012c7170059 0x76417c838101ba 0x36c0378007004a) (w 0x213c00740078e2e 0x377c4ce852d0232 0x214419480670236 0x3c9c430854510ca))) (q (q (w 0x21a41a0800b0006 0x5c42b800b000a 0x28ac7c9400f803e 0x173c2e48c5f1ca6) (w 0x210c6be89190dee 0x21a4279810306b6 0x40058863000a 0x5c42d8f2710c2)) (q (w 0xd0442b800f003e 0x2c00b800510d2 0xbc005400f803e 0x4004861311e2) (w 0x36c037801108c6 0x2e9a001c00f0006 0x19e477c8de902be 0xe0018858801f)))))) (q (q (q (q (q (w 0x46433801f0ede 0x40c0c585bf1be9 0x215c33c80230076 0x4002886910c6) (w 0x30400f8003002e 0x1dc443080090022 0xe02001c01f0006 0x1bc0ed8d6501be)) (q (w 0x184c003401181b6 0x7c06080030022 0x2a001c0090002 0xe00f800309e6) (w 0x4da003c0090181 0x148c5a481bb07a6 0x5c08185bf08f2 0x7c433885b0006))) (q (q (w 0xc8c24e401190c2 0xcbc0bd84a71966 0xc8c7108b868047 0x4442b40259966) (w 0x16fc01180248023 0x9a41af824e8047 0x1bd4180804f0376 0x147407b810101f6)) (q (w 0x11b423584670a46 0xcbc65980231b4e 0xc03782db0b7e 0xac42c80e3067e) (w 0x5c43180410166 0x4438b82db10c2 0x7a008c001003e 0x21a2008c0111f26)))) (q (q (q (w 0x400a4023808e 0x1d9c01140158006 0x7c008800310c2 0x9c1d587888047) (w 0xd941ea86f10dea 0x35f4291851f1aea 0x40c2df81bd0b6a 0x21a400180f108f2)) (q (w 0x218442f8025800a 0x44318857001a 0x4a008c01f0022 0x21a42df806b024a) (w 0x34430885f000a 0x3040118011003e 0x7a008c8670012 0x4643380110eda))) (q (q (w 0xc13f8d0d0069 0x215c43080610012 0x7401040238022 0x3be45d38c251bda) (w 0x218c00b8de90cf2 0x4413f801910d2 0x2e7200bc0030002 0x1b7c00ec7e9049a)) (q (w 0xcfc1c88679065e 0x218400b801b0072 0x8c026801104fe 0x2406080030012) (w 0x21a40148856802f 0x168451c8bb28043 0x218c0cf867900ce 0x216c2a2876910d2))))) (q (q (q (q (w 0x5c1c38011003e 0x6401040178002 0x3522010c0090006 0x2644318679003a) (w 0x21a4010833f065e 0x5c008827f0032 0x1c00080030012 0x9fc6128038800f)) (q (w 0xc00380110952 0x24060801b10c2 0x562d08014802f 0x66434812106b1) (w 0x212442881810029 0xc20380c50682 0x1c008801f0032 0x1e00480c1002e))) (q (q (w 0x21846f6800f0089 0x217c00288690cf2 0x44060801f001a 0x4001885710c6) (w 0x1c9404d400f8012 0x3094515827704da 0x21a400784a50afe 0x4443080c1000a)) (q (w 0x7c006885f10c6 0x240008003000e 0x217c002886919be 0x2184060801f001a) (w 0x1c009400f8012 0x62c03d88588027 0x3c009858315de 0x30400288690cf2)))) (q (q (w 0x217c431801110c2 0x4003801f001a 0x94060400f8012 0x3442f886110c6) (w 0x4004800f003e 0x2a6c3778d00802b 0x4c2c183351456 0x3094136801510ae)) (q (w 0x21846f6800f0952 0x217c00288690cf2 0x44060801f001a 0x4004800310c6) (w 0x13cc003801f047e 0x4005801e8003 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h12 h15 h28 h30 h44 h52 h58 h59 h60 h64 h76 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1023,(R Z1814 u97 97),(R u128 Z2473 128)⟩,⟨⟨(R Z298 u69 69),Z3960,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1201,(R u101 Z1987 101),Z2768⟩,⟨(R u15 Z530 15),Z1393,(R (R Z2142 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨Z818,Z1597,Z2344,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,Z1858,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z401,Z4061,Z401,Z401⟩,Z1230,Z2023,(R Z2803 u117 117)⟩,⟨(R (R Z668 u69 69) u79 79),(R u85 Z1487 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z920,Z1723,Z2368,Z3388⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1132 21),Z1905,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1282 u81 81),Z2048,Z2840⟩,⟨(R Z718 u94 94),(R u30 Z1516 30),Z2251,(R u30 Z3167 30)⟩,⟨Z943,Z1753,Z2390,Z3498⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3931 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1170 85),(R u101 Z1941 101),Z2679⟩,⟨⟨Z491,Z4139,Z491,Z491⟩,Z1358,(R u57 Z2080 57),(R (R Z2882 u52 52) u184 184)⟩,⟨(R u15 Z744 15),Z1562,(R u101 Z2311 101),Z3252⟩,⟨Z980,Z1782,Z2425,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,Z1819,Z2483⟩,⟨⟨(R Z323 u5 5),Z4023,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1206,(R u101 Z1997 101),(R Z2776 u53 53)⟩,⟨Z558,Z1431,Z2161,(R u121 Z2941 121)⟩,⟨(R (R Z825 u76 76) u79 79),(R u30 Z1608 30),Z2348,Z3321⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 (R u21 Z1081 21) 30),Z1867,Z2583⟩,⟨⟨Z405,Z4068,Z405,Z405⟩,(R u57 Z1242 57),Z2028,Z2813⟩,⟨(R u30 Z677 30),(R Z1496 u94 94),Z2203,(R u57 Z3118 57)⟩,⟨Z924,Z1727,Z2373,Z3417⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3895 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R u37 Z1910 37),Z2627⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1296,Z2054,Z2851⟩,⟨(R Z722 u94 94),(R u30 Z1520 30),(R (R Z2274 u76 76) u124 124),(R u128 Z3187 128)⟩,⟨Z954,Z1757,(R u15 Z2395 15),Z3506⟩⟩,⟨⟨⟨Z177,(R (R Z3938 u12 12) u76 76),Z177,Z177⟩,Z1187,(R u37 Z1960 37),Z2686⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2100 121),(R u128 Z2899 128)⟩,⟨Z777,(R u15 Z1569 15),Z2325,(R u128 Z3293 128)⟩,⟨(R Z985 u81 81),(R Z1791 u33 33),Z2435,Z3602⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,(R u21 Z1044 21),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2516 121)⟩,⟨⟨Z359,Z4034,Z359,Z359⟩,Z1218,Z2009,Z2791⟩,⟨(R u15 Z619 15),(R u30 (R u21 Z1449 21) 30),(R Z2168 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨Z897,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2354,Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R u37 Z1873 37),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z414 1),Z4072,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1254 57),Z2033,Z2824⟩,⟨(R u30 Z685 30),(R u30 Z1506 30),Z2215,(R u121 Z3137 121)⟩,⟨Z928,Z1732,Z2379,Z3471⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3918 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R Z1931 u166 166),Z2642⟩,⟨⟨Z466,Z4123,Z466,Z466⟩,(R (R Z1336 u94 94) u122 122),Z2061,(R Z2856 u117 117)⟩,⟨(R u15 Z729 15),Z1553,(R u37 Z2281 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z962 u17 17),(R Z1763 u97 97),(R u15 Z2401 15),Z3522⟩⟩,⟨⟨⟨Z186,Z3946,Z186,Z186⟩,Z1191,(R u37 Z1970 37),(R Z2695 u124 124)⟩,⟨⟨(R Z507 u76 76),Z4153,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1374,(R Z2112 u97 97),(R u57 Z2924 57)⟩,⟨(R u15 Z786 15),(R u15 Z1573 15),Z2333,(R u128 Z3300 128)⟩,⟨Z995,Z1799,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),Z1845,Z2548⟩,⟨⟨(R Z376 u136 136),Z4053,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1224,Z2018,Z2797⟩,⟨Z651,(R u21 Z1458 21),Z2185,(R u121 Z3039 121)⟩,⟨Z903,(R u128 Z1650 128),Z2362,Z3353⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1128 u94 94),(R u101 Z1889 101),Z2606⟩,⟨⟨(R Z429 u137 137),Z4103,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1271 121),Z2043,(R Z2832 u53 53)⟩,⟨(R u30 Z690 30),(R u30 Z1512 30),Z2220,(R u121 Z3150 121)⟩,⟨(R Z934 u81 81),Z1749,(R u15 Z2386 15),Z3491⟩⟩,⟨⟨⟨Z141,(R (R Z3925 u12 12) u76 76),Z141,Z141⟩,(R u85 Z1166 85),(R u101 Z1936 101),Z2646⟩,⟨⟨Z478,Z4132,Z478,Z478⟩,(R (R Z1340 u94 94) u122 122),(R u57 Z2067 57),Z2869⟩,⟨(R u15 Z734 15),Z1558,(R u37 Z2290 37),(R u128 Z3241 128)⟩,⟨Z970,Z1772,Z2413,Z3546⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,Z1196,(R u37 Z1974 37),Z2764⟩,⟨(R u15 Z524 15),Z1389,Z2135,(R u57 Z2928 57)⟩,⟨Z793,Z1584,Z2340,(R u128 Z3310 128)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1809,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1029,(R Z1815 u97 97),Z2474⟩,⟨⟨(R u15 Z305 15),Z4018,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1202,(R u101 Z1988 101),Z2769⟩,⟨(R u15 Z531 15),Z1421,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨Z819,(R Z1600 u79 79),Z2345,Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),Z1859,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z402,Z4063,Z402,Z402⟩,Z1231,Z2024,Z2806⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1488 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z921,Z1724,Z2370,Z3390⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3870,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R u37 Z1906 37),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z443 65),Z4113,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2049,Z2841⟩,⟨Z719,(R u30 Z1517 30),Z2254,(R u30 Z3168 30)⟩,⟨Z944,Z1754,(R u15 Z2391 15),Z3500⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3932 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1171 85),Z1957,Z2680⟩,⟨⟨Z492,Z4140,Z492,Z492⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2083 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1563 15),(R u101 Z2316 101),Z3257⟩,⟨Z981,Z1785,(R Z2431 u79 79),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1039,Z1822,Z2488⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,Z1213,(R u101 Z1998 101),(R Z2777 u53 53)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1445 u76 76) u124 124),(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨Z883,(R u30 Z1609 30),Z2349,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),Z1868,Z2586⟩,⟨⟨Z406,Z4069,Z406,Z406⟩,(R u57 Z1245 57),Z2029,Z2814⟩,⟨Z678,(R u30 Z1501 30),Z2205,(R u57 Z3124 57)⟩,⟨Z925,Z1728,Z2374,Z3418⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1143 21),(R u37 Z1911 37),Z2630⟩,⟨⟨Z455,Z4117,Z455,Z455⟩,(R u30 Z1305 30),Z2055,(R Z2853 u117 117)⟩,⟨(R Z723 u94 94),(R u30 Z1521 30),(R (R Z2275 u76 76) u124 124),(R (R Z3209 u94 94) u122 122)⟩,⟨Z956,Z1758,(R u15 Z2398 15),Z3517⟩⟩,⟨⟨⟨Z179,(R (R Z3939 u12 12) u76 76),Z179,Z179⟩,Z1188,(R u37 Z1961 37),Z2689⟩,⟨⟨Z504,Z4147,Z504,Z504⟩,(R (R Z1367 u59 59) u155 155),(R u121 Z2102 121),(R u128 Z2903 128)⟩,⟨(R u15 Z780 15),(R u15 Z1570 15),Z2329,(R u128 Z3294 128)⟩,⟨Z989,Z1796,Z2437,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z363,Z4035,Z363,Z363⟩,Z1219,Z2011,Z2792⟩,⟨(R u15 Z622 15),(R u30 (R u21 Z1452 21) 30),(R Z2169 u122 122),(R u121 Z3036 121)⟩,⟨Z898,(R u128 Z1639 128),Z2356,Z3328⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,(R u85 Z1108 85),(R u37 Z1875 37),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z415 1),Z4075,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1256 u17 17),Z2034,(R Z2827 u53 53)⟩,⟨(R u30 Z687 30),(R u30 Z1507 30),Z2217,(R u121 Z3138 121)⟩,⟨Z929,(R Z1734 u33 33),Z2382,Z3475⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3922 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R u101 Z1932 101),Z2643⟩,⟨⟨Z469,Z4124,Z469,Z469⟩,(R (R Z1337 u94 94) u122 122),Z2062,Z2859⟩,⟨(R u15 Z730 15),Z1554,(R u37 Z2284 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z967,Z1765,(R u15 Z2402 15),Z3524⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3949,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1193,(R u37 Z1971 37),(R Z2698 u124 124)⟩,⟨⟨(R Z508 u76 76),Z4163,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1375,Z2117,(R u57 Z2925 57)⟩,⟨(R u15 Z787 15),Z1575,Z2335,(R u128 Z3304 128)⟩,⟨Z1001,Z1800,(R (R Z2457 u44 44) u176 176),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3745,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),Z1846,Z2551⟩,⟨⟨(R Z377 u136 136),Z4055,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1225,Z2019,Z2798⟩,⟨Z654,(R u21 Z1461 21),Z2188,(R u121 Z3040 121)⟩,⟨(R Z904 u17 17),(R u128 Z1651 128),Z2365,Z3359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,(R u101 Z1891 101),Z2607⟩,⟨⟨(R u65 Z434 65),Z4106,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),Z2044,Z2837⟩,⟨Z698,(R u30 Z1513 30),Z2221,(R Z3155 u117 117)⟩,⟨Z936,Z1750,Z2387,Z3493⟩⟩,⟨⟨⟨Z151,(R (R Z3928 u12 12) u76 76),Z151,Z151⟩,(R u85 Z1167 85),(R u101 Z1937 101),Z2674⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,Z1341,(R u57 Z2070 57),Z2875⟩,⟨(R u15 Z736 15),(R u15 Z1559 15),(R u37 Z2296 37),(R u128 Z3245 128)⟩,⟨Z971,Z1773,Z2414,Z3547⟩⟩,⟨⟨⟨Z288,Z3953,Z288,Z288⟩,Z1197,(R Z1983 u167 167),Z2765⟩,⟨(R u15 Z525 15),Z1390,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z797,Z1586,Z2341,(R u128 (R Z3311 u124 124) 128)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1810,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1036,(R Z1817 u97 97),(R u128 Z2478 128)⟩,⟨⟨(R u15 Z308 15),Z4019,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1203,(R u101 Z1995 101),Z2770⟩,⟨Z532,Z1422,Z2147,(R u121 Z2939 121)⟩,⟨Z823,(R Z1603 u79 79),Z2346,Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 (R u21 Z1078 21) 30),Z1865,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,Z1235,Z2025,Z2811⟩,⟨Z671,(R u85 Z1490 85),(R (R Z2196 u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z922,Z1725,Z2371,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3871,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u37 Z1907 37),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u30 Z1293 30),Z2050,Z2849⟩,⟨(R Z720 u94 94),(R u30 Z1518 30),Z2260,(R u30 Z3178 30)⟩,⟨Z945,Z1755,(R u15 Z2392 15),Z3501⟩⟩,⟨⟨⟨Z173,(R (R Z3933 u12 12) u76 76),Z173,Z173⟩,Z1180,Z1958,Z2683⟩,⟨⟨Z495,Z4141,Z495,Z495⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2093 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R (R u15 Z746 15) u143 143),(R u15 Z1565 15),(R u101 Z2320 101),Z3263⟩,⟨Z982,(R Z1787 u33 33),(R Z2432 u79 79),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,Z1825,(R u57 Z2490 57)⟩,⟨⟨Z336,Z4032,Z336,Z336⟩,Z1215,(R u101 Z1999 101),(R Z2778 u53 53)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1446 u76 76) u124 124),(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨Z894,Z1614,Z2351,Z3323⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u30 (R u21 Z1085 21) 30),Z1869,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1248 57),Z2030,Z2815⟩,⟨(R u30 Z683 30),(R u30 Z1503 30),Z2211,(R Z3129 u53 53)⟩,⟨Z926,Z1729,Z2375,Z3420⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R u37 Z1912 37),Z2639⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2056,(R Z2854 u117 117)⟩,⟨(R u15 Z725 15),(R u30 Z1524 30),Z2276,Z3211⟩,⟨(R Z957 u17 17),(R Z1760 u97 97),Z2399,Z3519⟩⟩,⟨⟨⟨Z180,Z3943,Z180,Z180⟩,Z1189,(R u37 Z1962 37),Z2692⟩,⟨⟨Z505,Z4150,Z505,Z505⟩,Z1372,(R u121 Z2106 121),Z2908⟩,⟨(R u15 Z781 15),Z1571,Z2330,(R u128 Z3298 128)⟩,⟨Z990,Z1797,Z2439,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1050 21),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2541⟩,⟨⟨Z370,Z4048,Z370,Z370⟩,Z1220,Z2016,Z2794⟩,⟨(R Z643 u5 5),(R u30 (R u21 Z1455 21) 30),Z2170,(R u121 Z3037 121)⟩,⟨Z899,(R u128 Z1641 128),Z2359,Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R u37 Z1879 37),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z420 1),Z4077,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1265 121),Z2035,(R Z2829 u53 53)⟩,⟨(R u30 Z688 30),(R u30 Z1510 30),Z2218,(R u121 Z3143 121)⟩,⟨(R Z930 u81 81),(R Z1735 u33 33),Z2383,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3923 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),(R u101 Z1933 101),Z2644⟩,⟨⟨Z476,Z4126,Z476,Z476⟩,(R Z1338 u122 122),Z2063,Z2862⟩,⟨(R u15 Z731 15),(R u15 Z1556 15),(R u37 Z2285 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z968,Z1770,Z2409,Z3525⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3950,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1194,(R u37 Z1972 37),(R Z2699 u124 124)⟩,⟨⟨(R Z511 u76 76),Z4164,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1384,Z2122,(R u57 Z2926 57)⟩,⟨Z791,Z1580,Z2336,(R u128 Z3305 128)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1801,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),Z1849,Z2560⟩,⟨⟨Z395,Z4057,Z395,Z395⟩,Z1226,Z2020,(R Z2800 u117 117)⟩,⟨(R (R Z665 u69 69) u79 79),(R u21 Z1462 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨(R Z906 u17 17),(R Z1653 u94 94),Z2366,Z3375⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u101 Z1895 101),Z2610⟩,⟨⟨(R u65 Z437 65),Z4107,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),Z2045,Z2838⟩,⟨Z706,(R u30 Z1514 30),Z2222,Z3158⟩,⟨Z941,Z1751,Z2388,Z3495⟩⟩,⟨⟨⟨Z157,(R (R Z3929 u12 12) u76 76),Z157,Z157⟩,(R u85 Z1168 85),(R u101 Z1938 101),Z2676⟩,⟨⟨(R Z480 u12 12),Z4134,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1353,(R u57 Z2074 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z742 15),Z1560,(R Z2299 u173 173),(R u128 Z3246 128)⟩,⟨Z972,Z1774,Z2416,Z3557⟩⟩,⟨⟨⟨Z291,Z3954,Z291,Z291⟩,Z1199,(R u101 Z1985 101),Z2766⟩,⟨Z528,Z1391,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨(R Z803 u12 12),Z1588,Z2342,(R u128 (R Z3312 u124 124) 128)⟩,⟨Z1017,Z1811,(R u128 Z2467 128),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3663,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1037,Z1818,(R u128 Z2480 128)⟩,⟨⟨(R u15 Z317 15),Z4022,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1205,(R u101 Z1996 101),Z2771⟩,⟨Z554,Z1425,Z2152,(R u121 Z2940 121)⟩,⟨(R (R Z824 u76 76) u79 79),Z1606,Z2347,Z3319⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),Z1866,Z2580⟩,⟨⟨Z404,Z4067,Z404,Z404⟩,(R u57 Z1239 57),Z2026,Z2812⟩,⟨(R u30 Z674 30),(R u85 Z1493 85),Z2201,(R u57 Z3117 57)⟩,⟨Z923,Z1726,Z2372,Z3415⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3872,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),(R u37 Z1908 37),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z449 65),Z4115,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u30 Z1294 30),Z2052,Z2850⟩,⟨(R Z721 u94 94),(R u30 Z1519 30),(R (R Z2272 u76 76) u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z946,Z1756,Z2394,Z3505⟩⟩,⟨⟨⟨Z174,(R (R Z3936 u12 12) u76 76),Z174,Z174⟩,Z1182,(R u37 Z1959 37),Z2685⟩,⟨⟨Z502,Z4144,Z502,Z502⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2096 121),(R u128 Z2896 128)⟩,⟨(R (R u15 Z748 15) u143 143),Z1566,(R u101 Z2322 101),(R u128 Z3292 128)⟩,⟨(R Z983 u81 81),(R Z1788 u33 33),(R Z2433 u79 79),Z3601⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3670,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1041,Z1831,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4033,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1216,(R u101 Z2000 101),Z2790⟩,⟨Z618,Z1447,(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨Z896,(R u30 Z1620 30),Z2353,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),Z1870,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z411 1),Z4071,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1251 57),Z2031,Z2823⟩,⟨Z684,(R u30 Z1504 30),Z2214,(R u121 Z3132 121)⟩,⟨Z927,Z1730,Z2377,Z3445⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3914,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1154 u151 151),(R u37 Z1913 37),Z2641⟩,⟨⟨Z465,Z4122,Z465,Z465⟩,Z1328,Z2057,(R Z2855 u117 117)⟩,⟨(R u15 Z727 15),(R u30 Z1525 30),(R u37 Z2278 37),Z3231⟩,⟨(R Z959 u17 17),(R Z1761 u97 97),(R u15 Z2400 15),Z3521⟩⟩,⟨⟨⟨Z183,Z3945,Z183,Z183⟩,Z1190,(R u37 Z1969 37),(R Z2694 u124 124)⟩,⟨⟨(R Z506 u76 76),Z4152,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1373,(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨(R u15 Z785 15),(R u15 Z1572 15),Z2332,(R u128 Z3299 128)⟩,⟨Z992,Z1798,Z2450,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2547⟩,⟨⟨Z373,Z4050,Z373,Z373⟩,Z1222,Z2017,Z2796⟩,⟨Z650,(R u30 (R u21 Z1456 21) 30),Z2183,(R u121 Z3038 121)⟩,⟨Z901,(R u128 Z1642 128),Z2361,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2594⟩,⟨⟨(R u1 Z421 1),Z4078,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1268 121),Z2042,(R Z2830 u53 53)⟩,⟨Z689,(R u30 Z1511 30),Z2219,(R u121 Z3144 121)⟩,⟨(R Z932 u81 81),(R Z1737 u33 33),Z2385,Z3489⟩⟩,⟨⟨⟨Z139,(R (R Z3924 u12 12) u76 76),Z139,Z139⟩,(R u85 Z1159 85),(R u101 Z1934 101),Z2645⟩,⟨⟨Z477,Z4131,Z477,Z477⟩,(R (R Z1339 u94 94) u122 122),Z2064,Z2863⟩,⟨(R u15 Z733 15),Z1557,(R u37 Z2287 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z969,Z1771,Z2411,Z3545⟩⟩,⟨⟨⟨Z284,Z3951,Z284,Z284⟩,Z1195,(R u37 Z1973 37),Z2753⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,Z1388,Z2124,(R u57 Z2927 57)⟩,⟨Z792,Z1583,Z2339,(R u128 Z3306 128)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1808,(R (R Z2459 u64 64) u176 176),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3747,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1853,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z400,Z4058,Z400,Z400⟩,Z1227,Z2022,(R Z2802 u117 117)⟩,⟨(R (R Z666 u69 69) u79 79),(R u21 Z1467 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨(R Z908 u17 17),Z1712,Z2367,Z3385⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2613⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),Z2046,Z2839⟩,⟨Z715,(R u30 Z1515 30),Z2250,Z3166⟩,⟨Z942,Z1752,(R u15 Z2389 15),Z3496⟩⟩,⟨⟨⟨Z160,(R (R Z3930 u12 12) u76 76),Z160,Z160⟩,(R u85 Z1169 85),(R u101 Z1939 101),Z2677⟩,⟨⟨(R Z481 u12 12),Z4137,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1355,(R u57 Z2076 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z743 15),(R u15 Z1561 15),(R u101 Z2310 101),Z3251⟩,⟨Z979,Z1775,Z2420,Z3560⟩⟩,⟨⟨⟨Z292,Z3959,Z292,Z292⟩,Z1200,(R u101 Z1986 101),Z2767⟩,⟨(R u15 Z529 15),Z1392,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z817,Z1592,Z2343,(R u128 (R Z3315 u124 124) 128)⟩,⟨Z1021,(R Z1813 u97 97),Z2472,Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
